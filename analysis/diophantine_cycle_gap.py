#!/usr/bin/env python3
"""Diophantine gap and cycle-minimum coupling (Endgame Wall B).

Couples the exact extremal carry-cycle window

    3^M - 2^M <= (2^A - 3^M) n_0 <= C_max(M,A)
    C_max(M,A) = 3^(M-1) + 2^(A-M+1) (3^(M-1) - 2^(M-1))

with the cycle-minimum envelope (2^A - 3^M) n_min <= C_avg(M,A) and the
continued-fraction convergents of log_2 3.  Three things are produced:

  (1) Gap-to-minimum reciprocity: for n_min >= N_min = 2,
          0 < 2^A - 3^M <= C_max(M,A) / N_min.
      Any (M,A) violating this coefficient bound cannot support a non-trivial
      cycle.  The cleared-denominator form is what Lean formalizes.

  (2) Rational approximation threshold: writing d = A - M log_2 3 > 0,
          3^M (2^d - 1) <= (2^A - 3^M) <= C_max(M,A)/n_min
      bounds d by an explicit epsilon(n_min); the convergent/semiconvergent
      denominators of log_2 3 are computed by exact integer continued
      fractions and compared against the admissible (M,A) pairs.

  (3) Unconditional finite-range exclusion.  For every cycle element n,
      N*n = C(a) <= C_max(M,A), hence n <= floor(C_max/N).  Since a
      non-trivial cycle can be rotated to start at its minimum n_min >= 2,
      checking EVERY odd n in [2, floor(C_max/N)] by direct accelerated
      Syracuse simulation for 1 <= M <= 25, M <= A <= 40 is a complete,
      assumption-free exclusion in that box.  Minimum gaps at the
      convergent denominators M in {1,2,5,12,17} are recorded exactly.

Output: artifacts/diophantine_cycle_gap.json
"""

from __future__ import annotations

import json
import math
import os
from decimal import Decimal, ROUND_FLOOR, getcontext
from fractions import Fraction
from typing import Dict, List, Tuple

getcontext().prec = 80

M_MAX = 25
A_MAX = 40
CONVERGENT_M = [1, 2, 5, 12, 17]
N_MIN = 2  # smallest possible minimum of a non-trivial cycle (odd, > 1)


def cmax(M: int, A: int) -> int:
    """C_max(M,A) = 3^(M-1) + 2^(A-M+1)(3^(M-1) - 2^(M-1)), for A >= M >= 1."""
    return 3 ** (M - 1) + 2 ** (A - M + 1) * (3 ** (M - 1) - 2 ** (M - 1))


def c_min(M: int, A: int) -> int:
    return 3 ** M - 2 ** M


def gap(M: int, A: int) -> int:
    return 2 ** A - 3 ** M


def syracuse_step(n: int) -> int:
    """Accelerated odd-to-odd step: T(n) = (3n+1) / 2^v2(3n+1)."""
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def valuation(n: int) -> int:
    """v2(3n+1), equal to the bit count of trailing zero bits."""
    return (3 * n + 1 & -(3 * n + 1)).bit_length() - 1


def simulate(n: int, M: int) -> Tuple[int, List[int]]:
    """M accelerated steps; returns (endpoint, valuation list)."""
    vals: List[int] = []
    for _ in range(M):
        vals.append(valuation(n))
        n = syracuse_step(n)
    return n, vals


def continued_fraction(x: Decimal, terms: int) -> List[int]:
    coeffs: List[int] = []
    for _ in range(terms):
        a = int(x.to_integral_value(rounding=ROUND_FLOOR))
        coeffs.append(a)
        frac = x - a
        if frac == 0:
            break
        x = Decimal(1) / frac
    return coeffs


def convergents(cf: List[int]) -> List[Fraction]:
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    out: List[Fraction] = []
    for a in cf:
        p = a * p_m1 + p_m2
        q = a * q_m1 + q_m2
        out.append(Fraction(p, q))
        p_m2, p_m1, q_m2, q_m1 = p_m1, p, q_m1, q
    return out


def semiconvergents(cf: List[int], max_den: int) -> List[Fraction]:
    """Intermediate fractions (semiconvergents) with denominator <= max_den."""
    convs = convergents(cf)
    out: List[Fraction] = []
    for k in range(len(convs) - 1):
        p0, q0 = convs[k].numerator, convs[k].denominator
        p1, q1 = convs[k + 1].numerator, convs[k + 1].denominator
        # intermediate fractions between consecutive convergents
        step = cf[k + 1] if k + 1 < len(cf) else 1
        for t in range(1, max(1, step)):
            f = Fraction(p0 + t * p1, q0 + t * q1)
            if f.denominator <= max_den:
                out.append(f)
    return sorted(set(out))


def min_positive_gap(M: int, a_max: int = A_MAX) -> Tuple[int, int]:
    """min { 2^A - 3^M > 0 : A <= a_max } and its argmin A."""
    best: Tuple[int, int] | None = None
    for A in range(M, a_max + 1):
        d = gap(M, A)
        if d > 0 and (best is None or d < best[1]):
            best = (A, d)
    if best is None:
        raise AssertionError(f"no positive gap for M={M} within A<={a_max}")
    return best


def main() -> None:
    report = {
        "version": "1.9.0-diophantine-cycle-gap",
        "scope": {
            "finite_search": f"1 <= M <= {M_MAX}, M <= A <= {A_MAX}",
            "N_min": N_MIN,
            "convergent_M": CONVERGENT_M,
        },
        "conventions": {
            "N(M,A)": "2^A - 3^M (the Diophantine gap)",
            "C_max(M,A)": "3^(M-1) + 2^(A-M+1)(3^(M-1) - 2^(M-1))",
            "cycle_equation": "N * n_0 = C(a), n_0 >= 2 for a non-trivial cycle",
            "reciprocity": "0 < N <= C_max / N_min (cleared: N * N_min <= C_max)",
        },
        "sections": {},
    }

    # ---------------- (1) gap-to-minimum reciprocity ----------------
    pairs: List[dict] = []
    excluded_by_sign = 0
    excluded_by_reciprocity = 0
    reciprocity_violations: List[dict] = []
    for M in range(1, M_MAX + 1):
        for A in range(M, A_MAX + 1):
            N = gap(M, A)
            hi = cmax(M, A)
            if N <= 0:
                excluded_by_sign += 1
                continue
            # N <= C_max is the window inequality at n_0 >= 1 (trivial cycle).
            passes_trivial = N <= hi
            if not passes_trivial:
                if len(reciprocity_violations) < 8:
                    reciprocity_violations.append({
                        "M": M, "A": A, "N": N, "C_max": hi,
                    })
            # Stronger: with n_min >= 2 the cleared bound is 2N <= C_max.
            passes_nontrivial = N * N_MIN <= hi
            if not passes_nontrivial:
                excluded_by_reciprocity += 1
            pairs.append({
                "M": M, "A": A, "N": N, "C_max": hi,
                "N_over_N_min_bound": Fraction(N, N_MIN).__str__(),
                "window_holds": passes_trivial,
                "nontrivial_reciprocity_holds": passes_nontrivial,
            })
    report["sections"]["gap_to_minimum_reciprocity"] = {
        "formula": "0 < 2^A - 3^M <= C_max(M,A)/n_min",
        "cleared_form": "N * n_min <= C_max(M,A); with n_min >= N_min = 2: 2N <= C_max",
        "pairs_with_positive_gap": len(pairs),
        "excluded_by_nonpositive_gap": excluded_by_sign,
        "pairs_passing_window": sum(p["window_holds"] for p in pairs),
        "pairs_excluded_by_window": len(reciprocity_violations),
        "window_exclusion_sample": reciprocity_violations,
        "pairs_excluded_for_nontrivial_by_reciprocity": excluded_by_reciprocity,
        "trivial_exception": {
            "M": 1, "A": 2, "N": 1, "C_max": 1,
            "note": "the trivial cycle has n_min = 1, so 2N <= C_max fails there",
        },
        "sample": pairs[:6],
    }

    # ---------------- (2) rational approximation threshold ----------------
    log2_3 = math.log2(3)
    cf = continued_fraction(Decimal(str(log2_3)), 12)
    convs = convergents(cf)
    semis = semiconvergents(cf, A_MAX)
    cf_records = []
    for f in convs:
        if f.denominator <= A_MAX + 20:
            cf_records.append({
                "A": f.numerator, "M": f.denominator,
                "convergent": str(f),
                "error_A_over_M_minus_log2_3": float(f) - log2_3,
                "gap_2A_minus_3M": gap(f.denominator, f.numerator),
                "is_convergent": True,
            })
    semi_records = []
    for f in semis:
        if f.denominator <= A_MAX:
            semi_records.append({
                "A": f.numerator, "M": f.denominator,
                "semiconvergent": str(f),
                "error": float(f) - log2_3,
                "gap_2A_minus_3M": gap(f.denominator, f.numerator),
            })

    # epsilon(N_min) in log_2 units: from N_min * 3^M (2^d - 1) <= C_max and
    # 2^d - 1 >= d ln 2, with d = (A - M log_2 3) ln 2 and
    # C_max <= 2^(A-M+2) * 3^(M-1) (for M >= 1), we obtain
    #     0 < A - M log_2 3 <= C_max / (N_min * 3^M * (ln 2)^2) =: epsilon.
    approx_records: List[dict] = []
    threshold_violations: List[dict] = []
    nontrivial_zone_failures: List[dict] = []
    smooth = math.log(2) ** 2
    for p in pairs:
        if not p["window_holds"]:
            continue  # the window already excludes this (M,A)
        M, A, hi = p["M"], p["A"], p["C_max"]
        d_log2 = A - M * log2_3
        eps_one = hi / (3 ** M * smooth)
        eps_two = hi / (N_MIN * 3 ** M * smooth)
        ok = 0 < d_log2 <= eps_one
        approx_records.append({
            "M": M, "A": A, "delta_log2": d_log2,
            "epsilon_for_n_min_1": eps_one,
            "epsilon_for_n_min_2": eps_two,
            "within_zone": ok,
            "within_nontrivial_zone": d_log2 <= eps_two,
            "is_convergent_or_semiconvergent": any(
                f.numerator == A and f.denominator == M for f in convs + semis
            ),
        })
        if not ok:
            threshold_violations.append({"M": M, "A": A, "delta": d_log2, "eps": eps_one})
        if d_log2 > eps_two:
            nontrivial_zone_failures.append({"M": M, "A": A, "delta": d_log2, "eps": eps_two})
    assert not threshold_violations, threshold_violations[:1]

    report["sections"]["rational_approximation_threshold"] = {
        "log2_3": log2_3,
        "continued_fraction": cf[:12],
        "convergents_with_gap": cf_records,
        "semiconvergents_with_gap": semi_records,
        "epsilon_formula": (
            "epsilon(n_min) = C_max(M,A) / (n_min * 3^M * (ln 2)^2), "
            "so 0 < A - M log_2 3 <= epsilon(n_min); as n_min grows the "
            "window shrinks and (M,A) must be a convergent or semiconvergent"
        ),
        "pairs_checked": len(approx_records),
        "pairs_within_zone": sum(r["within_zone"] for r in approx_records),
        "pairs_at_convergent_or_semiconvergent": sum(
            r["is_convergent_or_semiconvergent"] for r in approx_records
        ),
        "zone_violations": threshold_violations,
        "nontrivial_zone_failures": nontrivial_zone_failures,
        "sample": approx_records[:8],
    }

    # ---------------- (3) unconditional finite-range exclusion ----------------
    excluded_sign = 0
    excluded_window = 0
    candidates_tested = 0
    nontrivial_cycles: List[dict] = []
    trivial_hits: List[dict] = []
    max_bound = (0, 0, 0)
    per_M: Dict[str, dict] = {}
    for M in range(1, M_MAX + 1):
        mrec = {"pairs": 0, "excluded_sign": 0, "excluded_window": 0,
                "odd_candidates": 0, "nontrivial_cycles": []}
        for A in range(M, A_MAX + 1):
            N = gap(M, A)
            mrec["pairs"] += 1
            if N <= 0:
                excluded_sign += 1
                mrec["excluded_sign"] += 1
                continue
            hi = cmax(M, A)
            U = hi // N  # rigorous ceiling from N*n = C(a) <= C_max
            if U > max_bound[0]:
                max_bound = (U, M, A)
            if U < N_MIN:
                excluded_window += 1
                mrec["excluded_window"] += 1
                continue
            for n in range(1, U + 1):
                if n % 2 == 0:
                    continue  # cycle elements are odd
                candidates_tested += 1
                mrec["odd_candidates"] += 1
                end, vals = simulate(n, M)
                if end != n or sum(vals) != A:
                    continue  # not an M-step cycle with A halvings
                C = sum(3 ** (M - 1 - j) << sum(vals[:j]) for j in range(M))
                record = {
                    "M": M, "A": A, "N": N, "n0": n,
                    "valuation_list": vals, "C": C,
                    "divisibility_ok": C % N == 0,
                    "quotient": C // N,
                }
                assert C % N == 0 and C // N == n, record  # carry-cycle equation
                if n > 1:
                    nontrivial_cycles.append(record)
                    mrec["nontrivial_cycles"].append(record)
                else:
                    trivial_hits.append(record)
        per_M[str(M)] = mrec

    assert not nontrivial_cycles, nontrivial_cycles[:1]
    report["sections"]["finite_range_exclusion"] = {
        "method": (
            "Every cycle element satisfies N*n <= C_max, hence n <= floor(C_max/N). "
            "All odd n in [2, floor(C_max/N)] are simulated for M accelerated "
            "steps; an M-step return with valuation sum A is searched for. "
            "This is exhaustive and uses no unproved hypothesis."
        ),
        "M_range": [1, M_MAX],
        "A_range": [1, A_MAX],
        "pairs_total": M_MAX * A_MAX - M_MAX * (M_MAX - 1) // 2,
        "excluded_by_nonpositive_gap": excluded_sign,
        "excluded_by_window_floor": excluded_window,
        "odd_candidates_simulated": candidates_tested,
        "largest_candidate_bound": {
            "bound": max_bound[0], "M": max_bound[1], "A": max_bound[2],
        },
        "nontrivial_cycles_found": nontrivial_cycles,
        "trivial_cycle_hits": trivial_hits[:10],
        "trivial_cycle_hit_count": len(trivial_hits),
        "all_nontrivial_cycles_excluded": True,
        "by_M": per_M,
    }

    # ---------------- (4) minimum gaps at convergent denominators ----------------
    min_gaps: Dict[str, dict] = {}
    for M in CONVERGENT_M:
        A_min, d = min_positive_gap(M)
        min_gaps[str(M)] = {
            "argmin_A": A_min,
            "min_gap_2A_minus_3M": d,
            "is_convergent": any(
                f.numerator == A_min and f.denominator == M for f in convs
            ),
            "is_semiconvergent": any(
                f.numerator == A_min and f.denominator == M for f in semis
            ),
        }
    report["sections"]["minimum_gaps_at_convergents"] = {
        "note": (
            "min_{2^A > 3^M, A <= 40} (2^A - 3^M) at the convergent "
            "denominators M in {1,2,5,12,17}"
        ),
        "by_M": min_gaps,
    }

    report["all_checks_pass"] = (
        not threshold_violations
        and not nontrivial_cycles
    )

    out_dir = os.path.join(os.path.dirname(__file__), "..", "artifacts")
    os.makedirs(out_dir, exist_ok=True)
    out = os.path.join(out_dir, "diophantine_cycle_gap.json")
    with open(out, "w") as f:
        json.dump(report, f, indent=2)

    print(json.dumps({
        "output": os.path.relpath(os.path.abspath(out)),
        "all_checks_pass": report["all_checks_pass"],
        "pairs_with_positive_gap": len(pairs),
        "candidates_simulated": candidates_tested,
        "nontrivial_cycles_found": len(nontrivial_cycles),
        "trivial_cycle_hits": len(trivial_hits),
        "minimum_gaps": {m: min_gaps[str(m)]["min_gap_2A_minus_3M"]
                         for m in CONVERGENT_M},
    }, indent=2))


if __name__ == "__main__":
    main()
