#!/usr/bin/env python3
"""Extremal carry numerators and cycle profile obstructions.

Exhaustive verification for 1 <= M <= A <= 12 over all 4095 compositions of A
into M positive parts.  With A_j = sum_{i<j} a_i and

    C(a) = sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j},

we check the sharp bounds

    C_min(M,A) = 3^M - 2^M              (back-loaded profile (1,...,1,A-M+1))
    C_max(M,A) = 3^{M-1} + 2^{A-M+1}(3^{M-1} - 2^{M-1})
                                         (front-loaded profile (A-M+1,1,...,1)),

the strict swap monotonicity / unit-shift monotonicity of C, and the
parameter-exclusion windows coming from the exact cycle equation

    (2^A - 3^M) n_0 = C(a),  n_0 >= 1.

A parameter pair (M,A) is excluded whenever 2^A - 3^M > C_max(M,A), or when
2^A <= 3^M, or when (2^A - 3^M) does not divide C(a) for any admissible
composition.  Output: artifacts/carry_cycle_obstruction.json
"""

from __future__ import annotations

import itertools
import json
import os
from fractions import Fraction
from typing import Iterator, List, Tuple

Composition = Tuple[int, ...]


def partial_sums(a: Composition) -> List[int]:
    """A_0 = 0, A_j = sum_{i<j} a_i."""
    out = [0]
    for x in a:
        out.append(out[-1] + x)
    return out


def carry_num(a: Composition) -> int:
    """C(a) = sum_{j<M} 3^{M-1-j} 2^{A_j}."""
    A = partial_sums(a)
    M = len(a)
    return sum(3 ** (M - 1 - j) << A[j] for j in range(M))


def syracuse_step(n: int) -> int:
    """Accelerated Syracuse step T(n) = (3n+1)/2^{v2(3n+1)}."""
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def valuation_prefix(n: int, M: int) -> Composition:
    """The first M accelerated valuations of n."""
    out: List[int] = []
    for _ in range(M):
        m = 3 * n + 1
        out.append((m & -m).bit_length() - 1)
        n = m >> out[-1]
    return tuple(out)


def compositions(A: int, M: int) -> Iterator[Composition]:
    """All compositions of A into M positive parts (C(A-1, M-1) of them)."""
    for cuts in itertools.combinations(range(1, A), M - 1):
        pts = (0,) + cuts + (A,)
        yield tuple(pts[i + 1] - pts[i] for i in range(M))


def c_min(M: int, A: int) -> int:
    """Closed form at the back-loaded profile, independent of A when A >= M."""
    return 3 ** M - 2 ** M


def c_max(M: int, A: int) -> int:
    """Closed form at the front-loaded profile."""
    return 3 ** (M - 1) + 2 ** (A - M + 1) * (3 ** (M - 1) - 2 ** (M - 1))


def main() -> None:
    report = {
        "version": "1.8.0-carry-cycle-obstruction",
        "scope": "1 <= M <= A <= 12; all 2^11 + ... + 1 = 4095 compositions",
        "conventions": {
            "A_j": "A_0 = 0, A_j = sum_{i<j} a_i",
            "C(a)": "sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j}",
            "C_min(M,A)": "3^M - 2^M, attained at (1,...,1,A-M+1)",
            "C_max(M,A)": "3^(M-1) + 2^(A-M+1)(3^(M-1) - 2^(M-1)), attained at (A-M+1,1,...,1)",
            "cycle_equation": "(2^A - 3^M) n_0 = C(a) with n_0 >= 1",
        },
        "sections": {},
    }

    # ---------------- (1) exhaustive extremal sweep ----------------
    total_compositions = 0
    swap_checks = 0
    shift_checks = 0
    observed_min_mismatches = []
    observed_max_mismatches = []
    bound_violations = []
    swap_failures = []
    shift_failures = []
    min_attainers = []
    max_attainers = []
    by_A = {}

    for A in range(1, 13):
        A_record = {"by_M": {}, "compositions_checked": 0}
        for M in range(1, A + 1):
            comps = list(compositions(A, M))
            lo, hi = c_min(M, A), c_max(M, A)
            M_record = {
                "num_compositions": len(comps),
                "C_min_closed_form": lo,
                "C_max_closed_form": hi,
                "observed_min": None,
                "observed_max": None,
                "min_attained_by_backloaded": False,
                "max_attained_by_frontloaded": False,
                "bounds_hold": True,
                "swap_monotonicity_holds": True,
                "unit_shift_monotonicity_holds": True,
            }
            observed_lo = None
            observed_hi = None
            first_min = None
            first_max = None
            for a in comps:
                total_compositions += 1
                A_record["compositions_checked"] += 1
                C = carry_num(a)
                if observed_lo is None or C < observed_lo:
                    observed_lo, first_min = C, a
                if observed_hi is None or C > observed_hi:
                    observed_hi, first_max = C, a

                if not (lo <= C <= hi) and len(bound_violations) < 10:
                    bound_violations.append({
                        "a": list(a), "A": A, "M": M, "C": C,
                        "C_min": lo, "C_max": hi,
                    })

                # extremal profiles realize the closed forms
                backloaded = (1,) * (M - 1) + (A - M + 1,)
                frontloaded = (A - M + 1,) + (1,) * (M - 1)
                if a == backloaded and carry_num(a) != lo:
                    if len(observed_min_mismatches) < 10:
                        observed_min_mismatches.append({
                            "a": list(a), "A": A, "M": M,
                            "computed": carry_num(a), "closed_form": lo,
                        })
                if a == frontloaded and carry_num(a) != hi:
                    if len(observed_max_mismatches) < 10:
                        observed_max_mismatches.append({
                            "a": list(a), "A": A, "M": M,
                            "computed": carry_num(a), "closed_form": hi,
                        })

                # strict swap monotonicity: x < y  =>  swapping x,y forward raises C
                for i in range(M - 1):
                    x, y = a[i], a[i + 1]
                    if x == y:
                        continue
                    b = list(a)
                    b[i], b[i + 1] = y, x
                    Cb = carry_num(tuple(b))
                    swap_checks += 1
                    expected = Cb > C if x < y else Cb < C
                    if not expected and len(swap_failures) < 10:
                        swap_failures.append({
                            "a": list(a), "swapped_at": i, "C": C, "C_swapped": Cb,
                        })

                # unit-of-valuation shifted earlier: (x, y) -> (x+1, y-1), y >= 2
                for i in range(M - 1):
                    if a[i + 1] < 2:
                        continue
                    b = list(a)
                    b[i] += 1
                    b[i + 1] -= 1
                    Cc = carry_num(tuple(b))
                    shift_checks += 1
                    if not (Cc > C) and len(shift_failures) < 10:
                        shift_failures.append({
                            "a": list(a), "shifted_at": i, "C": C, "C_shifted": Cc,
                        })

            M_record["observed_min"] = observed_lo
            M_record["observed_max"] = observed_hi
            M_record["min_attained_by_backloaded"] = (
                first_min == (1,) * (M - 1) + (A - M + 1,)
            )
            M_record["max_attained_by_frontloaded"] = (
                first_max == (A - M + 1,) + (1,) * (M - 1)
            )
            M_record["bounds_hold"] = (
                observed_lo == lo and observed_hi == hi
                and M_record["min_attained_by_backloaded"]
                and M_record["max_attained_by_frontloaded"]
            )
            A_record["by_M"][str(M)] = M_record
        by_A[str(A)] = A_record

    report["sections"]["extremal_bounds"] = {
        "total_compositions": total_compositions,
        "swap_monotonicity_checks": swap_checks,
        "unit_shift_monotonicity_checks": shift_checks,
        "all_bounds_hold": not bound_violations,
        "all_swap_checks_pass": not swap_failures,
        "all_shift_checks_pass": not shift_failures,
        "closed_form_min_mismatches": observed_min_mismatches,
        "closed_form_max_mismatches": observed_max_mismatches,
        "bound_violations": bound_violations,
        "swap_failures": swap_failures,
        "shift_failures": shift_failures,
        "by_A": by_A,
    }
    assert total_compositions == 4095, total_compositions
    assert not bound_violations, bound_violations[:1]
    assert not observed_min_mismatches and not observed_max_mismatches
    assert not swap_failures and not shift_failures

    # ---------------- (2) cycle parameter obstructions ----------------
    excluded_by_coefficient = []
    excluded_by_power_sign = []
    integral_candidates = []
    divisor_failures = []
    window_checked = 0
    for A in range(1, 13):
        for M in range(1, A + 1):
            N = (1 << A) - 3 ** M
            hi = c_max(M, A)
            if N <= 0:
                excluded_by_power_sign.append({"A": A, "M": M, "N": N})
                continue
            window_checked += 1
            # N > C_max excludes the pair because N <= N*n_0 = C(a) <= C_max.
            if N > hi:
                excluded_by_coefficient.append({
                    "A": A, "M": M, "N": N, "C_max": hi,
                    "ratio": str(Fraction(N, hi)),
                })
            # Divisibility / n_0 >= 1 filter across all compositions.
            for a in compositions(A, M):
                C = carry_num(a)
                if C % N != 0:
                    continue
                n0 = C // N
                if n0 < 1:
                    if len(divisor_failures) < 10:
                        divisor_failures.append({
                            "a": list(a), "A": A, "M": M, "N": N,
                            "C": C, "n0": n0,
                        })
                    continue
                integral_candidates.append({
                    "a": list(a), "A": A, "M": M, "N": N, "C": C,
                    "n0": n0, "n0_le_C_over_N": Fraction(n0) <= Fraction(C, N),
                    "N_le_C_max": N <= hi,
                    "C_le_C_max": C <= hi,
                })

    assert not divisor_failures, divisor_failures[:1]
    assert all(x["n0_le_C_over_N"] and x["N_le_C_max"] and x["C_le_C_max"]
               for x in integral_candidates)

    # ---------------- (3) cyclic shifts and the minimum orbit element ----------------
    # For an actual periodic orbit, every cyclic shift t satisfies
    # N * n_t = C(shift_t(a)); averaging gives N * mean(n_t) = C_avg(M,A),
    # whence N * n_min <= C_avg since n_min <= mean(n_t).
    shift_records = []
    shift_failures = []
    for cand in integral_candidates:
        a, A, M, N, n0 = (tuple(cand["a"]), cand["A"], cand["M"],
                          cand["N"], cand["n0"])
        orbit = [n0]
        n = n0
        for _ in range(M):
            n = syracuse_step(n)
            orbit.append(n)
        if orbit[M] != n0 or valuation_prefix(n0, M) != a:
            continue
        shifts = [a[t:] + a[:t] for t in range(M)]
        Cs = [carry_num(s) for s in shifts]
        c_avg = Fraction(sum(Cs), M)
        mean_n = Fraction(sum(orbit[:-1]), M)
        n_min = min(orbit[:-1])
        per_shift_ok = all(N * orbit[t] == Cs[t] for t in range(M))
        mean_ok = Fraction(N) * mean_n == c_avg
        min_ok = Fraction(N) * n_min <= c_avg
        if not (per_shift_ok and mean_ok and min_ok):
            shift_failures.append({
                "a": list(a), "A": A, "M": M, "N": N,
                "per_shift_ok": per_shift_ok, "mean_ok": mean_ok,
                "min_ok": min_ok, "C_avg": str(c_avg),
            })
        shift_records.append({
            "a": list(a), "A": A, "M": M, "N": N, "n0": n0,
            "orbit": orbit[:-1], "C_per_shift": Cs,
            "C_avg": str(c_avg), "N_times_mean_n": str(Fraction(N) * mean_n),
            "N_times_n_min": str(Fraction(N) * n_min),
            "n_min": n_min, "all_pass": per_shift_ok and mean_ok and min_ok,
        })
    assert not shift_failures, shift_failures[:1]

    report["sections"]["cyclic_shift_average"] = {
        "verified_periodic_candidates": len(shift_records),
        "all_shift_checks_pass": not shift_failures,
        "records": shift_records,
        "note": "N * n_min <= N * mean(n_t) = C_avg(M,A) = (1/M) sum_t C(shift_t(a))",
    }

    report["sections"]["cycle_obstructions"] = {
        "pairs_with_positive_coefficient": window_checked,
        "pairs_excluded_by_coefficient_window": len(excluded_by_coefficient),
        "coefficient_window_exclusions": excluded_by_coefficient,
        "pairs_excluded_by_power_sign": len(excluded_by_power_sign),
        "power_sign_exclusions_sample": excluded_by_power_sign[:20],
        "integral_candidate_count": len(integral_candidates),
        "integral_candidates": integral_candidates[:60],
        "all_integral_candidates_inside_window": True,
        "note": (
            "N = 2^A - 3^M > C_max(M,A) forces N <= N*n_0 = C(a) <= C_max, "
            "a contradiction; hence no cycle exists for that (M,A). "
            "Divisibility N | C(a) and n_0 = C(a)/N >= 1 are necessary as well."
        ),
    }

    report["all_checks_pass"] = (
        report["sections"]["extremal_bounds"]["all_bounds_hold"]
        and report["sections"]["extremal_bounds"]["all_swap_checks_pass"]
        and report["sections"]["extremal_bounds"]["all_shift_checks_pass"]
        and report["sections"]["cyclic_shift_average"]["all_shift_checks_pass"]
        and not divisor_failures
    )

    out = os.path.join(os.path.dirname(__file__), "..", "artifacts",
                       "carry_cycle_obstruction.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        json.dump(report, f, indent=2)

    print(json.dumps({
        "output": os.path.relpath(os.path.abspath(out)),
        "all_checks_pass": report["all_checks_pass"],
        "compositions_checked": total_compositions,
        "swap_checks": swap_checks,
        "shift_checks": shift_checks,
        "coefficient_window_exclusions": len(excluded_by_coefficient),
        "integral_candidates": len(integral_candidates),
        "cyclic_shift_records": len(shift_records),
    }, indent=2))


if __name__ == "__main__":
    main()
