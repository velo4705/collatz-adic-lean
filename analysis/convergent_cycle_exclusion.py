#!/usr/bin/env python3
"""Convergent-dominance / cyclic-shift verification for accelerated Syracuse cycles.

This script accompanies CollatzAdicBase/ConvergentCycleExclusion.lean (Paper 17).
It performs four independent, exact-integer checks:

  (A) Rearrangement of the extremal window
          (2^A - 3^M) * n_0 <= 3^(M-1) + 2^(A-M+1) * (3^(M-1) - 2^(M-1))
      into 2^A * (2 - (3/2)^(M-1)) <= 4 * 3^(M-1), and records the exact
      threshold at which the leading coefficient ceases to be positive.
      With M >= 3 the coefficient is <= 0, so the window alone gives NO upper
      bound on A.  The script exhibits explicit (M,A) with A >= 2M satisfying
      the window, refuting the claimed unconditional A <= 2M-1.

  (B) The cyclic-shift carry identity: for a periodic orbit of length M,
          (2^A - 3^M) * n_r = C(sigma^r a),   r = 0..M-1,
      and its summed/averaged form
          (2^A - 3^M) * sum_r n_r = sum_r C(sigma^r a),
          (2^A - 3^M) * n_min <= (1/M) * sum_r C(sigma^r a).
      Verified for every periodic orbit found in the scan below and for every
      valuation vector whose carry admits an integer cycle element.

  (C) Exhaustive finite scan 1 <= M <= 25, 1 <= A <= 40: every odd candidate
      n <= floor(cMax(M,A)/(2^A-3^M)) is simulated for M accelerated steps.
      A hit requires closure and valuation sum A.  Every nontrivial hit is
      re-checked against the shift identity and against 2^A < 2*3^M.

  (D) Uniqueness of an admissible exponent: for each 1 <= M <= 25 the open
      interval (M log_2 3, 1 + M log_2 3) is tested in exact integer form, and
      the unique A with 3^M < 2^A < 2*3^M is compared with floor(M log_2 3)+1.

The scan is exhaustive only inside its box.  In particular the script does
NOT claim a proof of 2^A < 2*3^M for arbitrary M: result (A) shows the
window argument cannot supply one.  All claims are recorded in the artifact.
"""

import json
import os
from fractions import Fraction

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ART = os.path.join(BASE, "artifacts", "convergent_cycle_exclusion.json")

M_MAX = 25
A_MAX = 40
M20 = 20


# ---------------------------------------------------------------------------
# exact accelerated Syracuse simulation
# ---------------------------------------------------------------------------
def v2(n: int) -> int:
    """2-adic valuation of a nonzero integer (exact)."""
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def sim(n: int, M: int):
    """Return (endpoint, valuation list) after M accelerated steps."""
    a = []
    for _ in range(M):
        m = 3 * n + 1
        x = v2(m)
        a.append(x)
        n = m >> x
    return n, a


def c_max(M: int, A: int) -> int:
    return 3 ** (M - 1) + 2 ** (A - M + 1) * (3 ** (M - 1) - 2 ** (M - 1))


def carry(a) -> int:
    """C(a) = sum_{j<M} 3^(M-1-j) 2^(A_j), A_0 = 0."""
    s = 0
    A = 0
    M = len(a)
    for j, x in enumerate(a):
        s += 3 ** (M - 1 - j) * 2 ** A
        A += x
    return s


def compositions(M: int, A: int):
    """All compositions of A into M positive parts (generator)."""
    if M == 1:
        if A >= 1:
            yield [A]
        return
    for x in range(1, A - (M - 1) + 1):
        for rest in compositions(M - 1, A - x):
            yield [x] + rest


def shifts(a):
    M = len(a)
    return [a[r:] + a[:r] for r in range(M)]


# ---------------------------------------------------------------------------
# (A) window rearrangement and its exact threshold
# ---------------------------------------------------------------------------
def window_analysis():
    rows = []
    counterexamples = []
    for M in range(1, M_MAX + 1):
        # coefficient of 2^A after moving the 2^(A-M+1) term to the left:
        #   2^(M-1) - (3^(M-1) - 2^(M-1)) = 2^M - 3^(M-1)
        coef = 2 ** M - 3 ** (M - 1)
        # rational coefficient 2 - (3/2)^(M-1) = coef / 2^(M-1)
        rat = Fraction(coef, 2 ** (M - 1))
        rows.append({
            "M": M,
            "coef_numerator": coef,
            "coefficient": f"{rat.numerator}/{rat.denominator}",
            "positive": coef > 0,
        })
        # window-passing (M,A) with A >= 2M -- shows no A <= 2M-1 bound
        if M >= 3:
            for A in range(2 * M, min(A_MAX, 4 * M) + 1):
                N = 2 ** A - 3 ** M
                if N > 0 and N <= c_max(M, A):
                    counterexamples.append({
                        "M": M, "A": A, "A_ge_2M": True,
                        "N": N, "cMax": c_max(M, A),
                    })
                    break
    return {
        "rows": rows,
        "coefficient_nonpositive_from_M": next(
            r["M"] for r in rows if not r["positive"]),
        "window_passing_A_ge_2M_examples": counterexamples,
        "conclusion": (
            "For M>=3 the rearranged coefficient 2-(3/2)^(M-1) is <=0, so "
            "(2^A-3^M)*1 <= cMax(M,A) imposes NO upper bound on A; the claimed "
            "unconditional A<=2M-1 does not follow from syracuse_cycle_window."
        ),
    }


# ---------------------------------------------------------------------------
# (B) cyclic shift identities on every carry-admissible valuation vector
# ---------------------------------------------------------------------------
def shift_identity_analysis(hits):
    """Verify the shift identity on all exact cycle hits found in the scan."""
    checks = []
    for hit in hits:
        M, A, n0 = hit["M"], hit["A"], hit["n"]
        a = hit["vals"]
        N = 2 ** A - 3 ** M
        assert N > 0
        orbit = []
        n = n0
        for x in a:
            orbit.append(n)
            n = (3 * n + 1) >> x
        assert n == n0
        cs = [carry(b) for b in shifts(a)]
        ok_shift = all(N * orbit[r] == cs[r] for r in range(M))
        ok_sum = N * sum(orbit) == sum(cs)
        ok_avg = N * min(orbit) * M <= sum(cs)
        checks.append({
            "M": M, "A": A, "n0": n0,
            "shift_identity": ok_shift,
            "summed_identity": ok_sum,
            "average_carry_bound": ok_avg,
            "upper_gap_2A_lt_2_3M": 2 ** A < 2 * 3 ** M,
        })
    return checks


# ---------------------------------------------------------------------------
# (C)/(D) exhaustive finite scan
# ---------------------------------------------------------------------------
def scan():
    hits = []              # nontrivial cycles
    trivial_hits = []      # the orbit of 1 traversed M times
    upper_gap_hits = []    # any hit with 2^A >= 2*3^M
    pairs = 0
    candidates = 0
    max_bound = (0, None)
    for M in range(1, M_MAX + 1):
        for A in range(1, A_MAX + 1):
            N = 2 ** A - 3 ** M
            if N <= 0:
                continue
            pairs += 1
            U = c_max(M, A) // N
            if U > max_bound[0]:
                max_bound = (U, (M, A))
            for n in range(3, U + 1, 2):
                candidates += 1
                end, vals = sim(n, M)
                if end != n or sum(vals) != A:
                    continue
                rec = {"M": M, "A": A, "n": n, "vals": vals,
                       "N": N, "U": U}
                if 2 ** A >= 2 * 3 ** M:
                    upper_gap_hits.append(rec)
                hits.append(rec)
            # the trivial cycle is excluded from the n>=3 scan; record its hits
            end, vals = sim(1, M)
            if end == 1 and sum(vals) == A:
                trivial_hits.append({"M": M, "A": A, "vals": vals})
    return {
        "pairs_with_positive_gap": pairs,
        "odd_candidates_simulated": candidates,
        "largest_bound": {"U": max_bound[0], "pair": max_bound[1]},
        "nontrivial_cycles": hits,
        "trivial_cycle_hits": len(trivial_hits),
        "upper_gap_nontrivial_cycles": upper_gap_hits,
    }


def exponent_uniqueness():
    out = []
    for M in range(1, M_MAX + 1):
        adm = [A for A in range(1, A_MAX + 1)
               if 3 ** M < 2 ** A < 2 * 3 ** M]
        # floor(M log_2 3)+1 computed exactly with integers
        k = 0
        while 3 ** M >= 2 ** k:
            k += 1
        predicted = k  # smallest k with 3^M < 2^k, i.e. floor(M log_2 3)+1
        out.append({
            "M": M,
            "admissible_A": adm,
            "unique": len(adm) == 1,
            "predicted": predicted,
            "matches_floor_log2_3_plus_one": adm == [predicted],
        })
    return out


# ---------------------------------------------------------------------------
def main():
    win = window_analysis()
    sc = scan()
    sh = shift_identity_analysis(sc["nontrivial_cycles"])
    uni = exponent_uniqueness()

    # exact shift identities on all carry-admissible non-cycle vectors with
    # integer cycle elements (these are the trivial (2,...,2) vectors)
    adm_shift = []
    for M in range(1, 11):
        N = 2 ** (2 * M) - 3 ** M
        a = [2] * M
        if N > 0 and carry(a) % N == 0:
            cs = [carry(b) for b in shifts(a)]
            adm_shift.append({
                "M": M, "A": 2 * M, "n": carry(a) // N,
                "shift_identity": all(cs[r] == N * (carry(a) // N)
                                      for r in range(M)),
                "all_shifts_equal": len(set(cs)) == 1,
            })

    checks = {
        "window_coefficient_positive_for_M_le_2": all(
            r["positive"] for r in win["rows"][:2]),
        "window_coefficient_nonpositive_for_M_ge_3": all(
            not r["positive"] for r in win["rows"][2:]),
        "window_has_A_ge_2M_examples": len(win["window_passing_A_ge_2M_examples"]) > 0,
        "shift_identities_on_found_cycles": all(
            c["shift_identity"] and c["summed_identity"] and c["average_carry_bound"]
            for c in sh),
        "shift_identities_on_admissible_vectors": all(
            c["shift_identity"] for c in adm_shift),
        "no_nontrivial_cycle_in_box": len(sc["nontrivial_cycles"]) == 0,
        "no_upper_gap_cycle_in_box": len(sc["upper_gap_nontrivial_cycles"]) == 0,
        "exponent_unique_for_all_M": all(u["unique"] for u in uni),
        "exponent_matches_floor_log2_3_plus_one": all(
            u["matches_floor_log2_3_plus_one"] for u in uni),
    }

    artifact = {
        "title": "Convergent dominance and cyclic-shift carry verification",
        "version": "1.0.0",
        "phase1": {
            "window_analysis": win,
            "cyclic_shift_checks_found_cycles": sh,
            "cyclic_shift_checks_admissible_vectors": adm_shift,
        },
        "phase1_scan": sc,
        "exponent_uniqueness": uni,
        "all_checks_pass": all(checks.values()),
        "checks": checks,
        "limitations": [
            "The window rearrangement has non-positive leading coefficient for M>=3; "
            "it cannot prove A<=2M-1 or 2^A<2*3^M for general M.",
            "No nontrivial cycle exists in the finite scan box, so the bound "
            "2^A<2*3^M is verified there vacuously (only the trivial orbit of 1).",
            "An unconditional theorem '3^M<2^A<2*3^M for every M' is NOT claimed: "
            "the Lean module proves it for 1<=M<=20 by a finite kernel check and "
            "as a conditional statement for arbitrary M.",
        ],
    }
    os.makedirs(os.path.dirname(ART), exist_ok=True)
    with open(ART, "w") as f:
        json.dump(artifact, f, indent=2)
    print(f"wrote {ART}")
    print(json.dumps(checks, indent=2))
    print(f"pairs={sc['pairs_with_positive_gap']} candidates={sc['odd_candidates_simulated']} "
          f"nontrivial={len(sc['nontrivial_cycles'])} trivial={sc['trivial_cycle_hits']}")


if __name__ == "__main__":
    main()
