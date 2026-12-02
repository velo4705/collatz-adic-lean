#!/usr/bin/env python3
"""Multiplicative Syracuse orbit-product bounds and the two-sided envelope.

Companion to CollatzAdicBase/OrbitProductBound.lean (Paper 18).  Every check
below uses exact Python integers; no floating point is used for any claim.

Checks performed:

  (1) Closed-orbit product identity
          2^A * prod_{r<M} n_r = prod_{r<M} (3 n_r + 1)
      along every simulated odd orbit that closes (including the trivial
      orbit 1 -> 1), and along every odd candidate in the exclusion scan.

  (2) Unconditional step-wise factor bounds
          3n + 1 <= 4n                for every n >= 1,
          3 * (3n + 1) <= 10 n       for every n >= 3.
      The first forces 2^A <= 4^M (A <= 2M) for *all* periodic orbits; the
      second forces 3^M * 2^A <= 10^M for every non-trivial periodic orbit
      (all n_r odd and > 1, hence >= 3).  Both are checked exactly over the
      whole scan range and symbolically by the inequalities themselves.

  (3) Exact admissible (M, A) set for 1 <= M <= 30: the two-sided envelope
          3^M < 2^A  and  3^M * 2^A <= 10^M.
      For each admissible pair we also verify 2^A <= 4^M and record
      floor(M log_2(10/3)) computed by an integer loop.

  (4) Exhaustive cycle exclusion through 1 <= M <= 30.  For each admissible
      pair, the product inequality 2^A * m^M <= (3m+1)^M at the cycle minimum
      m rules out m >= B, where B is the least integer with
      (3B+1)^M >= 2^A * B^M.  Every odd 3 <= m < B is simulated for M
      accelerated steps; a hit requires closure and valuation sum A.  The
      largest B over all admissible pairs with M <= 30 is 387, so the scan is
      small and exhaustive (no cMax-style approximation is used).

The artifact is artifacts/orbit_product_bound.json.
"""

import json
import os

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ART = os.path.join(BASE, "artifacts", "orbit_product_bound.json")

M_MAX = 30
A_MAX = 60
N_TEST = 5000


# ---------------------------------------------------------------------------
# exact accelerated Syracuse simulation
# ---------------------------------------------------------------------------
def v2(n: int) -> int:
    """2-adic valuation of a nonzero positive integer (exact)."""
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def sim(n: int, M: int):
    """Return (endpoint, valuations) after M accelerated steps."""
    vals = []
    orbit = [n]
    for _ in range(M):
        m = 3 * n + 1
        a = v2(m)
        vals.append(a)
        n = m >> a
        orbit.append(n)
    return n, vals, orbit


def product_identity(orbit, vals):
    """Check 2^A * prod_{r<M} n_r = prod_{r<M} (3 n_r + 1)."""
    A = sum(vals)
    prod_n = 1
    prod_num = 1
    for n in orbit[:-1]:                     # r = 0 .. M-1; orbit[-1] = n_M
        prod_n *= n
        prod_num *= 3 * n + 1
    return (2 ** A) * prod_n == prod_num


def shifted_identity(orbit, vals):
    """stepProd_eq: prod (3 n_r + 1) = 2^A * prod n_{r+1}, true for every
    valuation sequence, closed or not."""
    prod_shift = 1
    prod_num = 1
    for n in orbit[1:]:
        prod_shift *= n
    for n in orbit[:-1]:
        prod_num *= 3 * n + 1
    return prod_num == (2 ** sum(vals)) * prod_shift


# ---------------------------------------------------------------------------
# (1)/(2) step-factor and orbit-product bounds
# ---------------------------------------------------------------------------
def step_factor_checks():
    step_four = all(3 * n + 1 <= 4 * n for n in range(1, N_TEST + 1))
    step_ten = all(3 * (3 * n + 1) <= 10 * n for n in range(3, N_TEST + 1))
    strict_four_ge3 = all(3 * n + 1 < 4 * n for n in range(3, N_TEST + 1))
    # exact identities at the two extremal points
    return {
        "range_checked": N_TEST,
        "three_n_plus_one_le_four_n": step_four,
        "three_three_n_plus_one_le_ten_n_n_ge_3": step_ten,
        "strict_three_n_plus_one_lt_four_n_n_ge_3": strict_four_ge3,
        "equality_3n1_eq_4n_iff_n_eq_1":
            3 * 1 + 1 == 4 * 1 and all(3 * n + 1 != 4 * n for n in range(2, N_TEST + 1)),
        "equality_3_3n1_eq_10n_iff_n_eq_3":
            3 * (3 * 3 + 1) == 10 * 3 and
            all(3 * (3 * n + 1) != 10 * n for n in range(4, N_TEST + 1)),
    }


def trivial_orbit_check():
    """The trivial cycle: equality in 2^A <= 4^M, strict failure of the
    non-trivial bound (its minimum is 1, not >= 3)."""
    rows = []
    for M in range(1, M_MAX + 1):
        end, vals, orbit = sim(1, M)
        A = sum(vals)
        rows.append({
            "M": M, "A": A,
            "closed": end == 1,
            "identity_holds": product_identity(orbit, vals),
            "two_pow_A_eq_four_pow_M": 2 ** A == 4 ** M,
            "three_pow_A_le_ten_pow_M": 3 ** M * 2 ** A <= 10 ** M,
        })
    return rows


# ---------------------------------------------------------------------------
# (3) exact admissible (M, A) set
# ---------------------------------------------------------------------------
def floor_log2_10_3(M: int) -> int:
    """Largest k with 2^k * 3^M <= 10^M, computed exactly."""
    k = 0
    while 2 ** (k + 1) * 3 ** M <= 10 ** M:
        k += 1
    return k


def admissible_pairs():
    rows = []
    by_M = {}
    for M in range(1, M_MAX + 1):
        adm = [A for A in range(1, A_MAX + 1)
               if 3 ** M < 2 ** A and 3 ** M * 2 ** A <= 10 ** M]
        by_M[M] = adm
        for A in adm:
            rows.append({
                "M": M,
                "A": A,
                "two_pow_A_le_four_pow_M": 2 ** A <= 4 ** M,
                "A_le_2M": A <= 2 * M,
                "A_le_floor_log2_10_over_3": A <= floor_log2_10_3(M),
                "product": 3 ** M * 2 ** A,
                "ten_pow_M": 10 ** M,
            })
    return rows, by_M


# ---------------------------------------------------------------------------
# (4) exhaustive exclusion through M = 30
# ---------------------------------------------------------------------------
def exclusion_bound(M: int, A: int) -> int:
    """Least B >= 3 with (3B+1)^M < 2^A * B^M.  Since (3n+1)/n decreases in
    n, every m >= B then satisfies (3m+1)^M < 2^A m^M and is ruled out as a
    cycle minimum; only odd 3 <= m < B need to be simulated."""
    B = 3
    while (3 * B + 1) ** M >= 2 ** A * B ** M:
        B += 1
    return B


def exhaustive_exclusion(adm_rows):
    hits = []
    identity_checks = 0
    scans = []
    for row in adm_rows:
        M, A = row["M"], row["A"]
        B = exclusion_bound(M, A)
        found = []
        for n in range(3, B, 2):
            end, vals, orbit = sim(n, M)
            assert shifted_identity(orbit, vals)
            if end == n:
                assert product_identity(orbit, vals)
                identity_checks += 1
            if end == n and sum(vals) == A:
                found.append(n)
        scans.append({
            "M": M, "A": A,
            "first_excluded_minimum_B": B,
            "odd_candidates": (B - 1) // 2,
            "hits": found,
            "bound_is_valid":
                (3 * (B - 1) + 1) ** M >= 2 ** A * (B - 1) ** M and
                (3 * B + 1) ** M < 2 ** A * B ** M,
        })
        hits.extend({"M": M, "A": A, "n": n} for n in found)
    return {
        "admissible_pairs_scanned": len(scans),
        "odd_candidates_simulated": sum(s["odd_candidates"] for s in scans),
        "orbit_identity_checks": identity_checks,
        "largest_minimum_bound": max((s["first_excluded_minimum_B"], (s["M"], s["A"]))
                                     for s in scans),
        "nontrivial_cycle_hits": hits,
        "all_bounds_valid": all(s["bound_is_valid"] for s in scans),
        "per_pair": scans,
    }


# ---------------------------------------------------------------------------
def main():
    factors = step_factor_checks()
    trivial = trivial_orbit_check()
    adm_rows, by_M = admissible_pairs()
    exclusion = exhaustive_exclusion(adm_rows)

    checks = {
        "step_factor_bounds": all([
            factors["three_n_plus_one_le_four_n"],
            factors["three_three_n_plus_one_le_ten_n_n_ge_3"],
            factors["strict_three_n_plus_one_lt_four_n_n_ge_3"],
            factors["equality_3n1_eq_4n_iff_n_eq_1"],
            factors["equality_3_3n1_eq_10n_iff_n_eq_3"],
        ]),
        "orbit_identity_on_trivial_orbits": all(
            r["identity_holds"] for r in trivial),
        "trivial_equality_two_pow_eq_four_pow": all(
            r["two_pow_A_eq_four_pow_M"] for r in trivial),
        "trivial_fails_nongeometric_bound": all(
            not r["three_pow_A_le_ten_pow_M"] for r in trivial),
        "admissible_pairs_respect_four_pow": all(
            r["two_pow_A_le_four_pow_M"] and r["A_le_2M"]
            and r["A_le_floor_log2_10_over_3"] for r in adm_rows),
        "exclusion_bounds_valid": exclusion["all_bounds_valid"],
        "no_nontrivial_cycle_M_le_30": len(exclusion["nontrivial_cycle_hits"]) == 0,
        "nonempty_admissible_set": len(adm_rows) > 0,
    }

    artifact = {
        "title": "Multiplicative Syracuse orbit-product bounds, Paper 18",
        "version": "2.0.0",
        "M_max": M_MAX,
        "A_max": A_MAX,
        "phase1": {
            "step_factor_checks": factors,
            "trivial_orbit": trivial,
            "admissible_pairs": adm_rows,
            "admissible_by_M": {str(k): v for k, v in by_M.items()},
        },
        "phase1_exhaustive_exclusion": exclusion,
        "all_checks_pass": all(checks.values()),
        "checks": checks,
        "notes": [
            "The shifted identity prod (3 n_r + 1) = 2^A prod n_{r+1} holds "
            "for every valuation sequence; on a closed orbit n_M = n_0 gives "
            "the exact closed-orbit form 2^A prod_{r<M} n_r = prod_{r<M} (3 n_r + 1).",
            "3n+1 <= 4n for all n >= 1 gives 2^A <= 4^M unconditionally, "
            "with equality exactly on the trivial cycle n_r = 1.",
            "For a non-trivial cycle every n_r is odd and >= 3, so "
            "3(3n_r+1) <= 10 n_r at each step and 3^M 2^A <= 10^M holds for "
            "every M >= 1; no M >= 3 sign-flip obstruction is involved.",
            "The exclusion scan is exhaustive because the product bound at "
            "the cycle minimum bounds that minimum by B <= 387 for M <= 30.",
        ],
    }
    os.makedirs(os.path.dirname(ART), exist_ok=True)
    with open(ART, "w") as f:
        json.dump(artifact, f, indent=2)
    print(f"wrote {ART}")
    print(json.dumps(checks, indent=2))
    print(f"admissible pairs={len(adm_rows)} candidates="
          f"{exclusion['odd_candidates_simulated']} hits="
          f"{len(exclusion['nontrivial_cycle_hits'])} "
          f"largest B={exclusion['largest_minimum_bound']}")


if __name__ == "__main__":
    main()
