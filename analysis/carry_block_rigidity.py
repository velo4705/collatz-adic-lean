#!/usr/bin/env python3
"""Layer 8 extension: M-step valuation-block carry propagation.

Verifies, exhaustively for 1 <= M <= A <= 12, that

  (1) the exact M-step affine Syracuse identity
          2^A n_M = 3^M n_0 + C(a),   C(a) = sum_{j<M} 3^{M-1-j} 2^{A_j},
      holds along every composition a = (a_0,...,a_{M-1}) of positive
      valuations with A_j = sum_{i<j} a_i;

  (2) there is exactly ONE odd residue class modulo 2^{A+1} realizing a
      given valuation prefix, namely

          r(a) = 3^{-M} (2^A - C(a))  (mod 2^{A+1}),

      derived from oddness of n_M in 2^A n_M = 3^M n_0 + C(a);

  (3) the unit-ascent specialization C(1^k) = 3^k - 2^k and
      r(1^k) = -1 (mod 2^{k+1}), together with
      n_k = 2*3^k*q - 1 for n_0 = 2^{k+1} q - 1;

  (4) the carry-cycle numerator identity
          (2^A - 3^M) n_0 = C(a)    whenever n_M = n_0,
      and its numerical consequences.  The brief's strict bound
      C/(2^A-3^M) < 3^M/(2^A-3^M) is FALSE; explicit counterexamples
      (including the trivial cycle traversed with a=(2,2,2)) are recorded,
      and a corrected bound is verified instead.

Output: artifacts/carry_block_rigidity.json
"""

from __future__ import annotations

import itertools
import json
import os
from fractions import Fraction
from typing import List, Tuple

Composition = Tuple[int, ...]


def v2(n: int) -> int:
    """Exact 2-adic valuation of a positive integer."""
    if n == 0:
        raise ValueError("v2(0) is infinite")
    return (n & -n).bit_length() - 1


def syracuse_step(n: int) -> int:
    """Accelerated Syracuse step T(n) = (3n+1)/2^{v2(3n+1)}."""
    m = 3 * n + 1
    return m >> v2(m)


def valuation_prefix(n: int, M: int) -> Composition:
    """The first M accelerated valuations of n."""
    out: List[int] = []
    for _ in range(M):
        out.append(v2(3 * n + 1))
        n = syracuse_step(n)
    return tuple(out)


def partial_sums(a: Composition) -> List[int]:
    """A_0 = 0, A_j = a_0 + ... + a_{j-1}."""
    A = [0]
    for x in a:
        A.append(A[-1] + x)
    return A


def carry_num(a: Composition) -> int:
    """C(a) = sum_{j<M} 3^{M-1-j} 2^{A_j}."""
    A = partial_sums(a)
    M = len(a)
    return sum(3 ** (M - 1 - j) << A[j] for j in range(M))


def compositions(A: int, M: int):
    """All compositions of A into M positive parts (there are C(A-1,M-1))."""
    for cuts in itertools.combinations(range(1, A), M - 1):
        pts = (0,) + cuts + (A,)
        yield tuple(pts[i + 1] - pts[i] for i in range(M))


def residue_formula(a: Composition) -> int:
    """Unique odd r(a) modulo 2^{A+1}, in [1, 2^{A+1})."""
    A = sum(a)
    M = len(a)
    mod = 1 << (A + 1)
    r = (pow(3, -M, mod) * ((1 << A) - carry_num(a))) % mod
    if r % 2 == 0:  # cannot happen for A>=1, but keep the representative odd
        r = (r + mod) % mod
    return r


def affine_lhs_rhs(n0: int, a: Composition) -> Tuple[int, int, int]:
    """Return (2^A n_M, 3^M n_0 + C, n_M) for the prefix a."""
    A = sum(a)
    M = len(a)
    n = n0
    for _ in range(M):
        n = syracuse_step(n)
    return (n << A), (3 ** M) * n0 + carry_num(a), n


def main() -> None:
    report = {
        "version": "1.7.0-layer8-extension",
        "scope": "1 <= M <= A <= 12; all C(A-1,M-1) compositions",
        "conventions": {
            "A_j": "A_0=0, A_j=sum_{i<j} a_i",
            "C(a)": "sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j}",
            "residue": "r(a) = 3^{-M}(2^A - C(a)) mod 2^{A+1}",
            "syracuse_step": "T(n) = (3n+1)/2^{v2(3n+1)}",
        },
        "sections": {},
    }

    # ---------------- (1)+(2) exhaustive affine identity and residue uniqueness
    by_A = {}
    total_compositions = 0
    total_residue_checks = 0
    total_affine_checks = 0
    first_failures = []

    for A in range(1, 13):
        A_record = {
            "compositions_checked": 0,
            "odd_residues_scanned_per_comp": 1 << A,
            "by_M": {},
        }
        for M in range(1, A + 1):
            comps = list(compositions(A, M))
            assert len(comps) == (1 if M == 1 else _binom(A - 1, M - 1))
            M_record = {
                "num_compositions": len(comps),
                "all_affine_identities_hold": True,
                "all_residues_unique": True,
                "example": None,
            }
            for a in comps:
                total_compositions += 1
                A_record["compositions_checked"] += 1
                C = carry_num(a)
                mod = 1 << (A + 1)
                r = residue_formula(a)

                # --- brute-force uniqueness over all odd residues mod 2^{A+1}
                matches = []
                for cand in range(1, mod, 2):
                    total_residue_checks += 1
                    if valuation_prefix(cand, M) == a:
                        matches.append(cand)
                        if len(matches) > 1:
                            break
                if matches != [r]:
                    M_record["all_residues_unique"] = False
                    if len(first_failures) < 5:
                        first_failures.append({
                            "kind": "residue", "a": a, "A": A, "M": M,
                            "formula": r, "brute": matches,
                        })

                # --- affine identity at the canonical residue and its lifts
                for t in range(3):
                    n0 = r + t * mod
                    lhs, rhs, n_M = affine_lhs_rhs(n0, a)
                    total_affine_checks += 1
                    if lhs != rhs or valuation_prefix(n0, M) != a:
                        M_record["all_affine_identities_hold"] = False
                        if len(first_failures) < 5:
                            first_failures.append({
                                "kind": "affine", "a": a, "A": A, "M": M,
                                "n0": n0, "lhs": lhs, "rhs": rhs,
                            })
                if M_record["example"] is None:
                    lhs, rhs, n_M = affine_lhs_rhs(r, a)
                    M_record["example"] = {
                        "a": list(a), "C": C, "residue": r,
                        "modulus": mod, "n_M": n_M,
                        "affine_lhs": lhs, "affine_rhs": rhs,
                    }
            A_record["by_M"][str(M)] = M_record
        by_A[str(A)] = A_record

    report["sections"]["affine_and_residue"] = {
        "total_compositions": total_compositions,
        "total_odd_residue_checks": total_residue_checks,
        "total_affine_identity_checks": total_affine_checks,
        "all_pass": not first_failures,
        "first_failures": first_failures,
        "by_A": by_A,
    }
    assert not first_failures, first_failures[:1]

    # ---------------- (3) unit-ascent specialization
    unit = {"by_k": {}, "all_pass": True}
    for k in range(1, 13):
        a = (1,) * k
        C = carry_num(a)
        mod = 1 << (k + 1)
        r = residue_formula(a)
        ok_C = (C == 3 ** k - 2 ** k)
        ok_r = (r == mod - 1)  # r == -1 mod 2^{k+1}
        iterate_ok = True
        for q in range(1, 6):
            n0 = (1 << (k + 1)) * q - 1
            lhs, rhs, n_k = affine_lhs_rhs(n0, a)
            if n_k != 2 * 3 ** k * q - 1 or lhs != rhs:
                iterate_ok = False
        ok = ok_C and ok_r and iterate_ok
        unit["all_pass"] &= ok
        unit["by_k"][str(k)] = {
            "C": C, "expected_C": 3 ** k - 2 ** k,
            "residue": r, "modulus": mod, "minus_one": mod - 1,
            "iterate_formula_holds": iterate_ok,
            "pass": ok,
        }
    report["sections"]["unit_specialization"] = unit
    assert unit["all_pass"]

    # ---------------- (4) carry-cycle identity and numerator bounds
    cycles = []
    brief_bound_violations = []
    corrected_bound_ok = True
    total_cycle_compositions = 0
    realizable_cycles = 0
    for A in range(1, 13):
        for M in range(1, A + 1):
            for a in compositions(A, M):
                N = (1 << A) - 3 ** M
                if N <= 0:
                    continue
                total_cycle_compositions += 1
                C = carry_num(a)
                quotient_exact = (C % N == 0)
                n0 = C // N if quotient_exact else None

                # The brief's claimed strict inequality is C < 3^M (after
                # cancelling the positive denominator).  It is false.
                brief_holds = C < 3 ** M
                if not brief_holds and len(brief_bound_violations) < 12:
                    brief_bound_violations.append({
                        "a": list(a), "A": A, "M": M, "C": C,
                        "N": N, "numerator_bound": str(Fraction(C, N)),
                        "brief_rhs": str(Fraction(3 ** M, N)),
                        "n0_if_integral": n0,
                    })

                # Corrected bound: A_j <= A-(M-1-j) gives
                # C <= 2^{A+1}((3/2)^M - 1).
                corrected_rhs = Fraction(1 << (A + 1)) * (Fraction(3, 2) ** M - 1)
                if not (Fraction(C) <= corrected_rhs):
                    corrected_bound_ok = False

                if quotient_exact and n0 >= 1:
                    lhs, rhs, n_M = affine_lhs_rhs(n0, a)
                    periodic = (n_M == n0)
                    prefix_ok = (valuation_prefix(n0, M) == a)
                    if periodic and prefix_ok:
                        realizable_cycles += 1
                    cycles.append({
                        "a": list(a), "A": A, "M": M, "N": N, "C": C,
                        "n0": n0, "periodic": periodic,
                        "prefix_ok": prefix_ok,
                        "n0_le_C_over_N": Fraction(n0) <= Fraction(C, N),
                        "corrected_bound_holds":
                            Fraction(n0) <= Fraction(C, N) <= corrected_rhs,
                    })
    report["sections"]["cycle_carry"] = {
        "compositions_with_2A_gt_3M": total_cycle_compositions,
        "integral_numerators_found": len(cycles),
        "verified_periodic_realizations": realizable_cycles,
        "brief_strict_bound_C_lt_3M_holds_for_all": not brief_bound_violations,
        "brief_bound_violations_sampled": brief_bound_violations,
        "brief_bound_note": (
            "The brief's bound n0 <= C/N < (3/2)^M/(2^{A-M}-(3/2)^M) = 3^M/N "
            "is equivalent to C < 3^M, which fails already for the trivial "
            "cycle with a=(2,2,2) (A=6,M=3,C=37>27,n0=1).  The correct "
            "general estimate is C <= 2^{A+1}((3/2)^M-1)."
        ),
        "corrected_bound_all_pass": corrected_bound_ok,
        "integral_examples": cycles[:40],
    }
    assert corrected_bound_ok

    # ---------------- top-level verdict
    report["all_checks_pass"] = (
        report["sections"]["affine_and_residue"]["all_pass"]
        and unit["all_pass"]
        and corrected_bound_ok
    )

    out = os.path.join(os.path.dirname(__file__), "..", "artifacts",
                       "carry_block_rigidity.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        json.dump(report, f, indent=2)

    print(json.dumps({
        "output": os.path.relpath(os.path.abspath(out)),
        "all_checks_pass": report["all_checks_pass"],
        "compositions": total_compositions,
        "residue_checks": total_residue_checks,
        "affine_checks": total_affine_checks,
        "brief_bound_violations_sampled": len(brief_bound_violations),
        "corrected_bound_all_pass": corrected_bound_ok,
        "integral_cycles_found": len(cycles),
    }, indent=2))


def _binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(1, k + 1):
        r = r * (n - k + i) // i
    return r


if __name__ == "__main__":
    main()
