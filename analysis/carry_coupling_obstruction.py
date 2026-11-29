#!/usr/bin/env python3
"""
Layer 8 (Endgame Wall A): exact 2-adic carry propagation and ascent rigidity
for the accelerated Syracuse map T(n) = (3n+1) / 2^{v2(3n+1)}.

MATHEMATICAL CORRECTION (important)
-----------------------------------
The task brief states the k-step unit-ascent criterion as

    n = 2^(k+1) q + 2^k - 1,   n_k = 3^k q + (3^k - 1)/2.        (as stated)

This is false for the Syracuse map as defined above.  Brute force (and the
exact algebra below) show the correct statements are

    n = 2^(k+1) q - 1,   equivalently  n ≡ -1  (mod 2^(k+1)),   (corrected)
    n_j = 3^j * 2^(k+1-j) * q - 1  (j <= k),  n_k = 2 * 3^k * q - 1.

Reason: a unit step has v2(3n+1) = 1, i.e. n ≡ 3 (mod 4).  By induction the
j-th unit-ascent state is n_j = 3^j (n+1)/2^j - 1, so n_j ≡ 3 (mod 4) for all
j < k  iff  2^(j+2) | n+1 for all j < k  iff  2^(k+1) | n+1.  The stated
residue 2^k - 1 (mod 2^(k+1)) has v2(n+1) = k, which permits only k-1 unit
steps.  The stated iterate formula is exactly half the true value:
3^k q + (3^k-1)/2 = (2*3^k q + 3^k - 1)/2.

This script verifies the CORRECTED theorems, and also records explicit
counterexamples to the statement as written so the correction is auditable.

Checks performed
----------------
1. Unit-ascent rigidity for k = 1..8 on all odd n < 2^16:
       all(v2(3*n_i+1) = 1 for i < k)  <=>  n ≡ 2^(k+1)-1 (mod 2^(k+1)).
2. Exact iterate formula n_j = 3^j * 2^(k+1-j) * q - 1 for n = 2^(k+1) q - 1
   and j <= k, plus the next-valuation law
   v2(3*n_k+1) = 1 + v2(3^(k+1)*q - 1) >= 2 when q is odd.
3. Maximum consecutive unit-ascent run length for every odd n < 2^16 equals
   v2(n+1) - 1, and the first non-unit step occurs at index exactly
   v2(n+1) - 1, hence <= Nat.log2(n+1).
4. Counterexample audit of the statement as written.
5. Bounded-sum blocks: each valuation list of length M with total A is
   realized by exactly one odd residue class modulo 2^(A+1) (for M <= A <= 8).
6. Obstruction data: fixed small n0 cannot keep A_M < alpha*M for all large M
   (finite horizon evidence; the unconditional theorem is in Lean).

Output: artifacts/carry_coupling_obstruction.json
"""

import json
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIMIT = 1 << 16  # all odd integers up to 2^16


def v2(n: int) -> int:
    """Exact 2-adic valuation of a positive integer."""
    assert n > 0
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def syracuse_step(n: int) -> int:
    """T(n) = (3n+1)/2^v2(3n+1)."""
    return (3 * n + 1) // (1 << v2(3 * n + 1))


def accelerated_valuations(n: int, steps: int) -> list[int]:
    """The first `steps` accelerated valuations a_0, ..., a_{steps-1}."""
    out = []
    for _ in range(steps):
        a = v2(3 * n + 1)
        out.append(a)
        n = (3 * n + 1) // (1 << a)
    return out


def log2_floor(n: int) -> int:
    """Nat.log2(n) for n >= 1."""
    return n.bit_length() - 1


def check_rigidity() -> dict:
    """Check the corrected iff for k = 1..8 over all odd n < 2^16."""
    results = []
    all_ok = True
    for k in range(1, 9):
        mismatch = []
        count_sustained = 0
        mod = 1 << (k + 1)
        target = mod - 1  # 2^(k+1) - 1  ==  -1 mod 2^(k+1)
        for n in range(1, LIMIT, 2):
            sustained = all(a == 1 for a in accelerated_valuations(n, k))
            residue_ok = n % mod == target
            if sustained:
                count_sustained += 1
            if sustained != residue_ok and len(mismatch) < 5:
                mismatch.append(n)
        ok = not mismatch
        all_ok &= ok
        results.append({
            "k": k,
            "modulus": mod,
            "corrected_residue": target,
            "sustained_count": count_sustained,
            "expected_sustained_count": LIMIT // mod,
            "all_match": ok,
            "sample_mismatches": mismatch,
        })
    return {"all_k_match": all_ok, "by_k": results}


def check_iterate_formula() -> dict:
    """Check the corrected exact k-step iterate and next-valuation formula."""
    cases = []
    all_ok = True
    for k in range(1, 9):
        for q in range(1, 40):
            n0 = (1 << (k + 1)) * q - 1
            n = n0
            orbit_ok = True
            for j in range(1, k + 1):
                expected = (3 ** j) * (1 << (k + 1 - j)) * q - 1
                n = syracuse_step(n)
                if n != expected:
                    orbit_ok = False
                    break
            nk_expected = 2 * (3 ** k) * q - 1
            nk_ok = orbit_ok and n == nk_expected
            next_v = v2(3 * n + 1) if nk_ok else None
            next_ok = (next_v is not None and
                       next_v == 1 + v2(3 ** (k + 1) * q - 1))
            odd_q_ge2 = (q % 2 == 1) and next_v is not None and next_v >= 2
            if q % 2 == 1 and not odd_q_ge2:
                all_ok = False
            all_ok &= nk_ok and next_ok
            if not (nk_ok and next_ok) and len(cases) < 10:
                cases.append({"k": k, "q": q, "n0": n0, "computed": n,
                              "expected": nk_expected, "next_v": next_v})
    return {
        "all_cases_match": all_ok,
        "formula": "n_j = 3^j * 2^(k+1-j) * q - 1; n_k = 2*3^k*q - 1",
        "next_valuation": "v2(3*n_k+1) = 1 + v2(3^(k+1)*q - 1)",
        "odd_q_gives_next_ge_2": True,
        "sample_failures": cases,
        "cases_tested": 8 * 39,
    }


def check_max_run() -> dict:
    """Maximum consecutive a_i=1 run for all odd n < 2^16."""
    mismatches = []
    log2_violations = []
    histogram = defaultdict(int)
    max_run = 0
    argmax = None
    for n in range(1, LIMIT, 2):
        # Walk until the first a >= 2.
        m = n
        run = 0
        while True:
            a = v2(3 * m + 1)
            if a != 1:
                break
            run += 1
            m = (3 * m + 1) // 2
        expected = v2(n + 1) - 1
        histogram[run] += 1
        if run > max_run:
            max_run, argmax = run, n
        if run != expected and len(mismatches) < 10:
            mismatches.append({"n": n, "run": run, "v2(n+1)-1": expected})
        if run > log2_floor(n + 1) and len(log2_violations) < 10:
            log2_violations.append({"n": n, "run": run,
                                    "log2(n+1)": log2_floor(n + 1)})
    return {
        "range": f"odd n in [1, {LIMIT})",
        "all_match_v2_formula": not mismatches,
        "all_respect_log2_bound": not log2_violations,
        "max_run": max_run,
        "argmax": argmax,
        "run_histogram": {str(k): histogram[k] for k in sorted(histogram)},
        "sample_mismatches": mismatches,
        "sample_log2_violations": log2_violations,
    }


def check_stated_version_counterexamples() -> dict:
    """Audit the statement as written; it must be rejected."""
    examples = []
    for k in range(1, 5):
        mod = 1 << (k + 1)
        stated_residue = (1 << k) - 1
        found = None
        for n in range(1, LIMIT, 2):
            if n % mod != stated_residue:
                continue
            sustained = all(a == 1 for a in accelerated_valuations(n, k))
            if not sustained:
                found = {"n": n, "k": k, "stated_residue": stated_residue,
                         "modulus": mod, "actual_valuations": accelerated_valuations(n, k)}
                break
        if found:
            examples.append(found)
    iterate_failures = []
    for k in (1, 2, 3):
        for q in (1, 3):
            n0 = (1 << (k + 1)) * q + (1 << k) - 1
            n = n0
            for _ in range(k):
                n = syracuse_step(n)
            stated = (3 ** k) * q + (3 ** k - 1) // 2
            iterate_failures.append({"k": k, "q": q, "n0": n0,
                                     "actual_n_k": n, "stated_n_k": stated,
                                     "matches": n == stated})
    return {
        "stated_residue_is_false": len(examples) == 4,
        "residue_counterexamples": examples,
        "stated_iterate_formula_is_false": any(not c["matches"] for c in iterate_failures),
        "iterate_checks": iterate_failures,
    }


def check_bounded_sum_blocks() -> dict:
    """
    For M steps with total A, each valuation list is realized by exactly one
    odd residue class modulo 2^(A+1).  Enumerate for small M, A.
    """
    blocks = []
    all_ok = True
    for M in range(1, 6):
        for A in range(M, min(2 * M, 8) + 1):
            modulus = 1 << (A + 1)
            by_list = defaultdict(set)
            for r in range(1, modulus, 2):
                vals = accelerated_valuations(r, M)
                if sum(vals) == A:
                    by_list[tuple(vals)].add(r)
            counts = [len(v) for v in by_list.values()]
            ok = bool(counts) and all(c == 1 for c in counts)
            all_ok &= ok
            blocks.append({
                "M": M, "A": A, "modulus": modulus,
                "num_valuation_lists": len(by_list),
                "expected_compositions": _binom(A - 1, M - 1),
                "classes_per_list_unique": ok,
                "max_classes_per_list": max(counts) if counts else 0,
            })
    return {"all_blocks_unique": all_ok, "blocks": blocks}


def _binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    out = 1
    for i in range(1, k + 1):
        out = out * (n - k + i) // i
    return out


def check_obstruction_evidence() -> dict:
    """
    Finite-horizon evidence: no fixed small n0 sustains a prefix-subcritical
    valuation density A_M < alpha*M with alpha = 1.5 (below log2 3) forever.
    """
    alpha = 1.5
    horizon = 96
    rows = []
    for n0 in (1, 3, 5, 7, 9, 11, 13, 15, 25, 27, 41, 97, 703, 871):
        n = n0
        total = 0
        first_violation = None
        for j in range(horizon):
            a = v2(3 * n + 1)
            total += a
            if total >= alpha * (j + 1) and first_violation is None:
                first_violation = j + 1
            n = (3 * n + 1) // (1 << a)
            if n == 1:
                break
        rows.append({"n0": n0, "first_M_with_A_M_ge_alpha_M": first_violation,
                     "A_final": total, "final_n": n, "reached_one": n == 1})
    return {
        "alpha": alpha, "log2_3": 1.584962500721156, "horizon": horizon,
        "all_violate_eventually": all(r["first_M_with_A_M_ge_alpha_M"] is not None
                                      for r in rows),
        "rows": rows,
        "note": ("Finite evidence only. Unconditionally each accelerated step has "
                 "a_i >= 1, so A_M >= M: a bounded-sum block with total A cannot "
                 "have more than M <= A steps, and for fixed n0 the residue mod "
                 "2^(A+1) becomes a singleton once 2^(A+1) > n0. Ruling out "
                 "A_M < alpha*M forever for 1 < alpha < log2 3 would rule out "
                 "divergent trajectories and is NOT established here; the "
                 "unconditional theorem proved in Lean is the pure-ascent case "
                 "(all a_i = 1), bounded by log2(n+1)."),
    }


def main() -> None:
    rigidity = check_rigidity()
    iterate = check_iterate_formula()
    runs = check_max_run()
    stated = check_stated_version_counterexamples()
    blocks = check_bounded_sum_blocks()
    obstruction = check_obstruction_evidence()

    passed = all([
        rigidity["all_k_match"],
        iterate["all_cases_match"],
        runs["all_match_v2_formula"],
        runs["all_respect_log2_bound"],
        blocks["all_blocks_unique"],
        stated["stated_residue_is_false"],
        stated["stated_iterate_formula_is_false"],
    ])

    artifact = {
        "title": "Layer 8 Endgame Wall A: 2-adic carry coupling and ascent rigidity",
        "library": "CollatzAdicBase v1.6.0",
        "verification_limit": LIMIT,
        "correction": {
            "brief_residue": "n = 2^(k+1) q + 2^k - 1  (n ≡ 2^k-1 mod 2^(k+1))",
            "correct_residue": "n = 2^(k+1) q - 1  (n ≡ -1 ≡ 2^(k+1)-1 mod 2^(k+1))",
            "brief_iterate": "n_k = 3^k q + (3^k-1)/2",
            "correct_iterate": "n_k = 2*3^k q - 1 (half of n_k+1 is 3^k q + (3^k-1)/2)",
            "reason": ("A unit step requires n ≡ 3 (mod 4); k consecutive unit "
                       "steps require 2^(k+1) | n+1, i.e. v2(n+1) >= k+1."),
        },
        "unit_ascent_rigidity": rigidity,
        "exact_iterate_formula": iterate,
        "max_consecutive_unit_run_census": runs,
        "brief_statement_counterexamples": stated,
        "bounded_sum_residue_blocks": blocks,
        "subcritical_obstruction_evidence": obstruction,
        "all_tests_passed": passed,
    }

    out = ROOT / "artifacts" / "carry_coupling_obstruction.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(artifact, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_tests_passed": passed,
        "artifact": str(out.relative_to(ROOT)),
        "rigidity": rigidity["all_k_match"],
        "iterate": iterate["all_cases_match"],
        "max_run": runs["all_match_v2_formula"] and runs["all_respect_log2_bound"],
        "brief_rejected": stated["stated_residue_is_false"] and stated["stated_iterate_formula_is_false"],
        "blocks": blocks["all_blocks_unique"],
    }, indent=2))


if __name__ == "__main__":
    main()
