#!/usr/bin/env python3
"""Multi-circuit Syracuse cycles -- exact Phase 1 verification.

We generalize the 1-circuit and 2-circuit valley identities of Papers 19/20 to
an arbitrary m-circuit Syracuse cycle.  A closed Syracuse valuation vector is
decomposed into maximal circuits C_j = (1^{k_j}, b_j), k_j >= 0, b_j >= 2, with

    M_j = k_j + 1,        A_j = k_j + b_j,
    M   = sum_j M_j,      A   = sum_j A_j.

Every computation below is exact (Python integers and ``fractions.Fraction``);
there is no floating point anywhere in the checks.

1.  Universal m-circuit telescoping identity.
    The exact circuit-valley shift is

        2^{A_j} (x_{j+1} + 1) = 3^{M_j} (x_j + 1) + 2^{M_j} c_j,
        c_j = 2^{b_j - 1} - 1,

    with x_m = x_0 around a closed orbit.  Iterating it gives the exact
    m-circuit valley equation

        (2^A - 3^M) (x_0 + 1)
            = sum_{j<m} 3^{sum_{r>j} M_r} 2^{sum_{r<j} A_r + M_j} c_j
            =: W_m(k_0,b_0,...,k_{m-1},b_{m-1}).

    Equivalently, with C the carry numerator of the flattened valuation vector,

        W_m = C(a) + 2^A - 3^M,

    which is verified exhaustively below (and is what makes the identity a
    purely arithmetic statement, independent of x_0).  For m = 1 it is the
    Paper 19 factorization (2^A - 3^M)(x+1) = 2^M (2^{b-1}-1), and for m = 2 it
    is the Paper 20 coupled equation two_circuit_cycle_eq.

2.  Universal (4/3)^m valley ratio envelope.
    For a circuit whose exit valley satisfies x' >= 3 (so x' + 1 >= 4),

        3 * 2^{A_j} (x_{j+1} + 1) < 4 * 3^{M_j} (x_j + 1).

    Multiplying over j and using prod_j (x_{j+1}+1) = prod_j (x_j+1) gives

        3^M < 2^A   and   2^A * 3^m < 3^M * 4^m,
        i.e.  1 < 2^A / 3^M < (4/3)^m,

    unconditionally for every non-trivial m-circuit cycle (all x_j >= 3).

3.  3-circuit (m = 3) non-enumerative exclusion.
    A 3-circuit cycle with x_0 >= 3 forces, for some 3 <= M <= 25,

        3^M < 2^A,   27 * 2^A < 64 * 3^M,   (2^A - 3^M) | W_3,
        W_3 / (2^A - 3^M) >= 4.

    Enumerating only the circuit shape (M_1, M_2, b_1, b_2) -- never the
    starting value x_0 -- leaves no survivor.

Output: artifacts/multi_circuit_obstruction.json
"""

from __future__ import annotations

import json
import os
import random
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

KN_MAX = 6
B_MAX = 8
RANDOM_TUPLES = 200000
M3_MAX = 25

CircuitSpec = Tuple[int, int]  # (k, b)


# ---------------------------------------------------------------------------
# exact Syracuse primitives
# ---------------------------------------------------------------------------

def valuation(n: int) -> int:
    """v2(3n+1) by exact bit arithmetic."""
    m = 3 * n + 1
    return (m & -m).bit_length() - 1


def step(n: int) -> int:
    m = 3 * n + 1
    return m >> valuation(n)


def circuit(k: int, b: int) -> Tuple[int, ...]:
    return (1,) * k + (b,)


def flatten(cs: Sequence[CircuitSpec]) -> Tuple[int, ...]:
    out: Tuple[int, ...] = ()
    for k, b in cs:
        out += circuit(k, b)
    return out


def carry_num(a: Sequence[int]) -> int:
    """C([]) = 0, C(a::as) = 3^|as| + 2^a C(as)."""
    c = 0
    for i, ai in enumerate(reversed(a)):
        c = 3 ** i + 2 ** ai * c
    return c


def mvals(cs: Sequence[CircuitSpec]) -> Tuple[List[int], List[int]]:
    M = [k + 1 for k, _ in cs]
    A = [k + b for k, b in cs]
    return M, A


def valley_weight(cs: Sequence[CircuitSpec]) -> int:
    """W_m = sum_j 3^{suffix M} 2^{prefix A + M_j} c_j."""
    M, A = mvals(cs)
    total = 0
    for j in range(len(cs)):
        suffix_m = sum(M[j + 1:])
        prefix_a = sum(A[:j])
        c = 2 ** (cs[j][1] - 1) - 1
        total += 3 ** suffix_m * 2 ** (prefix_a + M[j]) * c
    return total


def solve_cycle(cs: Sequence[CircuitSpec],
                require_integral: bool = False) -> Optional[Dict]:
    """Exact solution of the cyclic shift system, if 2^A > 3^M."""
    M, A = mvals(cs)
    M_tot, A_tot = sum(M), sum(A)
    D = 2 ** A_tot - 3 ** M_tot
    if D <= 0:
        return None
    c = [2 ** (b - 1) - 1 for _, b in cs]
    W = valley_weight(cs)
    if require_integral and W % D:
        return None
    ys = [Fraction(W, D)]
    for j in range(len(cs)):
        ys.append(Fraction(3 ** M[j] * ys[j] + 2 ** M[j] * c[j], 2 ** A[j]))
    return {"ys": ys, "M": M_tot, "A": A_tot, "D": D, "W": W, "c": c}


# ---------------------------------------------------------------------------
# 1. universal m-circuit telescoping identity
# ---------------------------------------------------------------------------

def verify_telescope(m: int) -> Tuple[bool, Dict]:
    """Exhaustively check the identity and all shift equations for m circuits.

    Both integer starting values (``require_integral``) and exact rational
    solutions of the cyclic system are checked; the telescoping identity is
    algebraic, so the rational cases are meaningful and far more numerous.
    """
    checked = 0
    closed = 0
    integer_closed = 0
    for cs in _product_specs(m):
        for integral in (True, False):
            r = solve_cycle(cs, require_integral=integral)
            if r is None:
                continue
            ys, M, A, D, W, c = r["ys"], r["M"], r["A"], r["D"], r["W"], r["c"]
            Ms, As = mvals(cs)
            # every exact shift equation holds
            for j in range(m):
                if 2 ** As[j] * ys[j + 1] != 3 ** Ms[j] * ys[j] + 2 ** Ms[j] * c[j]:
                    return False, {"failed": "shift", "cs": cs, "j": j}
            # closure x_m = x_0
            if ys[m] != ys[0]:
                return False, {"failed": "closure", "cs": cs,
                               "ys": [str(y) for y in ys]}
            closed += 1
            if integral:
                integer_closed += 1
            # the universal m-circuit valley identity
            if D * (ys[0]) != W:  # ys[0] = x_0 + 1
                return False, {"failed": "valley_identity", "cs": cs,
                               "lhs": str(D * ys[0]), "rhs": str(W)}
            # equivalent carry form W = C(a) + 2^A - 3^M
            a = flatten(cs)
            if W != carry_num(a) + 2 ** A - 3 ** M:
                return False, {"failed": "carry_form", "cs": cs}
            checked += 1
    return True, {
        "m": m,
        "circuit_specs_per_circuit": f"[0,{KN_MAX}] x [2,{B_MAX}]",
        "closed_systems_checked": closed,
        "integer_starting_values_checked": integer_closed,
        "rational_starting_values_checked": closed - integer_closed,
        "identities_checked": checked,
        "valley_identity":
            "(2^A - 3^M)(x_0 + 1) = sum_j 3^{suffix M_j} 2^{prefix A_j + M_j} c_j",
        "carry_form": "W_m = C(flatten) + 2^A - 3^M",
    }


def _product_specs(m: int):
    specs = [(k, b) for k in range(KN_MAX + 1) for b in range(2, B_MAX + 1)]
    # each entry is a tuple of m circuit specifications
    for cs in _rec(specs, m):
        yield cs


def _rec(specs, m):
    if m == 0:
        yield ()
        return
    for s in specs:
        for rest in _rec(specs, m - 1):
            yield (s,) + rest


def verify_specializations() -> Tuple[bool, Dict]:
    """m = 1 is the Paper 19 factorization; m = 2 is the Paper 20 equation."""
    one_ok = True
    two_ok = True
    for k in range(KN_MAX + 1):
        for b in range(2, B_MAX + 1):
            M, A, c = k + 1, k + b, 2 ** (b - 1) - 1
            # Paper 19: (2^A - 3^M)(x+1) = 2^M (2^{b-1}-1)
            if valley_weight([(k, b)]) != 2 ** M * c:
                one_ok = False
    for k1 in range(0, 5):
        for b1 in range(2, 7):
            for k2 in range(0, 5):
                for b2 in range(2, 7):
                    M1, M2 = k1 + 1, k2 + 1
                    A1, A2 = k1 + b1, k2 + b2
                    c1, c2 = 2 ** (b1 - 1) - 1, 2 ** (b2 - 1) - 1
                    # Paper 20 two_circuit_cycle_eq, circuits labelled
                    # (circuit 2, circuit 1) so that x_0 is the circuit-2 valley
                    paper20 = 3 ** M1 * 2 ** M2 * c2 + 2 ** (A2 + M1) * c1
                    if valley_weight([(k2, b2), (k1, b1)]) != paper20:
                        two_ok = False
    return one_ok and two_ok, {
        "m1_equals_one_circuit_cycle_factorization": one_ok,
        "m2_equals_two_circuit_cycle_eq": two_ok,
        "note": "for m=2 the circuit list is read starting at the Paper 20 "
                "circuit-2 valley, matching two_circuit_cycle_eq exactly",
    }


# ---------------------------------------------------------------------------
# 2. universal (4/3)^m valley ratio envelope
# ---------------------------------------------------------------------------

def verify_envelope() -> Tuple[bool, Dict]:
    rng = random.Random(20261215)
    tested = 0
    envelope_ok = True
    per_circuit_ok = True
    max_ratio = Fraction(0)
    examples: List[Dict] = []
    for _ in range(RANDOM_TUPLES):
        m = rng.randint(1, 4)
        cs = [(rng.randint(0, 6), rng.randint(2, 9)) for _ in range(m)]
        r = solve_cycle(cs)
        if r is None:
            continue
        ys, M, A = r["ys"], r["M"], r["A"]
        if not all(y >= 4 for y in ys[:-1]):  # every valley x_j >= 3
            continue
        tested += 1
        ratio = Fraction(2 ** A, 3 ** M)
        max_ratio = max(max_ratio, ratio)
        # per-circuit inequality
        Ms, As = mvals(cs)
        for j in range(m):
            if not (3 * 2 ** As[j] * ys[j + 1] < 4 * 3 ** Ms[j] * ys[j]):
                per_circuit_ok = False
        # multiplied envelope
        if not (3 ** M < 2 ** A and 2 ** A * 3 ** m < 3 ** M * 4 ** m):
            envelope_ok = False
            if len(examples) < 5:
                examples.append({"cs": cs, "M": M, "A": A,
                                 "ratio": str(ratio)})
    return envelope_ok and per_circuit_ok, {
        "random_virtual_cycles_with_all_valleys_ge_3": tested,
        "per_circuit_inequality_holds": per_circuit_ok,
        "envelope_3M_lt_2A_and_2A_3m_lt_3M_4m": envelope_ok,
        "max_ratio_2A_over_3M": str(max_ratio),
        "max_ratio_float": float(max_ratio),
        "counterexamples": examples,
    }


# ---------------------------------------------------------------------------
# 3. 3-circuit non-enumerative exclusion
# ---------------------------------------------------------------------------

def three_circuit_survivors(Mmax: int) -> List[Dict]:
    """All 3-circuit shapes passing the necessary conditions (never x_0)."""
    survivors: List[Dict] = []
    for M in range(3, Mmax + 1):
        p3 = 3 ** M
        for A in range(3 * M):
            p2 = 2 ** A
            if not (p3 < p2 and 27 * p2 < 64 * p3):
                continue
            D = p2 - p3
            S = A - M + 3  # = b_1 + b_2 + b_3
            for M1 in range(1, M):
                for M2 in range(1, M - M1 + 1):
                    M3 = M - M1 - M2
                    if M3 < 1:
                        continue
                    for b1 in range(2, S - 2):
                        for b2 in range(2, S - b1 - 1):
                            b3 = S - b1 - b2
                            if b3 < 2:
                                continue
                            cs = [(M1 - 1, b1), (M2 - 1, b2), (M3 - 1, b3)]
                            W = valley_weight(cs)
                            if W % D:
                                continue
                            x0p1 = W // D
                            if x0p1 < 4:
                                continue
                            survivors.append({
                                "M": M, "A": A, "M1": M1, "M2": M2, "M3": M3,
                                "b1": b1, "b2": b2, "b3": b3,
                                "D": str(D), "W3": str(W),
                                "x0_plus_1": str(x0p1),
                            })
    return survivors


def verify_three_circuit_exclusion() -> Tuple[bool, Dict]:
    survivors = three_circuit_survivors(M3_MAX)
    return not survivors, {
        "M_range": [3, M3_MAX],
        "necessary_conditions": [
            "3^M < 2^A",
            "27 * 2^A < 64 * 3^M",
            "(2^A - 3^M) | W_3",
            "W_3 / (2^A - 3^M) >= 4   (x_0 >= 3)",
        ],
        "starting_value_enumerated": False,
        "nontrivial_survivors": survivors,
        "conclusion": "no 3-circuit cycle with all valleys >= 3 for "
                      f"3 <= M <= {M3_MAX}",
    }


# ---------------------------------------------------------------------------
# driver
# ---------------------------------------------------------------------------

def main() -> None:
    tel = {}
    tel_ok = True
    for m in (1, 2, 3):
        ok, rec = verify_telescope(m)
        tel_ok &= ok
        tel[f"m{m}"] = {"verified": ok, **rec}
    spec_ok, spec = verify_specializations()
    env_ok, env = verify_envelope()
    three_ok, three = verify_three_circuit_exclusion()

    report = {
        "version": "1.0.0-multi-circuit-obstruction",
        "scope": "arbitrary m-circuit Syracuse cycles; maximal circuits "
                 "(1^k_j, b_j), k_j >= 0, b_j >= 2; exact arithmetic only",
        "library": "CollatzAdicBase v2.2.0 (CircuitDecomposition.lean)",
        "phase_1_exact_python_verification": {
            "universal_m_circuit_telescoping_identity": {"all_verified": tel_ok, **tel},
            "specializations": {"verified": spec_ok, **spec},
            "four_thirds_pow_valley_envelope": {"verified": env_ok, **env},
            "three_circuit_exclusion_M_3_to_25": {"verified": three_ok, **three},
        },
        "conclusions": [
            "For every m >= 1 the exact telescoping identity "
            "(2^A-3^M)(x_0+1) = W_m holds, with W_m = C(flatten) + 2^A - 3^M; "
            "m=1 is the Paper 19 factorization and m=2 the Paper 20 equation.",
            "Every non-trivial m-circuit cycle (all valleys >= 3) satisfies "
            "3^M < 2^A and 2^A * 3^m < 3^M * 4^m, i.e. 1 < 2^A/3^M < (4/3)^m.",
            "For m = 3 the window 3^M < 2^A and 27*2^A < 64*3^M together with "
            "the divisibility (2^A-3^M) | W_3 and x_0 >= 3 leaves no circuit "
            "shape for 3 <= M <= 25, with no enumeration of starting values.",
        ],
    }

    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                           "artifacts")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "multi_circuit_obstruction.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, sort_keys=True)
        f.write("\n")

    print("MULTI-CIRCUIT SYRACUSE OBSTRUCTION -- exact verification")
    for m in (1, 2, 3):
        print(f"  m={m} telescoping identities   : "
              f"{tel[f'm{m}']['identities_checked']}  ok={tel[f'm{m}']['verified']}")
    print(f"  m=1 / m=2 specializations     : ok={spec_ok}")
    print(f"  envelope (all valleys >= 3)   : {env['random_virtual_cycles_with_all_valleys_ge_3']} "
          f"virtual cycles  ok={env_ok}")
    print(f"  3-circuit survivors M<=25     : {len(three['nontrivial_survivors'])}  ok={three_ok}")
    print(f"  wrote {out_path}")
    if not (tel_ok and spec_ok and env_ok and three_ok):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
