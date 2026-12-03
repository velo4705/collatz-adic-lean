#!/usr/bin/env python3
"""1-Circuit (Single-Peak) Cycle Obstruction -- exact verification (Phase 1).

A 1-circuit valuation composition is  a = (1^k, b) = replicate k 1 ++ [b]
with k >= 1, b >= 2, length M = k+1 >= 2, total valuation A = k+b = M+b-1.

We verify, with exact integers and rationals only (no floating-point tests):

  1. Exact 1-circuit carry collapse
         C(1^k, b) = 3^M - 2^M = 3^(k+1) - 2^(k+1),
     independently of b: every 1-circuit realizes the extremal minimum
     C_min(M,A) from CarryCycleObstruction.

  2. Exact 2-adic factorization of a closed 1-circuit orbit:
         (2^A - 3^M) (n_0 + 1) = 2^M (2^(b-1) - 1).
     Since 2^A - 3^M is odd, 2^M | (n_0+1), so n_0 = 2^M u - 1 with
     u >= 1 and (2^A - 3^M) u = 2^(b-1) - 1 < 2^(A-M).

  3. Razor-thin exponential squeeze (necessary for ANY 1-circuit cycle):
         3^M < 2^A  and  (2^M - 1) 2^A < 2^M 3^M,
     equivalently  1 < 2^A/3^M < 2^M/(2^M - 1).

  4. For every 2 <= M <= 100 no integer A satisfies both inequalities.  The
     only possible candidate is A* = bit_length(3^M) = ceil(M log_2 3), and
     the exact check (2^M-1) 2^A* < 2^M 3^M fails by an enormous margin.
     We record the closest continued-fraction convergents of log_2 3
     (M = 2, 5, 12, 53 among them) and quantify the failure exactly.

Output: artifacts/circuit_cycle_obstruction.json
"""

from __future__ import annotations

import json
import math
import os
from decimal import Decimal, getcontext
from fractions import Fraction
from typing import Dict, List, Tuple

getcontext().prec = 120
LN2 = Decimal(2).ln()


def carry_num(a: Tuple[int, ...]) -> int:
    """C([]) = 0, C(a::as) = 3^|as| + 2^a C(as)."""
    c = 0
    for i, ai in enumerate(reversed(a)):
        c = 3 ** i + 2 ** ai * c
    return c


def syracuse_step(n: int) -> int:
    """T(n) = (3n+1) / 2^v2(3n+1), with v2 extracted by bit arithmetic."""
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def valuation_prefix(n: int, M: int) -> Tuple[int, ...]:
    out: List[int] = []
    for _ in range(M):
        m = 3 * n + 1
        out.append((m & -m).bit_length() - 1)
        n = m >> out[-1]
    return tuple(out)


def one_circuit(k: int, b: int) -> Tuple[int, int, int, int]:
    """Return (M, A, composition, C) for a = (1^k, b)."""
    a = (1,) * k + (b,)
    return k + 1, k + b, a, carry_num(a)


# ---------------------------------------------------------------------------
# 1. Exact carry collapse
# ---------------------------------------------------------------------------

def verify_carry_collapse(kmax: int = 40, bmax: int = 60) -> Tuple[bool, Dict]:
    checked = 0
    samples = []
    for k in range(1, kmax + 1):
        for b in range(2, bmax + 1):
            M, A, a, C = one_circuit(k, b)
            expected = 3 ** M - 2 ** M
            if C != expected:
                return False, {"failed": {"k": k, "b": b, "C": C, "expected": expected}}
            if A != M + b - 1:
                return False, {"failed": {"k": k, "b": b, "A": A}}
            checked += 1
            if (k, b) in {(1, 2), (1, 3), (2, 4), (5, 7), (20, 31)}:
                samples.append({"k": k, "b": b, "M": M, "A": A,
                                "composition": list(a), "C": str(C)})
    return True, {"pairs_checked": checked, "k_max": kmax, "b_max": bmax,
                  "identity": "C(replicate k 1 ++ [b]) = 3^(k+1) - 2^(k+1)",
                  "samples": samples}


# ---------------------------------------------------------------------------
# 2. Exact 2-adic factorization
# ---------------------------------------------------------------------------

def verify_factorization(kmax: int = 40, bmax: int = 60) -> Tuple[bool, Dict]:
    checked = 0
    odd_checked = 0
    integral_candidates: List[Dict] = []
    samples = []
    for k in range(1, kmax + 1):
        for b in range(2, bmax + 1):
            M, A, _a, C = one_circuit(k, b)
            D = 2 ** A - 3 ** M
            if D <= 0:
                continue  # no closed orbit is possible; 2^A > 3^M is necessary
            if D % 2 != 1:
                return False, {"failed_odd": {"k": k, "b": b, "D": D}}
            odd_checked += 1
            # n0 = C / D in exact rationals (the cycle equation (2^A-3^M)n0=C)
            n0 = Fraction(C, D)
            lhs = D * (n0 + 1)
            rhs = (2 ** M) * (2 ** (b - 1) - 1)
            if lhs != rhs:
                return False, {"failed_factor": {"k": k, "b": b,
                                                 "lhs": str(lhs), "rhs": str(rhs)}}

            # 2^M | (n0+1): after dividing by 2^M the denominator must be odd.
            u = (n0 + 1) / (2 ** M)
            if u.denominator % 2 == 0:
                return False, {"failed_dvd": {"k": k, "b": b, "u": str(u)}}

            # (2^A - 3^M) u = 2^(b-1)-1 < 2^(A-M), and u >= 1.
            if D * u != 2 ** (b - 1) - 1 or not (2 ** (b - 1) - 1 < 2 ** (A - M)):
                return False, {"failed_u": {"k": k, "b": b, "u": str(u)}}

            checked += 1
            if u.denominator == 1:
                n0int = u.numerator * (2 ** M) - 1
                prefix_ok = valuation_prefix(n0int, M) == (1,) * k + (b,)
                integral_candidates.append({"k": k, "b": b, "M": M, "A": A,
                                            "u": str(u), "n0": str(n0int),
                                            "orbit_valuation_ok": prefix_ok})
                if not prefix_ok:
                    return False, {"failed_orbit": integral_candidates[-1]}
            if (k, b) in {(1, 3), (2, 4), (3, 5), (5, 7)}:
                samples.append({"k": k, "b": b, "D": str(D),
                                "n0_rational": str(n0), "u_rational": str(u),
                                "lhs_equals_rhs": str(lhs)})
    return True, {
        "pairs_checked": checked,
        "odd_coefficient_checked": odd_checked,
        "identity": "(2^A - 3^M)(n0+1) = 2^M (2^(b-1)-1)",
        "odd_identity": "Odd (2^A - 3^M) for A>=1, M>=1",
        "u_identity": "(2^A - 3^M) u = 2^(b-1)-1 < 2^(A-M)",
        "integral_candidates": integral_candidates,
        "samples": samples,
    }


# ---------------------------------------------------------------------------
# 3-4. Exponential squeeze and the M = 2..100 obstruction
# ---------------------------------------------------------------------------

def squeeze_record(M: int) -> Dict:
    """The only candidate A is A* = ceil(M log_2 3) = bit_length(3^M)."""
    p3 = 3 ** M
    A_star = p3.bit_length()  # 2^(A*-1) <= 3^M < 2^A*
    lhs = (2 ** M - 1) * 2 ** A_star
    rhs = (2 ** M) * p3
    holds = lhs < rhs
    # Exact failure margin lhs/rhs >= 1.  Decimal logs make the tiny
    # logarithmic widths visible: log2(2^M/(2^M-1)) ~ 2^-M / ln 2.
    log_gap = (Decimal(A_star) * LN2 - Decimal(p3).ln()) / LN2
    log_tol = (Decimal(M) * LN2 - Decimal(2 ** M - 1).ln()) / LN2
    return {
        "M": M,
        "A_star": A_star,
        "3^M": str(p3),
        "2^A_star": str(2 ** A_star),
        "two_over_ratio": str(Fraction(2 ** A_star, p3)),
        "tolerance_2M_over_2M_minus_1": str(Fraction(2 ** M, 2 ** M - 1)),
        "lhs": str(lhs),
        "rhs": str(rhs),
        "lhs_minus_rhs": str(lhs - rhs),
        "lhs_div_rhs": str(Fraction(lhs, rhs)),
        "log2_gap": float(log_gap),
        "log2_tolerance": float(log_tol),
        "log2_margin_ratio": float(log_gap / log_tol),
        "squeeze_possible": holds,
    }


def log2_3_convergents(max_den: int = 100) -> Tuple[List[Dict], List[int]]:
    """Continued-fraction convergents of log_2 3 with denominator <= max_den."""
    x = Decimal(3).ln() / LN2
    a0 = int(x)
    convergents = []
    p_prev, q_prev = 1, 0
    p_cur, q_cur = a0, 1
    convergents.append({"A": p_cur, "M": q_cur,
                        "side": "above" if Decimal(p_cur) > q_cur * x else "below",
                        "error": float(Decimal(p_cur) - q_cur * x)})
    frac = x - Decimal(a0)
    while q_cur <= max_den:
        frac = 1 / frac
        an = int(frac)
        frac -= an
        p_prev, p_cur = p_cur, an * p_cur + p_prev
        q_prev, q_cur = q_cur, an * q_cur + q_prev
        if q_cur > max_den:
            break
        convergents.append({"A": p_cur, "M": q_cur,
                            "side": "above" if Decimal(p_cur) > q_cur * x else "below",
                            "error": float(Decimal(p_cur) - q_cur * x)})
    denoms = [c["M"] for c in convergents]
    return convergents, denoms


def verify_squeeze_range(Mmin: int = 2, Mmax: int = 100) -> Tuple[bool, Dict]:
    records = [squeeze_record(M) for M in range(Mmin, Mmax + 1)]
    bad = [r["M"] for r in records if r["squeeze_possible"]]
    closest = sorted(records, key=lambda r: r["log2_margin_ratio"])[:8]
    conv, denoms = log2_3_convergents(Mmax)
    highlight = {}
    for M in (2, 5, 12, 53):
        rec = next((r for r in records if r["M"] == M), None)
        if rec is not None:
            highlight[str(M)] = rec
    report = {
        "M_range": [Mmin, Mmax],
        "candidate_rule": "A* = ceil(M log_2 3) = (3^M).bit_length()",
        "necessary_and_sufficient_test": "(2^M - 1) * 2^A* < 2^M * 3^M",
        "M_with_squeeze_possible": bad,
        "no_integer_A_count": len(records),
        "closest_calls_by_margin": [
            {"M": r["M"], "A_star": r["A_star"],
             "log2_gap": r["log2_gap"], "log2_tolerance": r["log2_tolerance"],
             "log2_margin_ratio": r["log2_margin_ratio"]}
            for r in closest
        ],
        "log2_3_convergents_M_le_100": conv,
        "convergent_denominators_M_le_100": denoms,
        "highlighted_M_2_5_12_53": highlight,
        "all_records": records,
    }
    return not bad, report


def main() -> None:
    ok1, collapse = verify_carry_collapse()
    ok2, factor = verify_factorization()
    ok3, squeeze = verify_squeeze_range()

    report = {
        "version": "1.0.0-circuit-cycle-obstruction",
        "scope": "1-circuit composition (1^k,b), k>=1, b>=2; exhaustive 2<=M<=100",
        "library": "CollatzAdicBase v2.0.0 (OrbitProductBound.lean restored from tag)",
        "phase_1_exact_python_verification": {
            "exact_carry_collapse": {"verified": ok1, **collapse},
            "exact_2_adic_factorization": {"verified": ok2, **factor},
            "exponential_squeeze": {"verified": ok3, **squeeze},
        },
        "conclusions": [
            "C(1^k,b) = 3^M - 2^M = C_min(M,A) identically, independent of b.",
            "(2^A-3^M)(n0+1) = 2^M(2^(b-1)-1); Odd(2^A-3^M) gives 2^M | n0+1.",
            "(2^A-3^M)u = 2^(b-1)-1 < 2^(A-M) forces 3^M < 2^A and "
            "(2^M-1)2^A < 2^M 3^M for every M >= 2.",
            "No integer A satisfies the squeeze for any 2 <= M <= 100; "
            "hence no 1-circuit periodic Syracuse orbit exists in that range.",
        ],
    }

    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "artifacts")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "circuit_cycle_obstruction.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, sort_keys=True)
        f.write("\n")

    print("1-CIRCUIT CYCLE OBSTRUCTION -- exact verification")
    print(f"  carry collapse pairs checked      : {collapse['pairs_checked']}  ok={ok1}")
    print(f"  factorization pairs checked       : {factor['pairs_checked']}  ok={ok2}")
    print(f"  integral orbit candidates found   : {len(factor['integral_candidates'])}")
    print(f"  M in [2,100] with squeeze possible : {squeeze['M_with_squeeze_possible']}")
    print("  closest calls (M, A*, log2 gap / log2 tolerance):")
    for c in squeeze["closest_calls_by_margin"][:5]:
        print(f"    M={c['M']:>3}  A*={c['A_star']:>3}  ratio={c['log2_margin_ratio']:.6e}")
    print(f"  convergents (A/M) of log2 3, M<=100: "
          f"{[(c['A'], c['M'], c['side']) for c in squeeze['log2_3_convergents_M_le_100']]}")
    print(f"  wrote {out_path}")
    if not (ok1 and ok2 and ok3):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
