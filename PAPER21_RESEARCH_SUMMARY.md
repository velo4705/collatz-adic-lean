# Paper 21 — Multi-Circuit Syracuse Obstruction: Arbitrary-$m$ Telescoping and 3-Circuit Exclusion

**Library:** verified `CollatzAdicBase` v2.2.0 (`CircuitDecomposition.lean` restored from tag `v2.2.0`), extended by this paper  
**Date:** 2026-12-15  
**New module:** <file path="CollatzAdicBase/MultiCircuitObstruction.lean" /> (imports `CollatzAdicBase.CircuitDecomposition`)  
**Analysis:** <file path="analysis/multi_circuit_obstruction.py" /> → <file path="artifacts/multi_circuit_obstruction.json" /> (every exact check verified)  
**Wiring:** <file path="CollatzAdicBase.lean" />, <file path="CollatzAdicBase/Axioms.lean" />

---

## Scope and reading of the result

A closed accelerated Syracuse valuation vector with at least one descent decomposes
uniquely into maximal **circuits**

$$C_j=(1^{k_j},b_j),\qquad k_j\ge 0,\ b_j\ge 2,$$

`k_j` unit ascents followed by one descent of valuation `b_j`.  For a list of `m`
circuits write

$$M_j=k_j+1,\quad A_j=k_j+b_j,\quad M=\sum_{j<m}M_j,\quad A=\sum_{j<m}A_j,$$

and let `x_j` be the valley entering circuit `j`, so `x_m = x_0` on a closed orbit.

Everything below is a **necessary condition derived from a hypothetical cycle**, or an
exact algebraic identity.  It is a family attack on cycles with a *bounded number of
descents*, not a proof of the Collatz conjecture.

---

## Phase 1 — exact Python verification

`analysis/multi_circuit_obstruction.py` uses only Python integers and
`fractions.Fraction`; there is no floating point in any check.
`artifacts/multi_circuit_obstruction.json` records the counts.

### 1.1 Universal $m$-circuit telescoping identity

The exact circuit-valley shift is

$$2^{A_j}(x_{j+1}+1)=3^{M_j}(x_j+1)+2^{M_j}c_j,\qquad c_j=2^{b_j-1}-1.$$

Because $2^{M_j}c_j=2^{A_j}-2^{M_j}$, adding the shifts around the closed orbit gives

$$(2^A-3^M)(x_0+1)=\sum_{j<m}3^{\sum_{r>j}M_r}\,2^{\sum_{r<j}A_r+M_j}\,c_j=:W_m.$$

Equivalently, with $C$ the carry numerator of the flattened valuation vector,

$$W_m=C(\text{flatten})+2^A-3^M.$$

This is the carry identity proved in Lean as
`carry_add_pow_eq_valleyWeightSum`.  The Python check solves the cyclic system exactly
(rational valleys), verifies every shift equation and the closure $x_m=x_0$, and checks
$W_m=(2^A-3^M)(x_0+1)=C+2^A-3^M$.  It was run for $m=1,2,3$ over
$(k,b)\in[0,6]\times[2,8]$ per circuit: **37** identities for $m=1$, **1,999** for $m=2$
and **104,434** for $m=3$ (integer and rational starting values combined).

**Note on exponent placement.**  The pairing of $\sum_{r>j}M_r$ with $\sum_{r<j}A_r$ is
forced by the forward circuit order: circuit $j$'s carry defect is multiplied by the
*suffix* of remaining odd steps and the *prefix* of preceding valuations.  Swapping the
two exponents gives the same identity for the reversed circuit list; it coincides with
the forward form only in symmetric cases.

### 1.2 Specializations

- `m = 1`: $W_1=2^M(2^{b-1}-1)$, exactly the Paper 19 factorization `one_circuit_cycle_factorization`.
- `m = 2`: $W_2=3^{M_1}2^{M_0}c_0+2^{A_0+M_1}c_1$, exactly the Paper 20 equation `two_circuit_cycle_eq` (read from the circuit-2 valley; `two_circuit_cycle_eq_start` is the mirror reading).

Both are checked exactly in Python, and in Lean as
`single_circuit_telescope_specialization` and `two_circuit_telescope_specialization`.

### 1.3 Universal $(4/3)^m$ valley ratio envelope

For any circuit whose exit valley satisfies $x'\ge 3$ (so $x'+1\ge 4$), the shift gives

$$3\cdot 2^{A_j}(x_{j+1}+1)<4\cdot 3^{M_j}(x_j+1).$$

Indeed, substituting $3^{M_j}(x_j+1)=2^{A_j}(x_{j+1}+1)-2^{M_j}c_j$, the inequality is
equivalent to $4c_j<2^{b_j-1}(x_{j+1}+1)$, which holds because
$4(2^{b_j-1}-1)<4\cdot2^{b_j-1}\le 2^{b_j-1}(x_{j+1}+1)$.

Multiplying over $j$ and using $\prod_j(x_{j+1}+1)=\prod_j(x_j+1)$ telescopes to

$$3^m2^A<4^m3^M,\qquad\text{while}\qquad 3^M<2^A$$

(the second is the cycle carry inequality).  Hence for every non-trivial $m$-circuit cycle
(all valleys $\ge 3$),

$$1<\frac{2^A}{3^M}<\left(\frac43\right)^m.$$

The Python check confirms both the per-circuit inequality and the multiplied envelope on
**5,011** exact rational virtual cycles with all valleys $\ge 3$ (the integer cycle set in
the scanned range is only the trivial cycle, so integer examples are vacuous).

### 1.4 3-circuit exclusion, $3\le M\le 25$

For $m=3$ a non-trivial cycle forces, for some $3\le M\le25$,

$$3^M<2^A,\qquad 27\cdot2^A<64\cdot3^M,\qquad (2^A-3^M)\mid W_3,\qquad \frac{W_3}{2^A-3^M}\ge 4.$$

Enumerating only the circuit shape $(M_1,M_2,b_1,b_2)$ — never $x_0$ — leaves **no
survivor** for $3\le M\le25$.  (An earlier draft checked $W_3\bmod D$ with $A_j$ wrongly
replaced by $M_j$; that produced one spurious tuple at $M=6$.  With the exact
$A_j=k_j+b_j-1$ there is none, which is why the Lean certificate also needs no
integrality side conditions beyond the four listed.)

---

## Phase 2 — Lean 4 formalization

<file path="CollatzAdicBase/MultiCircuitObstruction.lean" /> imports
`CollatzAdicBase.CircuitDecomposition` and works in namespace
`CollatzAdicBase.MultiCircuitObstruction`.  A circuit specification is
`CircuitSpec := Nat × Nat`, `multiCircuit` flattens the blocks, and
`valleyWeightSum` is the recursive form of $W_m$; `threeCircuitWB` is the explicit
3-circuit form $U_3$ used by the kernel certificate.

Requested theorems:

1. **`multi_circuit_valley_telescope`** — for any closed $m$-circuit orbit ($m\ge1$)
   with $b_j\ge2$,
   $(2^A-3^M)(x_0+1)=W_m$.  Proved from the cycle carry equation
   `syracuse_cycle_carry_eq` and the pure carry identity
   `carry_add_pow_eq_valleyWeightSum`.
2. **`single_circuit_valley_ratio_bound`** — for a circuit $(k,b)$ with exit valley
   $x'\ge3$, $3\cdot2^{k+b}(x'+1)<4\cdot3^{k+1}(x+1)$.
3. **`multi_circuit_four_thirds_pow_bound`** — multiplying the per-circuit inequalities
   (`ratioNum_le_ratioDen`) and telescoping the valley products
   (`exitProd_eq_valleyProd`, via `List.prod_rotate`) gives, unconditionally for a
   closed $m$-circuit cycle with all valleys $\ge3$: $3^M<2^A$ and $2^A3^m<3^M4^m$.
4. **`no_three_circuit_cycle_up_to_M20`** — for $m=3$ and $3\le M\le20$, the window
   $3^M<2^A$, $27\cdot2^A<64\cdot3^M$, the divisibility $(2^A-3^M)\mid U_3$ and
   $U_3/(2^A-3^M)\ge4$ are jointly impossible, by the kernel certificate
   `threeCircuitFeasibleB_3_le_20` (`interval_cases M <;> decide`).  The starting value
   is never enumerated.

Supporting declarations: `CircuitSpec`, `circuitBlock`, `circuitLen`, `circuitVal`,
`multiCircuit`, `valleyWeightSum`, `syracuseCarryNum_append`, `valleyList`, `exitList`,
`valleyProd`, `exitProd`, `ratioNum`, `ratioDen`, `threeCircuitWB`,
`threeCircuitCandidateB`, `threeCircuitFeasibleB`, and the specialization lemmas.

---

## Axiom audit

`LAKE_JOBS=1 lake -K jobs=1 build` completed successfully (18,298 jobs, zero errors,
zero warnings).  `lake env lean CollatzAdicBase/Axioms.lean > AXIOM_AUDIT.txt` reports
198 audited declarations with **zero `sorryAx`**; the only axioms anywhere are
`propext`, `Classical.choice` and `Quot.sound`.  For the new module:

```
'syracuseCarryNum_append'                  depends on axioms: [propext]
'carry_add_pow_eq_valleyWeightSum'          depends on axioms: [propext, Classical.choice, Quot.sound]
'multi_circuit_valley_telescope'            depends on axioms: [propext, Classical.choice, Quot.sound]
'single_circuit_telescope_specialization'   depends on axioms: [propext, Classical.choice, Quot.sound]
'two_circuit_telescope_specialization'      depends on axioms: [propext, Classical.choice, Quot.sound]
'single_circuit_valley_ratio_bound'         depends on axioms: [propext, Classical.choice, Quot.sound]
'multi_circuit_four_thirds_pow_bound'       depends on axioms: [propext, Classical.choice, Quot.sound]
'threeCircuitFeasibleB_3_le_20'             depends on axioms: [propext]
'no_three_circuit_cycle_up_to_M20'          depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Limitations and reproduction

- The exclusion covers 3-circuit compositions only, and only $M\le20$ in the kernel
  certificate (the Python check extends to $M\le25$).  For larger $M$ the envelope is
  still a proved necessary condition, but its Diophantine impossibility is not
  established here.
- The envelope is a necessary condition, not a cycle count: it says nothing about
  non-cycle trajectories.
- Reproduce Phase 1: `python3 analysis/multi_circuit_obstruction.py`.
- Reproduce Phase 2: `lake exe cache get` (once), then `LAKE_JOBS=1 lake -K jobs=1 build`.
