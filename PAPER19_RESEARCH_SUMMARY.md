# Paper 19 — 1-Circuit (Single-Peak) Cycle Obstruction

**Library:** verified `CollatzAdicBase` v2.0.0 (`OrbitProductBound.lean` restored from tag `v2.0.0`), extended by this paper  
**Date:** 2026-12-03  
**New module:** <file path="CollatzAdicBase/CircuitCycleObstruction.lean" /> (imports `CollatzAdicBase.OrbitProductBound`)  
**Analysis:** <file path="analysis/circuit_cycle_obstruction.py" /> → <file path="artifacts/circuit_cycle_obstruction.json" /> (all three exact checks `verified: true`)  
**Wiring:** <file path="CollatzAdicBase.lean" />, <file path="CollatzAdicBase/Axioms.lean" />

---

## Scope and reading of the result

A **1-circuit** valuation composition is

$$\mathbf a=(1^k,b)=\underbrace{(1,\dots,1)}_{k\ \text{unit ascents}},b,\qquad k\ge 1,\ b\ge 2,$$

of length $M=k+1\ge 2$ and total valuation $A=k+b=M+(b-1)$.  This is the unique
single-peak profile: a maximal unit-ascent run followed by one descent.  The
question addressed here is whether a *periodic* accelerated Syracuse orbit can
have exactly this valuation pattern.

All inequalities below are **necessary conditions derived from a hypothetical
cycle**.  The phrase "all-$M$ squeeze" means: for every $M\ge2$, *if* a
1-circuit cycle with length $M$ exists, then its exponent $A$ is trapped in a
window of relative width $2^M/(2^M-1)$ around $3^M$.  It is not an
unconditional inequality about arbitrary $(M,A)$, and it says nothing about
compositions with two or more descents.

---

## Phase 1 — exact carry collapse, factorization, and the finite squeeze

### 1.1 Exact 1-circuit carry collapse

With $A_j=\sum_{i<j}a_i$ and
$C(\mathbf a)=\sum_{j<M}3^{M-1-j}2^{A_j}$, appending one final valuation gives
$C(\mathbf a\mathbin{+\!\!+}[b])=3C(\mathbf a)+2^{|\mathbf a|}$.  Since
$C(1^k)=3^k-2^k$ (CarryBlockRigidity),

$$C(1^k,b)=3(3^k-2^k)+2^k=3^{k+1}-2^{k+1}=3^M-2^M,$$

**independently of $b$**.  By `CarryCycleObstruction`, $3^M-2^M=C_{\min}(M,A)$:
every 1-circuit realizes the extremal minimum carry identically.  Verified
exactly for all $1\le k\le40$, $2\le b\le60$ (2,360 pairs) in Python.

### 1.2 Exact 2-adic factorization

The cycle carry equation $(2^A-3^M)n_0=C$ becomes
$(2^A-3^M)n_0=3^M-2^M$.  Adding $2^A-3^M$ to both sides:

$$(2^A-3^M)(n_0+1)=(3^M-2^M)+(2^A-3^M)=2^A-2^M=2^M(2^{b-1}-1).$$

$2^A-3^M$ is **odd** for $A,M\ge1$ (even minus odd), hence coprime to $2^M$.
Therefore $2^M\mid(n_0+1)$: write $n_0=2^Mu-1$ with $u\ge1$.  Cancelling
$2^M$ in the factorization gives

$$(2^A-3^M)u=2^{b-1}-1<2^{A-M}.$$

All four steps were checked with exact `Fraction` arithmetic for the 1,877
parameter pairs with $2^A>3^M$ in the same grid; no integral orbit candidate
occurred in that range (so the checks are algebraic, not a search for cycles).

### 1.3 Razor-thin exponential squeeze

Since $u\ge1$ and $2^{b-1}-1\ge1$:

$$0<2^A-3^M\le 2^{b-1}-1<2^{A-M}\quad\Longrightarrow\quad
(2^A-3^M)2^M<2^A.$$

Expanding yields the two equivalent forms

$$3^M<2^A,\qquad (2^M-1)2^A<2^M3^M,\qquad
\text{i.e.}\quad 1<\frac{2^A}{3^M}<\frac{2^M}{2^M-1}.$$

The interval width is $\log_2\!\bigl(2^M/(2^M-1)\bigr)\approx 2^{-M}/\ln2$.

### 1.4 No integer exponent for $2\le M\le100$

The only candidate is $A^*=\lceil M\log_2 3\rfloor=(3^M).bit\_length()$; the
exact test is $(2^M-1)2^{A^*}<2^M3^M$.  It fails for **all 99 values** of
$M\in[2,100]$.  Closest continued-fraction convergents of $\log_2 3$ with
denominator $\le100$ are $1/1,\;2/1,\;3/2,\;8/5,\;19/12,\;65/41,\;84/53$;
the requested highlights $M=2,5,12,53$ are among their denominators.

| $M$ | $A^*$ | $(2^M-1)2^{A^*}/(2^M3^M)$ | $\log_2$ gap / $\log_2$ tolerance |
|---:|---:|---:|---:|
| 2 | 4 | $4/3$ | $2.0$ |
| 5 | 8 | $248/243$ | $1.64$ |
| 12 | 20 | $116480/59049$ | $2.78\times10^{3}$ |
| 53 | 85 | $\approx2.0\times10^{15}$ | $6.22\times10^{15}$ |

The tightest calls over the whole range are in fact $M=3,5,2$ with margin
ratios $1.27,\;1.64,\;2.00$: even the closest approach overshoots the allowed
window by at least $27\%$.  For large $M$ the margin grows exponentially, so
there is no near-miss that could survive a larger finite scan.

---

## Phase 2 — Lean 4 formalization

<file path="CollatzAdicBase/CircuitCycleObstruction.lean" /> imports
`CollatzAdicBase.OrbitProductBound` and works in namespace
`CollatzAdicBase.CircuitCycleObstruction`.  It defines `oneCircuit k b :=
replicate k 1 ++ [b]` with `[simp]` length and sum lemmas.  The five requested
theorems are:

1. **`syracuseCarryNum_one_circuit`** — for all $k,b$:
   $C(\text{replicate }k\,1\mathbin{+\!\!+}[b])=3^{k+1}-2^{k+1}$, proved from
   `syracuseCarryNum_replicate_one` and a new append-singleton lemma.
2. **`one_circuit_cycle_factorization`** — given `ValSeq n (oneCircuit k b)`,
   periodicity at $M=k+1$, $n>0$, $1\le k$, $2\le b$:
   $(2^{k+b}-3^{k+1})(n+1)=2^{k+1}(2^{b-1}-1)$.
3. **`one_circuit_two_pow_dvd`** — $2^{k+1}\mid(n+1)$, using
   `one_circuit_coefficient_odd` and
   `Nat.Coprime.dvd_of_dvd_mul_left` on
   `Nat.Coprime (2^(k+1)) (2^(k+b)-3^(k+1))`.
4. **`one_circuit_exponential_squeeze`** — from the divisibility witness
   $n+1=2^Mu$, cancellation gives $(2^A-3^M)u=2^{b-1}-1$; $u\ge1$ then forces
   $3^{k+1}<2^{k+b}$ and $(2^{k+1}-1)2^{k+b}<2^{k+1}3^{k+1}$.  The proof is
   uniform in $k,b,n$: the squeeze holds for **every** $M=k+1\ge2$.
5. **`no_one_circuit_cycle_up_to_M100`** — for $2\le k+1\le100$, any periodic
   1-circuit orbit is impossible.  `squeeze_A_lt_three_mul` bounds the exponent
   by $A<3M$; `noSqueezeB_2_le_100` is a kernel `by decide` certificate that
   `List.range (3*M)` contains no satisfying $A$ for any $2\le M\le100$.  The
   theorem consumes only the squeeze — **no candidate $n_0$ is ever enumerated**.

Supporting kernel facts: `one_circuit_cycle_carry_eq`,
`one_circuit_coefficient_odd`, `one_pow_sub_one_pos`, `squeezeHolds`,
`squeezeHoldsB`, `noSqueezeB`, `squeeze_A_lt_three_mul`.  Sanity examples confirm
the reflected Bool computes both outcomes (`squeezeHoldsB 1 2 = true`,
`squeezeHoldsB 2 4 = false`, `squeezeHoldsB 100 159 = false`).

### Axiom audit

`LAKE_JOBS=1 lake -K jobs=1 build` completed synchronously and successfully
(18,294 jobs).  `#print axioms` in both the module and
<file path="CollatzAdicBase/Axioms.lean" /> reports, for all five new theorems
and the kernel certificate:

```
'...syracuseCarryNum_one_circuit'       depends on axioms: [propext, Classical.choice, Quot.sound]
'...one_circuit_cycle_factorization'    depends on axioms: [propext, Classical.choice, Quot.sound]
'...one_circuit_two_pow_dvd'            depends on axioms: [propext, Classical.choice, Quot.sound]
'...one_circuit_exponential_squeeze'    depends on axioms: [propext, Classical.choice, Quot.sound]
'...noSqueezeB_2_le_100'                depends on axioms: [propext]
'...no_one_circuit_cycle_up_to_M100'    depends on axioms: [propext, Classical.choice, Quot.sound]
```

Zero `sorryAx`, zero project-specific axioms.  `OrbitProductBound.lean` was
restored byte-for-byte from tag `v2.0.0` (it had been removed at HEAD) and its
axiom lines were re-added to the audit file.

---

## Limitations and reproduction

* The exclusion covers **only** compositions of shape $(1^k,b)$.  General
  multi-descent cycles are untouched; this is a family attack, not a proof of
  the Collatz conjecture.
* The finite kernel certificate stops at $M=100$; for $M>100$ the squeeze is
  still a proved necessary condition, but its Diophantine impossibility is not
  established here.  Given the exponentially growing margins, extending the
  `by decide` range is a matter of compute budget, not of new mathematics.
* Reproduce Phase 1: `python3 analysis/circuit_cycle_obstruction.py`.
* Reproduce Phase 2: `lake exe cache get` (once), then
  `LAKE_JOBS=1 lake -K jobs=1 build`.
