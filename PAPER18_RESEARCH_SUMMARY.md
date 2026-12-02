# Paper 18 — Multiplicative Orbit-Product Bound and the Unconditional All-$M$ Envelope

**Library:** verified `CollatzAdicBase` v2.0.0 (capstone release)  
**Date:** 2026-12-02  
**New module:** <file path="CollatzAdicBase/OrbitProductBound.lean" /> (imports `CollatzAdicBase.ConvergentCycleExclusion`)  
**Analysis:** <file path="analysis/orbit_product_bound.py" /> → <file path="artifacts/orbit_product_bound.json" /> (`all_checks_pass: true`)

> **Scope of the result.**  The additive extremal window of Paper 17 has a
> non-positive coefficient for $M\ge3$, so it cannot bound $A$.  The
> multiplicative orbit-product identity does.  Two universal step-wise
> factor inequalities turn the closed-orbit product identity into an
> unconditional two-sided envelope, valid for **every** $M\ge1$:
> $$3^M<2^A\le 4^M,\qquad 3^M\,2^A\le 10^M\quad\text{(non-trivial cycles)}.$$
> The second inequality replaces the $M\ge3$ sign-flip obstruction entirely;
> it is the exact arithmetic statement behind $A\le\lfloor M\log_2(10/3)\rfloor<1.737M$.

---

## Phase 1 — orbit-product bounds and the exact admissible set

### 1.1 Exact closed-orbit identity

For a valuation list $\mathbf a=(a_0,\dots,a_{M-1})$ the accelerated step
equation $2^{a_r}n_{r+1}=3n_r+1$ gives, for every (not necessarily closed)
orbit,

$$\prod_{r<M}(3n_r+1)=2^{A}\prod_{r<M}n_{r+1},\qquad A=\sum_{r<M}a_r.$$

If the orbit closes, $n_M=n_0$, and the cyclic product of successors equals
the product of the orbit points:

$$2^{A}\prod_{r<M}n_r=\prod_{r<M}(3n_r+1).$$

The Python script checks this identity exactly on every closed candidate in
its scan and the shifted form on every simulated valuation sequence; the Lean
formalization proves it from `stepProd_eq` and `orbitProd_rotate`.

### 1.2 Universal factor bounds

| Bound | Domain | Consequence |
|---|---|---|
| $3n+1\le4n$ | all $n\ge1$, equality iff $n=1$ | $2^A\le4^M$, i.e. $A\le2M$, for **all** periodic orbits |
| $3(3n+1)\le10n$ | all $n\ge3$, equality iff $n=3$ | $3^M2^A\le10^M$ for **all** non-trivial periodic orbits |

A non-trivial cycle has every $n_r$ odd and $>1$, hence $n_r\ge3$; multiplying
$3(3n_r+1)\le10n_r$ over $r<M$ and cancelling $\prod n_r>0$ gives

$$3^M2^A\le10^M\iff 2^A\le(10/3)^M\iff A\le\lfloor M\log_2(10/3)\rfloor<1.737M.$$

This is unconditional in $M$: no window sign, no $M\le12$ or $M\le20$ ceiling.

### 1.3 Exact admissible pairs and exhaustive exclusion for $1\le M\le30$

The two-sided envelope is $3^M<2^A$ (Diophantine gap) together with
$3^M2^A\le10^M$ (non-trivial product bound).  For $1\le M\le30$ the script
finds **71** admissible pairs; $M=1,2$ have none, which is consistent with the
product bound requiring a minimum $\ge3$.

For each pair the exclusion is exhaustive: at the cycle minimum $m$ the exact
inequality $2^Am^M\le(3m+1)^M$ holds, and since $(3n+1)/n$ decreases in $n$,
the least $B$ with $(3B+1)^M<2^AB^M$ rules out every minimum $m\ge B$.  All
odd $3\le m<B$ are simulated.  The largest $B$ over all admissible pairs is
$387$ (at $M=29,A=46$), so **606** odd candidates are checked in total and
**zero** non-trivial cycles are found.  The artifact records the full
per-pair table, the identity checks, and all eight boolean checks (all true).

---

## Phase 2 — Lean 4 formalization

New module <file path="CollatzAdicBase/OrbitProductBound.lean" />, wired into
<file path="CollatzAdicBase.lean" /> and <file path="CollatzAdicBase/Axioms.lean" />.

### 2.1 Identity and unconditional bounds

* `syracuse_orbit_prod_eq` — $2^A\cdot\mathrm{orbitProd}(n,\mathbf a)=\mathrm{stepProd}(n,\mathbf a)$,
  the exact closed-orbit product identity.
* `cycle_two_pow_le_four_pow` — $2^A\le4^M$ **and** $A\le2M$ for every
  periodic Syracuse orbit with $M\ge1$, proved by multiplying $3n+1\le4n$
  across the orbit and cancelling the positive orbit product.
* `cycle_two_pow_eq_four_pow_iff` — equality $2^A=4^M$ holds iff
  $n_r=1$ for every $r<M$ (the trivial cycle).  One direction rotates the
  orbit to any point $\ge3$ and uses the strict step factor there.
* `nontrivial_cycle_three_two_pow_le_ten_pow` — $3^M2^A\le10^M$ for every
  $n_0>1$, $M\ge1$.  It combines the product identity with
  `stepProd_min_bound` at $n_{\min}=3$ and cancellation, directly
  generalizing the finiteness ingredient of `cycle_gap_power_bound` from the
  $M\le12$ exclusion to all lengths.

### 2.2 Kernel-verified exclusion through $M=25$

* `uniqueExpM25` / `uniqueExpM25_spec` — the pinned exponent
  $3^M<2^{u_M}<2\cdot3^M$ for $1\le M\le25$ ($u_{21}=34,\dots,u_{25}=40$).
* `exponent_le_43_of_product_bound` — $A\le43$ from $2^A3^M\le10^M$, $M\le25$.
* `cycle_min_le_200_M25` — the cycle minimum is at most $200$, discharged by
  `norm_num` on all $25$ pinned exponents.
* `noMinCycleM25` — the two-sided envelope `3^M < 2^A ∧ 3^M*2^A ≤ 10^M`
  selects the admissible $(M,A)$ cells; every odd $n\le200$ is probed with
  the zero-trust `minCycleProbe`.  `by decide` kernel-reduces the sweep.
* `no_nontrivial_cycle_up_to_M25` — no non-trivial accelerated Syracuse
  cycle exists for $1\le M\le25$, extending the Paper 17 $M\le20$ result.

### 2.3 Build and axiom audit

`LAKE_JOBS=1 lake -K jobs=1 build` was run synchronously in the foreground:
**18,292 jobs**, zero errors, zero warnings.  The build emits **359**
`#print axioms` reports: 36 of them concern `OrbitProductBound` (18 from the
module itself and 18 from the aggregate `Axioms.lean` pass).  Across the
entire log there are **zero** occurrences of `sorryAx` and **no** axiom outside
the core set `propext`, `Classical.choice`, `Quot.sound`.  In particular
`noMinCycleM25_true` depends only on `propext`, confirming that the $M\le25$
sweep is a kernel-reduced `by decide` check, never `native_decide`.
The audit is mirrored in <file path="AXIOM_AUDIT.txt" /> (now including the
new module).

---

## Interpretation and limits

* $2^A\le4^M$ is completely elementary and holds for the trivial cycle too;
  $3^M2^A\le10^M$ is the non-trivial envelope, valid for every length $M$.
* The finite kernel sweeps are exhaustive only inside their boxes.  The
  general theorem proved here is the envelope; exclusion is proved for
  $1\le M\le25$ (Lean) and verified for $1\le M\le30$ (Python, box).
* The upper bound $A\le\lfloor M\log_2(10/3)\rfloor$ is weaker than the
  conjectural unconditional pinning $A<1+M\log_2 3$ for large $M$, but unlike
  the Paper 17 window it is a theorem for all $M$ and is exactly the
  ingredient needed to make the finite exclusion terminate.

## Build / axiom audit (final)

| Check | Result |
|---|---|
| `LAKE_JOBS=1 lake -K jobs=1 build` | success, **18,292** jobs |
| Errors / warnings | **0 / 0** |
| `#print axioms` reports | **359** (36 for `OrbitProductBound`) |
| `sorryAx` occurrences | **0** |
| Custom axioms | **0** (only `propext`, `Classical.choice`, `Quot.sound`) |
| `noMinCycleM25_true` | `[propext]` — kernel `by decide` |
| Phase 1 `all_checks_pass` | `true` (71 admissible pairs, 606 candidates, 0 hits) |
