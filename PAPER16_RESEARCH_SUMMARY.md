# Paper 16 — Diophantine Cycle Gaps, CF Thresholds, and the Small-$M$ Cycle Exclusion

**Library:** verified `CollatzAdicBase` v1.8.0 (`CarryCycleObstruction.lean`, `CarryBlockRigidity.lean`, `CycleExclusion.lean`, `SyracuseLogDrift.lean`), extended by this paper to release **v1.9.0**  
**Status:** Phase 1 unconditional finite-range analysis verified; Phase 2 Lean 4 formalization builds with zero `sorryAx` and zero custom axioms (18,288 jobs, 267 axiom reports)  
**Date:** 2026-11-29

---

## Phase 1 — Diophantine gap and cycle-minimum coupling

### 1.1 Setup

For a composition $\mathbf a=(a_0,\dots,a_{M-1})\in(\mathbb Z_{\ge1})^M$ of total sum $A$ we write

$$N(M,A):=2^{A}-3^{M},\qquad C_{\max}(M,A)=3^{M-1}+2^{A-M+1}\bigl(3^{M-1}-2^{M-1}\bigr).$$

The exact carry-cycle equation (`syracuse_cycle_carry_eq`) and the extremal carry window (`syracuse_cycle_window`) give

$$3^{M}-2^{M}\ \le\ N\,n_0=C(\mathbf a)\ \le\ C_{\max}(M,A),\qquad N>0,$$

and averaging the $M$ cyclic shifts gives the cycle-minimum envelope

$$N\,n_{\min}\ \le\ C_{\mathrm{avg}}(M,A)\ \le\ C_{\max}(M,A).$$

### 1.2 Gap-to-minimum reciprocity

Since $N>0$, dividing the cleared inequality $N\,n_{\min}\le C_{\max}$ by a lower bound $N_{\min}\le n_{\min}$ yields

$$0<2^{A}-3^{M}\ \le\ \frac{C_{\max}(M,A)}{N_{\min}},\qquad N_{\min}=2\ \text{for a non-trivial cycle}.$$

The cleared form $N\cdot N_{\min}\le C_{\max}$ is the one formalized in Lean (it avoids division). In the scan $1\le M\le25$, $M\le A\le40$ (700 pairs) the reciprocity filter behaves as follows:

| Filter | Count |
|---|---|
| Pairs with $N\le0$ (no positive gap) | 203 |
| Pairs with $N>0$ | 497 |
| Pairs failing the window $N\le C_{\max}$ | 8 |
| Pairs failing the stronger $2N\le C_{\max}$ (non-trivial) | 110 |
| Trivial exception $(M,A)=(1,2)$ | $N=C_{\max}=1$, $n_{\min}=1$ |

### 1.3 Rational approximation threshold

Writing $\delta=(A-M\log_2 3)\ln 2>0$, one has
$N=3^{M}(2^{\delta}-1)\ge 3^{M}\delta\ln 2$; combined with $N\le C_{\max}/n_{\min}$ and $C_{\max}\le 2^{A-M+2}3^{M-1}$ this gives the explicit threshold

$$0<A-M\log_2 3\ \le\ \epsilon(n_{\min})=\frac{C_{\max}(M,A)}{n_{\min}\,3^{M}\,(\ln 2)^2}.$$

As $n_{\min}$ grows the admissible zone collapses onto the best rational approximations of $\log_2 3$, forcing $(M,A)$ to be a continued-fraction convergent or semiconvergent. The computed continued fraction and convergents (denominator $M\le40$) are

$$\log_2 3=[\,1;1,1,2,2,3,1,5,2,23,\dots\,],\quad \frac11,\frac21,\frac32,\frac85,\frac{19}{12},\frac{65}{41},\frac{84}{53},$$

with semiconvergents $\frac{11}{7},\frac{27}{17}$; the requested denominators $M\in\{1,2,5,12,17\}$ are convergents except $M=17$, a semiconvergent. All $423$ window-passing pairs lie inside the zone for $n_{\min}=1$; the only pair outside the stricter $n_{\min}=2$ zone is the trivial $(1,2)$.

### 1.4 Explicit finite-range exclusion

Every cycle element obeys $N\,n_t=C(\mathbf a^{(t)})\le C_{\max}(M,A)$, hence $n_t\le\lfloor C_{\max}/N\rfloor$. A non-trivial cycle can be rotated to start at its minimum $n_{\min}\ge2$; therefore simulating **every odd** $n$ in $[2,\lfloor C_{\max}/N\rfloor]$ for $1\le M\le25$, $M\le A\le40$ is exhaustive and assumption-free. A candidate is accepted only if the $M$-step accelerated orbit returns to $n$ and its valuation sum equals $A$; for every accepted candidate the exact carry identity $C=Nn$ was rechecked.

| Check | Result |
|---|---|
| Pairs in the box | 700 |
| Odd candidates simulated | 202,185 |
| Largest candidate bound | $\lfloor C_{\max}/N\rfloor=73{,}381$ at $(M,A)=(25,40)$ |
| Non-trivial cycles found | **0** |
| Trivial-cycle hits | 18 (the cycle $1\to1$ traversed $M=3,\dots,20$ times with $\mathbf a=(2,\dots,2)$) |

Exact minimum gaps $\min_{2^{A}>3^{M},\,A\le40}(2^{A}-3^{M})$ at the specified denominators:

| $M$ | 1 | 2 | 5 | 12 | 17 |
|---|---|---|---|---|---|
| argmin $A$ | 2 | 4 | 8 | 20 | 27 |
| $\min(2^{A}-3^{M})$ | 1 | 7 | 13 | 517,135 | 5,077,565 |

Script: <file path="analysis/diophantine_cycle_gap.py" />  
Artifact: <file path="artifacts/diophantine_cycle_gap.json" /> (`all_checks_pass: true`)

---

## Phase 2 — Lean 4 formalization

New module: <file path="CollatzAdicBase/DiophantineCycleGap.lean" />, importing <file path="CollatzAdicBase/CarryCycleObstruction.lean" /> and <file path="CollatzAdicBase/SyracuseLogDrift.lean" />, wired into <file path="CollatzAdicBase.lean" /> and <file path="CollatzAdicBase/Axioms.lean" />.

### 2.1 Gap and exponent-ratio results

1. **`cycle_gap_upper_of_min`** — $0<2^{A}-3^{M}$ and $(2^{A}-3^{M})n\le C_{\max}(M,A)$ for any cycle element $n$; obtained by composing `syracuse_cycle_carry_eq` with `syracuse_cycle_window`.
2. **`gap_le_cmax_div_nmin`** — the divided form $N\le C_{\max}/n$ for $n>0$ (using `Nat.le_div_iff_mul_le`).
3. **`cycle_gap_dvd_carry`** — the carry-window divisibility filter $N\mid C(\mathbf a)$ with the cycle element as explicit witness.
4. **`cycle_exponent_ratio_window`** — $3^{M}<2^{A}$ and the cleared inequality
   $$2^{A}n\le 3^{M-1}(3n+1)+2^{A-M+1}\bigl(3^{M-1}-2^{M-1}\bigr),$$
   proved from $(2^{A}-3^{M})n=C(\mathbf a)\le C_{\max}$ via $3^{M-1}(3n+1)=3^{M}n+3^{M-1}$.

### 2.2 Finiteness bound and kernel-verified small-$M$ exclusion

The key algebraic step is a **product inequality**. Let $n_{\min}$ be the smallest point of a closed $M$-step orbit and assume $n_{\min}\ge3$. For every orbit point $n_t\ge n_{\min}$,

$$(3n_t+1)\,n_{\min}\ \le\ (3n_{\min}+1)\,n_t .$$

Multiplying over $t<M$, using $3n_t+1=2^{a_t}n_{t+1}$ and cyclicity, and cancelling the positive orbit product gives $2^{A}n_{\min}^{M}\le(3n_{\min}+1)^{M}$. Since $3(3n_{\min}+1)\le10n_{\min}$ for $n_{\min}\ge3$, raising to the $M$-th power and cancelling $n_{\min}^{M}$ yields the parameter-free bound

$$2^{A}\,3^{M}\ \le\ 10^{M}\qquad(\text{theorem `cycle_gap_power_bound`}).$$

For $1\le M\le12$ this forces $A\le20$: `no_nontrivial_cycle_small_M` derives this by `interval_cases M` and `norm_num`/`nlinarith` from $2^{A}\ge2^{21}$ (e.g. $3^{12}\cdot2^{21}>10^{12}$). Once $A$ is bounded, a **kernel-reduced decidable sweep** (`noNontrivialCycleSmallM`, proof `by decide` — *not* `native_decide`) checks every odd $n$ up to $\lfloor C_{\max}/N\rfloor$ for $1\le M\le12$, $M\le A\le20$. The sweep uses kernel-reducible substitutes `v2decompFuel`/`v2fast` and `syracuseStepFast`, justified by `v2fast_eq_v2` and `syracuseStepFast_eq`, because `padicValNat` and `divMaxPow` are opaque to kernel reduction. `stepVals_eq_of_valSeq` connects the simulated list to `ValSeq`, so any genuine cycle would be detected.

**Theorem 3 (`no_nontrivial_cycle_small_M`).** For $2\le n$, $1\le M\le12$, $M\le A$, any `ValSeq n as` of length $M$, sum $A$, positive parts, with `syracuseOrbit n M = n`, is impossible. The start need not be the minimum: the finite set of orbit points supplies $n_{\min}$ via `Finset.min'`, and $n_{\min}\ge3$ follows from oddness plus the fact that an orbit containing $1$ cannot return to $n>1$ (`orbit_one`, `orbit_add`).

### 2.3 Build and axiom audit

`LAKE_JOBS=1 lake -K jobs=1 build` completed successfully (18,288 jobs). Across the full log there are $267$ `#print axioms` reports, **zero** occurrences of `sorryAx`, and **no** custom axioms: every dependency is a subset of `propext`, `Classical.choice`, `Quot.sound`. Notably `noNontrivialCycleSmallM_true` depends only on `propext`, confirming the finite check is kernel-verified. The audit is mirrored in <file path="AXIOM_AUDIT.txt" /> (now sixteen modules).

---

## Interpretation and limits

* The reciprocity bound and the product bound are necessary conditions, not a general cycle-exclusion proof. The unconditional Lean exclusion is **restricted to $1\le M\le12$** (with $A\le20$ proved, not assumed); the Python exclusion covers $1\le M\le25$, $M\le A\le40$.
* The continued-fraction threshold in Phase 1 is an analytic/heuristic coupling recorded in the artifact; it is **not** formalized in Lean, and no irrationality/transcendence result for $\log_2 3$ is used.
* For $M\ge13$ the product bound still holds but leaves $A$ unbounded, so the finite `decide` sweep does not apply; that remains Wall B proper.
