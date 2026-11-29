# Paper 15 — Extremal Carry Numerators and Profile Obstructions for Syracuse Cycles

**Library:** verified `CollatzAdicBase` v1.8.0 (`CarryBlockRigidity.lean`, `CarryCouplingObstruction.lean`, `CycleExclusion.lean`, `SyracuseLogDrift.lean`), extended by this paper  
**Status:** Phase 1 exhaustive analysis verified; Phase 2 Lean 4 formalization builds with zero `sorryAx` and zero custom axioms  
**Date:** 2026-11-29

---

## Phase 1 — Extremal carry numerators and cycle profile obstructions

### 1.1 Setup

For a composition $\mathbf a=(a_0,\dots,a_{M-1})\in(\mathbb Z_{\ge1})^M$ with partial sums $A_j=\sum_{i<j}a_i$ ($A_0=0$, $A_M=A\ge M$), the carry numerator is

$$C(\mathbf a)=\sum_{j=0}^{M-1}3^{M-1-j}2^{A_j},\qquad C(\varnothing)=0,\quad C(a::\mathbf a')=3^{|\mathbf a'|}+2^{a}C(\mathbf a').$$

Along a valid valuation prefix, the exact affine law is $2^{A}n_M=3^{M}n_0+C(\mathbf a)$ (`syracuse_block_affine`), and for a periodic orbit $n_M=n_0\ge1$ it specializes to the carry-cycle equation (`syracuse_cycle_carry_eq`)

$$(2^{A}-3^{M})\,n_0=C(\mathbf a),\qquad 2^{A}>3^{M}.$$

### 1.2 Strict swap monotonicity

Fix a prefix $p$ of length $i$ and sum $P$, and a tail $t$ of length $r$; then $M=i+2+r$. Only the $A_{i+1}$ term and the intermediate exponent change when adjacent parts $x=a_i<y=a_{i+1}$ are swapped: the tail exponents depend on $x+y$ only. Hence

$$C\bigl(p+(x,y)+t\bigr)-C\bigl(p+(y,x)+t\bigr)=3^{\,r}\,2^{P}\bigl(2^{y}-2^{x}\bigr)>0.$$

Likewise shifting one unit earlier, $(x,y)\mapsto(x+1,y-1)$ with $y\ge2$, changes only $A_{i+1}$ and yields

$$C\bigl(p+(x+1,y-1)+t\bigr)-C\bigl(p+(x,y)+t\bigr)=3^{\,r}\,2^{P+x}>0.$$

Thus $C$ is strictly increased by sorting valuation mass earlier; the extremal profiles are the back-loaded (ascending) and front-loaded (descending) ones. Both statements are formalized below as `syracuseCarryNum_swap_strict_mono` and `syracuseCarryNum_shift_unit_strict_mono`.

### 1.3 Sharp minimum: back-loaded profile

Since every $a_i\ge1$, one has $A_j\ge j$ for all $j<M$, with equality for $\mathbf a_{\min}=(1,\dots,1,A-M+1)$. Monotonicity of $2^{A_j}$ gives

$$C(\mathbf a)\ \ge\ \sum_{j=0}^{M-1}3^{M-1-j}2^{j}=\frac{3^{M}-2^{M}}{3-2}=3^{M}-2^{M}=:C_{\min}(M,A).$$

The bound is independent of $A$ (for $A\ge M$) and is attained exactly by $\mathbf a_{\min}$.

### 1.4 Sharp maximum: front-loaded profile

The remaining $M-j$ parts after position $j$ are each at least $1$, so $A_j\le A-(M-j)=A-M+j$, with simultaneous equality for $\mathbf a_{\max}=(A-M+1,1,\dots,1)$. Therefore

$$C(\mathbf a)\le 3^{M-1}+\sum_{j=1}^{M-1}3^{M-1-j}2^{A-M+j}.$$

Putting $k=M-1-j$ and summing the geometric series,

$$\sum_{j=1}^{M-1}3^{M-1-j}2^{A-M+j}=2^{A-1}\sum_{k=0}^{M-2}\left(\frac32\right)^{k}=2^{A-M+1}\bigl(3^{M-1}-2^{M-1}\bigr),$$

so

$$C(\mathbf a)\le C_{\max}(M,A):=3^{M-1}+2^{A-M+1}\bigl(3^{M-1}-2^{M-1}\bigr).$$

For $M=1$ this reads $C=1$, consistent with $3^{0}-2^{0}=0$ in the extra factor.

### 1.5 Cycle window and parameter exclusions

Combining $C_{\min}\le C(\mathbf a)\le C_{\max}$ with $N n_0=C(\mathbf a)$, $N:=2^{A}-3^{M}$, yields

$$3^{M}-2^{M}\ \le\ N n_0\ \le\ C_{\max}(M,A).$$

Because $n_0\ge1$ and $N>0$ on any cycle, $N\le Nn_0$, hence the **parameter window**

$$2^{A}-3^{M}\ \le\ C_{\max}(M,A).$$

A pair $(M,A)$ is ruled out if (i) $2^{A}\le3^{M}$, (ii) $N>C_{\max}(M,A)$, or (iii) no composition of $A$ into $M$ positive parts satisfies $N\mid C(\mathbf a)$ with $C(\mathbf a)/N\ge1$. In the scan range $1\le M\le A\le12$, condition (ii) excludes exactly the $18$ pairs $(1,A)$ for $3\le A\le12$ and $(2,A)$ for $5\le A\le12$; only $6$ integral candidates survive, all with $\mathbf a=(2,\dots,2)$ and $n_0=1$, i.e. the trivial cycle.

### 1.6 Cyclic shifts and the minimum orbit element

Let $n_0,\dots,n_{M-1}$ be a periodic orbit with valuation vector $\mathbf a$ and let $\mathbf a^{(t)}$ be the valuation vector after a cyclic shift by $t$. Each shift satisfies $N n_t=C(\mathbf a^{(t)})$. Averaging over $t=0,\dots,M-1$,

$$N\cdot\frac1M\sum_{t=0}^{M-1}n_t=\underbrace{\frac1M\sum_{t=0}^{M-1}C(\mathbf a^{(t)})}_{=:C_{\mathrm{avg}}(M,A)}.$$

Since $n_{\min}\le\frac1M\sum_t n_t$, we obtain $(2^{A}-3^{M})n_{\min}\le C_{\mathrm{avg}}(M,A)$. The arithmetic identity and this inequality are checked for every realizable candidate in the scan range.

### 1.7 Python verification

Script: <file path="analysis/carry_cycle_obstruction.py" />  
Artifact: <file path="artifacts/carry_cycle_obstruction.json" /> (`all_checks_pass: true`)

| Check | Scope | Result |
|---|---|---|
| $C_{\min}(M,A)\le C(\mathbf a)\le C_{\max}(M,A)$ | all $4095$ compositions, $1\le M\le A\le12$ | all hold; observed extrema equal the closed forms |
| Back-loaded / front-loaded closed forms | every $(M,A)$ in range | $C(1,\dots,1,A-M+1)=3^M-2^M$, $C(A-M+1,1,\dots,1)=C_{\max}(M,A)$ |
| Strict swap monotonicity | $12\,744$ adjacent unequal pairs | increase iff mass moves earlier |
| Strict unit-shift monotonicity | $9\,217$ shifts with $a_{i+1}\ge2$ | all strictly increase $C$ |
| Coefficient exclusion $N>C_{\max}$ | all $(M,A)$ with $N>0$ | $18$ excluded pairs (listed in artifact) |
| Divisibility $N\mid C(\mathbf a)$ and $n_0\ge1$ | all compositions with $N>0$ | $6$ integral candidates, none with $n_0<1$ |
| Cyclic-shift average and $Nn_{\min}\le C_{\mathrm{avg}}$ | $6$ realizable periodic candidates | all per-shift identities and both inequalities hold |

---

## Phase 2 — Lean 4 formalization

New module: <file path="CollatzAdicBase/CarryCycleObstruction.lean" />, importing <file path="CollatzAdicBase/CarryBlockRigidity.lean" /> and wired into <file path="CollatzAdicBase.lean" /> and <file path="CollatzAdicBase/Axioms.lean" />.

Formalized declarations (all inside `CollatzAdicBase.CarryCycleObstruction`):

1. **`syracuseCarryNum_min_bound`** — $3^{M}-2^{M}\le C(\mathbf a)$ for every composition with positive parts. The proof uses the padded induction invariant $3^{M}\le C(\mathbf a)+2^{M}$, which avoids truncated subtraction.
2. **`syracuseCarryNum_max_bound`** — $C(\mathbf a)\le 3^{M-1}+2^{A-M+1}(3^{M-1}-2^{M-1})$ for $M\ge1$, with the same positivity hypotheses. The padded invariant is $C(\mathbf a)+2^{A-M+1}2^{M-1}\le 3^{M-1}+2^{A-M+1}3^{M-1}$, combined with `length_le_sum_of_pos` ($A\ge M$) and `Nat.le_sub_of_add_le`.
3. **`syracuse_cycle_window`** — for `ValSeq n as`, `syracuseOrbit n as.length = n`, `n>0`, $1\le M$ and positive parts: the two-sided window $3^{M}-2^{M}\le Nn\le C_{\max}(M,A)$, plus the consequence $N\le C_{\max}(M,A)$ obtained from $n\ge1$.
4. Supporting results: `swap_head_strict`, `syracuseCarryNum_swap_strict_mono`, `shift_head_strict`, `syracuseCarryNum_shift_unit_strict_mono` (strict monotonicity), `carryNum_backloaded_closed`, `carryNum_frontloaded_closed` (sharpness of the closed forms), and the elementary `length_le_sum_of_pos`, `two_le_two_pow_of_pos`.

**Build and axiom audit.** `LAKE_JOBS=1 lake -K jobs=1 build` completed successfully (18\,286 jobs). `#print axioms` on all new declarations (in the module and again in `Axioms.lean`) reports only subsets of `propext`, `Classical.choice`, `Quot.sound`. Across the full build log there are $233$ axiom reports, zero occurrences of `sorryAx`, and no custom axioms.

---

## Interpretation and limits

The window and divisibility conditions are **necessary** conditions on a Syracuse cycle, not a proof of cycle exclusion in general: for $M\ge2$ one has $C_{\max}(M,A)\ge 2^{A}$, so $N\le C_{\max}$ holds automatically whenever $N>0$ is small relative to $2^A$. The genuinely exclusionary regime is small $M$ (recorded above) and the arithmetic divisibility filter $N\mid C(\mathbf a)$. Within $1\le M\le A\le12$ the only surviving integral candidates are the trivial cycle traversed with $\mathbf a=(2,\dots,2)$.
