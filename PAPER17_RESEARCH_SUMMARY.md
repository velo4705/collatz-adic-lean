# Paper 17 — Cyclic-Shift Carry Dominance and the $M \le 20$ Cycle Exclusion

**Library:** verified `CollatzAdicBase` v1.9.0, extended by this paper to **v1.10.0**  
**Date:** 2026-11-29  
**New module:** <file path="CollatzAdicBase/ConvergentCycleExclusion.lean" /> (imports `CollatzAdicBase.DiophantineCycleGap`)  
**Analysis:** <file path="analysis/convergent_cycle_exclusion.py" /> → <file path="artifacts/convergent_cycle_exclusion.json" /> (`all_checks_pass: true`)

> **Scientific correction to the requested Phase 1 sketch.**  Two steps in the
> brief are algebraically false and were *not* implemented:
> 1. The rearranged window is
>    $2^A\bigl(2-(3/2)^{M-1}\bigr)\le 4\cdot 3^{M-1}$, whose coefficient
>    $(2^M-3^{M-1})/2^{M-1}$ is **non-positive for every $M\ge3$**.  Hence the
>    window $n_0\ge1$ bound does **not** give $A\le 2M-1$; explicit
>    window-passing pairs with $A\ge2M$ are recorded in the artifact.
> 2. The displayed "average" $\frac{N}{M}\sum_j 3^{M-1-j}2^{A_j}/N$ is not the
>    average of the shifted carries $C(\sigma^r\mathbf a)$.  The correct
>    averaged statement is proved below from the exact cyclic-shift identity.
>
> Consequently an **unconditional** theorem $2^A<2\cdot3^M$ for *all* $M$ is
> not claimed: it does not follow from these ingredients.  It is proved here
> for $1\le M\le20$ by a finite kernel check, and in conditional form for
> arbitrary $M$.

---

## Phase 1 — convergent dominance and exact-integer verification

### 1.1 The window threshold

Writing $N=2^A-3^M$ and $C_{\max}(M,A)=3^{M-1}+2^{A-M+1}(3^{M-1}-2^{M-1})$, the
window of `syracuse_cycle_window` rearranges (after multiplying by $2^{M-1}$) to

$$2^{A}\bigl(2^{M}-3^{M-1}\bigr)\ \le\ 4\cdot 3^{M-1}\cdot 2^{M-1}.$$

The coefficient $2^M-3^{M-1}$ equals $1$ at $M=1$ and $1$ at $M=2$, and is
$\le 0$ for $M\ge3$ (Lemma `two_pow_le_three_pow_pred`, Lemma
`window_coefficient_nonpos`).  At $M=3$, for instance, $A=6,7,8,\dots$ all
satisfy the window with $N>0$.  The Python check records the sign for
$1\le M\le25$ and one explicit $A\ge2M$ example per $M\ge3$.

### 1.2 Cyclic-shift averaging (the valid replacement)

For a closed orbit with valuation list $\mathbf a=(a_0,\dots,a_{M-1})$,
rotation $\sigma^r\mathbf a$ is the valuation list of the orbit started at
$n_r$.  The carry-cycle equation gives, for every $r$,

$$N\,n_r=C(\sigma^r\mathbf a),\qquad
N\sum_{r<M}n_r=\sum_{r<M}C(\sigma^r\mathbf a),$$

so with $n_{\min}=\min_r n_r$,

$$M\,N\,n_{\min}\ \le\ \sum_{r<M}C(\sigma^r\mathbf a).$$

This is the "cyclic-minimum average" dominance relation; it is exact, needs no
heuristics, and is formalized in Phase 2.

### 1.3 Exhaustive finite scan

For $1\le M\le25$, $1\le A\le40$ with $N>0$, every odd
$3\le n\le\lfloor C_{\max}/N\rfloor$ was simulated for $M$ accelerated steps
(exact integers, no floating point).  A hit requires closure and valuation
sum $A$.

| Check | Result |
|---|---|
| Pairs with $N>0$ | 497 |
| Odd candidates simulated | 201,798 |
| Non-trivial cycles found | **0** |
| Trivial-cycle hits ($1\to1$) | 20 |
| Cycles with $2^A\ge2\cdot3^M$ | **0** |
| Shift/sum/average carry identities on all detected vectors | hold |
| $M$ with a unique $A$ satisfying $3^M<2^A<2\cdot3^M$ | all $1\le M\le25$ |
| That $A$ equals $\lfloor M\log_2 3\rfloor+1$ | all $1\le M\le25$ |

The bound $2^A<2\cdot3^M$ is therefore verified *inside the scan box*; since
the box contains no non-trivial cycles, this is vacuous for non-trivial orbits
and is **not** a general theorem.

---

## Phase 2 — Lean 4 formalization

New module `CollatzAdicBase/ConvergentCycleExclusion.lean`, wired into
<file path="CollatzAdicBase.lean" /> and <file path="CollatzAdicBase/Axioms.lean" />.

### 2.1 Shift invariance and the summed identity

* `syracuseStep_pos`, `syracuseOrbit_pos`, `orbit_periodic_at` — positivity and
  periodicity at every point of a closed orbit.
* `valSeq_append`, `valSeq_rotate_one`, `valSeq_rotate` — a closed orbit's
  valuation witness survives every cyclic rotation (iterated `List.rotate`).
* `cycle_carry_shift` — $N n_r=C(\sigma^r\mathbf a)$ using
  `syracuse_cycle_carry_eq` at the rotated orbit.
* **`cycle_sum_shifts_carry`** —
  $N\sum_{r<M}n_r=\sum_{r<M}C(\sigma^r\mathbf a)$ by `Finset.mul_sum` and
  `Finset.sum_congr`.
* **`cycle_min_le_average_carry`** — $M N n_{\min}\le\sum_{r<M}C(\sigma^r\mathbf a)$.

### 2.2 Pinning the exponent for $M\le20$

* `cycle_nontrivial_product_bound` — reuses the verified product inequality
  $2^A n_{\min}^M\le(3n_{\min}+1)^M$ to obtain $2^A3^M\le10^M$ and hence, by
  `exponent_le_34_of_product_bound`, $A\le34$ for $M\le20$.
* `cycle_A_upper_bound_M20` — if a non-trivial cycle had $2^A\ge2\cdot3^M$,
  rotate to its minimum, bound the minimum by $200$ (`cycle_min_le_200`,
  discharged by `norm_num` on the 20 pinned $(M,A)$ pairs), and run the
  kernel-reduced probe sweep `noUpperGapM20`.  Contradiction, so
  $2^A<2\cdot3^M$.
* **`cycle_A_uniquely_determined`** — for $1\le M\le20$,
  $3^M<2^A<2\cdot3^M$; `exponent_unique_of_window` proves uniqueness of such
  an $A$ by strict monotonicity of $x\mapsto2^x$.
* `cycle_A_unique_of_window` — the same uniqueness statement for arbitrary
  $M$, explicitly conditional on the upper gap hypothesis.

### 2.3 $M\le20$ exclusion

* `minCycleProbe` / `minCycleProbeAux` — kernel-reducible accelerated
  simulation that prunes as soon as the orbit falls below the candidate
  minimum or the valuation sum exceeds $A$;
  `minCycleProbe_true_of_cycle` proves it detects every genuine
  minimum-started cycle.
* `noMinCycleM20` — for each $M\le20$, the unique admissible $A$ is scanned
  over all odd $n\le200$ with this probe; `by decide` verifies the sweep.
* **`no_nontrivial_cycle_up_to_M20`** — no non-trivial accelerated Syracuse
  cycle with $1\le M\le20$ (this covers the convergent $M=12$ and the
  semiconvergent $M=17$).  The proof rotates the cycle to its minimum and
  contradicts the kernel check.

### 2.4 Build and axiom audit

`LAKE_JOBS=1 lake -K jobs=1 build` completed successfully in the foreground:
**18,290 jobs**, zero errors.  Across the full build log there are **323**
`#print axioms` reports, **zero** occurrences of `sorryAx`, and no custom
axiom: every report is a subset of `propext`, `Classical.choice`,
`Quot.sound`.  In particular `noUpperGapM20_true` and
`noMinCycleM20_true` depend only on `propext`, confirming that both finite
sweeps are kernel-reduced `by decide` checks, never `native_decide`.  The
audit is mirrored in <file path="AXIOM_AUDIT.txt" /> (now including the new
module).

---

## Interpretation and limits

* The paper replaces an invalid window-based $A$-bound with a rigorous
  cyclic-shift averaging identity plus finite kernel-verified sweeps.  It
  extends the unconditional Lean exclusion from $M\le12$ to $M\le20$.
* The exponent pinning $3^M<2^A<2\cdot3^M$ is proved only for $M\le20$; for
  larger $M$ it remains a hypothesis, not a theorem of this library.  The
  Python scan covers $M\le25$ but its verdict is likewise conditional on the
  finite box.
* No irrationality/transcendence result for $\log_2 3$ is used; continued
  fractions appear only as the arithmetic observation that an interval of
  length $1$ with irrational endpoints contains exactly one integer.
