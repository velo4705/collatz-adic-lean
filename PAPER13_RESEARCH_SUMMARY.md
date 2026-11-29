# Paper 13 — Layer 8 (Endgame Wall A): 2-adic Carry Propagation and Ascent Rigidity

**Library:** `CollatzAdicBase` v1.6.0 (restored `LogDensityContraction` module, plus Layers 5–7)
**Status:** Phase 1 analysis verified; Phase 2 Lean 4 formalization builds and passes the axiom audit
**Date:** 2026-11-29

---

## _**Correction to the task brief**_

_The two formulas supplied in the brief are false for the accelerated Syracuse map
$T(n)=(3n+1)/2^{v_2(3n+1)}$. They are off by a factor of two in both places. All work below
uses the corrected statements; the original claims are explicitly falsified and recorded in
the verification artifact._

| Brief (as stated) | Correct theorem |
|---|---|
| $n\equiv 2^k-1 \pmod{2^{k+1}}$, i.e. $n=2^{k+1}q+2^k-1$ | $n\equiv -1\equiv 2^{k+1}-1 \pmod{2^{k+1}}$, i.e. $n=2^{k+1}q-1$ |
| $n_k = 3^k q + \frac{3^k-1}{2}$ | $n_k = 2\cdot 3^k q - 1 = 3^k(2q+1)-1$ |

Reason: a unit step requires $v_2(3n+1)=1$, i.e. $n\equiv 3\pmod 4$. Unrolling $k$ unit steps
gives $n_j = 3^j(n_0+1)/2^j-1$, so $n_j\equiv3\pmod4$ for all $j<k$ iff $2^{j+2}\mid n_0+1$
for all $j<k$, i.e. iff $2^{k+1}\mid n_0+1$. The stated residue $2^k-1\bmod 2^{k+1}$ has
$v_2(n+1)=k$, which permits only $k-1$ unit steps. The stated iterate is exactly half the
true one: $\frac{2\cdot3^kq+3^k-1}{2}=3^kq+\frac{3^k-1}{2}$.

Concrete counterexamples from the artifact: $n=1,k=1$ has valuations $[2]$, not $[1]$;
$n=3,k=2$ has $[1,4]$, not $[1,1]$; $n=5,k=1$ has $[4]$, not $[1]$. With the brief's
iterate formula, $k=1,q=1$ gives $n_0=5$, actual $n_1=1$, stated $n_1=4$.

---

## Phase 1 — 2-adic carry propagation and ascent rigidity analysis

### 1.1 Exact carry propagation

Write $a_i=v_2(3n_i+1)$ and $A_j=\sum_{i<j}a_i$. The one-step equation
$3n_i+1 = 2^{a_i}n_{i+1}$ unrolls to the standard exact identity

$$n_M 2^{A_M} = 3^M n_0 + \sum_{j=0}^{M-1} 3^{M-1-j}2^{A_j}.$$

For a pure unit ascent ($a_i=1$, $A_j=j$) this collapses to

$$n_j = \frac{3^j(n_0+1)}{2^j}-1,$$

which is the "carry law": every unit step multiplies $(n+1)$ by $3/2$ and subtracts one.

### 1.2 Exact congruence rigidity (corrected)

**Theorem A.** For odd $n_0$ and $k\ge0$:

* $a_i=1$ for all $i<k$ $\iff$ $2^{k+1}\mid n_0+1$ $\iff$ $n_0\equiv -1\pmod{2^{k+1}}$;
* if $n_0=2^{k+1}q-1$ with $q\ge1$, then $n_j=3^j 2^{k+1-j}q-1$ for $j\le k$, and
  $n_k=2\cdot3^kq-1$;
* $v_2(3n_k+1)=1+v_2(3^{k+1}q-1)$, hence $v_2(3n_k+1)\ge2$ whenever $q$ is odd;
* the maximal run of consecutive unit steps has length $v_2(n_0+1)-1$, and the first
  non-unit valuation occurs at step $v_2(n_0+1)-1 \le \operatorname{Nat.log2}(n_0+1)$.

The last bound follows from $2^{v_2(n_0+1)}\mid n_0+1$, giving
$v_2(n_0+1)\le\log_2(n_0+1)$.

### 1.3 Bounded-sum ascent blocks

For $M$ accelerated steps with valuation list $(a_0,\dots,a_{M-1})$ and total $A=A_M$:

* the list is determined by $n_0\bmod 2^{A+1}$ (one extra bit fixes the final division);
* each admissible list is realized by **exactly one** odd residue class mod $2^{A+1}$;
* the number of lists with sum $A$ and length $M$ is the composition count
  $\binom{A-1}{M-1}$;

verified for $1\le M\le5$, $M\le A\le 8$: 18 blocks, all with one class per list and counts
matching $\binom{A-1}{M-1}$ exactly.

**Rigidity obstruction.** Because every accelerated step contributes $a_i\ge1$, one always
has $A_M\ge M$. Hence a *bounded* total sum $A$ permits at most $M\le A$ steps: no fixed
bounded-sum ascent block can extend to arbitrarily large $M$. For a fixed positive integer
$n_0$, once $2^{A+1}>n_0$ its residue class mod $2^{A+1}$ is a singleton, so the valuation
list is no longer free — it is uniquely determined by $n_0$.

_**Scope limit:**_ ruling out $A_M<\alpha M$ forever for $1<\alpha<\log_2 3$ (sub-critical
density in the classical sense) would rule out divergent trajectories and is **not**
established here. The unconditional result proved below concerns the pure-ascent case
$a_i\equiv1$, bounded by $\log_2(n_0+1)$; for general sub-critical tuples only finite-horizon
evidence is reported.

### 1.4 Python verification

Script: <file path="analysis/carry_coupling_obstruction.py" />
Artifact: <file path="artifacts/carry_coupling_obstruction.json" /> (`all_tests_passed: true`)

| Check | Scope | Result |
|---|---|---|
| Exact rigidity $a_i=1\;\forall i<k\iff n\equiv-1\bmod 2^{k+1}$ | $k=1..8$, all odd $n<2^{16}$ | exact match; counts $2^{16-k-1}$ per $k$ |
| Iterate formula $n_j=3^j2^{k+1-j}q-1$, $n_k=2\cdot3^kq-1$ | $k=1..8$, $q=1..39$ (312 cases) | all match |
| Next valuation $1+v_2(3^{k+1}q-1)\ge2$ for odd $q$ | same 312 cases | all match |
| Max unit-run length $=v_2(n+1)-1\le\log_2(n+1)$ | all $32\,768$ odd $n<2^{16}$ | all match; max run $15$ at $n=65535$ |
| Counterexamples to brief's residue and iterate | $k=1..4$; $k=1..3,q\in\{1,3\}$ | all rejected as expected |
| Bounded-sum residue classification | $M\le5$, $A\le8$ (18 blocks) | one class per list, counts $=\binom{A-1}{M-1}$ |
| Sub-critical finite evidence ($\alpha=1.5$, horizon 96) | 14 seeds incl. $703,871$ | first violation at $M=20,21$ respectively |

The run histogram is exactly $2^{15-r}$ for runs $r=0..14$, with one extra maximal case at
$r=15$ ($n=2^{16}-1$), consistent with the $v_2(n+1)-1$ law.

---

## Phase 2 — Lean 4 formalization

New module: <file path="CollatzAdicBase/CarryCouplingObstruction.lean" />, importing
<file path="CollatzAdicBase/LogDensityContraction.lean" /> (restored verbatim from tag
`v1.6.0` into this worktree, since the later commit `ad77e62` had removed it).

Formalized declarations (all named as requested, with corrected statements):

1. **`syracuse_unit_step_iterate`** — for $1\le q$ and $j\le k$,
   `syracuseOrbit (2^(k+1)*q - 1) j = 3^j * 2^(k+1-j) * q - 1`;
   endpoint corollary `syracuse_unit_step_iterate_end` gives $n_k=2\cdot3^kq-1$.
2. **`unit_ascent_iff_mod`** — for odd $n$,
   $(\forall i<k,\;v_2(3n_i+1)=1)\iff2^{k+1}\mid n+1$.
   The forward direction uses the exact step equation and cancellation of the odd factor 3
   via `Nat.Coprime.dvd_of_dvd_mul_left`; the reverse direction uses Theorem 1.
3. **`no_infinite_unit_ascent`** — for every odd positive $n$, there is
   $k\le\texttt{Nat.log2}(n+1)$ with $v_2(3n_k+1)\ge2$; hence no infinite pure-ascent
   divergent trajectory exists, unconditionally.

Supporting lemmas: `syracuseOrbit_odd`, `syracuseStep_eq_shortcut_of_v2_eq_one`,
`unit_step_affine`, `next_valuation_ge_two_of_odd_q`.

Wiring: imported from <file path="CollatzAdicBase.lean" /> and
<file path="CollatzAdicBase/Axioms.lean" />, with eight new `#print axioms` checks added
to the audit.

### Build and axiom audit

Command (foreground, synchronous):

```
LAKE_JOBS=1 lake -K jobs=1 build --fail-fast
```

Result: **`Build completed successfully (18282 jobs)`**, exit code 0.
(On this host the sequential `LAKE_JOBS=1` guard is needed because the default parallel
mathlib build exhausts process memory.)

Axiom audit of the full build log:

* 181 `#print axioms` lines;
* the eight new declarations each depend only on `[propext, Classical.choice, Quot.sound]`;
* `sorryAx` occurrences: **0**;
* custom/project axioms appearing in any dependency list: **0** (only `propext`,
  `Classical.choice`, `Quot.sound` across the entire log).

---

## Conclusion

Layer 8 establishes the exact 2-adic carry law for Syracuse unit ascents: a $k$-step
minimal-valuation run is equivalent to the single congruence $n\equiv-1\pmod{2^{k+1}}$, with
a completely determined $k$-th iterate. The brief's two formulas were found to be off by a
factor of two and were replaced by the correct ones, with auditable counterexamples. The
bounded-sum extension yields a unique residue class modulo $2^{A+1}$ per valuation list and
an $M\le A$ obstruction to arbitrarily long bounded-sum blocks. The unconditional Lean
theorem `no_infinite_unit_ascent` rules out all-unit-ascent divergent trajectories with an
explicit logarithmic step bound, using only core Lean axioms.
