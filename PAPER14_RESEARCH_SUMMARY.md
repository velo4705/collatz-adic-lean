# Paper 14 — Layer 8 Extension: General $M$-Step Valuation-Block Carry Propagation

**Library:** `CollatzAdicBase` v1.7.0 (Layer 8 extended from unit ascents to arbitrary valuation blocks)  
**Status:** Phase 1 exhaustive analysis verified; Phase 2 Lean 4 formalization builds with zero `sorryAx` and zero custom axioms  
**Date:** 2026-11-29

---

## _**Correction to the task brief**_

_The affine identity, residue rigidity and cycle numerator identity in the brief are correct. The additional strict estimate_

$$\frac{C(\mathbf a)}{2^A - 3^M} < \frac{(3/2)^M}{2^{A-M} - (3/2)^M} = \frac{3^M}{2^A - 3^M}$$

_is equivalent to $C(\mathbf a) < 3^M$ (the denominator is positive) and is **false**. All work below uses the correct estimate; the counterexample is recorded in the verification artifact._

For $\mathbf a = (2,2,2)$ one has $M=3$, $A=6$, $C = 9+12+16 = 37 > 27 = 3^3$, and $2^A - 3^M = 37$, so $n_0 = 1$ realizes the trivial cycle with this valuation block. The claimed bound would force $1 < 27/37 < 1$, a contradiction. The correct general estimate follows from $A_j \le A - (M-1-j)$ (each of the remaining $M-1-j$ valuations is at least one):

$$C(\mathbf a) \le \sum_{i=0}^{M-1} 3^{i} 2^{A-i} = 2^{A+1}\bigl((3/2)^M - 1\bigr).$$

This is verified exhaustively by the Python script for all $1 \le M \le A \le 12$.

---

## Phase 1 — General affine carry law, residue rigidity, cycle numerator

### 1.1 Exact $M$-step affine Syracuse identity

Write $a_i = v_2(3n_i+1) \ge 1$, $n_{i+1} = (3n_i+1)/2^{a_i}$, and $A_j = \sum_{i<j} a_i$ with $A_0=0$, $A_M=A$. The one-step equation $2^{a_i} n_{i+1} = 3n_i+1$ unrolls by induction on $M$ to

$$2^{A_M}\, n_M = 3^{M}\, n_0 + C(\mathbf a), \qquad C(\mathbf a) = \sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j}.$$

Equivalently $C$ is characterized by $C(\varnothing)=0$, $C(a_0::\mathbf a') = 3^{M-1} + 2^{a_0} C(\mathbf a')$. Note that the last valuation $a_{M-1}$ does **not** appear in $C$; the carry numerator depends only on the first $M-1$ valuations.

### 1.2 Exact residue-class rigidity

Since $n_M$ is odd, $2^A n_M = 2^{A+1} t + 2^A$ for $t = (n_M-1)/2$, hence the affine identity modulo $2^{A+1}$ gives

$$3^{M} n_0 + C(\mathbf a) \equiv 2^{A} \pmod{2^{A+1}}.$$

Because $3$ is odd, $3^M$ is invertible modulo $2^{A+1}$, so this congruence determines exactly one odd residue

$$\boxed{\; r(\mathbf a) \equiv 3^{-M}\bigl(2^{A} - C(\mathbf a)\bigr) \pmod{2^{A+1}} \;}$$

and $n_0$ has valuation prefix $\mathbf a$ **iff** $n_0 \equiv r(\mathbf a) \pmod{2^{A+1}}$. (The "if" direction is also immediate from `ExcursionTail.valList_eq_of_modEq` with $L=A+1$.) There are $\binom{A-1}{M-1}$ admissible compositions of $A$ into $M$ positive parts, hence exactly that many distinct odd residue classes modulo $2^{A+1}$ with prefix length $M$ and total $A$.

**Unit specialization.** For $\mathbf a = (1,\dots,1)$ ($k$ ones), $A_j=j$ and

$$C(1^k) = \sum_{j=0}^{k-1} 3^{k-1-j} 2^{j} = \frac{3^k - 2^k}{3-2} = 3^k - 2^k,$$

and $r(1^k) = 3^{-k}(2^k - (3^k-2^k)) = -1 \pmod{2^{k+1}}$, recovering $n_0 = 2^{k+1}q-1$ and $n_k = 2\cdot 3^k q - 1$.

### 1.3 Carry-cycle congruence

If the accelerated orbit is periodic, $n_M = n_0$, the affine identity becomes

$$(2^{A} - 3^{M})\, n_0 = C(\mathbf a).$$

Since $n_0 \ge 1$ and $C(\mathbf a) \ge 3^{M-1} > 0$ for $M \ge 1$, one gets $2^A > 3^M$ and therefore $n_0 \equiv r(\mathbf a) \pmod{2^{A+1}}$. In this regime $n_0 = C(\mathbf a)/(2^A-3^M)$; the corrected bound of Section "Correction" applies.

### 1.4 Python verification

Script: <file path="analysis/carry_block_rigidity.py" />  
Artifact: <file path="artifacts/carry_block_rigidity.json" /> (`all_checks_pass: true`)

| Check | Scope | Result |
|---|---|---|
| Affine identity $2^A n_M = 3^M n_0 + C$ | all $4095$ compositions, $1\le M\le A\le 12$, three lifts per composition ($12\,285$ checks) | all hold |
| Residue uniqueness $\bmod\,2^{A+1}$ | all $4095$ compositions, all $11\,184\,810$ odd residues scanned | exactly one match per composition, equal to $3^{-M}(2^A-C)$ |
| Unit specialization $C(1^k)=3^k-2^k$, $r(1^k)=-1$, $n_k=2\cdot3^kq-1$ | $k=1..12$, $q=1..5$ | all hold |
| Cycle numerator $(2^A-3^M)n_0=C$ | all compositions with $2^A>3^M$ | $6$ integral numerators in range, all realized by periodic prefixes (the trivial cycle $n_0=1$ with $\mathbf a=(2,\dots,2)$, $M=1..6$) |
| Brief's strict bound $C<3^M$ | all compositions with $2^A>3^M$ | **fails**; counterexample $\mathbf a=(2,2,2)$, $C=37>27$, $n_0=1$ |
| Corrected bound $C \le 2^{A+1}((3/2)^M-1)$ | same | all hold |

---

## Phase 2 — Lean 4 formalization

New module: <file path="CollatzAdicBase/CarryBlockRigidity.lean" />, importing <file path="CollatzAdicBase/CarryCouplingObstruction.lean" /> and <file path="CollatzAdicBase/CycleExclusion.lean" />, wired into <file path="CollatzAdicBase.lean" /> and <file path="CollatzAdicBase/Axioms.lean" />.

Formalized declarations:

1. **`syracuseCarryNum`** — the carry numerator by the recursion $C(\varnothing)=0$, $C(a::\mathbf a)=3^{|\mathbf a|}+2^a C(\mathbf a)$; `syracuseCarryNum_eq_syracuseT` identifies it with the `syracuseT` carry sum of `SyracuseLogDrift`, and `syracuseCarryNum_pos` proves positivity on nonempty blocks.
2. **`syracuse_block_affine`** — $n_M \cdot 2^{\mathtt{as.sum}} = 3^{\mathtt{as.length}} n_0 + C(\mathbf a)$, obtained from `SyracuseLogDrift.syracuse_identity` and `syracuseA_length`.
3. **`syracuse_carry_unit_specialization`** — the two-part theorem $C(1^k)=3^k-2^k$ together with $n_k = 2\cdot3^kq-1$ for $n_0=2^{k+1}q-1$, recovered via `unit_ascent_iff_mod` and the block affine law (`syracuse_carry_unit_iterate_end`).
4. **`syracuse_block_residue_unique`** — for odd $n,m$ with `ValSeq n as` and `ValSeq m as`, $n \equiv m \pmod{2^{\mathtt{as.sum}+1}}$. The proof uses $2^A n_M \equiv 2^A \pmod{2^{A+1}}$ (oddness of $n_M$), subtracts the two affine identities, cancels $C$ by `Nat.ModEq.add_right_cancel'`, and cancels $3^M$ by `Nat.ModEq.cancel_left_of_coprime` using `Nat.Coprime.pow`. `block_residue_characterization` states the equivalent fixed-point form $3^M r + C \equiv 2^A$.
5. **`syracuse_cycle_carry_eq`** — from `syracuseOrbit n as.length = n`, $n>0$ and $1\le \mathtt{as.length}$, the pair $(2^A-3^M)n = C(\mathbf a)$ and $2^A > 3^M$.

**Build and axiom audit.** `LAKE_JOBS=1 lake -K jobs=1 build` completes successfully (18284 jobs). `#print axioms` on all eleven new declarations (in the module and again in `Axioms.lean`) reports only subsets of `propext`, `Classical.choice`, `Quot.sound`, with zero `sorryAx` in the entire build log. There is no `sorry`, `admit`, or custom axiom in any module.

---

## Scope limits

* The residue theorem is about a **fixed finite prefix**; it does not by itself rule out divergent trajectories, whose valuation sums grow with $M$.
* The cycle identity bounds $n_0$ only when $2^A>3^M$; when $2^A\le 3^M$ it constrains $n_0$ to be negative in the integer interpretation, which is impossible, so no positive periodic orbit exists in that regime — already covered by `SyracuseLogDrift.cycle_min_upper_bound`.
* The corrected bound is an upper bound on $n_0$ in terms of $A$ and $M$; combined with $A\ge M$ it is weaker than the Diophantine exclusions in `CycleExclusion` for the small-$M$ window, and no new cycle exclusion is claimed here.
