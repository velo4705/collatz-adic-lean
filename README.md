# collatz-adic-lean

Kernel-checked Lean 4 formalizations surrounding the "Trailing Ones and
High-Altitude Backbones" papers.  Twenty verified modules are exported together
from the single root `CollatzAdicBase` and audited with `#print axioms` during
every build.  The library proves 381 theorems/lemmas in total (378 in the twenty
audited modules, 3 in `Basic.lean`), with 462 declarations in the audited modules
(378 theorems/lemmas, 82 `def`s, 2 `abbrev`s; 469 including the 7 declarations in
`Basic.lean`), zero `sorry` and zero project-specific axioms.  Seven additional
private helper theorems and 11 anonymous `example`s are not included in these
counts.  The build emits 377 `#print axioms` reports (187 from per-module passes,
190 from the aggregate `Axioms.lean` pass), all of which reduce to `propext`,
`Classical.choice` and `Quot.sound`.

See [CORRIGENDUM.md](CORRIGENDUM.md) for the step-index correction in Lemma 3
($n_0 = 3$: the value 1 is reached at step 7, not step 6). A revised version of
Paper 2 is intentionally **not** being uploaded to Zenodo until Paper 3 is
finished, so that the verified Lean repository can be cross-linked directly.

Build with `lake build`. Everything is pinned to Lean/Mathlib v4.36.0;
`Basic.lean` reuses Mathlib's `Nat.iterate` definition (identical to the one
originally defined locally), and `RationalDescent.lean` uses Mathlib's
arithmetic and tactics.  No project-specific axioms and no `sorry` appear
anywhere: the full axiom audit is recorded in
[AXIOM_AUDIT.txt](AXIOM_AUDIT.txt).

## Preprints & Releases

| Release | Annotated tag | Preprint (TeX / PDF) | Result |
| --- | --- | --- | --- |
| v2.1.0 | [`v2.1.0`](https://github.com/velo4705/collatz-adic-lean/tree/v2.1.0) (`c55f0eb`) | [TeX](papers/paper12_one_circuit_obstruction.tex) · [PDF](papers/paper12_one_circuit_obstruction.pdf) | exact 1-circuit carry collapse, 2-adic valley factorization and non-enumerative exclusion through $M=100$ |
| v2.2.0 | [`v2.2.0`](https://github.com/velo4705/collatz-adic-lean/tree/v2.2.0) (`8f61e35`) | [TeX](papers/paper13_circuit_decomposition.tex) · [PDF](papers/paper13_circuit_decomposition.pdf) | universal circuit-valley shift law, mirror 2-circuit identities and non-enumerative exclusion through $M=30$ |

The archives `collatz-adic-base-v2.1.0.zip` and `collatz-adic-base-v2.2.0.zip`
are produced with `git archive` from the annotated tags and kept in
`~/collatz-releases/`; they are not tracked in this repository.

## Files

- `CollatzAdicBase/Basic.lean` — `collatz`, `shortcut`, `Nat.iterate`, glide predicates.
- `CollatzAdicBase/FuelLaw.lean` — Proposition 4 (initial 2-adic fuel law).
- `CollatzAdicBase/RationalDescent.lean` — rational 3-adic descent, Lemmas 2.1–2.4,
  Theorem 1, and the small-$k$ kernel-checked computation (Paper 1).
- `CollatzAdicBase/Refueling.lean` — the mid-flight refueling congruence
  (Paper 2, Section 6): $r \le v_2(u+1) \leftrightarrow 2^{s+r} \mid 3^k q + 2^s - 1$.
- `CollatzAdicBase/AlternatingGlide.lean` — Theorem 1 and Lemma 3 (Paper 2).
- `CollatzAdicBase/LatentSaturation.lean` — denominator lifting and cycle
  saturation lemmas (Paper 4).
- `CollatzAdicBase/CycleExclusion.lean` — algebraic and modular cycle
  exclusion, cycle-sum identity and kernel-checked small-cycle checks (Paper 6).
- `CollatzAdicBase/StoppingTimeDensity.lean` — two-block drift identity and
  stopping-time residue-class certificates (Paper 7).
- `CollatzAdicBase/GlideMarkovChain.lean` — accelerated parity-vector branching,
  exact trajectory product bound, Terras injectivity and exponential survivor
  density decay (Paper 8).  30 theorems/lemmas, including the main density bound.
- `CollatzAdicBase/SyracuseLogDrift.lean` — accelerated odd-to-odd Syracuse step,
  exact $M$-step identity, geometric valuation law and cycle-minimum bound from
  continued-fraction gaps (Paper 9).  19 theorems/lemmas.
- `CollatzAdicBase/SyracuseRenewal.lean` — renewal of accelerated valuations at
  half-step times, exact composition count, geometric MGF and exponential
  contraction of non-contracting odd classes (Paper 10).  25 theorems/lemmas.
- `CollatzAdicBase/ExcursionTail.lean` — prefix ratio bound, finite-modulus
  excursion set and the uniform-in-horizon $26\,B^{-1/2}$ power-law tail
  (Paper 11).  28 theorems/lemmas.
- `CollatzAdicBase/LogDensityContraction.lean` — bounded-excursion contraction
  and dyadic logarithmic density decay (Paper 12, Layer 7).  11 theorems/lemmas.
- `CollatzAdicBase/CarryCouplingObstruction.lean` — exact 2-adic carry rigidity
  for unit ascents and the unconditional unit-ascent cutoff (Paper 13, Layer 8).
  8 theorems/lemmas.
- `CollatzAdicBase/CarryBlockRigidity.lean` — $M$-step affine carry law, closed-form
  residue bijection, and cycle-carry identity for general valuation blocks
  (Paper 14, Layer 8 extension).  11 theorems/lemmas.
- `CollatzAdicBase/CarryCycleObstruction.lean` — extremal carry numerators
  $3^M-2^M\le C\le 3^{M-1}+2^{A-M+1}(3^{M-1}-2^{M-1})$, strict swap/unit-shift
  monotonicity, and the Syracuse cycle window (Paper 15, Layer 8 extension).
  15 theorems/lemmas.
- `CollatzAdicBase/DiophantineCycleGap.lean` — Diophantine gap reciprocity, the
  cleared exponent-ratio window, and kernel-verified exclusion of every
  non-trivial accelerated Syracuse cycle with $1\le M\le 12$ (Paper 16, Layer 10).
  21 theorems/lemmas.
- `CollatzAdicBase/ConvergentCycleExclusion.lean` — exact cyclic-shift carry
  identity and averaged carry dominance, exponent pinning and kernel-verified
  exclusion of every non-trivial accelerated Syracuse cycle with $1\le M\le 20$
  (Paper 17, v1.10.0, Layer 10 extension).  28 theorems/lemmas.
- `CollatzAdicBase/OrbitProductBound.lean` — all-$M$ multiplicative orbit-product
  bounds $2^A\le4^M$ (and $2^A3^M\le10^M$ off the trivial cycle), with a
  kernel-verified cycle exclusion through $M=25$ (Paper 18, v2.0.0; restored
  verbatim from tag `v2.0.0`).  18 theorems/lemmas, 2 `def`s.
- `CollatzAdicBase/CircuitCycleObstruction.lean` — exact 1-circuit carry
  collapse, 2-adic factorization, the exponential squeeze, and kernel-verified
  exclusion of $(1^k,b)$ cycles through $M=100$ (Paper 19, v2.1.0).
  13 theorems/lemmas, 4 `def`s.
- `CollatzAdicBase/CircuitDecomposition.lean` — universal circuit-valley shift
  law at every circuit length $k\ge0$, the exact coupled 2-circuit valley system
  and its mirror, the $2^{M_j}\mid(x_j+1)$ bounds, the $1<2^A/3^M<16/9$ squeeze,
  and non-enumerative exclusion of all non-trivial 2-circuit cycles through
  $M=30$ (Paper 20, v2.2.0).  16 theorems/lemmas, 4 `def`s.
- `CollatzAdicBase/Axioms.lean` — `#print axioms` audit over all twenty modules,
  run during `lake build`.

### Exact declaration counts (20 audited modules)

| Module | theorems/lemmas | `def`s | `abbrev`s | declarations |
|---|---:|---:|---:|---:|
| RationalDescent | 32 | 7 | 1 | 40 |
| AlternatingGlide | 33 | 1 | 0 | 34 |
| FuelLaw | 12 | 0 | 0 | 12 |
| LatentSaturation | 12 | 2 | 1 | 15 |
| Refueling | 13 | 1 | 0 | 14 |
| CycleExclusion | 17 | 7 | 0 | 24 |
| StoppingTimeDensity | 17 | 7 | 0 | 24 |
| GlideMarkovChain | 29 | 15 | 0 | 44 |
| SyracuseLogDrift | 19 | 8 | 0 | 27 |
| SyracuseRenewal | 25 | 2 | 0 | 27 |
| ExcursionTail | 28 | 4 | 0 | 32 |
| LogDensityContraction | 11 | 2 | 0 | 13 |
| CarryCouplingObstruction | 8 | 0 | 0 | 8 |
| CarryBlockRigidity | 11 | 1 | 0 | 12 |
| CarryCycleObstruction | 15 | 0 | 0 | 15 |
| DiophantineCycleGap | 21 | 10 | 0 | 31 |
| ConvergentCycleExclusion | 28 | 5 | 0 | 33 |
| OrbitProductBound | 18 | 2 | 0 | 20 |
| CircuitCycleObstruction | 13 | 4 | 0 | 17 |
| CircuitDecomposition | 16 | 4 | 0 | 20 |
| **Total (20 modules)** | **378** | **82** | **2** | **462** |
| `Basic.lean` (not audited) | 3 | 4 | 0 | 7 |
| **Library total** | **381** | **86** | **2** | **469** |

Counts are of named top-level declarations; 7 private helper theorems and
11 anonymous `example`s are excluded.  The full axiom record is in
[AXIOM_AUDIT.txt](AXIOM_AUDIT.txt).

## Results

### Fuel law (Paper 2, Proposition 4)

For `k ≥ 1, q ≥ 1` and `n = 2^k q - 1`:

- `iterate shortcut j n = 3^j 2^(k-j) q - 1` for all `j ≤ k`;
- each `j < k` value is odd and strictly smaller than the next one;
- `iterate collatz t n > n` for `1 ≤ t ≤ 2k`, and
  `iterate collatz (2k) n = 3^k q - 1`; hence
  `GlideAtLeast (2^k q - 1) (2k)` (`G(n) ≥ 2k+1`).

### Rational descent (Paper 1)

For a reduced rational state `(a, d)` with `d` odd and `Coprime a d`:

- `gcd (3a + d) d ∣ 3`: only the prime 3 can change in the denominator;
- all primes `p ≠ 3` have stable $p$-adic valuation (Lemma 2.1);
- each odd step at a denominator divisible by 3 removes exactly one factor of 3
  (Lemma 2.2), and cycles are 3-free (Lemma 2.4);
- `theorem_1_pure_three_power_descent`: for `0 < a` coprime to `3^k`, the orbit
  from `(a, 3^k)` reaches `(m, 1)` using at most `k` odd steps;
- `verification_all_reduced_small_k`: all reduced numerators for `1 ≤ k ≤ 6`
  reach `(1, 1)` within 100 reduced steps (kernel-checked `decide`).

### Refueling (Paper 2, Section 6)

Writing the exhausted block as `3^k q - 1 = 2^s u` with `u` odd:

- `refuel_landing`: after `2k + s` Collatz steps the orbit reaches `u`;
- `refuel_exhausts_fuel`: `v₂(3^k q - 1) = s`;
- `refuel_congruence`: `r ≤ v₂(u+1) ↔ 2^(s+r) ∣ 3^k q + 2^s - 1`;
- `refuel_mod_invariant`: the criterion depends only on `q mod 2^(s+r)`;
- concrete witnesses include `n = 6,631,675` and the `τ = 18` backbone.

### Alternating glide (Paper 2)

For `n_alt k = (2^(2k+3)+1)/3`, `k ≥ 1`:

- `3 ∣ 2^(2k+3)+1` for every `k`;
- `iterate collatz 2 (n_alt k) = 2^(2k+2)+1`;
- `iterate collatz 5 (n_alt k) = 3·2^(2k)+1`;
- `iterate collatz 8 (n_alt k) = 9·2^(2k-2)+1`;
- `iterate collatz t (n_alt k) > n_alt k` for `1 ≤ t ≤ 7`, and
  `iterate collatz 8 (n_alt k) < n_alt k`, formalized as
  `GlideEq (n_alt k) 8` (`G(n_alt k) = 8`).

### Latent saturation (Paper 4)

- `gcd_lift`: at level `k ≥ 1`, `gcd (3a + 3^k d') (3^k d') = 3`;
- `ratStep_lift`: the odd step strips exactly one factor of 3;
- `lift_congruence` and `cycle_dvd_pow_sub`: $2^E A \equiv a \pmod{d'}$ and
  $d \mid 2^E - 3^M$;
- `three_free_preserved` and `ratStep_valid`: validity and 3-freeness are
  preserved, so every cycle lives at a 3-free home denominator.

### Glide Markov chain (Paper 8, v1.2.0)

For the accelerated half-step $S(n)=n/2$ (even) or $(3n+1)/2$ (odd), with
$w_K(n)$ counting odd steps:

- `glide_identity`: $2^K S^K(n)=3^{w_K(n)}n+c_K(n)$ with $0\le c_K<3^K$;
  `glide_drop`: $3^{w_K(n)}<2^K$ and $n\ge3^K$ imply $S^K(n)<n$.
- `parityMap_injective_mod` and `glideVal_child`: the $K$-bit parity vector
  determines $r\bmod 2^K$, and the two children $r,r+2^K$ satisfy
  $S^K(r+2^K)=S^K(r)+3^{w_K(r)}$ (one odd step, one halving).
- `heavyCount_tilt`: $\#\{b\in\{0,1\}^K: \mathrm{wt}(b)\ge m\}\cdot 2^m\le3^K$;
  `survF_card_le_heavy` transfers this to residue classes by injectivity.
- `true_survivor_decay`: at $K=8t$, the number of odd survivors satisfies
  $\#\text{survivors}\cdot2\cdot32^t\le6561^t$, i.e.
  $\delta(8t)\le(6561/8192)^t=e^{-0.02775\ldots K}$ — a kernel-checked Terras
  density theorem in constructive form.  The exact $K=1,\dots,16$ comparison
  against Chernoff/Hoeffding bounds is in `analysis/glide_markov_chain.py` and
  `artifacts/glide_markov_chain.json`.

### Syracuse log drift (Paper 9, v1.2.0)

For odd $n$, $T_{\mathrm{Syr}}(n)=(3n+1)/2^{v_2(3n+1)}$:

- `syracuseStep` and `syracuse_identity`: the exact $M$-step law
  $n_M 2^{A_M}=3^M n_0+\sum_{j<M}3^{M-1-j}2^{A_j}$, $A_j=\sum_{i<j}a_i$.
- `exactValF_card`: exactly $2^{K-a-1}$ odd residues mod $2^K$ have
  $v_2(3n+1)=a$ for $1\le a<K$, giving the geometric law $\mathbb P(a=j)=2^{-j}$
  and $\mathbb E[a]=2$, hence $\mathbb E[\log(n_M/n_0)]=M\log(3/4)+O(1/n_0)$.
- `cycle_min_upper_bound`: $n_{\min}(2^E-3^M)\le\widetilde T_{\max}(M,E)
  =2^{E-M}(3^M-2^M)$, linking the Diophantine gap to the cycle size.
- Convergents of $\log_2 3$ with $q\le10^6$ give
  $2^E-3^M>3^M\ln 2/10\,781\,874$; with the verified search bound $2^{40}$ the
  least fraction in $(\log_2 3,\log_2(3+2^{-40}))$ is $17\,087\,915/10\,781\,274$
  ($L=E+M\ge27\,869\,189$).  Script: `analysis/syracuse_log_drift.py`;
  data: `artifacts/syracuse_log_drift.json`.  Full write-up:
  [PAPER9_RESEARCH_SUMMARY.md](PAPER9_RESEARCH_SUMMARY.md).

### Syracuse renewal (Paper 10, v1.4.0)

- `glide_at_acc_times`: at the accelerated times $A_j$ the half-step orbit and
  parity weight agree with the accelerated orbit and step count.
- `compCount_eq_choose`: $M$-tuples of positive naturals summing to $E$ are
  counted by $\binom{E-1}{M-1}$.
- `mgfPartial_closed` / `mgf_lambda_closed`: exact rational MGF
  $\mathbb E[x^a]=x/(2-x)=1/(2^{\lambda+1}-1)$ with finite remainder.
- `syracuseFail_rational_decay`: at $M=5t$ the failing odd classes have density
  at most $(24/25)^{5t}$.  Script: `analysis/syracuse_renewal.py`; data:
  `artifacts/syracuse_renewal.json`; write-up:
  [PAPER10_RESEARCH_SUMMARY.md](PAPER10_RESEARCH_SUMMARY.md).

### Uniform excursion tail (Paper 11, v1.5.0)

- `syracuseOrbit_ratio_le`: $n_j/n_0\le 3^j/2^{A_j}+(3^j-2^j)/(n_0\,2^j)$.
- `excursionFailF`: odd residues mod $2^K$ whose prefix multiplier reaches $B$.
- `excursionFailF_tail_uniform`: with the rational $\lambda=1/2$ tilt
  $x=5/7$, $\beta=26/15$ and contraction $\rho=26/27$,
  $\#\mathcal E\cdot\sqrt B\le 26\cdot2^{K-1}$ uniformly in horizon $M$ and
  modulus $K$, i.e. $\mathbb P(\max_j 3^j/2^{A_j}\ge B)\le 26\,B^{-1/2}$.
  Script: `analysis/excursion_tail.py`; data: `artifacts/excursion_tail.json`;
  write-up: [PAPER11_RESEARCH_SUMMARY.md](PAPER11_RESEARCH_SUMMARY.md).

### Dyadic log-density contraction (Paper 12, v1.6.0)

- `goodTrajectoryF`: odd classes mod $2^K$ avoiding both terminal
  non-contraction and intermediate upward excursion, of density at least
  $1-(24/25)^{5t}-26/\sqrt B$.
- `bounded_and_contracts_of_vals` / `goodTrajectory_contracts_to_alpha`:
  bounded peak $n_j/n_0\le B+1$ and terminal contraction $n_M<n_0$ with
  explicit factor $1-2^{-(K-1)}$.  The module was restored verbatim from tag
  `v1.6.0` for this release.

### 2-adic carry rigidity (Paper 13, v1.7.0)

- `syracuse_unit_step_iterate`: for $n_0=2^{k+1}q-1$,
  $n_j=3^j2^{k+1-j}q-1$ for $j\le k$, hence $n_k=2\cdot3^kq-1$.
- `unit_ascent_iff_mod`: $a_i=1$ for all $i<k$ iff $2^{k+1}\mid n_0+1$,
  i.e. $n_0\equiv-1\pmod{2^{k+1}}$.  The formulation $n\equiv2^k-1\pmod{2^{k+1}}$
  in the brief is off by one factor of two.
- `no_infinite_unit_ascent`: for odd positive $n_0$ some $k\le\log_2(n_0+1)$
  has $a_k\ge2$; no infinite pure-ascent trajectory exists unconditionally.
  Script: `analysis/carry_coupling_obstruction.py`; data:
  `artifacts/carry_coupling_obstruction.json`;
  write-up: [PAPER13_RESEARCH_SUMMARY.md](PAPER13_RESEARCH_SUMMARY.md).

### General valuation-block carry rigidity (Paper 14, v1.8.0)

For a composition $\mathbf a=(a_0,\dots,a_{M-1})$ of positive valuations with
$A_j=\sum_{i<j}a_i$ and $A=A_M$:

- `syracuse_block_affine`: $2^A n_M=3^M n_0+C(\mathbf a)$, where
  $C(\mathbf a)=\sum_{j<M}3^{M-1-j}2^{A_j}$ (`syracuseCarryNum`);
- `syracuse_block_residue_unique`: the valuation prefix determines exactly one
  odd residue mod $2^{A+1}$, namely $r(\mathbf a)\equiv3^{-M}(2^A-C(\mathbf a))$.
  For $\mathbf a=(1,\dots,1)$ this gives $C=3^k-2^k$, $r\equiv-1$, and
  `syracuse_carry_unit_specialization` recovers $n_k=2\cdot3^kq-1$;
- `syracuse_cycle_carry_eq`: a periodic orbit satisfies
  $(2^A-3^M)n_0=C(\mathbf a)$ and $2^A>3^M$.
  The brief's bound $C/(2^A-3^M)<3^M/(2^A-3^M)$ is false (e.g.
  $\mathbf a=(2,2,2)$); the verified substitute is
  $C\le 2^{A+1}((3/2)^M-1)$.
  Script: `analysis/carry_block_rigidity.py`; data:
  `artifacts/carry_block_rigidity.json`;
  write-up: [PAPER14_RESEARCH_SUMMARY.md](PAPER14_RESEARCH_SUMMARY.md).

### Extremal carry numerators and cycle obstructions (Paper 15, v1.8.0)

For a composition $\mathbf a$ of $A$ into $M$ positive parts with
$C(\mathbf a)=\sum_{j<M}3^{M-1-j}2^{A_j}$:

- `syracuseCarryNum_min_bound` / `syracuseCarryNum_max_bound`:
  $3^M-2^M\le C(\mathbf a)\le 3^{M-1}+2^{A-M+1}(3^{M-1}-2^{M-1})$, attained
  at the back-loaded $(1,\dots,1,A-M+1)$ and front-loaded
  $(A-M+1,1,\dots,1)$ profiles; `carryNum_backloaded_closed` and
  `carryNum_frontloaded_closed` certify the closed forms.
- `syracuseCarryNum_swap_strict_mono` and
  `syracuseCarryNum_shift_unit_strict_mono`: moving valuation mass earlier
  strictly increases $C$; `syracuse_cycle_window` gives
  $3^M-2^M\le(2^A-3^M)n_0\le C_{\max}(M,A)$ and hence
  $2^A-3^M\le C_{\max}(M,A)$ for any cycle.
  Script: `analysis/carry_cycle_obstruction.py`; data:
  `artifacts/carry_cycle_obstruction.json`;
  write-up: [PAPER15_RESEARCH_SUMMARY.md](PAPER15_RESEARCH_SUMMARY.md).

### Diophantine cycle gaps and small-$M$ exclusion (Paper 16, v1.9.0, Layer 10)

- `cycle_gap_upper_of_min`: on a cycle $0<N=2^A-3^M$ and
  $N\,n_0\le C_{\max}(M,A)$; `gap_le_cmax_div_nmin` gives $N\le C_{\max}/n_0$
  and `cycle_gap_dvd_carry` records the divisibility filter $N\mid C(\mathbf a)$.
- `cycle_exponent_ratio_window`: $3^M<2^A$ and the cleared inequality
  $2^A n\le 3^{M-1}(3n+1)+2^{A-M+1}(3^{M-1}-2^{M-1})$.
- `cycle_gap_power_bound`: any cycle with minimum $\ge3$ satisfies
  $2^A3^M\le10^M$, which forces $A\le20$ when $1\le M\le 12$.
- `no_nontrivial_cycle_small_M`: kernel-verified (`by decide`, not
  `native_decide`) exclusion of all non-trivial cycles with $1\le M\le 12$.
  The Python sweep over $1\le M\le 25$, $M\le A\le 40$ tested 202,185 odd
  candidates and found no non-trivial cycle; exact minimum gaps at
  $M\in\{1,2,5,12,17\}$ are $1,7,13,517135,5077565$.
  Script: `analysis/diophantine_cycle_gap.py`; data:
  `artifacts/diophantine_cycle_gap.json`;
  write-up: [PAPER16_RESEARCH_SUMMARY.md](PAPER16_RESEARCH_SUMMARY.md).

### Cyclic-shift carry identity and $M\le20$ exclusion (Paper 17, v1.10.0, Layer 10 extension)

- `cycle_sum_shifts_carry` — for a closed orbit,
  $(2^A-3^M)\sum_{r<M}n_r=\sum_{r<M}C(\sigma^r\mathbf a)$; this follows from
  `valSeq_rotate` (a closed orbit's `ValSeq` survives every cyclic rotation)
  and the carry-cycle equation at each rotated orbit point.
  `cycle_min_le_average_carry` gives $M(2^A-3^M)n_{\min}\le\sum_{r<M}C(\sigma^r\mathbf a)$.
- The brief's window rearrangement has coefficient $2-(3/2)^{M-1}$, which is
  non-positive for $M\ge3$; it therefore cannot give $A\le2M-1$.  This is
  proved (`two_pow_le_three_pow_pred`, `window_coefficient_nonpos`) and recorded
  in the Python artifact rather than papered over.
- `cycle_A_upper_bound_M20` and `cycle_A_uniquely_determined`: for
  $1\le M\le20$, $3^M<2^A<2\cdot3^M$, pinning $A=\lfloor M\log_2 3\rfloor+1$.
  For arbitrary $M$ only the conditional uniqueness form
  (`cycle_A_unique_of_window`) is claimed.
- `no_nontrivial_cycle_up_to_M20`: kernel-verified (`by decide`) exclusion of
  all non-trivial cycles with $1\le M\le20$, using the product bound
  $2^A3^M\le10^M$, the minimum bound $n_{\min}\le200$ and the pruning probe
  `minCycleProbe`.  The Python sweep over $1\le M\le25$, $M\le A\le40$ tested
  201,798 odd candidates and found no non-trivial cycle.
  Script: `analysis/convergent_cycle_exclusion.py`; data:
  `artifacts/convergent_cycle_exclusion.json`;
  write-up: [PAPER17_RESEARCH_SUMMARY.md](PAPER17_RESEARCH_SUMMARY.md).

### 1-Circuit cycle obstruction (Paper 19, v2.1.0)

**Scope boundary:** this result excludes *only* periodic Syracuse orbits whose
valuation composition is a single-peak 1-circuit $\mathbf a=(1^k,b)$ with
$k\ge1$, $b\ge2$, length $M=k+1$ in the range $2\le M\le100$.  Compositions with
two or more descents, and lengths $M>100$, are outside its scope.

- `syracuseCarryNum_one_circuit`: $C(1^k,b)=3^{k+1}-2^{k+1}=3^M-2^M$ for every
  $k,b$ — every 1-circuit attains the extremal minimum carry $C_{\min}(M,A)$
  identically, independent of the descent valuation $b$.
- `one_circuit_cycle_factorization`: a closed 1-circuit orbit satisfies
  $(2^A-3^M)(n_0+1)=2^M(2^{b-1}-1)$.  `one_circuit_coefficient_odd` makes
  $2^A-3^M$ odd, so `one_circuit_two_pow_dvd` gives $2^M\mid(n_0+1)$ via
  `Nat.Coprime.dvd_of_dvd_mul_left`; writing $n_0=2^Mu-1$ with $u\ge1$ yields
  $(2^A-3^M)u=2^{b-1}-1<2^{A-M}$.
- `one_circuit_exponential_squeeze`: for **every** $M\ge2$, a hypothetical
  1-circuit cycle forces $3^M<2^A$ and $(2^M-1)2^A<2^M3^M$, i.e.
  $1<2^A/3^M<2^M/(2^M-1)$ — a window of relative width about $2^{-M}$.
- `no_one_circuit_cycle_up_to_M100`: zero-trust kernel `by decide` exclusion
  for all $2\le M\le100$, using only the exponent squeeze (`A<3M` bounds the
  search); no starting value $n_0$ is enumerated.  The Python scan confirms
  no integer $A$ satisfies the window for any of the 99 lengths, with the
  closest near-misses ($M=3,5,2$) still missing by ≥27%.
  Script: `analysis/circuit_cycle_obstruction.py`; data:
  `artifacts/circuit_cycle_obstruction.json`;
  write-up: [PAPER19_RESEARCH_SUMMARY.md](PAPER19_RESEARCH_SUMMARY.md).

### Multi-circuit valley decomposition and 2-circuit exclusion (Paper 20, v2.2.0)

A closed valuation vector with at least one descent $a_i\ge2$ splits into
maximal circuits $C_j=(1^{k_j},b_j)$, $k_j\ge0$, $b_j\ge2$, with
$M=\sum_j(k_j+1)$ and $A=\sum_j(k_j+b_j)$.  For $\mathbf
a=(1^{k_1},b_1,1^{k_2},b_2)$ let $n_0$ enter circuit 1 and
$x_1=T^{M_1}(n_0)$ enter circuit 2.

- `syracuseCarryNum_circuit_all_k`: $C(1^k,b)=3^{k+1}-2^{k+1}$ for **every**
  $k\ge0$, including the zero-ascent circuit $k=0$.
- `circuit_valley_shift_eq`: the universal exact transition
  $2^{k+b}(x'+1)=3^{k+1}(x+1)+2^{k+1}(2^{b-1}-1)$.
- `two_circuit_cycle_eq` and `two_circuit_cycle_eq_start` are the **mirror
  valley identities** obtained by eliminating $n_0$ or $x_1$ respectively:
  $(2^A-3^M)(x_1+1)=2^{A_2+M_1}(2^{b_1-1}-1)+3^{M_1}2^{M_2}(2^{b_2-1}-1)$
  and $(2^A-3^M)(n_0+1)=2^{M_1}3^{M_2}(2^{b_1-1}-1)+2^{A_1+M_2}(2^{b_2-1}-1)$.
  The stated first form is the one in the valley $x_1$ entering circuit 2.
- `two_circuit_two_pow_bound`: $2^{M_1}\mid(n_0+1)$ and
  $2^{M_2}\mid(x_1+1)$.  Dividing the coupled equations by these
  circuit-minimum powers of two gives the **ratio squeeze**
  $1<2^A/3^M<16/9$ when both valleys are at least $3$ (the coarse form
  $2^A<4\cdot3^M$ is `two_circuit_exp_coarse_bound`), forcing
  $A=\lceil M\log_2 3\rceil$.
- `no_two_circuit_cycle_up_to_M30`: zero-trust `by decide` **non-enumerative**
  exclusion of all non-trivial 2-circuit cycles for $2\le M\le30$.  The
  certificate searches only the circuit shape $(A,M_1,b_1)$, never a starting
  value $n_0$.  The **valley hypothesis $3\le x_1$** is explicit and necessary:
  $n_0=x_1=1$ with $M_1=M_2=1$, $b_1=b_2=2$ is the trivial cycle at $M=2$.
  The Python sweep extends the exact divisibility filter to $2\le M\le40$ and
  likewise finds only that trivial solution.
  Script: `analysis/circuit_decomposition.py`; data:
  `artifacts/circuit_decomposition.json`;
  write-up: [PAPER20_RESEARCH_SUMMARY.md](PAPER20_RESEARCH_SUMMARY.md).

## Corrigendum

The requested Lemma 3 statement "`iterate collatz 6 3 = 1`" is an off-by-one
error under the stated definition of `collatz`: the kernel-checked orbit is

`3 → 10 → 5 → 16 → 8 → 4 → 2 → 1 → 4`,

so `iterate collatz 6 3 = 2`, `iterate collatz 7 3 = 1`, and
`iterate collatz 8 3 = 4`. The formalized Lemma 3 uses the correct step 7
(and also records `iterate collatz 6 3 = 2 < 3`).
