import CollatzAdicBase.DiophantineCycleGap

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# Convergent cycle exclusion: cyclic-shift carry dominance

This module extends the verified `CollatzAdicBase` v1.9.0 library.

**Phase 1 (analysis).**  The extremal window
`(2^A - 3^M) n_0 <= 3^(M-1) + 2^(A-M+1)(3^(M-1)-2^(M-1))`
rearranges to `2^A (2 - (3/2)^(M-1)) <= 4 * 3^(M-1)`.  The coefficient is
positive only for `M = 1, 2` (it is `2^(-(M-1)) (2^M - 3^(M-1))`), and is
non-positive for every `M >= 3`.  Consequently this window alone gives **no**
upper bound on `A` for `M >= 3`, and the claimed unconditional `A <= 2M-1`
cannot be derived from it.  The exact-integer verification is in
`analysis/convergent_cycle_exclusion.py` and its artifact.

The mathematically valid replacement used here is the *cyclic-minimum
averaging* identity proved below: summing the carry equation over all `M`
cyclic shifts yields
`(2^A - 3^M) * sum_r n_r = sum_r C(sigma^r a)`, hence
`(2^A - 3^M) * n_min <= (1/M) * sum_r C(sigma^r a)`.
For the finite range `M <= 20` this pins the exponent by a kernel-verified
sweep: no cycle has `2^A >= 2 * 3^M`, so `3^M < 2^A < 2 * 3^M`.  For general
`M` an unconditional pinning is **not** claimed here (it is not a consequence
of the window bound); the conditional form is proved as
`cycle_A_unique_of_window`.

**Phase 2 (Lean).**  Main results:

* `cycle_sum_shifts_carry` -- exact summed cyclic-shift carry identity;
* `cycle_min_le_average_carry` -- the averaged carry dominance inequality;
* `cycle_A_upper_bound_M20` -- `2^A < 2 * 3^M` for `1 <= M <= 20`, by a
  finite `decide` sweep (kernel reduction, not `decide`);
* `cycle_A_uniquely_determined` -- `3^M < 2^A < 2 * 3^M` for `1 <= M <= 20`;
* `no_nontrivial_cycle_up_to_M20` -- kernel-verified exclusion for
  `1 <= M <= 20`, using the product bound `2^A 3^M <= 10^M` to bound `A <= 34`.

All theorems use only core Lean axioms: no `sorry`, no custom axioms.
-/

namespace CollatzAdicBase

namespace ConvergentCycleExclusion

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw
open CarryCouplingObstruction
open CycleExclusion
open CarryBlockRigidity
open CarryCycleObstruction
open DiophantineCycleGap

-- =========================================================================
-- Section 1 -- positivity and orbit periodicity
-- =========================================================================

/-- The accelerated step maps a positive integer to a positive integer. -/
lemma syracuseStep_pos (n : Nat) (hn : 0 < n) : 0 < syracuseStep n := by
  have h := syracuseStep_mul_pow_v2 n
  by_contra hzero
  have hs : syracuseStep n = 0 := by omega
  rw [hs] at h
  simp at h

/-- Every point of an orbit from a positive integer is positive. -/
lemma syracuseOrbit_pos (n r : Nat) (hn : 0 < n) : 0 < syracuseOrbit n r := by
  induction r with
  | zero => simpa [syracuseOrbit] using hn
  | succ r ih =>
      rw [syracuseOrbit]
      exact syracuseStep_pos (syracuseOrbit n r) ih

/-- A closed orbit returns to each of its own points after one full period. -/
lemma orbit_periodic_at (n r M : Nat) (hcyc : syracuseOrbit n M = n) :
    syracuseOrbit (syracuseOrbit n r) M = syracuseOrbit n r := by
  calc
    syracuseOrbit (syracuseOrbit n r) M
        = syracuseOrbit n (r + M) := (DiophantineCycleGap.orbit_add n r M).symm
    _ = syracuseOrbit n (M + r) := by rw [Nat.add_comm]
    _ = syracuseOrbit (syracuseOrbit n M) r := DiophantineCycleGap.orbit_add n M r
    _ = syracuseOrbit n r := by rw [hcyc]

-- =========================================================================
-- Section 2 -- ValSeq is invariant under cyclic rotation of a closed orbit
-- =========================================================================

/-- Extend a valuation sequence by the valuation at its own endpoint. -/
lemma valSeq_append (n a : Nat) (as : List Nat) (hval : ValSeq n as)
    (ha : v2 (3 * syracuseOrbit n as.length + 1) = a) :
    ValSeq n (as ++ [a]) := by
  induction as generalizing n with
  | nil =>
      simpa [ValSeq, syracuseOrbit] using ha
  | cons b bs ih =>
      have hpair : v2 (3 * n + 1) = b ∧ ValSeq (syracuseStep n) bs := by
        simpa [ValSeq] using hval
      have ha' : v2 (3 * syracuseOrbit (syracuseStep n) bs.length + 1) = a := by
        simpa [syracuseOrbit_succ] using ha
      simpa [ValSeq] using And.intro hpair.1 (ih (syracuseStep n) hpair.2 ha')

/-- Rotation by one step of a closed orbit preserves `ValSeq`. -/
lemma valSeq_rotate_one (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) :
    ValSeq (syracuseStep n) (as.rotate 1) := by
  cases as with
  | nil => simp [ValSeq]
  | cons a bs =>
      have hpair : v2 (3 * n + 1) = a ∧ ValSeq (syracuseStep n) bs := by
        simpa [ValSeq] using hval
      have hcyc' : syracuseOrbit (syracuseStep n) bs.length = n := by
        simpa [syracuseOrbit_succ] using hcyc
      have hrot : (a :: bs).rotate 1 = bs ++ [a] := by
        rw [List.rotate_eq_rotate']
        simp [List.rotate'_cons_succ]
      rw [hrot]
      apply valSeq_append (syracuseStep n) a bs hpair.2
      simpa [hcyc'] using hpair.1

/-- Rotation by `r` steps of a closed orbit preserves `ValSeq`. -/
lemma valSeq_rotate (n r : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) :
    ValSeq (syracuseOrbit n r) (as.rotate r) := by
  induction r with
  | zero => simpa [syracuseOrbit] using hval
  | succ r ih =>
      rw [← List.rotate_rotate]
      change ValSeq (syracuseStep (syracuseOrbit n r)) ((as.rotate r).rotate 1)
      apply valSeq_rotate_one (syracuseOrbit n r) (as.rotate r) ih
      simpa [List.length_rotate] using orbit_periodic_at n r as.length hcyc

-- =========================================================================
-- Section 3 -- the exact cyclic-shift carry identity
-- =========================================================================

/-- The carry equation at the `r`-th cyclic shift:
    `(2^A - 3^M) * n_r = C(sigma^r a)`. -/
lemma cycle_carry_shift (n r : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) :
    (2 ^ as.sum - 3 ^ as.length) * syracuseOrbit n r =
      syracuseCarryNum (as.rotate r) := by
  have hlen : (as.rotate r).length = as.length := List.length_rotate as r
  have hsum : (as.rotate r).sum = as.sum := (List.rotate_perm as r).sum_eq
  have h := syracuse_cycle_carry_eq (syracuseOrbit n r) (as.rotate r)
      (valSeq_rotate n r as hval hcyc)
      (by simpa [hlen] using orbit_periodic_at n r as.length hcyc)
      (syracuseOrbit_pos n r hnpos)
      (by simpa [hlen] using hM)
  simpa [hlen, hsum] using h.1

/-- **Theorem 1 (`cycle_sum_shifts_carry`).**  Summing the carry equation
    around the whole cyclic orbit:
    `(2^A - 3^M) * sum_{r<M} n_r = sum_{r<M} C(sigma^r a)`. -/
theorem cycle_sum_shifts_carry (n M : Nat) (as : List Nat)
    (hval : ValSeq n as) (hcyc : syracuseOrbit n M = n) (hnpos : 0 < n)
    (hM : 1 ≤ M) (hlen : as.length = M) :
    (2 ^ as.sum - 3 ^ as.length) * (∑ r ∈ Finset.range M, syracuseOrbit n r) =
      ∑ r ∈ Finset.range M, syracuseCarryNum (as.rotate r) := by
  have hcyc' : syracuseOrbit n as.length = n := by simpa [hlen] using hcyc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  exact cycle_carry_shift n r as hval hcyc' hnpos (by simpa [hlen] using hM)

/-- **Theorem 2 (`cycle_min_le_average_carry`).**  Averaging the same
    identity and using `n_min <= n_r`:
    `M * (2^A - 3^M) * n_min <= sum_{r<M} C(sigma^r a)`. -/
theorem cycle_min_le_average_carry (n M : Nat) (as : List Nat)
    (hnmin : Nat) (hval : ValSeq n as) (hcyc : syracuseOrbit n M = n)
    (hnpos : 0 < n) (hM : 1 ≤ M) (hlen : as.length = M)
    (hmin : ∀ t, t < M → hnmin ≤ syracuseOrbit n t) :
    M * (2 ^ as.sum - 3 ^ as.length) * hnmin ≤
      ∑ r ∈ Finset.range M, syracuseCarryNum (as.rotate r) := by
  have hcyc' : syracuseOrbit n as.length = n := by simpa [hlen] using hcyc
  have hsumge : M * hnmin ≤ ∑ r ∈ Finset.range M, syracuseOrbit n r := by
    calc
      M * hnmin = ∑ r ∈ Finset.range M, hnmin := by simp
      _ ≤ ∑ r ∈ Finset.range M, syracuseOrbit n r := by
        apply Finset.sum_le_sum
        intro r hr
        exact hmin r (Finset.mem_range.mp hr)
  have heq := cycle_sum_shifts_carry n M as hval hcyc hnpos hM hlen
  have hNpos : 0 < 2 ^ as.sum - 3 ^ as.length := by
    exact Nat.sub_pos_of_lt
      (syracuse_cycle_carry_eq n as hval hcyc' hnpos (by simpa [hlen] using hM)).2
  rw [← heq]
  calc
    M * (2 ^ as.sum - 3 ^ as.length) * hnmin
        = (2 ^ as.sum - 3 ^ as.length) * (M * hnmin) := by ring
    _ ≤ (2 ^ as.sum - 3 ^ as.length) * (∑ r ∈ Finset.range M, syracuseOrbit n r) :=
      Nat.mul_le_mul_left _ hsumge

-- =========================================================================
-- Section 4 -- the analytic window does not bound A for M >= 3
-- =========================================================================

/-- `2^M <= 3^(M-1)` for every `M >= 3`.  This is the exact threshold of the
    rearranged window coefficient `2 - (3/2)^(M-1) = (2^M - 3^(M-1))/2^(M-1)`:
    it is positive for `M = 1, 2` and non-positive from `M = 3` on, so the
    window gives no upper bound on `A` for `M >= 3`. -/
lemma two_pow_le_three_pow_pred (M : Nat) (hM : 3 ≤ M) :
    2 ^ M ≤ 3 ^ (M - 1) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction K with
  | zero => norm_num
  | succ K ih =>
      have h2 : 2 ^ (3 + (K + 1)) = 2 * 2 ^ (3 + K) := by
        rw [show 3 + (K + 1) = (3 + K) + 1 by omega, pow_succ]
        ring
      have h3 : 3 ^ (3 + (K + 1) - 1) = 3 * 3 ^ (3 + K - 1) := by
        rw [show 3 + (K + 1) - 1 = (3 + K - 1) + 1 by omega, pow_succ]
        ring
      have ih' : 2 ^ (3 + K) ≤ 3 ^ (3 + K - 1) := ih (by omega)
      have hmul2 : 2 * 2 ^ (3 + K) ≤ 2 * 3 ^ (3 + K - 1) :=
        Nat.mul_le_mul_left 2 ih'
      have hmul3 : 2 * 3 ^ (3 + K - 1) ≤ 3 * 3 ^ (3 + K - 1) :=
        Nat.mul_le_mul_right (3 ^ (3 + K - 1)) (by norm_num)
      rw [h2, h3]
      exact le_trans hmul2 hmul3

/-- The rearranged window coefficient is non-positive for `M >= 3`. -/
lemma window_coefficient_nonpos (M : Nat) (hM : 3 ≤ M) :
    2 ^ M - 3 ^ (M - 1) = 0 ∨ 2 ^ M < 3 ^ (M - 1) := by
  have hle := two_pow_le_three_pow_pred M hM
  omega

-- =========================================================================
-- Section 5 -- cycle minima, product bound, and the exponent window
-- =========================================================================

/-- A nontrivial cycle starts at an odd integer. -/
lemma cycle_start_odd (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hpos : ∀ x ∈ as, 1 ≤ x) (hM : 1 ≤ as.length) : n % 2 = 1 := by
  cases as with
  | nil => simp at hM
  | cons a as' =>
      simp only [ValSeq] at hval
      have ha1 : 1 ≤ a := hpos a (by simp)
      have hv : v2 (3 * n + 1) = a := hval.1
      have hdvd : 2 ^ a ∣ 3 * n + 1 :=
        ((v2_eq_iff (by omega)).mp (by simpa [hv])).1
      have h2pow : 2 ∣ 2 ^ a := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        simp [pow_succ]
      have h2dvd : 2 ∣ 3 * n + 1 := dvd_trans h2pow hdvd
      have hmod : (3 * n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
      omega

/-- Every point of a nontrivial cycle is at least `3`. -/
lemma cycle_orbit_ge_three (n M : Nat) (hn2 : 2 ≤ n) (hodd : n % 2 = 1)
    (hcyc : syracuseOrbit n M = n) (hM : 1 ≤ M) :
    ∀ t, t < M → 3 ≤ syracuseOrbit n t := by
  intro t ht
  have hod := syracuseOrbit_odd n hodd t
  have hne1 : syracuseOrbit n t ≠ 1 := by
    intro h1
    have hdecomp : M = t + (M - t) := (Nat.add_sub_of_le (Nat.le_of_lt ht)).symm
    have htail : syracuseOrbit n M = syracuseOrbit (syracuseOrbit n t) (M - t) := by
      calc
        syracuseOrbit n M = syracuseOrbit n (t + (M - t)) :=
          congrArg (syracuseOrbit n) hdecomp
        _ = syracuseOrbit (syracuseOrbit n t) (M - t) :=
          DiophantineCycleGap.orbit_add n t (M - t)
    have htail1 : syracuseOrbit n M = 1 := by rw [htail, h1, orbit_one]
    rw [hcyc] at htail1
    omega
  omega

/-- The cycle minimum and the product bound `2^A 3^M <= 10^M`. -/
lemma cycle_nontrivial_product_bound (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn2 : 2 ≤ n) (hval : ValSeq n as)
    (hlen : as.length = M) (hsum : as.sum = A)
    (hpos : ∀ x ∈ as, 1 ≤ x) (hM : 1 ≤ M)
    (hcyc : syracuseOrbit n M = n) :
    ∃ nmin, 3 ≤ nmin ∧ nmin % 2 = 1 ∧
      (∀ t, t ≤ M → nmin ≤ syracuseOrbit n t) ∧
      (∃ t, t < M ∧ syracuseOrbit n t = nmin) ∧
      2 ^ A * 3 ^ M ≤ 10 ^ M := by
  have hodd := cycle_start_odd n as hval hpos (by simpa [hlen] using hM)
  let s : Finset Nat := (Finset.range M).image (fun t => syracuseOrbit n t)
  have hsne : s.Nonempty := by
    refine ⟨syracuseOrbit n 0, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hM, rfl⟩
  let nmin := s.min' hsne
  have hmin_lt : ∀ t, t < M → nmin ≤ syracuseOrbit n t := by
    intro t ht
    exact Finset.min'_le s (syracuseOrbit n t)
      (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  have hge3 := cycle_orbit_ge_three n M hn2 hodd hcyc hM
  have hnmin3 : 3 ≤ nmin := by
    dsimp [nmin]
    apply Finset.le_min'
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    exact hge3 t (Finset.mem_range.mp ht)
  have hmin_all : ∀ t, t ≤ M → nmin ≤ syracuseOrbit n t := by
    intro t ht
    by_cases hlt : t < M
    · exact hmin_lt t hlt
    · have htM : t = M := by omega
      subst t
      rw [hcyc]
      exact hmin_lt 0 hM
  have hnmin_mem : nmin ∈ s := by
    dsimp [nmin]
    exact Finset.min'_mem s hsne
  have hnmin_odd : nmin % 2 = 1 := by
    rcases Finset.mem_image.mp hnmin_mem with ⟨t, ht, hteq⟩
    rw [← hteq]
    exact syracuseOrbit_odd n hodd t
  have hnmin_idx : ∃ t, t < M ∧ syracuseOrbit n t = nmin := by
    rcases Finset.mem_image.mp hnmin_mem with ⟨t, ht, hteq⟩
    exact ⟨t, Finset.mem_range.mp ht, hteq⟩
  refine ⟨nmin, hnmin3, hnmin_odd, hmin_all, hnmin_idx, ?_⟩
  exact cycle_gap_power_bound n nmin M A as hnpos hval hlen hsum hcyc hnmin3 hmin_all

/-- From `2^A 3^M <= 10^M` and `M <= 20` one gets `A <= 34`. -/
lemma exponent_le_34_of_product_bound (M A : Nat) (hMle : M ≤ 20)
    (hbound : 2 ^ A * 3 ^ M ≤ 10 ^ M) : A ≤ 34 := by
  by_contra hnot
  have hA35 : 35 ≤ A := by omega
  have h2A : 2 ^ 35 ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA35
  interval_cases M <;> norm_num at hbound h2A ⊢ <;> nlinarith

-- =========================================================================
-- Section 6 -- a kernel-reducible, early-pruning cycle-minimum probe
-- =========================================================================

/-- Probe auxiliary: starting at `cur` with accumulated valuation sum `s`,
    run `k` accelerated steps.  The probe returns `false` as soon as the orbit
    drops below the candidate minimum `n0` or the valuation sum exceeds `A`;
    otherwise it tests closure and total sum at the end. -/
def minCycleProbeAux (n0 A : Nat) : Nat → Nat → Nat → Bool
  | 0, cur, s => (cur == n0) && (s == A)
  | k + 1, cur, s =>
      let a := v2fast (3 * cur + 1)
      let nxt := syracuseStepFast cur
      if nxt < n0 then false
      else if A < s + a then false
      else minCycleProbeAux n0 A k nxt (s + a)

/-- Probe for a cycle whose *minimum* is `n`. -/
def minCycleProbe (n M A : Nat) : Bool := minCycleProbeAux n A M n 0

/-- Correctness of the auxiliary on a genuine tail of a minimum-started cycle. -/
lemma minCycleProbeAux_true_of_cycle (n0 A : Nat) (bs : List Nat) (s cur : Nat)
    (hval : ValSeq cur bs) (hsum : bs.sum + s = A)
    (hmin : ∀ t, t ≤ bs.length → n0 ≤ syracuseOrbit cur t)
    (hret : syracuseOrbit cur bs.length = n0) :
    minCycleProbeAux n0 A bs.length cur s = true := by
  induction bs generalizing cur s with
  | nil =>
      have hcur : cur = n0 := by simpa [syracuseOrbit] using hret
      have hsA : s = A := by simpa using hsum
      simp [minCycleProbeAux, hcur, hsA]
  | cons b bs ih =>
      have hpair : v2 (3 * cur + 1) = b ∧ ValSeq (syracuseStep cur) bs := by
        simpa [ValSeq] using hval
      have hb : v2fast (3 * cur + 1) = b := by
        rw [v2fast_eq_v2 (3 * cur + 1) (by omega)]
        exact hpair.1
      have hstep : syracuseStepFast cur = syracuseStep cur := syracuseStepFast_eq cur
      have hge : ¬ syracuseStep cur < n0 := by
        have := hmin 1 (by simp)
        simpa [syracuseOrbit] using this
      have hsum_exp : b + bs.sum + s = A := by
        simpa [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum
      have hslePlus : s + b ≤ A := by
        rw [← hsum_exp]
        omega
      have hsle : ¬ A < s + b := Nat.not_lt.mpr hslePlus
      have hval' : ValSeq (syracuseStep cur) bs := hpair.2
      have hsum' : bs.sum + (s + b) = A := by
        rw [← hsum_exp]
        omega
      have hmin' : ∀ t, t ≤ bs.length → n0 ≤ syracuseOrbit (syracuseStep cur) t := by
        intro t ht
        simpa [syracuseOrbit_succ] using hmin (t + 1) (Nat.succ_le_succ ht)
      have hret' : syracuseOrbit (syracuseStep cur) bs.length = n0 := by
        simpa [syracuseOrbit_succ] using hret
      simp [minCycleProbeAux, hb, hstep, hge, hsle]
      exact ih (s + b) (syracuseStep cur) hval' hsum' hmin' hret'

/-- Any cycle whose minimum is `n` is detected by `minCycleProbe`. -/
lemma minCycleProbe_true_of_cycle (n M A : Nat) (as : List Nat)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hcyc : syracuseOrbit n M = n)
    (hmin : ∀ t, t ≤ M → n ≤ syracuseOrbit n t) :
    minCycleProbe n M A = true := by
  unfold minCycleProbe
  simpa [hlen] using minCycleProbeAux_true_of_cycle n A as 0 n hval
    (by omega) (by simpa [hlen] using hmin) (by simpa [hlen] using hcyc)

/-- The product inequality `2^A n^M <= (3n+1)^M` fails for `n >= B` as soon as
    `2^A B^M > (3B+1)^M`: the function `x ↦ (3x+1)/x` decreases. -/
lemma product_bound_forces_small (n A B M : Nat) (hnpos : 0 < n)
    (hbound : 2 ^ A * n ^ M ≤ (3 * n + 1) ^ M)
    (hBbad : (3 * B + 1) ^ M < 2 ^ A * B ^ M) (hBn : B ≤ n) : False := by
  have hstep : (3 * n + 1) * B ≤ (3 * B + 1) * n := by nlinarith
  have hpow : (3 * n + 1) ^ M * B ^ M ≤ (3 * B + 1) ^ M * n ^ M := by
    have h := Nat.pow_le_pow_left hstep M
    simpa [mul_pow] using h
  have hmul : (2 ^ A * n ^ M) * B ^ M ≤ (3 * n + 1) ^ M * B ^ M :=
    Nat.mul_le_mul_right (B ^ M) hbound
  have hchain : 2 ^ A * B ^ M * n ^ M ≤ (3 * B + 1) ^ M * n ^ M := by
    calc
      2 ^ A * B ^ M * n ^ M = (2 ^ A * n ^ M) * B ^ M := by ring
      _ ≤ (3 * n + 1) ^ M * B ^ M := hmul
      _ ≤ (3 * B + 1) ^ M * n ^ M := hpow
  have hnMpos : 0 < n ^ M := pow_pos hnpos _
  have hcontra : 2 ^ A * B ^ M ≤ (3 * B + 1) ^ M :=
    Nat.le_of_mul_le_mul_right hchain hnMpos
  omega

/-- The smallest exponent with `3^M < 2^A` for `1 <= M <= 20`. -/
def uniqueExpM20 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 10
  | 7 => 12
  | 8 => 13
  | 9 => 15
  | 10 => 16
  | 11 => 18
  | 12 => 20
  | 13 => 21
  | 14 => 23
  | 15 => 24
  | 16 => 26
  | 17 => 27
  | 18 => 29
  | 19 => 31
  | 20 => 32
  | _ => 0

/-- `3^M < 2^u < 2*3^M` for `u = uniqueExpM20 M`, `1 <= M <= 20`. -/
lemma uniqueExpM20_spec (M : Nat) (hM : 1 ≤ M) (hMle : M ≤ 20) :
    3 ^ M < 2 ^ uniqueExpM20 M ∧ 2 ^ uniqueExpM20 M < 2 * 3 ^ M := by
  interval_cases M <;> norm_num [uniqueExpM20]

/-- For `1 <= M <= 20` and `3^M < 2^A`, the product bound forces the cycle
    minimum to be at most `200`.  Only 20 small `norm_num` cases are needed,
    using the minimal exponent `uniqueExpM20 M <= A`. -/
lemma cycle_min_le_200 (n M A : Nat) (hnpos : 0 < n)
    (hM : 1 ≤ M) (hMle : M ≤ 20) (hMleA : M ≤ A) (hAle34 : A ≤ 34)
    (hgaplo : 3 ^ M < 2 ^ A)
    (hbound : 2 ^ A * n ^ M ≤ (3 * n + 1) ^ M) : n ≤ 200 := by
  by_contra hnot
  have hn201 : 201 ≤ n := by omega
  have hspec := uniqueExpM20_spec M hM hMle
  have hpowlt : 2 ^ uniqueExpM20 M < 2 ^ (A + 1) := by
    calc
      2 ^ uniqueExpM20 M < 2 * 3 ^ M := hspec.2
      _ < 2 * 2 ^ A := Nat.mul_lt_mul_of_pos_left hgaplo (by norm_num)
      _ = 2 ^ (A + 1) := by rw [pow_succ]; ring
  have hule : uniqueExpM20 M ≤ A := by
    by_contra hbad
    have hAlt : A + 1 ≤ uniqueExpM20 M := by omega
    have hp : 2 ^ (A + 1) ≤ 2 ^ uniqueExpM20 M :=
      Nat.pow_le_pow_right (by norm_num) hAlt
    omega
  have hExpLe : 2 ^ uniqueExpM20 M ≤ 2 ^ A :=
    Nat.pow_le_pow_right (by norm_num) hule
  have hbad_u : (3 * 201 + 1) ^ M < 2 ^ uniqueExpM20 M * 201 ^ M := by
    interval_cases M <;> norm_num [uniqueExpM20]
  have hbad : (3 * 201 + 1) ^ M < 2 ^ A * 201 ^ M :=
    lt_of_lt_of_le hbad_u (Nat.mul_le_mul_right (201 ^ M) hExpLe)
  exact (product_bound_forces_small n A 201 M hnpos hbound hbad hn201).elim

/-- Rotating a closed orbit to its minimum preserves the "stays above the
    minimum" property for one full period. -/
lemma orbit_from_min_stays_above (n nmin t M u : Nat)
    (hcyc : syracuseOrbit n M = n) (hM : 1 ≤ M)
    (htlt : t < M) (ht : syracuseOrbit n t = nmin)
    (hmin : ∀ v, v ≤ M → nmin ≤ syracuseOrbit n v)
    (hu : u ≤ M) :
    nmin ≤ syracuseOrbit nmin u := by
  have hgoal : nmin ≤ syracuseOrbit (syracuseOrbit n t) u := by
    by_cases htu : t + u ≤ M
    · rw [← DiophantineCycleGap.orbit_add n t u]
      exact hmin (t + u) htu
    · have hwlt : t + u - M < M := by omega
      have heq : t + u = M + (t + u - M) := by omega
      rw [← DiophantineCycleGap.orbit_add n t u, heq,
        DiophantineCycleGap.orbit_add n M (t + u - M), hcyc]
      exact hmin (t + u - M) (Nat.le_of_lt hwlt)
  simpa [ht] using hgoal

-- =========================================================================
-- Section 7 -- finite, kernel-verified gap sweeps
-- =========================================================================

/-- Sweep of the "upper gap" parameter region `2^A >= 2 * 3^M` for `M <= 20`. -/
def noUpperGapM20 : Bool :=
  (List.range 20).all fun Mi =>
    let M := Mi + 1
    (List.range 34).all fun Ai =>
      let A := Ai + 1
      if 2 * 3 ^ M ≤ 2 ^ A then
        (List.range 201).all fun n =>
          !(2 ≤ n && n % 2 == 1 && minCycleProbe n M A)
      else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noUpperGapM20_true : noUpperGapM20 = true := by
  decide

/-- Full sweep: for each `1 <= M <= 20`, the unique exponent with
    `3^M < 2^A < 2*3^M` is tested against every odd `n <= 200` (the product
    bound on the cycle minimum) with the pruning probe `minCycleProbe`. -/
def noMinCycleM20 : Bool :=
  (List.range 20).all fun Mi =>
    let M := Mi + 1
    (List.range 34).all fun Ai =>
      let A := Ai + 1
      if 3 ^ M < 2 ^ A ∧ 2 ^ A < 2 * 3 ^ M then
        (List.range 201).all fun n =>
          !(2 ≤ n && n % 2 == 1 && minCycleProbe n M A)
      else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noMinCycleM20_true : noMinCycleM20 = true := by
  decide

-- =========================================================================
-- Section 7 -- the pinned exponent and the M <= 20 exclusion
-- =========================================================================

/-- Uniqueness of an exponent in the window `3^M < 2^A < 2 * 3^M`. -/
lemma exponent_unique_of_window {M A A' : Nat}
    (hAlo : 3 ^ M < 2 ^ A) (hAhi : 2 ^ A < 2 * 3 ^ M)
    (hA'lo : 3 ^ M < 2 ^ A') (hA'hi : 2 ^ A' < 2 * 3 ^ M) : A = A' := by
  apply Nat.le_antisymm
  · by_contra hnot
    have hAltA' : A' + 1 ≤ A := by omega
    have hp : 2 ^ (A' + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hAltA'
    rw [pow_succ'] at hp
    nlinarith
  · by_contra hnot
    have hA'ltA : A + 1 ≤ A' := by omega
    have hp : 2 ^ (A + 1) ≤ 2 ^ A' := Nat.pow_le_pow_right (by norm_num) hA'ltA
    rw [pow_succ'] at hp
    nlinarith

/-- Conditional form, valid for every `M >= 1`: if the upper gap bound is
    supplied as a hypothesis, the exponent is uniquely pinned. -/
theorem cycle_A_unique_of_window (M A A' : Nat)
    (hAlo : 3 ^ M < 2 ^ A) (hAhi : 2 ^ A < 2 * 3 ^ M)
    (hA'lo : 3 ^ M < 2 ^ A') (hA'hi : 2 ^ A' < 2 * 3 ^ M) : A = A' :=
  exponent_unique_of_window hAlo hAhi hA'lo hA'hi

/-- For `1 <= M <= 20` a nontrivial cycle has `2^A < 2 * 3^M`. -/
theorem cycle_A_upper_bound_M20 (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn2 : 2 ≤ n) (hval : ValSeq n as)
    (hlen : as.length = M) (hsum : as.sum = A)
    (hpos : ∀ x ∈ as, 1 ≤ x) (hM : 1 ≤ M) (hMle : M ≤ 20)
    (hcyc : syracuseOrbit n M = n) :
    2 ^ A < 2 * 3 ^ M := by
  obtain ⟨nmin, hnmin3, hnminodd, hmin, hnmin_idx, hbound⟩ :=
    cycle_nontrivial_product_bound n M A as hnpos hn2 hval hlen hsum hpos hM hcyc
  have hAle34 := exponent_le_34_of_product_bound M A hMle hbound
  have hMleA : M ≤ A := by
    rw [← hlen, ← hsum]
    exact CarryCycleObstruction.length_le_sum_of_pos as hpos
  have hApos : 1 ≤ A := le_trans hM hMleA
  by_contra hnot
  have hgap : 2 * 3 ^ M ≤ 2 ^ A := Nat.le_of_not_gt hnot
  have hgaplo : 3 ^ M < 2 ^ A := by nlinarith [show 0 < 3 ^ M by positivity]
  -- rotate the cycle to start at its minimum
  rcases hnmin_idx with ⟨t, htlt, htmin⟩
  have hcyc' : syracuseOrbit n as.length = n := by simpa [hlen] using hcyc
  have hvalmin : ValSeq nmin (as.rotate t) := by
    have hv := valSeq_rotate n t as hval hcyc'
    simpa [htmin] using hv
  have hcycmin : syracuseOrbit nmin M = nmin := by
    rw [← htmin]
    exact orbit_periodic_at n t M hcyc
  have hminmin : ∀ u, u ≤ M → nmin ≤ syracuseOrbit nmin u := by
    intro u hu
    exact orbit_from_min_stays_above n nmin t M u hcyc hM htlt htmin hmin hu
  have hprob := minCycleProbe_true_of_cycle nmin M A (as.rotate t)
    hvalmin (by simpa [List.length_rotate] using hlen)
    (by simpa [List.Perm.sum_eq (List.rotate_perm as t)] using hsum)
    hcycmin hminmin
  have hprodmin : 2 ^ A * nmin ^ M ≤ (3 * nmin + 1) ^ M := by
    have h := cycle_pow_bound_aux nmin nmin M A (as.rotate t)
      (by omega) hvalmin (by simpa [List.length_rotate] using hlen)
        (by simpa [(List.rotate_perm as t).sum_eq] using hsum) hcycmin hnmin3 hminmin
    simpa using h
  have hnmin_le200 : nmin ≤ 200 :=
    cycle_min_le_200 nmin M A (by omega) hM hMle hMleA hAle34 hgaplo hprodmin
  have hall : (List.range 20).all (fun Mi =>
      let M' := Mi + 1
      (List.range 34).all fun Ai =>
        let A' := Ai + 1
        if 2 * 3 ^ M' ≤ 2 ^ A' then
          (List.range 201).all fun m =>
            !(2 ≤ m && m % 2 == 1 && minCycleProbe m M' A')
        else true) = true := by
    simpa [noUpperGapM20] using noUpperGapM20_true
  have hrow := List.all_eq_true.mp hall (M - 1) (by simp; omega)
  have hcell := List.all_eq_true.mp hrow (A - 1) (by simp; omega)
  have hscan : (List.range 201).all (fun m =>
      !(2 ≤ m && m % 2 == 1 && minCycleProbe m M A)) = true := by
    have hM1 : M - 1 + 1 = M := by omega
    have hA1 : A - 1 + 1 = A := by omega
    simpa [hM1, hA1, hgap] using hcell
  have hnmem : nmin ∈ List.range 201 := Finset.mem_range.mpr (Nat.lt_succ_of_le hnmin_le200)
  have helem := List.all_eq_true.mp hscan nmin hnmem
  have hnmin_ge2 : 2 ≤ nmin := by omega
  simp [hnmin_ge2, hnminodd, hprob] at helem

/-- **Theorem 3 (`cycle_A_uniquely_determined`).**  For `1 <= M <= 20` every
    nontrivial cycle satisfies `3^M < 2^A < 2 * 3^M`; hence `A` is the unique
    integer in the interval `(M log_2 3, 1 + M log_2 3)`. -/
theorem cycle_A_uniquely_determined (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn2 : 2 ≤ n) (hval : ValSeq n as)
    (hlen : as.length = M) (hsum : as.sum = A)
    (hpos : ∀ x ∈ as, 1 ≤ x) (hM : 1 ≤ M) (hMle : M ≤ 20)
    (hcyc : syracuseOrbit n M = n) :
    3 ^ M < 2 ^ A ∧ 2 ^ A < 2 * 3 ^ M := by
  have hlow := (syracuse_cycle_carry_eq n as hval
    (by simpa [hlen] using hcyc) hnpos (by simpa [hlen] using hM)).2
  constructor
  · simpa [hlen, hsum] using hlow
  · exact cycle_A_upper_bound_M20 n M A as hnpos hn2 hval hlen hsum hpos hM hMle hcyc

/-- **Theorem 4 (`no_nontrivial_cycle_up_to_M20`).**  No nontrivial accelerated
    Syracuse cycle exists with `1 <= M <= 20`.  The exponent is bounded by
    `A <= 34` via `2^A 3^M <= 10^M`, and the finite sweep is kernel-reduced. -/
theorem no_nontrivial_cycle_up_to_M20 (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn2 : 2 ≤ n)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hpos : ∀ x ∈ as, 1 ≤ x)
    (hM : 1 ≤ M) (hMle : M ≤ 20) (hleA : M ≤ A)
    (hcyc : syracuseOrbit n M = n) : False := by
  obtain ⟨nmin, hnmin3, hnminodd, hmin, hnmin_idx, hbound⟩ :=
    cycle_nontrivial_product_bound n M A as hnpos hn2 hval hlen hsum hpos hM hcyc
  have hAle34 := exponent_le_34_of_product_bound M A hMle hbound
  have hgaplo : 3 ^ M < 2 ^ A := by
    have hgt := (syracuse_cycle_carry_eq n as hval
      (by simpa [hlen] using hcyc) hnpos (by simpa [hlen] using hM)).2
    simpa [hlen, hsum] using hgt
  have hgapup : 2 ^ A < 2 * 3 ^ M :=
    cycle_A_upper_bound_M20 n M A as hnpos hn2 hval hlen hsum hpos hM hMle hcyc
  have hall : (List.range 20).all (fun Mi =>
      let M' := Mi + 1
      (List.range 34).all fun Ai =>
        let A' := Ai + 1
        if 3 ^ M' < 2 ^ A' ∧ 2 ^ A' < 2 * 3 ^ M' then
          (List.range 201).all fun m =>
            !(2 ≤ m && m % 2 == 1 && minCycleProbe m M' A')
        else true) = true := by
    simpa [noMinCycleM20] using noMinCycleM20_true
  have hrow := List.all_eq_true.mp hall (M - 1) (by simp; omega)
  have hApos : 1 ≤ A := le_trans hM hleA
  have hcell := List.all_eq_true.mp hrow (A - 1) (by simp; omega)
  have hscan : (List.range 201).all (fun m =>
      !(2 ≤ m && m % 2 == 1 && minCycleProbe m M A)) = true := by
    have hM1 : M - 1 + 1 = M := by omega
    have hA1 : A - 1 + 1 = A := by omega
    simpa [hM1, hA1, hgaplo, hgapup] using hcell
  -- rotate the cycle so that it starts at its minimum
  rcases hnmin_idx with ⟨t, htlt, htmin⟩
  have hcyc' : syracuseOrbit n as.length = n := by simpa [hlen] using hcyc
  have hvalmin : ValSeq nmin (as.rotate t) := by
    have hv := valSeq_rotate n t as hval hcyc'
    simpa [htmin] using hv
  have hcycmin : syracuseOrbit nmin M = nmin := by
    rw [← htmin]
    exact orbit_periodic_at n t M hcyc
  have hminmin : ∀ u, u ≤ M → nmin ≤ syracuseOrbit nmin u := by
    intro u hu
    exact orbit_from_min_stays_above n nmin t M u hcyc hM htlt htmin hmin hu
  have hprob := minCycleProbe_true_of_cycle nmin M A (as.rotate t)
    hvalmin (by simpa [List.length_rotate] using hlen)
    (by simpa [List.Perm.sum_eq (List.rotate_perm as t)] using hsum)
    hcycmin hminmin
  -- the product inequality at the minimum bounds the minimum by 200
  have hprodmin : 2 ^ A * nmin ^ M ≤ (3 * nmin + 1) ^ M := by
    have h := cycle_pow_bound_aux nmin nmin M A (as.rotate t)
      (by omega) hvalmin (by simpa [List.length_rotate] using hlen)
        (by simpa [(List.rotate_perm as t).sum_eq] using hsum) hcycmin hnmin3 hminmin
    simpa using h
  have hnmin_le200 : nmin ≤ 200 :=
    cycle_min_le_200 nmin M A (by omega) hM hMle hleA hAle34 hgaplo hprodmin
  have hnmem : nmin ∈ List.range 201 := Finset.mem_range.mpr (Nat.lt_succ_of_le hnmin_le200)
  have helem := List.all_eq_true.mp hscan nmin hnmem
  have hnmin_ge2 : 2 ≤ nmin := by omega
  simp [hnmin_ge2, hnminodd, hprob] at helem

-- =========================================================================
-- Section 8 -- axiom audit
-- =========================================================================

#print axioms syracuseStep_pos
#print axioms syracuseOrbit_pos
#print axioms orbit_periodic_at
#print axioms valSeq_append
#print axioms valSeq_rotate_one
#print axioms valSeq_rotate
#print axioms cycle_carry_shift
#print axioms cycle_sum_shifts_carry
#print axioms cycle_min_le_average_carry
#print axioms two_pow_le_three_pow_pred
#print axioms window_coefficient_nonpos
#print axioms cycle_start_odd
#print axioms cycle_orbit_ge_three
#print axioms cycle_nontrivial_product_bound
#print axioms exponent_le_34_of_product_bound
#print axioms product_bound_forces_small
#print axioms uniqueExpM20_spec
#print axioms cycle_min_le_200
#print axioms minCycleProbeAux_true_of_cycle
#print axioms minCycleProbe_true_of_cycle
#print axioms orbit_from_min_stays_above
#print axioms noUpperGapM20_true
#print axioms noMinCycleM20_true
#print axioms exponent_unique_of_window
#print axioms cycle_A_unique_of_window
#print axioms cycle_A_upper_bound_M20
#print axioms cycle_A_uniquely_determined
#print axioms no_nontrivial_cycle_up_to_M20

end ConvergentCycleExclusion
end CollatzAdicBase
