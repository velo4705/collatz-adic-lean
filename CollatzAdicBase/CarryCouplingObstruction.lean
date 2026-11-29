import CollatzAdicBase.LogDensityContraction
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# Layer 8 (Endgame Wall A): 2-adic carry coupling and ascent rigidity

For odd `n` the accelerated Syracuse step has valuation `a(n) = v2(3n+1) >= 1`
and `T(n) = (3n+1) / 2^a(n)`.  A *unit ascent* is a run of steps with
`a(n_i) = 1`, equivalently `T(n_i) = (3n_i+1)/2 = shortcut(n_i)`.

The exact binary carry law is that `j` unit steps give

    n_j = 3^j * (n_0 + 1) / 2^j - 1.

Hence `n_j` is again `≡ 3 (mod 4)` for every `j < k` exactly when
`2^(k+1) | n_0 + 1`, i.e. `n_0 ≡ -1 (mod 2^(k+1))`.  In that case, writing
`n_0 = 2^(k+1) * q - 1` with `q >= 1`, the `k`-th iterate is

    n_k = 2 * 3^k * q - 1.

**Correction to the task brief.**  The brief states the criterion as
`n ≡ 2^k - 1 (mod 2^(k+1))` and the iterate as `3^k q + (3^k-1)/2`.  Both are
off by one factor of two: `2^k - 1 (mod 2^(k+1))` has `v2(n+1) = k`, which
allows only `k-1` unit steps, and `3^k q + (3^k-1)/2` is exactly half of the
correct `n_k`.  `analysis/carry_coupling_obstruction.py` records explicit
counterexamples (e.g. `n=3, k=2`: valuations `[1,4]`, not `[1,1]`).  The
theorems below use the corrected statements.

Main results (all with core Lean axioms only):

* `syracuse_unit_step_iterate`: exact orbit formula along a unit ascent;
* `unit_ascent_iff_mod`: `a(n_i)=1` for all `i<k` iff `2^(k+1) | n_0+1`;
* `no_infinite_unit_ascent`: an unconditional bound `k <= log2(n+1)` for the
  first non-unit valuation of every odd positive `n`, so no infinite pure
  ascent (divergent trajectory with all `a_i = 1`) exists.
-/

namespace CollatzAdicBase

namespace CarryCouplingObstruction

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw

-- =========================================================================
-- Section 1 -- elementary propagation lemmas
-- =========================================================================

/-- The accelerated orbit of an odd number stays odd. -/
lemma syracuseOrbit_odd (n : Nat) (hn : n % 2 = 1) :
    ∀ i, syracuseOrbit n i % 2 = 1 := by
  intro i
  induction i generalizing n with
  | zero => simpa [syracuseOrbit] using hn
  | succ i ih =>
      rw [syracuseOrbit_succ]
      exact ih (syracuseStep n) (syracuseStep_odd n)

/-- When `v2(3n+1) = 1`, the accelerated and shortcut steps coincide. -/
lemma syracuseStep_eq_shortcut_of_v2_eq_one {n : Nat} (hv : v2 (3 * n + 1) = 1) :
    syracuseStep n = shortcut n := by
  unfold shortcut
  have h := syracuseStep_mul_pow_v2 n
  rw [hv] at h
  norm_num at h
  rw [← h]
  simp

/-- One unit step on the canonical affine state `3^j 2^(k+1-j) q - 1`.

    For `j < k` the valuation of `3*(3^j 2^(k+1-j) q - 1) + 1` is exactly one,
    and the next state is `3^(j+1) 2^(k-j) q - 1`. -/
lemma unit_step_affine (j k q : Nat) (hj : j < k) (hq : 1 ≤ q) :
    v2 (3 * (3 ^ j * 2 ^ (k + 1 - j) * q - 1) + 1) = 1 ∧
    syracuseStep (3 ^ j * 2 ^ (k + 1 - j) * q - 1) =
      3 ^ (j + 1) * 2 ^ (k - j) * q - 1 := by
  let y : Nat := 3 ^ j * 2 ^ (k + 1 - j) * q
  let x : Nat := y - 1
  let u : Nat := 3 ^ (j + 1) * 2 ^ (k - j) * q
  have hj1 : j + 1 ≤ k := by omega
  have hkj1 : 1 ≤ k - j := by omega
  have hkj2 : 2 ≤ k + 1 - j := by omega
  have hsplit : k - j = (k - j - 1) + 1 := by omega
  have hsplit2 : k + 1 - j = (k - j) + 1 := by omega
  have hp2big : 4 ≤ 2 ^ (k + 1 - j) := by
    have hle : 2 ^ 2 ≤ 2 ^ (k + 1 - j) := Nat.pow_le_pow_right (by omega) hkj2
    norm_num at hle ⊢
    exact hle
  have hp3 : 1 ≤ 3 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
  have hp2 : 2 ≤ 2 ^ (k - j) := by
    have hle : 2 ^ 1 ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by omega) hkj1
    simpa using hle
  have hy_ge2 : 2 ≤ y := by
    dsimp [y]
    have h1p : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by omega)
    have hm : 1 * 4 * 1 ≤ 3 ^ j * 2 ^ (k + 1 - j) * q :=
      Nat.mul_le_mul (Nat.mul_le_mul h1p hp2big) hq
    exact le_trans (by norm_num : 2 ≤ 4) (by simpa using hm)
  have hu_ge2 : 2 ≤ u := by
    dsimp [u]
    have hm : 1 * 2 * 1 ≤ 3 ^ (j + 1) * 2 ^ (k - j) * q :=
      Nat.mul_le_mul (Nat.mul_le_mul hp3 hp2) hq
    simpa using hm
  have hpow_split : 2 ^ (k - j) = 2 ^ (k - j - 1) * 2 := by
    conv_lhs => rw [hsplit, pow_succ]
  have hu_eq : u = 2 * (3 ^ (j + 1) * 2 ^ (k - j - 1) * q) := by
    dsimp [u]
    rw [hpow_split]
    ring
  have hdecomp : u % 2 + 2 * (u / 2) = u := Nat.mod_add_div u 2
  have hum1_mod : (u - 1) % 2 = 1 := by omega
  have hpow3 : 3 ^ (j + 1) = 3 ^ j * 3 := by rw [pow_succ]
  have h3y : 3 * y = 3 ^ (j + 1) * 2 ^ (k + 1 - j) * q := by
    dsimp [y]
    rw [hpow3]
    ring
  have hpow2b : 2 ^ (k + 1 - j) = 2 ^ (k - j) * 2 := by
    conv_lhs => rw [hsplit2, pow_succ]
  have hx_eq : 3 ^ (j + 1) * 2 ^ (k + 1 - j) * q = 2 * u := by
    dsimp [u]
    rw [hpow2b]
    ring
  have h3x : 3 * x + 1 = 2 * (u - 1) := by
    dsimp [x]
    have hlin : 3 * (y - 1) + 1 = 3 * y - 2 := by omega
    rw [hlin, h3y, hx_eq]
    omega
  have hxpos : 3 * x + 1 ≠ 0 := by omega
  have hv : v2 (3 * x + 1) = 1 := by
    rw [v2_eq_iff hxpos]
    constructor
    · exact ⟨u - 1, h3x⟩
    · intro h4
      rcases h4 with ⟨t, ht⟩
      have hdu : 2 ∣ u - 1 := by
        refine ⟨t, ?_⟩
        have hlin : 2 * (u - 1) = 2 * (2 * t) := by omega
        exact Nat.mul_left_cancel (by norm_num : 0 < 2) hlin
      have hmod0 : (u - 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdu
      omega
  have hstep := syracuseStep_mul_pow_v2 x
  rw [hv] at hstep
  norm_num at hstep
  have hcancel : syracuseStep x * 2 = (u - 1) * 2 := by omega
  have hs_eq : syracuseStep x = u - 1 :=
    Nat.mul_right_cancel (by norm_num : 0 < 2) hcancel
  exact ⟨by simpa [x, y] using hv, by simpa [x, y, u] using hs_eq⟩

-- =========================================================================
-- Section 2 -- exact carries along a unit-ascent block
-- =========================================================================

/-- **Theorem 1.**  If `n_0 = 2^(k+1) q - 1` with `q >= 1`, then for every
    `j <= k` the `j`-th accelerated state is `3^j 2^(k+1-j) q - 1`. -/
theorem syracuse_unit_step_iterate (k q j : Nat) (hj : j ≤ k) (hq : 1 ≤ q) :
    syracuseOrbit (2 ^ (k + 1) * q - 1) j = 3 ^ j * 2 ^ (k + 1 - j) * q - 1 := by
  induction j with
  | zero => simp [syracuseOrbit]
  | succ j ih =>
      have hjle : j ≤ k := by omega
      have hjlt : j < k := by omega
      change syracuseStep (syracuseOrbit (2 ^ (k + 1) * q - 1) j) =
        3 ^ (j + 1) * 2 ^ (k + 1 - (j + 1)) * q - 1
      rw [ih hjle]
      rw [show k + 1 - (j + 1) = k - j by omega]
      exact (unit_step_affine j k q hjlt hq).2

/-- Endpoint: after `k` unit steps `n_k = 2 * 3^k * q - 1`. -/
theorem syracuse_unit_step_iterate_end (k q : Nat) (hq : 1 ≤ q) :
    syracuseOrbit (2 ^ (k + 1) * q - 1) k = 2 * 3 ^ k * q - 1 := by
  rw [syracuse_unit_step_iterate k q k le_rfl hq]
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub]
  norm_num
  have heq : 3 ^ k * 2 * q = 2 * 3 ^ k * q := by ring
  rw [heq]

-- =========================================================================
-- Section 3 -- the exact congruence rigidity theorem
-- =========================================================================

/-- **Theorem 2.**  For odd `n`, the first `k` accelerated valuations are all
    one iff `2^(k+1) | n+1`, i.e. `n ≡ -1 (mod 2^(k+1))`. -/
theorem unit_ascent_iff_mod (n k : Nat) (hn : n % 2 = 1) :
    (∀ i, i < k → v2 (3 * syracuseOrbit n i + 1) = 1) ↔
      2 ^ (k + 1) ∣ n + 1 := by
  induction k generalizing n with
  | zero =>
      constructor
      · intro _
        rw [show 0 + 1 = 1 by omega]
        exact Nat.dvd_iff_mod_eq_zero.mpr (by omega : (n + 1) % 2 = 0)
      · intro _ i hi
        omega
  | succ k ih =>
      constructor
      · intro h
        have hv0 : v2 (3 * n + 1) = 1 := by
          simpa [syracuseOrbit] using h 0 (by omega)
        have htail : ∀ i, i < k →
            v2 (3 * syracuseOrbit (syracuseStep n) i + 1) = 1 := by
          intro i hi
          have h' := h (i + 1) (by omega)
          simpa [syracuseOrbit_succ] using h'
        have hdvd : 2 ^ (k + 1) ∣ syracuseStep n + 1 :=
          (ih (syracuseStep n) (syracuseStep_odd n)).1 htail
        have hstep : syracuseStep n * 2 = 3 * n + 1 := by
          have hs := syracuseStep_mul_pow_v2 n
          rw [hv0] at hs
          norm_num at hs
          exact hs
        have heq : 2 * (syracuseStep n + 1) = 3 * (n + 1) := by omega
        have hdiv3 : 2 ^ (k + 2) ∣ 3 * (n + 1) := by
          rcases hdvd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [← heq, ht, pow_succ]
          ring
        have hcop : (2 ^ (k + 2) : Nat).Coprime 3 :=
          (show (2 : Nat).Coprime 3 by decide).pow_left (k + 2)
        exact hcop.dvd_of_dvd_mul_left hdiv3
      · intro hdvd i hi
        rcases hdvd with ⟨q, hqeq⟩
        have hq1 : 1 ≤ q := by
          by_contra hnot
          have hq0 : q = 0 := by omega
          subst q
          omega
        let p : Nat := 2 ^ (k + 2) * q
        have hpeq : p = n + 1 := by dsimp [p]; exact hqeq.symm
        have hnform : n = p - 1 := by omega
        rw [hnform]
        dsimp [p]
        rw [syracuse_unit_step_iterate (k + 1) q i (by omega) hq1]
        exact (unit_step_affine i (k + 1) q hi hq1).1

/-- The next valuation after a maximal unit-ascent block is at least two when
    the block parameter `q` is odd: `3 n_k + 1` carries at least two binary
    zeros immediately after the block. -/
theorem next_valuation_ge_two_of_odd_q (k q : Nat) (hq : 1 ≤ q) (hqodd : q % 2 = 1) :
    2 ≤ v2 (3 * syracuseOrbit (2 ^ (k + 1) * q - 1) k + 1) := by
  have hpow_even : 2 ∣ 2 ^ (k + 1) := by
    refine ⟨2 ^ k, ?_⟩
    rw [pow_succ]
    ring
  have hprod_mod : (2 ^ (k + 1) * q) % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hpow_even q)
  have hpow2 : 2 ≤ 2 ^ (k + 1) := by
    have hle : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k + 1)
    simpa using hle
  have hprod_pos : 2 ≤ 2 ^ (k + 1) * q := by
    simpa using Nat.mul_le_mul hpow2 hq
  have hnodd : (2 ^ (k + 1) * q - 1) % 2 = 1 := by omega
  have hle : 1 ≤ v2 (3 * syracuseOrbit (2 ^ (k + 1) * q - 1) k + 1) :=
    one_le_v2_three (syracuseOrbit_odd _ hnodd k)
  have hneq : v2 (3 * syracuseOrbit (2 ^ (k + 1) * q - 1) k + 1) ≠ 1 := by
    intro hvk
    have hunit : ∀ i, i < k + 1 →
        v2 (3 * syracuseOrbit (2 ^ (k + 1) * q - 1) i + 1) = 1 := by
      intro i hi
      by_cases hik : i < k
      · rw [syracuse_unit_step_iterate k q i (by omega) hq]
        exact (unit_step_affine i k q hik hq).1
      · have hieq : i = k := by omega
        subst i
        exact hvk
    have hmore : 2 ^ (k + 2) ∣ ((2 ^ (k + 1) * q - 1) + 1) :=
      (unit_ascent_iff_mod (2 ^ (k + 1) * q - 1) (k + 1) hnodd).1 hunit
    have hnotmore : ¬ 2 ^ (k + 2) ∣ ((2 ^ (k + 1) * q - 1) + 1) := by
      rw [show (2 ^ (k + 1) * q - 1) + 1 = 2 ^ (k + 1) * q by omega]
      intro hdiv
      rcases hdiv with ⟨a, ha⟩
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := by rw [pow_succ]
      rw [hpow] at ha
      have hcancel : 2 ^ (k + 1) * q = 2 ^ (k + 1) * (2 * a) := by
        simpa [Nat.mul_assoc] using ha
      have hqeq : q = 2 * a :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hcancel
      omega
    exact hnotmore hmore
  omega

-- =========================================================================
-- Section 4 -- unconditional no-infinite-ascent theorem
-- =========================================================================

/-- **Theorem 3.**  Every odd positive `n` has a first non-unit accelerated
    valuation at some step `k <= Nat.log2 (n+1)`.  Consequently a divergent
    trajectory consisting solely of `a_i = 1` steps cannot exist. -/
theorem no_infinite_unit_ascent (n : Nat) (hn : n % 2 = 1) (hnpos : 1 ≤ n) :
    ∃ k, k ≤ Nat.log2 (n + 1) ∧ 2 ≤ v2 (3 * syracuseOrbit n k + 1) := by
  let s : Nat := v2 (n + 1)
  have hs1 : 1 ≤ s := by
    dsimp [s]
    rw [v2_eq_multiplicity]
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) (by omega : n + 1 ≠ 0)).mp
      (by omega : 2 ∣ n + 1)
  have h2s : 2 ^ s ∣ n + 1 := by
    dsimp [s]
    exact v2_dvd (n + 1)
  have hnot2s1 : ¬ 2 ^ (s + 1) ∣ n + 1 := by
    dsimp [s]
    exact not_succ_v2_dvd (by omega : n + 1 ≠ 0)
  let k : Nat := s - 1
  have hks : k + 1 = s := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · have hlog : s ≤ Nat.log2 (n + 1) :=
      (Nat.le_log2 (by omega : n + 1 ≠ 0)).mpr
        (Nat.le_of_dvd (by omega : 0 < n + 1) h2s)
    dsimp [k]
    omega
  · have hall_lt : ∀ i, i < k → v2 (3 * syracuseOrbit n i + 1) = 1 := by
      intro i hi
      exact (unit_ascent_iff_mod n k hn).2 (by rw [hks]; exact h2s) i hi
    have hge1 : 1 ≤ v2 (3 * syracuseOrbit n k + 1) :=
      one_le_v2_three (syracuseOrbit_odd n hn k)
    by_contra hlt
    have hvk : v2 (3 * syracuseOrbit n k + 1) = 1 := by omega
    have hall_s : ∀ i, i < s → v2 (3 * syracuseOrbit n i + 1) = 1 := by
      intro i hi
      by_cases hik : i < k
      · exact hall_lt i hik
      · have hieq : i = k := by
          dsimp [k] at hi hik ⊢
          omega
        subst i
        exact hvk
    exact hnot2s1 ((unit_ascent_iff_mod n s hn).1 hall_s)

end CarryCouplingObstruction
end CollatzAdicBase
