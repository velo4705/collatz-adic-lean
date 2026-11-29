import CollatzAdicBase.CarryCouplingObstruction
import CollatzAdicBase.CycleExclusion

/-!
# Layer 8 extension: M-step valuation-block carry propagation

This module extends `CarryCouplingObstruction` from pure unit-ascent runs
(`a_i = 1` for all `i`) to an arbitrary composition of positive valuations
`as = [a_0, ..., a_{M-1}]` with partial sums `A_j = sum_{i<j} a_i`.

The carry numerator is

    C(as) = sum_{j<M} 3^{M-1-j} 2^{A_j},

encoded by the recursion `C([]) = 0`, `C(a::as) = 3^{|as|} + 2^a C(as)`
(this is `SyracuseLogDrift.syracuseT`).  The exact affine Syracuse identity

    2^{A_M} n_M = 3^M n_0 + C(as)

already exists as `SyracuseLogDrift.syracuse_identity`; we restate it in the
`C`/`A_M` vocabulary and draw its rigidity consequences.

Main results (all with core Lean axioms only):

* `syracuse_block_affine` -- the exact M-step affine identity;
* `syracuse_carry_unit_specialization` -- `C(1^k) = 3^k - 2^k` and the
  recovery of `syracuse_unit_step_iterate`;
* `syracuse_block_residue_unique` -- two odd integers with the same
  valuation prefix are congruent modulo `2^{A_M+1}`;
* `syracuse_cycle_carry_eq` -- a periodic orbit forces
  `(2^{A_M} - 3^M) n_0 = C(as)` and `2^{A_M} > 3^M`.

**Correction to the brief.**  The brief's additional strict estimate
`C/(2^A-3^M) < (3/2)^M/(2^{A-M}-(3/2)^M) = 3^M/(2^A-3^M)` is equivalent to
`C < 3^M` and is false: for `as = [2,2,2]` one has `A=6`, `M=3`,
`C=37 > 27 = 3^3`, and the trivial cycle `n_0 = 1` realizes it.
`analysis/carry_block_rigidity.py` records this and verifies the correct
estimate `C <= 2^{A+1}((3/2)^M - 1)`, obtained from `A_j <= A-(M-1-j)`.
-/

namespace CollatzAdicBase

namespace CarryBlockRigidity

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw
open CarryCouplingObstruction
open CycleExclusion

-- =========================================================================
-- Section 1 -- the carry numerator
-- =========================================================================

/-- The exact carry numerator of a valuation block:
    `C([]) = 0`, `C(a::as) = 3^{|as|} + 2^a C(as)`, i.e.
    `C(as) = sum_{j<M} 3^{M-1-j} 2^{A_j}`. -/
def syracuseCarryNum : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ a * syracuseCarryNum as

/-- `syracuseCarryNum` is the carry sum `syracuseT` of `SyracuseLogDrift`. -/
lemma syracuseCarryNum_eq_syracuseT (as : List Nat) :
    syracuseCarryNum as = syracuseT as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [syracuseCarryNum, syracuseT, ih]

/-- The carry numerator is positive on a nonempty valuation block. -/
lemma syracuseCarryNum_pos (as : List Nat) (hne : as ≠ []) :
    0 < syracuseCarryNum as := by
  cases as with
  | nil => contradiction
  | cons a as =>
      simp [syracuseCarryNum]

-- =========================================================================
-- Section 2 -- the exact M-step affine identity
-- =========================================================================

/-- **Theorem 1.**  Along a valid valuation prefix `as`, with `A_M = as.sum`
    and `M = as.length`,

        n_M * 2^{A_M} = 3^M n_0 + C(as). -/
theorem syracuse_block_affine (n : Nat) (as : List Nat) (hval : ValSeq n as) :
    syracuseOrbit n as.length * 2 ^ as.sum = 3 ^ as.length * n + syracuseCarryNum as := by
  have h := syracuse_identity n as hval
  rw [syracuseA_length] at h
  simpa [syracuseCarryNum_eq_syracuseT] using h

-- =========================================================================
-- Section 3 -- unit-ascent specialization
-- =========================================================================

/-- The carry numerator of `k` unit steps is `3^k - 2^k`. -/
lemma syracuseCarryNum_replicate_one (k : Nat) :
    syracuseCarryNum (List.replicate k 1) = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [syracuseCarryNum]
  | succ k ih =>
      rw [List.replicate_succ, syracuseCarryNum]
      simp only [List.length_replicate]
      rw [ih]
      have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have h3 : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
      rw [h3, h2]
      omega

/-- Build a `ValSeq` of unit valuations from the pointwise prefix condition. -/
lemma valSeq_of_prefix_ones (n k : Nat) (hnodd : n % 2 = 1)
    (hpre : ∀ i, i < k → v2 (3 * syracuseOrbit n i + 1) = 1) :
    ValSeq n (List.replicate k 1) := by
  induction k generalizing n with
  | zero => simp [ValSeq]
  | succ k ih =>
      rw [List.replicate_succ]
      simp only [ValSeq]
      constructor
      · simpa [syracuseOrbit] using hpre 0 (by omega)
      · apply ih (syracuseStep n) (syracuseStep_odd n)
        intro i hi
        have h' := hpre (i + 1) (by omega)
        simpa [syracuseOrbit_succ] using h'

/-- The unit-ascent endpoint, recovered from the general affine law.  For
    `n_0 = 2^{k+1} q - 1` with `q >= 1`, the `k`-th iterate is
    `n_k = 2 * 3^k * q - 1`. -/
theorem syracuse_carry_unit_iterate_end (k q : Nat) (hq : 1 ≤ q) :
    syracuseOrbit (2 ^ (k + 1) * q - 1) k = 2 * 3 ^ k * q - 1 := by
  let n0 : Nat := 2 ^ (k + 1) * q - 1
  have hprod : 2 ≤ 2 ^ (k + 1) * q := by
    have hp : 2 ≤ 2 ^ (k + 1) := by
      have hle : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using hle
    exact Nat.mul_le_mul hp hq
  have hn0eq : n0 + 1 = 2 ^ (k + 1) * q := by dsimp [n0]; omega
  have hpow2dvd : 2 ∣ 2 ^ (k + 1) := by
    refine ⟨2 ^ k, ?_⟩
    rw [pow_succ]
    ring
  have hXdvd : 2 ∣ 2 ^ (k + 1) * q := dvd_mul_of_dvd_left hpow2dvd q
  have hnodd : n0 % 2 = 1 := by
    have hcases : n0 % 2 = 0 ∨ n0 % 2 = 1 := by
      have hlt := Nat.mod_lt n0 (by norm_num : 0 < 2)
      omega
    rcases hcases with h0 | h1
    · have hdvdn0 : 2 ∣ n0 := Nat.dvd_iff_mod_eq_zero.mpr h0
      have hXdvd' : 2 ∣ n0 + 1 := by simpa [hn0eq] using hXdvd
      have hdvd1 : 2 ∣ 1 := by
        have hsub : 2 ∣ (n0 + 1) - n0 := Nat.dvd_sub hXdvd' hdvdn0
        simp at hsub
      norm_num at hdvd1
    · exact h1
  have hpre : ∀ i, i < k → v2 (3 * syracuseOrbit n0 i + 1) = 1 :=
    (unit_ascent_iff_mod n0 k hnodd).2 ⟨q, hn0eq⟩
  have hval : ValSeq n0 (List.replicate k 1) :=
    valSeq_of_prefix_ones n0 k hnodd hpre
  have h := syracuse_block_affine n0 (List.replicate k 1) hval
  simp [List.sum_replicate, syracuseCarryNum_replicate_one] at h
  have hlepow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hrewrite : 3 ^ k * n0 + (3 ^ k - 2 ^ k) = 2 ^ k * (2 * 3 ^ k * q - 1) := by
    dsimp [n0]
    have hX : 1 ≤ 2 ^ (k + 1) * q := by omega
    have hlemul : 3 ^ k ≤ 3 ^ k * (2 ^ (k + 1) * q) :=
      Nat.le_mul_of_pos_right (3 ^ k) (by omega)
    have hpow : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by
      rw [pow_succ]
      ring
    calc
      3 ^ k * (2 ^ (k + 1) * q - 1) + (3 ^ k - 2 ^ k)
          = (3 ^ k * (2 ^ (k + 1) * q) - 3 ^ k) + (3 ^ k - 2 ^ k) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      _ = 3 ^ k * (2 ^ (k + 1) * q) - 2 ^ k := by omega
      _ = 3 ^ k * (2 * (2 ^ k * q)) - 2 ^ k := by rw [hpow]
      _ = 2 ^ k * (2 * 3 ^ k * q) - 2 ^ k := by ring_nf
      _ = 2 ^ k * (2 * 3 ^ k * q - 1) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hrewrite] at h
  have hkpos : 0 < 2 ^ k := by positivity
  have h' : 2 ^ k * syracuseOrbit n0 k = 2 ^ k * (2 * 3 ^ k * q - 1) := by
    calc
      2 ^ k * syracuseOrbit n0 k = syracuseOrbit n0 k * 2 ^ k := by rw [mul_comm]
      _ = 2 ^ k * (2 * 3 ^ k * q - 1) := h
  exact Nat.eq_of_mul_eq_mul_left hkpos h'

/-- **Theorem 2 (unit specialization).**  Both the carry identity
    `C(1^k) = 3^k - 2^k` and the original unit-ascent iterate formula
    are recovered as the `a = (1,...,1)` case of the block law. -/
theorem syracuse_carry_unit_specialization (k q : Nat) (hq : 1 ≤ q) :
    syracuseCarryNum (List.replicate k 1) = 3 ^ k - 2 ^ k ∧
    syracuseOrbit (2 ^ (k + 1) * q - 1) k = 2 * 3 ^ k * q - 1 := by
  exact ⟨syracuseCarryNum_replicate_one k, syracuse_carry_unit_iterate_end k q hq⟩

-- =========================================================================
-- Section 4 -- exact residue-class rigidity for a valuation block
-- =========================================================================

/-- The congruence `2^A * t ≡ 2^A [MOD 2^{A+1}]` for every odd `t`. -/
lemma two_pow_mul_odd_modEq (A t : Nat) (ht : t % 2 = 1) :
    2 ^ A * t ≡ 2 ^ A [MOD 2 ^ (A + 1)] := by
  have hdec : t = 2 * (t / 2) + 1 := by
    have hd := Nat.div_add_mod t 2
    omega
  rw [hdec]
  have heq : 2 ^ A * (2 * (t / 2) + 1) = 2 ^ A + (t / 2) * 2 ^ (A + 1) := by
    rw [pow_succ]
    ring_nf
  rw [heq]
  simp

/-- **Theorem 3 (Exact Residue-Class Rigidity).**  Two odd integers whose
    first `M` accelerated valuations are the same composition `as` must be
    congruent modulo `2^{A_M+1}`.  Equivalently, the composition `as`
    determines a single odd residue class modulo `2^{A_M+1}`. -/
theorem syracuse_block_residue_unique (n m : Nat) (as : List Nat)
    (hnodd : n % 2 = 1) (hmodd : m % 2 = 1)
    (hvaln : ValSeq n as) (hvalm : ValSeq m as) :
    n ≡ m [MOD 2 ^ (as.sum + 1)] := by
  let A := as.sum
  let M := as.length
  let C := syracuseCarryNum as
  have hnendodd : syracuseOrbit n M % 2 = 1 := by
    simpa [M] using syracuseOrbit_odd n hnodd M
  have hmendodd : syracuseOrbit m M % 2 = 1 := by
    simpa [M] using syracuseOrbit_odd m hmodd M
  have han : 2 ^ A * syracuseOrbit n M = 3 ^ M * n + C := by
    have h := syracuse_block_affine n as hvaln
    simpa [A, M, C, mul_comm] using h
  have ham : 2 ^ A * syracuseOrbit m M = 3 ^ M * m + C := by
    have h := syracuse_block_affine m as hvalm
    simpa [A, M, C, mul_comm] using h
  have hcongn : 3 ^ M * n + C ≡ 2 ^ A [MOD 2 ^ (A + 1)] := by
    rw [← han]
    exact two_pow_mul_odd_modEq A (syracuseOrbit n M) hnendodd
  have hcongm : 3 ^ M * m + C ≡ 2 ^ A [MOD 2 ^ (A + 1)] := by
    rw [← ham]
    exact two_pow_mul_odd_modEq A (syracuseOrbit m M) hmendodd
  have hmul : 3 ^ M * n ≡ 3 ^ M * m [MOD 2 ^ (A + 1)] :=
    (hcongn.trans hcongm.symm).add_right_cancel' C
  have hcop : Nat.Coprime (2 ^ (A + 1)) (3 ^ M) :=
    Nat.Coprime.pow (A + 1) M (by decide : Nat.Coprime 2 3)
  have hres : n ≡ m [MOD 2 ^ (A + 1)] :=
    Nat.ModEq.cancel_left_of_coprime hcop hmul
  simpa [A] using hres

/-- The unique residue class is determined by `3^M r + C ≡ 2^A (mod 2^{A+1})`.
    Any two odd numbers satisfying this congruence are congruent. -/
lemma block_residue_characterization (n m : Nat) (as : List Nat)
    (hn : 3 ^ as.length * n + syracuseCarryNum as ≡ 2 ^ as.sum [MOD 2 ^ (as.sum + 1)])
    (hm : 3 ^ as.length * m + syracuseCarryNum as ≡ 2 ^ as.sum [MOD 2 ^ (as.sum + 1)]) :
    n ≡ m [MOD 2 ^ (as.sum + 1)] := by
  have hmul : 3 ^ as.length * n ≡ 3 ^ as.length * m
      [MOD 2 ^ (as.sum + 1)] :=
    (hn.trans hm.symm).add_right_cancel' (syracuseCarryNum as)
  have hcop : Nat.Coprime (2 ^ (as.sum + 1)) (3 ^ as.length) :=
    Nat.Coprime.pow (as.sum + 1) as.length (by decide : Nat.Coprime 2 3)
  exact Nat.ModEq.cancel_left_of_coprime hcop hmul

-- =========================================================================
-- Section 5 -- the carry-cycle congruence
-- =========================================================================

/-- **Theorem 4.**  If the accelerated orbit is periodic with valuation
    block `as`, then `(2^{A_M} - 3^M) n_0 = C(as)` and `2^{A_M} > 3^M`. -/
theorem syracuse_cycle_carry_eq (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) :
    (2 ^ as.sum - 3 ^ as.length) * n = syracuseCarryNum as ∧
      2 ^ as.sum > 3 ^ as.length := by
  let A := as.sum
  let M := as.length
  let C := syracuseCarryNum as
  have hposC : 0 < C := by
    dsimp [C]
    exact syracuseCarryNum_pos as (by intro hnil; subst as; simp at hM)
  have haff : 2 ^ A * n = 3 ^ M * n + C := by
    have h := syracuse_block_affine n as hval
    simpa [A, M, C, hcyc, mul_comm] using h
  have hlepow : 3 ^ M ≤ 2 ^ A := by
    by_contra hnot
    have hgt : 2 ^ A < 3 ^ M := by omega
    have hmul_lt : 2 ^ A * n < 3 ^ M * n := Nat.mul_lt_mul_of_pos_right hgt hnpos
    omega
  have hmul : (2 ^ A - 3 ^ M) * n + 3 ^ M * n = 2 ^ A * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hlepow]
  have heq : (2 ^ A - 3 ^ M) * n = C := by omega
  have hcoefpos : 0 < 2 ^ A - 3 ^ M := by
    by_contra hnot
    have hzero : 2 ^ A - 3 ^ M = 0 := by omega
    rw [hzero] at heq
    simp at heq
    omega
  constructor
  · simpa [A, M, C] using heq
  · simpa [A, M] using (Nat.sub_pos_iff_lt.mp hcoefpos)

-- =========================================================================
-- Section 6 -- axiom audit
-- =========================================================================

#print axioms syracuseCarryNum_eq_syracuseT
#print axioms syracuseCarryNum_pos
#print axioms syracuse_block_affine
#print axioms syracuseCarryNum_replicate_one
#print axioms valSeq_of_prefix_ones
#print axioms syracuse_carry_unit_iterate_end
#print axioms syracuse_carry_unit_specialization
#print axioms two_pow_mul_odd_modEq
#print axioms syracuse_block_residue_unique
#print axioms block_residue_characterization
#print axioms syracuse_cycle_carry_eq

end CarryBlockRigidity
end CollatzAdicBase
