import CollatzAdicBase.CarryBlockRigidity

/-!
# Layer 8 extension: extremal carry numerators and cycle profile obstructions

For a composition `as = [a_0, ..., a_{M-1}]` in positive parts with total sum
`A` and partial sums `A_j = sum_{i<j} a_i`, the carry numerator

    C(as) = sum_{j<M} 3^{M-1-j} 2^{A_j}

is extremal at the two monotone profiles:

* the back-loaded profile `(1, ..., 1, A-M+1)` has `A_j = j` and
  `C_min(M,A) = 3^M - 2^M`;
* the front-loaded profile `(A-M+1, 1, ..., 1)` has `A_0 = 0`,
  `A_j = A-M+j` for `1 <= j < M` and
  `C_max(M,A) = 3^{M-1} + 2^{A-M+1}(3^{M-1} - 2^{M-1})`.

Coupling these bounds with `CarryBlockRigidity.syracuse_cycle_carry_eq`,
`(2^A - 3^M) n_0 = C(as)`, yields the cycle window

    3^M - 2^M <= (2^A - 3^M) n_0 <= C_max(M,A)

and in particular `2^A - 3^M <= C_max(M,A)` since `n_0 >= 1`.  Adjacent
swaps that move valuation mass earlier (and unit shifts `x,y -> x+1,y-1`)
strictly increase `C`, which identifies the extremal profiles.

All results use only core Lean axioms (no `sorryAx`, no custom axioms).
-/

namespace CollatzAdicBase

namespace CarryCycleObstruction

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw
open CarryCouplingObstruction
open CycleExclusion
open CarryBlockRigidity

-- =========================================================================
-- Section 1 -- elementary consequences of positive parts
-- =========================================================================

/-- The head of a positive composition is positive. -/
lemma pos_head {a : Nat} {as : List Nat} (hpos : ∀ x ∈ a :: as, 1 ≤ x) : 1 ≤ a :=
  hpos a (by simp)

/-- The tail of a positive composition is positive. -/
lemma pos_tail {a : Nat} {as : List Nat} (hpos : ∀ x ∈ a :: as, 1 ≤ x) :
    ∀ x ∈ as, 1 ≤ x := by
  intro x hx
  exact hpos x (by simp [hx])

/-- A composition of `M` positive parts has sum at least `M`. -/
lemma length_le_sum_of_pos (as : List Nat) (hpos : ∀ x ∈ as, 1 ≤ x) :
    as.length ≤ as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
      have ha := pos_head (as := as) hpos
      have ht := pos_tail (a := a) hpos
      have ih' := ih ht
      simp only [List.length_cons, List.sum_cons]
      omega

/-- For `a >= 1` one has `2 <= 2^a`. -/
lemma two_le_two_pow_of_pos {a : Nat} (ha : 1 ≤ a) : 2 ≤ 2 ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [pow_succ]
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  nlinarith

-- =========================================================================
-- Section 2 -- the sharp lower bound
-- =========================================================================

/-- Padded form of the lower bound: `3^M <= C(as) + 2^M`.  This is equivalent
    to `3^M - 2^M <= C(as)` and avoids truncated subtraction in the induction. -/
lemma carryNum_min_padded (as : List Nat) (hpos : ∀ x ∈ as, 1 ≤ x) :
    3 ^ as.length ≤ syracuseCarryNum as + 2 ^ as.length := by
  induction as with
  | nil => simp [syracuseCarryNum]
  | cons a as ih =>
      have ha := pos_head (as := as) hpos
      have ht := pos_tail (a := a) hpos
      have ih' := ih ht
      have h2a := two_le_two_pow_of_pos ha
      rw [syracuseCarryNum]
      simp only [List.length_cons]
      rw [pow_succ, pow_succ]
      have hCc : 0 ≤ syracuseCarryNum as := Nat.zero_le _
      have h2L : 0 ≤ 2 ^ as.length := Nat.zero_le _
      nlinarith

/-- **Theorem 1 (minimum).**  For every composition with positive parts,
    `3^M - 2^M <= C(as)`, with equality for `(1,...,1,A-M+1)`. -/
theorem syracuseCarryNum_min_bound (as : List Nat) (hpos : ∀ x ∈ as, 1 ≤ x) :
    3 ^ as.length - 2 ^ as.length ≤ syracuseCarryNum as := by
  have h := carryNum_min_padded as hpos
  rw [Nat.sub_le_iff_le_add]
  simpa [add_comm] using h

-- =========================================================================
-- Section 3 -- the sharp upper bound
-- =========================================================================

/-- Padded form of the upper bound: with `M = as.length`, `A = as.sum`,
    `E = 2^{A-M+1}`, this says
    `C(as) + E * 2^{M-1} <= 3^{M-1} + E * 3^{M-1}`. -/
lemma carryNum_max_padded (as : List Nat) (hpos : ∀ x ∈ as, 1 ≤ x)
    (hne : as ≠ []) :
    syracuseCarryNum as + 2 ^ (as.sum - as.length + 1) * 2 ^ (as.length - 1)
      ≤ 3 ^ (as.length - 1) + 2 ^ (as.sum - as.length + 1) * 3 ^ (as.length - 1) := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
      have ha := pos_head (as := as) hpos
      have ht := pos_tail (a := a) hpos
      by_cases hnil : as = []
      · subst as
        simp [syracuseCarryNum]
      · let L := as.length
        let S := as.sum
        let E := 2 ^ (a + S - L)
        have hSL : L ≤ S := by
          dsimp [L, S]
          exact length_le_sum_of_pos as ht
        have hLpos : 1 ≤ L := by
          dsimp [L]
          exact List.ne_nil_iff_length_pos.mp hnil
        have ih' : syracuseCarryNum as + 2 ^ (S - L + 1) * 2 ^ (L - 1)
              ≤ 3 ^ (L - 1) + 2 ^ (S - L + 1) * 3 ^ (L - 1) := by
          simpa [L, S] using ih ht hnil
        have hexp : (a :: as).sum - (a :: as).length + 1 = a + S - L := by
          dsimp [S, L]
          omega
        have hEexp : a + (S - L + 1) = (a + S - L) + 1 := by omega
        have hE : 2 ^ a * 2 ^ (S - L + 1) = 2 * E := by
          dsimp [E]
          calc
            2 ^ a * 2 ^ (S - L + 1) = 2 ^ (a + (S - L + 1)) := by rw [← pow_add]
            _ = 2 ^ ((a + S - L) + 1) := by rw [hEexp]
            _ = 2 ^ (a + S - L) * 2 := by rw [pow_succ]
            _ = 2 * 2 ^ (a + S - L) := by ring
        have hLpow : 2 * 2 ^ (L - 1) = 2 ^ L := by
          obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
          rw [hL']
          simp [pow_succ, mul_comm]
        have hleft : 2 ^ a * (2 ^ (S - L + 1) * 2 ^ (L - 1)) = E * 2 ^ L := by
          calc
            2 ^ a * (2 ^ (S - L + 1) * 2 ^ (L - 1))
                = (2 ^ a * 2 ^ (S - L + 1)) * 2 ^ (L - 1) := by ring
            _ = (2 * E) * 2 ^ (L - 1) := by rw [hE]
            _ = E * (2 * 2 ^ (L - 1)) := by ring
            _ = E * 2 ^ L := by rw [hLpow]
        have hright : 2 ^ a * (2 ^ (S - L + 1) * 3 ^ (L - 1))
              = (2 * E) * 3 ^ (L - 1) := by
          rw [← mul_assoc, hE]
        have hmul := Nat.mul_le_mul_left (2 ^ a) ih'
        rw [Nat.mul_add, Nat.mul_add, hleft, hright] at hmul
        have haE : 2 ^ a ≤ E := by
          dsimp [E]
          apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
          omega
        have h3pow : 3 ^ L = 3 ^ (L - 1) * 3 := by
          obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
          rw [hL']
          simp [pow_succ, mul_comm]
        have hfinal : 2 ^ a * 3 ^ (L - 1) + (2 * E) * 3 ^ (L - 1) ≤ E * 3 ^ L := by
          rw [h3pow]
          have h3nonneg : 0 ≤ 3 ^ (L - 1) := Nat.zero_le _
          nlinarith
        have hcombined : 2 ^ a * syracuseCarryNum as + E * 2 ^ L ≤ E * 3 ^ L :=
          le_trans hmul hfinal
        rw [hexp]
        simp only [syracuseCarryNum, List.length_cons]
        change 3 ^ L + 2 ^ a * syracuseCarryNum as + E * 2 ^ L
            ≤ 3 ^ L + E * 3 ^ L
        simpa [add_assoc] using Nat.add_le_add_left hcombined (3 ^ L)

/-- **Theorem 2 (maximum).**  For every nonempty composition with positive
    parts and sum `A`, `C(as) <= 3^{M-1} + 2^{A-M+1}(3^{M-1} - 2^{M-1})`,
    with equality for `(A-M+1,1,...,1)`. -/
theorem syracuseCarryNum_max_bound (as : List Nat) (hpos : ∀ x ∈ as, 1 ≤ x)
    (hne : as ≠ []) :
    syracuseCarryNum as ≤
      3 ^ (as.length - 1) +
        2 ^ (as.sum - as.length + 1) * (3 ^ (as.length - 1) - 2 ^ (as.length - 1)) := by
  have hp := carryNum_max_padded as hpos hne
  have hle : 2 ^ (as.length - 1) ≤ 3 ^ (as.length - 1) :=
    Nat.pow_le_pow_left (by norm_num) _
  have hstep := Nat.le_sub_of_add_le hp
  rw [Nat.add_sub_assoc (Nat.mul_le_mul_left (2 ^ (as.sum - as.length + 1)) hle)] at hstep
  rw [← Nat.mul_sub_left_distrib] at hstep
  simpa using hstep

-- =========================================================================
-- Section 4 -- the cycle window
-- =========================================================================

/-- **Theorem 3 (cycle window).**  A periodic Syracuse orbit
    `n_M = n_0 >= 1` with positive valuation vector `as` satisfies

        3^M - 2^M <= (2^A - 3^M) n_0 <= C_max(M,A)

    and hence `2^A - 3^M <= C_max(M,A)`. -/
theorem syracuse_cycle_window (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) (hpos : ∀ x ∈ as, 1 ≤ x) :
    3 ^ as.length - 2 ^ as.length ≤ (2 ^ as.sum - 3 ^ as.length) * n ∧
    (2 ^ as.sum - 3 ^ as.length) * n ≤
      3 ^ (as.length - 1) +
        2 ^ (as.sum - as.length + 1) * (3 ^ (as.length - 1) - 2 ^ (as.length - 1)) ∧
    2 ^ as.sum - 3 ^ as.length ≤
      3 ^ (as.length - 1) +
        2 ^ (as.sum - as.length + 1) * (3 ^ (as.length - 1) - 2 ^ (as.length - 1)) := by
  have hcycle := syracuse_cycle_carry_eq n as hval hcyc hnpos hM
  rcases hcycle with ⟨heq, hgt⟩
  have hne : as ≠ [] := by intro hnil; subst as; simp at hM
  have hmin := syracuseCarryNum_min_bound as hpos
  have hmax := syracuseCarryNum_max_bound as hpos hne
  constructor
  · rw [heq]
    exact hmin
  · constructor
    · rw [heq]
      exact hmax
    · have hcoefpos : 0 < 2 ^ as.sum - 3 ^ as.length := Nat.sub_pos_iff_lt.mpr hgt
      have hcoefle : 2 ^ as.sum - 3 ^ as.length ≤ (2 ^ as.sum - 3 ^ as.length) * n :=
        Nat.le_mul_of_pos_right _ hnpos
      exact le_trans hcoefle (le_trans (by rw [heq]) hmax)

-- =========================================================================
-- Section 5 -- strict swap monotonicity and extremal profiles
-- =========================================================================

/-- Base case of swap monotonicity: for `x < y`,
    `C(x :: y :: t) < C(y :: x :: t)`. -/
lemma swap_head_strict (x y : Nat) (t : List Nat) (hxy : x < y) :
    syracuseCarryNum (x :: y :: t) < syracuseCarryNum (y :: x :: t) := by
  have hpow : 2 ^ x < 2 ^ y := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hxy
  have h3pos : 0 < 3 ^ t.length := by positivity
  simp only [syracuseCarryNum, List.length_cons]
  nlinarith

/-- **Theorem 4 (strict swap monotonicity).**  Moving a larger valuation
    earlier across an adjacent smaller one strictly increases the carry
    numerator.  A prefix `p` and tail `t` are arbitrary. -/
theorem syracuseCarryNum_swap_strict_mono (p t : List Nat) {x y : Nat} (hxy : x < y) :
    syracuseCarryNum (p ++ (x :: y :: t)) < syracuseCarryNum (p ++ (y :: x :: t)) := by
  induction p with
  | nil => simpa using swap_head_strict x y t hxy
  | cons a p ih =>
      change 3 ^ (p ++ (x :: y :: t)).length + 2 ^ a * syracuseCarryNum (p ++ (x :: y :: t)) <
        3 ^ (p ++ (y :: x :: t)).length + 2 ^ a * syracuseCarryNum (p ++ (y :: x :: t))
      have hlen : (p ++ (x :: y :: t)).length = (p ++ (y :: x :: t)).length := by simp
      rw [hlen]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih (k := 2 ^ a) (by positivity)) _

/-- Base case of unit-shift monotonicity: `(x,y) -> (x+1,y-1)` for `y >= 2`. -/
lemma shift_head_strict (x y : Nat) (t : List Nat) (hy : 2 ≤ y) :
    syracuseCarryNum (x :: y :: t) < syracuseCarryNum ((x + 1) :: (y - 1) :: t) := by
  have hpow : 2 ^ x < 2 ^ (x + 1) := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega)
  have htpool : 2 ^ (x + 1) * 2 ^ (y - 1) = 2 ^ x * 2 ^ y := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h3pos : 0 < 3 ^ t.length := by positivity
  simp only [syracuseCarryNum, List.length_cons]
  nlinarith

/-- **Theorem 5 (strict unit-shift monotonicity).**  Shifting one unit of
    valuation from a later part to an earlier one (keeping total sum fixed)
    strictly increases the carry numerator. -/
theorem syracuseCarryNum_shift_unit_strict_mono (p t : List Nat) {x y : Nat} (hy : 2 ≤ y) :
    syracuseCarryNum (p ++ (x :: y :: t)) <
      syracuseCarryNum (p ++ ((x + 1) :: (y - 1) :: t)) := by
  induction p with
  | nil => simpa using shift_head_strict x y t hy
  | cons a p ih =>
      change 3 ^ (p ++ (x :: y :: t)).length + 2 ^ a * syracuseCarryNum (p ++ (x :: y :: t)) <
        3 ^ (p ++ ((x + 1) :: (y - 1) :: t)).length +
          2 ^ a * syracuseCarryNum (p ++ ((x + 1) :: (y - 1) :: t))
      have hlen : (p ++ (x :: y :: t)).length = (p ++ ((x + 1) :: (y - 1) :: t)).length := by simp
      rw [hlen]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih (k := 2 ^ a) (by positivity)) _

/-- The back-loaded profile `(1,...,1,A-M+1)` attains `3^M - 2^M`. -/
lemma carryNum_backloaded_closed (M A : Nat) (hM : 1 ≤ M) (hMA : M ≤ A) :
    syracuseCarryNum (List.replicate (M - 1) 1 ++ [A - M + 1]) = 3 ^ M - 2 ^ M := by
  induction M generalizing A with
  | zero => omega
  | succ M ih =>
      by_cases hM0 : M = 0
      · subst M
        simp [syracuseCarryNum]
      · have hMpos : 1 ≤ M := by omega
        have hA' : M ≤ A - 1 := by omega
        have hrep : List.replicate M 1 = 1 :: List.replicate (M - 1) 1 := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega]
          rw [List.replicate_succ]
        rw [show M + 1 - 1 = M by omega, hrep]
        have hlast : A - (M + 1) + 1 = (A - 1) - M + 1 := by omega
        rw [hlast]
        simp only [List.cons_append]
        rw [syracuseCarryNum]
        have hlen : (List.replicate (M - 1) 1 ++ [(A - 1) - M + 1]).length = M := by
          simp
          omega
        rw [hlen, ih (A - 1) hMpos hA']
        simp only [pow_one]
        have h3succ : 3 ^ (M + 1) = 3 ^ M * 3 := by rw [pow_succ]
        have h2succ : 2 ^ (M + 1) = 2 ^ M * 2 := by rw [pow_succ]
        rw [h3succ, h2succ]
        have hle : 2 ^ M ≤ 3 ^ M := Nat.pow_le_pow_left (by norm_num) M
        omega

/-- The front-loaded profile `(A-M+1,1,...,1)` attains `C_max(M,A)`. -/
lemma carryNum_frontloaded_closed (M A : Nat) (_hM : 1 ≤ M) (_hMA : M ≤ A) :
    syracuseCarryNum ((A - M + 1) :: List.replicate (M - 1) 1) =
      3 ^ (M - 1) + 2 ^ (A - M + 1) * (3 ^ (M - 1) - 2 ^ (M - 1)) := by
  rw [syracuseCarryNum]
  simp only [List.length_replicate]
  rw [syracuseCarryNum_replicate_one]

-- =========================================================================
-- Section 6 -- axiom audit
-- =========================================================================

#print axioms pos_head
#print axioms pos_tail
#print axioms length_le_sum_of_pos
#print axioms two_le_two_pow_of_pos
#print axioms carryNum_min_padded
#print axioms syracuseCarryNum_min_bound
#print axioms carryNum_max_padded
#print axioms syracuseCarryNum_max_bound
#print axioms syracuse_cycle_window
#print axioms swap_head_strict
#print axioms syracuseCarryNum_swap_strict_mono
#print axioms shift_head_strict
#print axioms syracuseCarryNum_shift_unit_strict_mono
#print axioms carryNum_backloaded_closed
#print axioms carryNum_frontloaded_closed

end CarryCycleObstruction
end CollatzAdicBase
