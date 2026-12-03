import CollatzAdicBase.OrbitProductBound

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# 1-Circuit (Single-Peak) Cycle Obstruction (Paper 19)

A **1-circuit** valuation composition is `a = (1^k, b) = replicate k 1 ++ [b]`
with `k >= 1`, `b >= 2`: `k` unit ascents followed by one descent of
valuation `b`.  Its length is `M = k+1 >= 2` and its total valuation is
`A = k+b = M + (b-1)`.

Along a periodic Syracuse orbit with valuation block `a` the exact affine law
`2^A n_M = 3^M n_0 + C(a)` and the periodicity `n_M = n_0` give
`(2^A - 3^M) n_0 = C(a)`.  For a 1-circuit:

* **Exact carry collapse.** `C(1^k, b) = 3^M - 2^M` for *every* `b >= 2`.
  Every 1-circuit therefore realizes the extremal minimum `C_min(M,A)` of
  `CarryCycleObstruction` identically.
* **Exact 2-adic factorization.**
  `(2^A - 3^M)(n_0+1) = 2^M (2^(b-1)-1)`.  The coefficient `2^A - 3^M` is
  odd, so `2^M ∣ (n_0+1)`: write `n_0 = 2^M u - 1`, `u >= 1`.  Cancelling
  `2^M` gives `(2^A - 3^M) u = 2^(b-1)-1 < 2^(A-M)`.
* **Razor-thin exponential squeeze.** Because `u >= 1`,
  `3^M < 2^A` and `(2^M-1) 2^A < 2^M 3^M`, i.e.
  `1 < 2^A/3^M < 2^M/(2^M-1)`.  This necessary condition is independent of
  `n_0`, `b` and `A` beyond the stated window and holds for **every** `M >= 2`.
* **Kernel obstruction through `M = 100`.**  No integer `A` satisfies both
  inequalities for any `2 <= M <= 100`; `no_one_circuit_cycle_up_to_M100`
  proves this with `by decide`, with no enumeration of starting values `n_0`.

All theorems use only Lean's core axioms: no `sorry`, no custom axioms.
The exact Python verification is in `analysis/circuit_cycle_obstruction.py`,
with output `artifacts/circuit_cycle_obstruction.json`.
-/

namespace CollatzAdicBase

namespace CircuitCycleObstruction

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw
open CycleExclusion
open CarryCouplingObstruction
open CarryBlockRigidity
open CarryCycleObstruction
open DiophantineCycleGap
open ConvergentCycleExclusion
open OrbitProductBound

-- =========================================================================
-- Section 1 -- the 1-circuit composition and its exact carry collapse
-- =========================================================================

/-- The single-peak composition: `k` unit ascents followed by one descent `b`. -/
def oneCircuit (k b : Nat) : List Nat := List.replicate k 1 ++ [b]

@[simp] lemma oneCircuit_length (k b : Nat) : (oneCircuit k b).length = k + 1 := by
  simp [oneCircuit]

@[simp] lemma oneCircuit_sum (k b : Nat) : (oneCircuit k b).sum = k + b := by
  simp [oneCircuit]

/-- Appending one final valuation `b` to a block `as`:
    `C(as ++ [b]) = 3 C(as) + 2^{sum as}` (the new block length is `|as|+1`). -/
lemma syracuseCarryNum_append_singleton (as : List Nat) (b : Nat) :
    syracuseCarryNum (as ++ [b]) = 3 * syracuseCarryNum as + 2 ^ as.sum := by
  induction as with
  | nil => simp [syracuseCarryNum]
  | cons a as ih =>
      simp [syracuseCarryNum, List.length_append, ih]
      rw [pow_succ, pow_add]
      ring

/-- **Theorem 1 (exact 1-circuit carry collapse).**  For every `k >= 1`,
    `b >= 2`, `C(1^k, b) = 3^(k+1) - 2^(k+1) = 3^M - 2^M`: the descent
    valuation `b` does not enter the carry numerator at all. -/
theorem syracuseCarryNum_one_circuit (k b : Nat) :
    syracuseCarryNum (oneCircuit k b) = 3 ^ (k + 1) - 2 ^ (k + 1) := by
  rw [oneCircuit, syracuseCarryNum_append_singleton, List.sum_replicate,
    syracuseCarryNum_replicate_one]
  rw [nsmul_eq_mul, Nat.mul_one]
  have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  calc
    3 * (3 ^ k - 2 ^ k) + 2 ^ k = 3 * 3 ^ k - 3 * 2 ^ k + 2 ^ k := by
      rw [Nat.mul_sub_left_distrib]
    _ = 3 * 3 ^ k - 2 * 2 ^ k := by omega
    _ = 3 ^ (k + 1) - 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; ring

-- =========================================================================
-- Section 2 -- exact factorization of a closed 1-circuit orbit
-- =========================================================================

/-- The cycle carry equation specialized to a 1-circuit:
    `(2^A - 3^M) n = 3^M - 2^M` and `2^A > 3^M`. -/
lemma one_circuit_cycle_carry_eq (n k b : Nat) (hk : 1 ≤ k)
    (hval : ValSeq n (oneCircuit k b))
    (hcyc : syracuseOrbit n (k + 1) = n) (hnpos : 0 < n) :
    (2 ^ (k + b) - 3 ^ (k + 1)) * n = 3 ^ (k + 1) - 2 ^ (k + 1) ∧
      2 ^ (k + b) > 3 ^ (k + 1) := by
  have hcyc' : syracuseOrbit n (oneCircuit k b).length = n := by
    simpa using hcyc
  have hM : 1 ≤ (oneCircuit k b).length := by simp [hk]
  have h := syracuse_cycle_carry_eq n (oneCircuit k b) hval hcyc' hnpos hM
  constructor
  · simpa [syracuseCarryNum_one_circuit] using h.1
  · simpa using h.2

/-- **Theorem 2 (exact 2-adic factorization).**  A periodic 1-circuit orbit
    satisfies `(2^A - 3^M)(n+1) = 2^M (2^(b-1)-1)`. -/
theorem one_circuit_cycle_factorization (n k b : Nat) (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hval : ValSeq n (oneCircuit k b))
    (hcyc : syracuseOrbit n (k + 1) = n) (hnpos : 0 < n) :
    (2 ^ (k + b) - 3 ^ (k + 1)) * (n + 1) =
      2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by
  have hc := one_circuit_cycle_carry_eq n k b hk hval hcyc hnpos
  have hle : 3 ^ (k + 1) ≤ 2 ^ (k + b) := Nat.le_of_lt hc.2
  have hle2 : 2 ^ (k + 1) ≤ 2 ^ (k + b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle3 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) :=
    Nat.pow_le_pow_left (by norm_num) (k + 1)
  calc
    (2 ^ (k + b) - 3 ^ (k + 1)) * (n + 1)
        = (2 ^ (k + b) - 3 ^ (k + 1)) * n + (2 ^ (k + b) - 3 ^ (k + 1)) := by ring
    _ = (3 ^ (k + 1) - 2 ^ (k + 1)) + (2 ^ (k + b) - 3 ^ (k + 1)) := by rw [hc.1]
    _ = 2 ^ (k + b) - 2 ^ (k + 1) := by omega
    _ = 2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by
      have hexp : k + b = (k + 1) + (b - 1) := by omega
      rw [hexp, pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]

/-- The coefficient `2^A - 3^M` is odd (`A >= 1`, `M >= 1`): an even number
    minus an odd number. -/
lemma one_circuit_coefficient_odd (k b : Nat) (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hgt : 3 ^ (k + 1) < 2 ^ (k + b)) :
    Odd (2 ^ (k + b) - 3 ^ (k + 1)) := by
  have hle : 3 ^ (k + 1) ≤ 2 ^ (k + b) := Nat.le_of_lt hgt
  have h2even : ∃ t : Nat, 2 ^ (k + b) = 2 * t := by
    have hexp : (k + b - 1) + 1 = k + b := by omega
    refine ⟨2 ^ (k + b - 1), ?_⟩
    calc
      2 ^ (k + b) = 2 ^ ((k + b - 1) + 1) := by rw [hexp]
      _ = 2 * 2 ^ (k + b - 1) := by rw [pow_succ']
  have h3odd : ∃ s : Nat, 3 ^ (k + 1) = 2 * s + 1 := by
    rcases (show Odd (3 ^ (k + 1)) from (show Odd 3 by norm_num).pow) with ⟨s, hs⟩
    exact ⟨s, hs⟩
  rcases h2even with ⟨t, ht⟩
  rcases h3odd with ⟨s, hs⟩
  refine ⟨t - s - 1, ?_⟩
  omega

/-- **Theorem 3 (2-adic divisibility).**  `2^M ∣ (n+1)`, using the oddness of
    `2^A - 3^M` and `Nat.Coprime.dvd_of_dvd_mul_left`. -/
theorem one_circuit_two_pow_dvd (n k b : Nat) (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hval : ValSeq n (oneCircuit k b))
    (hcyc : syracuseOrbit n (k + 1) = n) (hnpos : 0 < n) :
    2 ^ (k + 1) ∣ n + 1 := by
  have hc := one_circuit_cycle_carry_eq n k b hk hval hcyc hnpos
  have hodd : Odd (2 ^ (k + b) - 3 ^ (k + 1)) :=
    one_circuit_coefficient_odd k b hk hb hc.2
  have hcop : Nat.Coprime (2 ^ (k + 1)) (2 ^ (k + b) - 3 ^ (k + 1)) :=
    (Nat.coprime_two_left.mpr hodd).pow_left (k + 1)
  apply hcop.dvd_of_dvd_mul_left
  rw [one_circuit_cycle_factorization n k b hk hb hval hcyc hnpos]
  exact dvd_mul_right (2 ^ (k + 1)) (2 ^ (b - 1) - 1)

-- =========================================================================
-- Section 3 -- the razor-thin exponential squeeze
-- =========================================================================

/-- `(2^{b-1}-1) >= 1` for `b >= 2`. -/
lemma one_pow_sub_one_pos (b : Nat) (hb : 2 ≤ b) : 1 ≤ 2 ^ (b - 1) - 1 := by
  have hle : 2 ^ 1 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hle ⊢
  omega

/-- If a 1-circuit cycle exists, its exponent `A = k+b` satisfies the squeeze
    `3^M < 2^A` and `(2^M-1) 2^A < 2^M 3^M`.  This is unconditional in `M`:
    it holds for every `M = k+1 >= 2` and every starting value `n`. -/
theorem one_circuit_exponential_squeeze (n k b : Nat) (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hval : ValSeq n (oneCircuit k b))
    (hcyc : syracuseOrbit n (k + 1) = n) (hnpos : 0 < n) :
    3 ^ (k + 1) < 2 ^ (k + b) ∧
      (2 ^ (k + 1) - 1) * 2 ^ (k + b) < 2 ^ (k + 1) * 3 ^ (k + 1) := by
  have hfac := one_circuit_cycle_factorization n k b hk hb hval hcyc hnpos
  have hdvd := one_circuit_two_pow_dvd n k b hk hb hval hcyc hnpos
  rcases hdvd with ⟨u, hu⟩
  have hu1 : 1 ≤ u := by
    by_contra hnot
    have hzero : u = 0 := by omega
    rw [hzero, mul_zero] at hu
    omega
  have hpowMpos : 0 < 2 ^ (k + 1) := by positivity
  have hDu : (2 ^ (k + b) - 3 ^ (k + 1)) * u = 2 ^ (b - 1) - 1 := by
    apply Nat.eq_of_mul_eq_mul_left hpowMpos
    calc
      2 ^ (k + 1) * ((2 ^ (k + b) - 3 ^ (k + 1)) * u)
          = (2 ^ (k + b) - 3 ^ (k + 1)) * (2 ^ (k + 1) * u) := by ring
      _ = (2 ^ (k + b) - 3 ^ (k + 1)) * (n + 1) := by rw [hu]
      _ = 2 ^ (k + 1) * (2 ^ (b - 1) - 1) := hfac
  have hRpos : 1 ≤ 2 ^ (b - 1) - 1 := one_pow_sub_one_pos b hb
  have hDpos : 0 < 2 ^ (k + b) - 3 ^ (k + 1) := by
    by_contra hnot
    have hzero : 2 ^ (k + b) - 3 ^ (k + 1) = 0 := by omega
    rw [hzero, zero_mul] at hDu
    omega
  have h3lt2 : 3 ^ (k + 1) < 2 ^ (k + b) := Nat.sub_pos_iff_lt.mp hDpos
  have hle : 3 ^ (k + 1) ≤ 2 ^ (k + b) := Nat.le_of_lt h3lt2
  have hDle : 2 ^ (k + b) - 3 ^ (k + 1) ≤ 2 ^ (b - 1) - 1 := by
    calc
      2 ^ (k + b) - 3 ^ (k + 1) ≤ (2 ^ (k + b) - 3 ^ (k + 1)) * u :=
        Nat.le_mul_of_pos_right _ (by omega)
      _ = 2 ^ (b - 1) - 1 := hDu
  have hDlt : 2 ^ (k + b) - 3 ^ (k + 1) < 2 ^ (b - 1) := by omega
  have hmul2 : (2 ^ (k + b) - 3 ^ (k + 1)) * 2 ^ (k + 1) < 2 ^ (k + b) := by
    have htmp := Nat.mul_lt_mul_of_pos_right hDlt hpowMpos
    have hexp : (b - 1) + (k + 1) = k + b := by omega
    rw [← pow_add, hexp] at htmp
    simpa [mul_comm] using htmp
  have hDadd : (2 ^ (k + b) - 3 ^ (k + 1)) + 3 ^ (k + 1) = 2 ^ (k + b) :=
    Nat.sub_add_cancel hle
  have hEq1 : 2 ^ (k + b) * 2 ^ (k + 1) =
      (2 ^ (k + b) - 3 ^ (k + 1)) * 2 ^ (k + 1) + 3 ^ (k + 1) * 2 ^ (k + 1) := by
    have h := congrArg (fun x : Nat => x * 2 ^ (k + 1)) hDadd.symm
    simpa [add_mul] using h
  have h2Mdecomp : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
    have : 0 < 2 ^ (k + 1) := by positivity
    omega
  have hEq2 : 2 ^ (k + b) * 2 ^ (k + 1) =
      2 ^ (k + b) * (2 ^ (k + 1) - 1) + 2 ^ (k + b) := by
    have h := congrArg (fun x : Nat => 2 ^ (k + b) * x) h2Mdecomp
    simpa [mul_add] using h
  have hcomm : 3 ^ (k + 1) * 2 ^ (k + 1) = 2 ^ (k + 1) * 3 ^ (k + 1) := mul_comm _ _
  have hcomm2 : (2 ^ (k + 1) - 1) * 2 ^ (k + b) =
      2 ^ (k + b) * (2 ^ (k + 1) - 1) := mul_comm _ _
  constructor
  · exact h3lt2
  · omega

-- =========================================================================
-- Section 4 -- zero-trust kernel obstruction for 2 <= M <= 100
-- =========================================================================

/-- The razor-thin window as a decidable arithmetic proposition. -/
def squeezeHolds (M A : Nat) : Prop :=
  3 ^ M < 2 ^ A ∧ (2 ^ M - 1) * 2 ^ A < 2 ^ M * 3 ^ M

/-- The window is a decidable arithmetic proposition (all Nat comparisons). -/
instance (M A : Nat) : Decidable (squeezeHolds M A) := by
  unfold squeezeHolds
  infer_instance

/-- Boolean reflection of `squeezeHolds`. -/
def squeezeHoldsB (M A : Nat) : Bool := decide (squeezeHolds M A)

/-- `noSqueezeB M = true` iff no exponent `A < 3*M` satisfies the squeeze.
    The bound `A < 3*M` is proved in `squeeze_A_lt_three_mul` below from the
    squeeze itself, so this exhausts *all* candidates. -/
def noSqueezeB (M : Nat) : Bool := (List.range (3 * M)).all (fun A => !squeezeHoldsB M A)

/-- Sanity checks: the reflected Bool really computes both outcomes in the
    kernel (`M=1, A=2` satisfies the window; `M=2, A=4` fails it). -/
example : squeezeHoldsB 1 2 = true := by decide
example : squeezeHoldsB 2 4 = false := by decide
example : squeezeHoldsB 100 159 = false := by decide

/-- Kernel (`by decide`) certificate for every `2 <= M <= 100`. -/
lemma noSqueezeB_2_le_100 (M : Nat) (h2 : 2 ≤ M) (h100 : M ≤ 100) :
    noSqueezeB M = true := by
  interval_cases M <;> decide

/-- Any exponent satisfying the squeeze obeyed `M < A` and `A < 3*M`. -/
lemma squeeze_A_lt_three_mul (M A : Nat) (hM : 2 ≤ M)
    (hlo : 3 ^ M < 2 ^ A) (hhi : (2 ^ M - 1) * 2 ^ A < 2 ^ M * 3 ^ M) :
    A < 3 * M := by
  have h3lt4 : 3 ^ M < 4 ^ M := by
    exact pow_lt_pow_left₀ (by norm_num : (3 : Nat) < 4)
      (by norm_num : (0 : Nat) ≤ 3) (by omega)
  have h4eq : 4 ^ M = 2 ^ (2 * M) := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
  have h3lt2 : 3 ^ M < 2 ^ (2 * M) := by simpa [h4eq] using h3lt4
  have h2Mminus1 : 1 ≤ 2 ^ M - 1 := by
    have hle : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    norm_num at hle ⊢
    omega
  have h2Alt : 2 ^ A < 2 ^ (3 * M) := by
    calc
      2 ^ A ≤ (2 ^ M - 1) * 2 ^ A := by
        simpa [mul_comm] using Nat.le_mul_of_pos_right (2 ^ A) h2Mminus1
      _ < 2 ^ M * 3 ^ M := hhi
      _ < 2 ^ M * 2 ^ (2 * M) := Nat.mul_lt_mul_of_pos_left h3lt2 (by positivity)
      _ = 2 ^ (3 * M) := by
        rw [← pow_add]
        congr 1
        omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2Alt

/-- **Theorem 4 (all-`M` kernel obstruction, `2 <= M <= 100`).**  Any periodic
    1-circuit orbit with `M = k+1 <= 100` is impossible.  The proof uses only
    the exponent squeeze and a kernel `by decide` certificate: no enumeration
    of starting values `n` whatsoever. -/
theorem no_one_circuit_cycle_up_to_M100 (n k b : Nat) (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hval : ValSeq n (oneCircuit k b))
    (hcyc : syracuseOrbit n (k + 1) = n) (hnpos : 0 < n)
    (hMle : k + 1 ≤ 100) : False := by
  let M := k + 1
  have hs := one_circuit_exponential_squeeze n k b hk hb hval hcyc hnpos
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  have hM100 : M ≤ 100 := by simpa [M] using hMle
  have hA_lt : k + b < 3 * M := by
    simpa [M] using squeeze_A_lt_three_mul M (k + b) hM2 hs.1 hs.2
  have hnb : noSqueezeB M = true := noSqueezeB_2_le_100 M hM2 hM100
  have hbval : squeezeHoldsB M (k + b) = false := by
    have hall := (List.all_eq_true.mp hnb) (k + b) (List.mem_range.mpr hA_lt)
    simpa using hall
  have hnhold : ¬ squeezeHolds M (k + b) := by
    exact of_decide_eq_false (by simpa [squeezeHoldsB] using hbval)
  apply hnhold
  simpa [M, squeezeHolds] using hs

-- =========================================================================
-- Section 5 -- axiom audit
-- =========================================================================

#print axioms syracuseCarryNum_one_circuit
#print axioms one_circuit_cycle_factorization
#print axioms one_circuit_two_pow_dvd
#print axioms one_circuit_exponential_squeeze
#print axioms no_one_circuit_cycle_up_to_M100

end CircuitCycleObstruction
end CollatzAdicBase
