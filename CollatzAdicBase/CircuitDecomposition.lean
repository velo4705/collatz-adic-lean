import CollatzAdicBase.CircuitCycleObstruction

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# Multi-Descent (2-Circuit) Circuit Decomposition (Paper 20)

A closed Syracuse valuation vector with at least one descent step decomposes
into maximal circuits `C_j = (1^k_j, b_j)`, `k_j >= 0`, `b_j >= 2`.  We extend
the exact single-circuit `(n+1)` factorization of Paper 19 to two circuits.

* **All-`k` carry collapse.** `C(replicate k 1 ++ [b]) = 3^(k+1) - 2^(k+1)`
  for every `k >= 0` (including the zero-ascent circuit `k = 0`) and `b >= 2`.
* **Circuit-valley shift.** For a valid single-circuit block taking the odd
  valley `x` to `x'`:
  `2^(k+b)(x'+1) = 3^(k+1)(x+1) + 2^(k+1)(2^(b-1)-1)`.
* **Coupled 2-circuit system.** For `a = (1^k1,b1) ++ (1^k2,b2)` with valley
  `x1 = syracuseOrbit n (k1+1)` entering circuit 2, eliminating the block-start
  valley `n` gives the exact equation of the task:
  `(2^A-3^M)(x1+1) = 2^(A2+M1)(2^(b1-1)-1) + 3^M1 2^M2 (2^(b2-1)-1)`.
  Eliminating `x1` instead gives the mirror equation in `n+1`.  Because
  `2^A-3^M` is odd, these force `2^M2 | (x1+1)` and `2^M1 | (n+1)`.
* **Kernel obstruction through `M = 30`.** Dividing the coupled equation by
  the circuit-minimum power of two leaves a parameter-only divisibility
  condition `2^A-3^M | U2`.  A single `by decide` certificate excludes every
  nontrivial 2-circuit cycle with `2 <= M <= 30`, with **no enumeration of
  starting values**.

All theorems use only Lean's core axioms: no `sorry`, no custom axioms.
Python verification: `analysis/circuit_decomposition.py`,
`artifacts/circuit_decomposition.json`.
-/

namespace CollatzAdicBase

namespace CircuitDecomposition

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
open CircuitCycleObstruction

-- =========================================================================
-- Section 1 -- maximal circuits and the all-k carry collapse
-- =========================================================================

/-- A maximal circuit `C(k,b) = (1^k, b)`: `k >= 0` unit ascents followed by
    one descent of valuation `b >= 2`. -/
def circuit (k b : Nat) : List Nat := List.replicate k 1 ++ [b]

@[simp] lemma circuit_length (k b : Nat) : (circuit k b).length = k + 1 := by
  simp [circuit]

@[simp] lemma circuit_sum (k b : Nat) : (circuit k b).sum = k + b := by
  simp [circuit]

/-- **Theorem 1 (all-`k` carry collapse).** `C(1^k,b) = 3^(k+1)-2^(k+1)` for
    every `k >= 0` and `b >= 2`.  Paper 19 proved the same identity; here we
    record it for the zero-ascent circuit `k = 0` explicitly. -/
lemma syracuseCarryNum_circuit_all_k (k b : Nat) :
    syracuseCarryNum (circuit k b) = 3 ^ (k + 1) - 2 ^ (k + 1) := by
  simpa [circuit, CircuitCycleObstruction.oneCircuit] using
    (CircuitCycleObstruction.syracuseCarryNum_one_circuit k b)

/-- A two-circuit valuation vector `(1^k1,b1) ++ (1^k2,b2)`. -/
def twoCircuit (k1 b1 k2 b2 : Nat) : List Nat := circuit k1 b1 ++ circuit k2 b2

@[simp] lemma twoCircuit_length (k1 b1 k2 b2 : Nat) :
    (twoCircuit k1 b1 k2 b2).length = (k1 + 1) + (k2 + 1) := by
  simp [twoCircuit]

@[simp] lemma twoCircuit_sum (k1 b1 k2 b2 : Nat) :
    (twoCircuit k1 b1 k2 b2).sum = (k1 + b1) + (k2 + b2) := by
  simp [twoCircuit]

/-- Splitting a `ValSeq` at a block boundary. -/
lemma valSeq_append_blocks (n : Nat) (as bs : List Nat) :
    ValSeq n (as ++ bs) ↔ ValSeq n as ∧ ValSeq (syracuseOrbit n as.length) bs := by
  induction as generalizing n with
  | nil => simp [ValSeq, syracuseOrbit]
  | cons a as ih =>
      simp only [List.cons_append, ValSeq, List.length_cons]
      constructor
      · intro h
        have htail := (ih (syracuseStep n)).mp h.2
        exact ⟨⟨h.1, htail.1⟩, by simpa [syracuseOrbit_succ] using htail.2⟩
      · intro h
        have htail : ValSeq (syracuseStep n) (as ++ bs) := by
          apply (ih (syracuseStep n)).mpr
          exact ⟨h.1.2, by simpa [syracuseOrbit_succ] using h.2⟩
        exact ⟨h.1.1, htail⟩

-- =========================================================================
-- Section 2 -- the exact circuit-valley shift
-- =========================================================================

/-- `2^(b-1)-1 >= 1` for `b >= 2`. -/
lemma circuit_carry_pos (b : Nat) (hb : 2 ≤ b) : 1 ≤ 2 ^ (b - 1) - 1 := by
  have hle : 2 ^ 1 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hle ⊢
  omega

/-- **Theorem 2 (universal circuit-valley shift law).**  A valid single
    circuit `(1^k,b)` taking the valley `x` to `x'` satisfies
    `2^(k+b)(x'+1) = 3^(k+1)(x+1) + 2^(k+1)(2^(b-1)-1)`. -/
theorem circuit_valley_shift_eq (x k b : Nat) (hb : 2 ≤ b)
    (hval : ValSeq x (circuit k b)) :
    2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1) =
      3 ^ (k + 1) * (x + 1) + 2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by
  have haff := syracuse_block_affine x (circuit k b) hval
  simp only [circuit, List.length_append, List.length_replicate, List.length_singleton,
    List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul, Nat.mul_one] at haff
  change syracuseOrbit x (k + 1) * 2 ^ (k + b) =
    3 ^ (k + 1) * x + syracuseCarryNum (circuit k b) at haff
  rw [syracuseCarryNum_circuit_all_k] at haff
  have hle32 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) :=
    Nat.pow_le_pow_left (by norm_num) (k + 1)
  have hle2 : 2 ^ (k + 1) ≤ 2 ^ (k + b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiff : 2 ^ (k + b) - 2 ^ (k + 1) =
      2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by
    have hexp : k + b = (k + 1) + (b - 1) := by omega
    rw [hexp, pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]
  calc
    2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1)
        = syracuseOrbit x (k + 1) * 2 ^ (k + b) + 2 ^ (k + b) := by ring
    _ = (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1))) + 2 ^ (k + b) := by
      rw [haff]
    _ = 3 ^ (k + 1) * x + 3 ^ (k + 1) + (2 ^ (k + b) - 2 ^ (k + 1)) := by omega
    _ = 3 ^ (k + 1) * (x + 1) + (2 ^ (k + b) - 2 ^ (k + 1)) := by ring
    _ = 3 ^ (k + 1) * (x + 1) + 2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by rw [hdiff]

-- =========================================================================
-- Section 3 -- the coupled 2-circuit valley system
-- =========================================================================

/-- The two exact valley-shift equations of a closed 2-circuit orbit, and
    both exact coupled eliminations.  Here `x1 = syracuseOrbit n (k1+1)` is
    the valley entering circuit 2 (the exit valley of circuit 1). -/
lemma two_circuit_coupled_eqs (n k1 b1 k2 b2 : Nat) (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n) :
    (2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) *
          (syracuseOrbit n (k1 + 1) + 1) =
        2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
          3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) ∧
    (2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) * (n + 1) =
        2 ^ (k1 + 1) * 3 ^ (k2 + 1) * (2 ^ (b1 - 1) - 1) +
          2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
  have hsplit := (valSeq_append_blocks n (circuit k1 b1) (circuit k2 b2)).mp
    (by simpa [twoCircuit] using hval)
  have hval1 : ValSeq n (circuit k1 b1) := hsplit.1
  have hval2 : ValSeq (syracuseOrbit n (k1 + 1)) (circuit k2 b2) := by
    simpa using hsplit.2
  have hcyc2 : syracuseOrbit (syracuseOrbit n (k1 + 1)) (k2 + 1) = n := by
    rw [← DiophantineCycleGap.orbit_add n (k1 + 1) (k2 + 1)]
    exact hcyc
  have sh1 := circuit_valley_shift_eq n k1 b1 hb1 hval1
  have sh2 := circuit_valley_shift_eq (syracuseOrbit n (k1 + 1)) k2 b2 hb2 hval2
  rw [hcyc2] at sh2
  have hypos : 0 < syracuseOrbit n (k1 + 1) + 1 := by omega
  have hnpos : 0 < n + 1 := by omega
  -- eliminate n+1: shift 1 times 2^A2, shift 2 times 3^M1
  have hmain1 :
      2 ^ ((k1 + b1) + (k2 + b2)) * (syracuseOrbit n (k1 + 1) + 1) =
        3 ^ ((k1 + 1) + (k2 + 1)) * (syracuseOrbit n (k1 + 1) + 1) +
          2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
          3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by
    calc
      2 ^ ((k1 + b1) + (k2 + b2)) * (syracuseOrbit n (k1 + 1) + 1)
          = 2 ^ (k2 + b2) * (2 ^ (k1 + b1) * (syracuseOrbit n (k1 + 1) + 1)) := by
            rw [pow_add]
            ring
      _ = 2 ^ (k2 + b2) *
            (3 ^ (k1 + 1) * (n + 1) + 2 ^ (k1 + 1) * (2 ^ (b1 - 1) - 1)) := by
            rw [sh1]
      _ = 3 ^ (k1 + 1) * (2 ^ (k2 + b2) * (n + 1)) +
            2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) := by
            rw [pow_add]
            ring
      _ = 3 ^ (k1 + 1) *
            (3 ^ (k2 + 1) * (syracuseOrbit n (k1 + 1) + 1) +
              2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1)) +
            2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) := by
            rw [sh2]
      _ = 3 ^ ((k1 + 1) + (k2 + 1)) * (syracuseOrbit n (k1 + 1) + 1) +
            2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
            3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by
            rw [pow_add]
            ring
  -- eliminate x1+1: shift 1 times 3^M2, shift 2 times 2^A1
  have hmain2 :
      2 ^ ((k1 + b1) + (k2 + b2)) * (n + 1) =
        3 ^ ((k1 + 1) + (k2 + 1)) * (n + 1) +
          2 ^ (k1 + 1) * 3 ^ (k2 + 1) * (2 ^ (b1 - 1) - 1) +
          2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
    calc
      2 ^ ((k1 + b1) + (k2 + b2)) * (n + 1)
          = 2 ^ (k1 + b1) * (2 ^ (k2 + b2) * (n + 1)) := by
            rw [pow_add]
            ring
      _ = 2 ^ (k1 + b1) *
            (3 ^ (k2 + 1) * (syracuseOrbit n (k1 + 1) + 1) +
              2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1)) := by
            rw [sh2]
      _ = 3 ^ (k2 + 1) * (2 ^ (k1 + b1) * (syracuseOrbit n (k1 + 1) + 1)) +
            2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
            rw [pow_add]
            ring
      _ = 3 ^ (k2 + 1) *
            (3 ^ (k1 + 1) * (n + 1) + 2 ^ (k1 + 1) * (2 ^ (b1 - 1) - 1)) +
            2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
            rw [sh1]
      _ = 3 ^ ((k1 + 1) + (k2 + 1)) * (n + 1) +
            2 ^ (k1 + 1) * 3 ^ (k2 + 1) * (2 ^ (b1 - 1) - 1) +
            2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
            rw [pow_add]
            ring
  constructor
  · rw [Nat.mul_sub_right_distrib]
    omega
  · rw [Nat.mul_sub_right_distrib]
    omega

/-- **Theorem 3 (exact coupled 2-circuit cycle identity).**  The user's
    closed-form equation in the circuit-2 valley `x1`. -/
theorem two_circuit_cycle_eq (n k1 b1 k2 b2 : Nat) (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n) :
    (2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) *
          (syracuseOrbit n (k1 + 1) + 1) =
        2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
          3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by
  exact (two_circuit_coupled_eqs n k1 b1 k2 b2 hb1 hb2 hval hcyc).1

/-- The mirror identity in the block-start valley `n`. -/
theorem two_circuit_cycle_eq_start (n k1 b1 k2 b2 : Nat)
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n) :
    (2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) * (n + 1) =
        2 ^ (k1 + 1) * 3 ^ (k2 + 1) * (2 ^ (b1 - 1) - 1) +
          2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
  exact (two_circuit_coupled_eqs n k1 b1 k2 b2 hb1 hb2 hval hcyc).2

-- =========================================================================
-- Section 4 -- 2-adic divisibility and exponential bounds
-- =========================================================================

/-- The coefficient `2^A - 3^M` is odd whenever `A >= 1` and `3^M < 2^A`. -/
lemma two_circuit_coefficient_odd (M A : Nat) (hA : 1 ≤ A)
    (hM : 3 ^ M < 2 ^ A) : Odd (2 ^ A - 3 ^ M) := by
  have hle : 3 ^ M ≤ 2 ^ A := Nat.le_of_lt hM
  have h2even : ∃ t : Nat, 2 ^ A = 2 * t := by
    have hexp : (A - 1) + 1 = A := by omega
    refine ⟨2 ^ (A - 1), ?_⟩
    calc
      2 ^ A = 2 ^ ((A - 1) + 1) := by rw [hexp]
      _ = 2 * 2 ^ (A - 1) := by rw [pow_succ']
  have h3odd : ∃ s : Nat, 3 ^ M = 2 * s + 1 := by
    rcases (show Odd (3 ^ M) from (show Odd 3 by norm_num).pow) with ⟨s, hs⟩
    exact ⟨s, hs⟩
  rcases h2even with ⟨t, ht⟩
  rcases h3odd with ⟨s, hs⟩
  refine ⟨t - s - 1, ?_⟩
  omega

/-- **Theorem 4 (two-power bounds).**  A closed 2-circuit cycle satisfies
    `2^(k1+1) | (n+1)` and `2^(k2+1) | (syracuseOrbit n (k1+1)+1)`. -/
theorem two_circuit_two_pow_bound (n k1 b1 k2 b2 : Nat)
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n) :
    2 ^ (k1 + 1) ∣ n + 1 ∧
      2 ^ (k2 + 1) ∣ syracuseOrbit n (k1 + 1) + 1 := by
  have hc := two_circuit_coupled_eqs n k1 b1 k2 b2 hb1 hb2 hval hcyc
  have hc1pos : 1 ≤ 2 ^ (b1 - 1) - 1 := circuit_carry_pos b1 hb1
  have hc2pos : 1 ≤ 2 ^ (b2 - 1) - 1 := circuit_carry_pos b2 hb2
  have hR1pos : 0 < 2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
      3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by positivity
  have hypos : 0 < syracuseOrbit n (k1 + 1) + 1 := by omega
  have hDpos : 0 < 2 ^ ((k1 + b1) + (k2 + b2)) -
      3 ^ ((k1 + 1) + (k2 + 1)) := by
    by_contra hnot
    have hzero : 2 ^ ((k1 + b1) + (k2 + b2)) -
        3 ^ ((k1 + 1) + (k2 + 1)) = 0 := by omega
    rw [hzero, zero_mul] at hc
    omega
  have hA : 1 ≤ (k1 + b1) + (k2 + b2) := by omega
  have hoddD : Odd (2 ^ ((k1 + b1) + (k2 + b2)) -
      3 ^ ((k1 + 1) + (k2 + 1))) := by
    apply two_circuit_coefficient_odd
    · exact hA
    · exact Nat.sub_pos_iff_lt.mp hDpos
  constructor
  · have hcop : Nat.Coprime (2 ^ (k1 + 1)) (
       2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) :=
      (Nat.coprime_two_left.mpr hoddD).pow_left (k1 + 1)
    apply hcop.dvd_of_dvd_mul_left
    rw [hc.2]
    apply dvd_add
    · exact ⟨3 ^ (k2 + 1) * (2 ^ (b1 - 1) - 1), by ring⟩
    · apply dvd_mul_of_dvd_left
      apply Nat.pow_dvd_pow 2
      omega
  · have hcop : Nat.Coprime (2 ^ (k2 + 1)) (
       2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) :=
      (Nat.coprime_two_left.mpr hoddD).pow_left (k2 + 1)
    apply hcop.dvd_of_dvd_mul_left
    rw [hc.1]
    apply dvd_add
    · apply dvd_mul_of_dvd_left
      apply Nat.pow_dvd_pow 2
      omega
    · exact ⟨3 ^ (k1 + 1) * (2 ^ (b2 - 1) - 1), by ring⟩

/-- **Ratio squeeze (coarse form).**  Every closed 2-circuit cycle satisfies
    `2^A < 4 * 3^M`.  Together with `3^M < 2^A` this leaves at most two
    exponents `A` for each length `M`, which is what makes the kernel
    certificate below cheap. -/
lemma two_circuit_exp_coarse_bound (n k1 b1 k2 b2 : Nat)
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n)
    (hnpos : 0 < n) :
    2 ^ ((k1 + b1) + (k2 + b2)) < 4 * 3 ^ ((k1 + 1) + (k2 + 1)) := by
  have hsplit := (valSeq_append_blocks n (circuit k1 b1) (circuit k2 b2)).mp
    (by simpa [twoCircuit] using hval)
  have hval1 : ValSeq n (circuit k1 b1) := hsplit.1
  have hval2 : ValSeq (syracuseOrbit n (k1 + 1)) (circuit k2 b2) := by simpa using hsplit.2
  have hcyc2 : syracuseOrbit (syracuseOrbit n (k1 + 1)) (k2 + 1) = n := by
    rw [← DiophantineCycleGap.orbit_add n (k1 + 1) (k2 + 1)]
    exact hcyc
  have sh1 := circuit_valley_shift_eq n k1 b1 hb1 hval1
  have sh2 := circuit_valley_shift_eq (syracuseOrbit n (k1 + 1)) k2 b2 hb2 hval2
  rw [hcyc2] at sh2
  have hdvd := two_circuit_two_pow_bound n k1 b1 k2 b2 hb1 hb2 hval hcyc
  rcases hdvd.1 with ⟨u1, hu1⟩
  rcases hdvd.2 with ⟨u2, hu2⟩
  have hu1pos : 1 ≤ u1 := by
    by_contra hnot
    have hz : u1 = 0 := by omega
    rw [hz, mul_zero] at hu1
    omega
  have hu2pos : 1 ≤ u2 := by
    by_contra hnot
    have hz : u2 = 0 := by omega
    rw [hz, mul_zero] at hu2
    omega
  have hY1ge : 2 ≤ 2 ^ (k1 + 1) * u1 := by
    have hp : 2 ≤ 2 ^ (k1 + 1) := by
      simpa using (Nat.pow_le_pow_right (by norm_num : (1 : Nat) ≤ 2) (by omega : 1 ≤ k1 + 1))
    exact Nat.mul_le_mul hp hu1pos
  have hY2ge : 2 ≤ 2 ^ (k2 + 1) * u2 := by
    have hp : 2 ≤ 2 ^ (k2 + 1) := by
      simpa using (Nat.pow_le_pow_right (by norm_num : (1 : Nat) ≤ 2) (by omega : 1 ≤ k2 + 1))
    exact Nat.mul_le_mul hp hu2pos
  have hred1 : 2 ^ ((k2 + 1) + b1 - 1) * u2 =
      3 ^ (k1 + 1) * u1 + (2 ^ (b1 - 1) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k1 + 1))
    calc
      2 ^ (k1 + 1) * (2 ^ ((k2 + 1) + b1 - 1) * u2)
          = (2 ^ (k1 + 1) * 2 ^ ((k2 + 1) + b1 - 1)) * u2 := by ring
      _ = 2 ^ ((k1 + 1) + ((k2 + 1) + b1 - 1)) * u2 := by rw [← pow_add]
      _ = 2 ^ ((k1 + b1) + (k2 + 1)) * u2 := by
            congr 2; omega
      _ = 2 ^ (k1 + b1) * (2 ^ (k2 + 1) * u2) := by rw [pow_add]; ring
      _ = 2 ^ (k1 + b1) * (syracuseOrbit n (k1 + 1) + 1) := by rw [← hu2]
      _ = 3 ^ (k1 + 1) * (n + 1) + 2 ^ (k1 + 1) * (2 ^ (b1 - 1) - 1) := sh1
      _ = 3 ^ (k1 + 1) * (2 ^ (k1 + 1) * u1) + 2 ^ (k1 + 1) * (2 ^ (b1 - 1) - 1) := by
            rw [hu1]
      _ = 2 ^ (k1 + 1) * (3 ^ (k1 + 1) * u1 + (2 ^ (b1 - 1) - 1)) := by ring
  have hred2 : 2 ^ ((k1 + 1) + b2 - 1) * u1 =
      3 ^ (k2 + 1) * u2 + (2 ^ (b2 - 1) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k2 + 1))
    calc
      2 ^ (k2 + 1) * (2 ^ ((k1 + 1) + b2 - 1) * u1)
          = (2 ^ (k2 + 1) * 2 ^ ((k1 + 1) + b2 - 1)) * u1 := by ring
      _ = 2 ^ ((k2 + 1) + ((k1 + 1) + b2 - 1)) * u1 := by rw [← pow_add]
      _ = 2 ^ ((k2 + b2) + (k1 + 1)) * u1 := by
            congr 2; omega
      _ = 2 ^ (k2 + b2) * (2 ^ (k1 + 1) * u1) := by rw [pow_add]; ring
      _ = 2 ^ (k2 + b2) * (n + 1) := by rw [← hu1]
      _ = 3 ^ (k2 + 1) * (syracuseOrbit n (k1 + 1) + 1) +
            2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := sh2
      _ = 3 ^ (k2 + 1) * (2 ^ (k2 + 1) * u2) +
            2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by rw [hu2]
      _ = 2 ^ (k2 + 1) * (3 ^ (k2 + 1) * u2 + (2 ^ (b2 - 1) - 1)) := by ring
  have hc1lt : 2 ^ (b1 - 1) - 1 < 2 ^ (b1 - 1) := by
    have hp : 0 < 2 ^ (b1 - 1) := by positivity
    omega
  have hc2lt : 2 ^ (b2 - 1) - 1 < 2 ^ (b2 - 1) := by
    have hp : 0 < 2 ^ (b2 - 1) := by positivity
    omega
  have hineq1 : 2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2 - 1) < 3 ^ (k1 + 1) * u1 := by
    have ht : 2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2) <
        3 ^ (k1 + 1) * u1 + 2 ^ (b1 - 1) := by
      calc
        2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2)
            = 2 ^ ((k2 + 1) + b1 - 1) * u2 := by
                rw [show (k2 + 1) + b1 - 1 = (b1 - 1) + (k2 + 1) by omega, pow_add]
                ring
        _ = 3 ^ (k1 + 1) * u1 + (2 ^ (b1 - 1) - 1) := hred1
        _ < 3 ^ (k1 + 1) * u1 + 2 ^ (b1 - 1) := by omega
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    apply (Nat.sub_lt_iff_lt_add
      (Nat.le_mul_of_pos_right (2 ^ (b1 - 1)) (by omega : 0 < 2 ^ (k2 + 1) * u2))).mpr
    simpa using ht
  have hineq2 : 2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1) < 3 ^ (k2 + 1) * u2 := by
    have ht : 2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1) <
        3 ^ (k2 + 1) * u2 + 2 ^ (b2 - 1) := by
      calc
        2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1)
            = 2 ^ ((k1 + 1) + b2 - 1) * u1 := by
                rw [show (k1 + 1) + b2 - 1 = (b2 - 1) + (k1 + 1) by omega, pow_add]
                ring
        _ = 3 ^ (k2 + 1) * u2 + (2 ^ (b2 - 1) - 1) := hred2
        _ < 3 ^ (k2 + 1) * u2 + 2 ^ (b2 - 1) := by omega
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    apply (Nat.sub_lt_iff_lt_add
      (Nat.le_mul_of_pos_right (2 ^ (b2 - 1)) (by omega : 0 < 2 ^ (k1 + 1) * u1))).mpr
    simpa using ht
  have hpos2 : 0 < 2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1) := by
    have : 1 ≤ 2 ^ (k1 + 1) * u1 - 1 := by omega
    positivity
  have hposb : 0 < 3 ^ (k1 + 1) * u1 := by positivity
  have hprod : (2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2 - 1)) *
        (2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1)) <
      (3 ^ (k1 + 1) * u1) * (3 ^ (k2 + 1) * u2) := by
    calc
      (2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2 - 1)) *
          (2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1))
          < (3 ^ (k1 + 1) * u1) *
              (2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1)) :=
            mul_lt_mul_of_pos_right hineq1 hpos2
      _ < (3 ^ (k1 + 1) * u1) * (3 ^ (k2 + 1) * u2) :=
            mul_lt_mul_of_pos_left hineq2 hposb
  have hlow1 : 2 * (2 ^ (k1 + 1) * u1 - 1) ≥ 2 ^ (k1 + 1) * u1 := by omega
  have hlow2 : 2 * (2 ^ (k2 + 1) * u2 - 1) ≥ 2 ^ (k2 + 1) * u2 := by omega
  have hprod2 : 4 * ((2 ^ (k2 + 1) * u2 - 1) * (2 ^ (k1 + 1) * u1 - 1)) ≥
      (2 ^ (k2 + 1) * u2) * (2 ^ (k1 + 1) * u1) := by
    have hm := Nat.mul_le_mul hlow2 hlow1
    nlinarith
  have hpowdec : 2 ^ ((k1 + b1) + (k2 + b2)) * (u1 * u2) =
      2 ^ (b1 + b2 - 2) * ((2 ^ (k2 + 1) * u2) * (2 ^ (k1 + 1) * u1)) := by
    have he : (k1 + b1) + (k2 + b2) = (b1 + b2 - 2) + ((k2 + 1) + (k1 + 1)) := by omega
    rw [he, pow_add]
    ring
  have hfour : 4 * ((2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2 - 1)) *
        (2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1))) =
      4 * 2 ^ (b1 + b2 - 2) * ((2 ^ (k2 + 1) * u2 - 1) *
        (2 ^ (k1 + 1) * u1 - 1)) := by
    have he : 2 ^ (b1 - 1) * 2 ^ (b2 - 1) = 2 ^ (b1 + b2 - 2) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      4 * ((2 ^ (b1 - 1) * (2 ^ (k2 + 1) * u2 - 1)) *
          (2 ^ (b2 - 1) * (2 ^ (k1 + 1) * u1 - 1)))
          = 4 * ((2 ^ (b1 - 1) * 2 ^ (b2 - 1)) *
              ((2 ^ (k2 + 1) * u2 - 1) * (2 ^ (k1 + 1) * u1 - 1))) := by ring
      _ = 4 * 2 ^ (b1 + b2 - 2) * ((2 ^ (k2 + 1) * u2 - 1) *
              (2 ^ (k1 + 1) * u1 - 1)) := by rw [he]; ring
  have hthreepow : (3 ^ (k1 + 1) * u1) * (3 ^ (k2 + 1) * u2) =
      3 ^ ((k1 + 1) + (k2 + 1)) * (u1 * u2) := by
    rw [pow_add]
    ring
  have hchain1 : 2 ^ ((k1 + b1) + (k2 + b2)) * (u1 * u2) <
      4 * (3 ^ ((k1 + 1) + (k2 + 1)) * (u1 * u2)) := by
    rw [hpowdec]
    have hm := Nat.mul_le_mul_left (2 ^ (b1 + b2 - 2)) hprod2
    have hm' := mul_lt_mul_of_pos_left hprod (by norm_num : (0 : Nat) < 4)
    rw [hfour, hthreepow] at hm'
    have hm2 : 2 ^ (b1 + b2 - 2) * ((2 ^ (k2 + 1) * u2) * (2 ^ (k1 + 1) * u1)) ≤
        4 * 2 ^ (b1 + b2 - 2) * ((2 ^ (k2 + 1) * u2 - 1) *
          (2 ^ (k1 + 1) * u1 - 1)) := by
      nlinarith [hm]
    exact lt_of_le_of_lt hm2 hm'
  exact Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hchain1)

-- =========================================================================
-- Section 5 -- zero-trust kernel obstruction for 2 <= M <= 30
-- =========================================================================

/-- The parameter-only necessary conditions for a nontrivial 2-circuit cycle.
    `M1` is the length of circuit 1, `b1` its descent valuation, and `A` the
    total exponent.  The condition `D | U2` with quotient `u2 = (x1+1)/2^M2`
    is forced by the coupled equation of Theorem 3 and the two-power bound.
    The starting value `n0` is **not** among the parameters. -/
def twoCircuitCandidateB (M A M1 b1 : Nat) : Bool :=
  let M2 := M - M1
  let b2 := A - M + 2 - b1
  let D := 2 ^ A - 3 ^ M
  let c1 := 2 ^ (b1 - 1) - 1
  let c2 := 2 ^ (b2 - 1) - 1
  let U2 := 2 ^ (M1 + b2 - 1) * c1 + 3 ^ M1 * c2
  decide (1 ≤ M1) && decide (M1 < M) && decide (M + 2 ≤ A) &&
  decide (2 ≤ b1) && decide (b1 + 2 ≤ A - M + 2) &&
  decide (3 ^ M < 2 ^ A) && decide (D ∣ U2) &&
  decide (3 ≤ 2 ^ M2 * (U2 / D) - 1)

/-- `true` iff some circuit shape `(A, M1, b1)` with `A < 3M` passes the
    parameter-only test.  The bound `A <= 2M` is proved for every periodic
    Syracuse orbit in `OrbitProductBound.cycle_two_pow_le_four_pow`. -/
def twoCircuitFeasibleB (M : Nat) : Bool :=
  (List.range (2 * M + 1)).any fun A =>
    if decide (M + 2 ≤ A) then
      if decide (3 ^ M < 2 ^ A) then
        if decide (2 ^ A < 4 * 3 ^ M) then
          (List.range M).any fun M1 =>
            (List.range (A - M + 1)).any fun b1 =>
              twoCircuitCandidateB M A M1 b1
        else false
      else false
    else false

/-- Kernel certificate: no circuit shape survives for `2 <= M <= 30`. -/
lemma twoCircuitFeasibleB_2_le_30 (M : Nat) (h2 : 2 ≤ M) (h30 : M ≤ 30) :
    twoCircuitFeasibleB M = false := by
  interval_cases M <;> decide

/-- **Theorem 5 (all-`M` kernel obstruction, `2 <= M <= 30`).**  No nontrivial
    closed 2-circuit Syracuse orbit with `M = (k1+1)+(k2+1) <= 30` exists,
    whatever the starting value `n`.  The proof uses only the exact coupled
    equation, the two-power bound and one `by decide` certificate; there is
    no enumeration of starting values. -/
theorem no_two_circuit_cycle_up_to_M30 (n k1 b1 k2 b2 : Nat)
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n)
    (hy3 : 3 ≤ syracuseOrbit n (k1 + 1))
    (hnpos : 0 < n) (hMle : (k1 + 1) + (k2 + 1) ≤ 30) : False := by
  let M := (k1 + 1) + (k2 + 1)
  let A := (k1 + b1) + (k2 + b2)
  let M1 := k1 + 1
  let y := syracuseOrbit n M1
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  have hcycM : syracuseOrbit n M = n := by simpa [M] using hcyc
  have hc := two_circuit_coupled_eqs n k1 b1 k2 b2 hb1 hb2 hval hcyc
  have hbnd := cycle_two_pow_le_four_pow n M A (twoCircuit k1 b1 k2 b2)
    (by simpa [twoCircuit] using hval) (by simp [M]) (by simp [A]) hnpos hcycM
  have hA3M : A < 3 * M := by omega
  have hExp : 2 ^ A < 4 * 3 ^ M := by
    dsimp [A, M]
    exact two_circuit_exp_coarse_bound n k1 b1 k2 b2 hb1 hb2 hval hcyc hnpos
  have hc1pos : 1 ≤ 2 ^ (b1 - 1) - 1 := circuit_carry_pos b1 hb1
  have hc2pos : 1 ≤ 2 ^ (b2 - 1) - 1 := circuit_carry_pos b2 hb2
  have hR1pos : 0 < 2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
      3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by positivity
  have hypos : 0 < y + 1 := by dsimp [y]; omega
  have hDpos : 0 < 2 ^ A - 3 ^ M := by
    have hc1' : (2 ^ A - 3 ^ M) * (y + 1) =
        2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
          3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by
      simpa [A, M, M1, y] using hc.1
    by_contra hnot
    have hzero : 2 ^ A - 3 ^ M = 0 := by omega
    rw [hzero, zero_mul] at hc1'
    omega
  have hdvd := two_circuit_two_pow_bound n k1 b1 k2 b2 hb1 hb2 hval hcyc
  rcases hdvd.2 with ⟨u2, hu2⟩
  have hu2pos : 1 ≤ u2 := by
    by_contra hnot
    have hzero : u2 = 0 := by omega
    rw [hzero, mul_zero] at hu2
    omega
  have hy3u : 3 ≤ 2 ^ (k2 + 1) * u2 - 1 := by
    have htmp : 3 ≤ (syracuseOrbit n (k1 + 1) + 1) - 1 := by omega
    rw [hu2] at htmp
    exact htmp
  have hpow2pos : 0 < 2 ^ (k2 + 1) := by positivity
  have hDu2 : (2 ^ A - 3 ^ M) * u2 =
      2 ^ (M1 + b2 - 1) * (2 ^ (b1 - 1) - 1) +
        3 ^ M1 * (2 ^ (b2 - 1) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hpow2pos
    calc
      2 ^ (k2 + 1) * ((2 ^ A - 3 ^ M) * u2)
          = (2 ^ A - 3 ^ M) * (2 ^ (k2 + 1) * u2) := by ring
      _ = (2 ^ A - 3 ^ M) * (y + 1) := by rw [hu2]
      _ = 2 ^ ((k2 + b2) + (k1 + 1)) * (2 ^ (b1 - 1) - 1) +
            3 ^ (k1 + 1) * 2 ^ (k2 + 1) * (2 ^ (b2 - 1) - 1) := by
            simpa [A, M, M1, y] using hc.1
      _ = 2 ^ (k2 + 1) *
            (2 ^ (M1 + b2 - 1) * (2 ^ (b1 - 1) - 1) +
              3 ^ M1 * (2 ^ (b2 - 1) - 1)) := by
            dsimp [M1]
            rw [show (k2 + b2) + (k1 + 1) = (k2 + 1) + ((k1 + 1) + b2 - 1) by omega]
            rw [pow_add]
            ring
  have hddvd : 2 ^ A - 3 ^ M ∣
      2 ^ (M1 + b2 - 1) * (2 ^ (b1 - 1) - 1) +
        3 ^ M1 * (2 ^ (b2 - 1) - 1) := by
    exact ⟨u2, hDu2.symm⟩
  have hquot : (2 ^ (M1 + b2 - 1) * (2 ^ (b1 - 1) - 1) +
        3 ^ M1 * (2 ^ (b2 - 1) - 1)) / (2 ^ A - 3 ^ M) = u2 := by
    rw [← hDu2]
    simpa [mul_comm] using (Nat.mul_div_right u2 hDpos)
  have hM1pos : 1 ≤ M1 := by dsimp [M1]; omega
  have hM1lt : M1 < M := by dsimp [M, M1]; omega
  have hAM2 : M + 2 ≤ A := by dsimp [A, M]; omega
  have hb1le : b1 + 2 ≤ A - M + 2 := by dsimp [A, M]; omega
  have hDlt : 3 ^ M < 2 ^ A := Nat.sub_pos_iff_lt.mp hDpos
  have hcandB : twoCircuitCandidateB M A M1 b1 = true := by
    unfold twoCircuitCandidateB
    dsimp only
    rw [show M - M1 = k2 + 1 by dsimp [M, M1]; omega]
    rw [show A - M + 2 - b1 = b2 by dsimp [A, M]; omega]
    rw [hquot]
    simp [hM1pos, hM1lt, hAM2, hb1, hb1le, hDlt, hddvd, hy3u]
  have hAin : A ∈ List.range (2 * M + 1) := List.mem_range.mpr (by omega)
  have hM1in : M1 ∈ List.range M := List.mem_range.mpr hM1lt
  have hb1in : b1 ∈ List.range (A - M + 1) :=
    List.mem_range.mpr (by dsimp [A, M]; omega)
  have hfeas : twoCircuitFeasibleB M = true := by
    simp only [twoCircuitFeasibleB, List.any_eq_true]
    refine ⟨A, by simpa using hAin, ?_⟩
    simp [hAM2, hDlt, hExp]
    exact ⟨M1, by simpa using hM1in, b1, by simpa using hb1in, hcandB⟩
  have hfalse : twoCircuitFeasibleB M = false :=
    twoCircuitFeasibleB_2_le_30 M hM2 (by simpa [M] using hMle)
  rw [hfalse] at hfeas
  cases hfeas

-- =========================================================================
-- Section 6 -- axiom audit
-- =========================================================================

#print axioms syracuseCarryNum_circuit_all_k
#print axioms circuit_valley_shift_eq
#print axioms two_circuit_cycle_eq
#print axioms two_circuit_cycle_eq_start
#print axioms two_circuit_two_pow_bound
#print axioms twoCircuitFeasibleB_2_le_30
#print axioms no_two_circuit_cycle_up_to_M30

end CircuitDecomposition
end CollatzAdicBase
