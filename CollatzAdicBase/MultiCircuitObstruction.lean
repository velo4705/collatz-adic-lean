import CollatzAdicBase.CircuitDecomposition

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 1000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# Multi-Circuit Syracuse Obstruction (Paper 21)

We generalize the 1-circuit (Paper 19) and 2-circuit (Paper 20) valley
identities to an arbitrary `m`-circuit Syracuse cycle and eliminate 3-circuit
cycles.  A circuit specification is a pair `(k, b)` with `k >= 0`, `b >= 2`
standing for the block `C_j = (1^k, b)`, i.e. `k` unit ascents followed by one
descent of valuation `b`.  For a list of `m` such specifications

* `M_j = k_j + 1`, `A_j = k_j + b_j`, `M = sum_j M_j`, `A = sum_j A_j`.

Main results:

* `multi_circuit_valley_telescope`: the exact `m`-circuit valley identity
  `(2^A - 3^M)(x_0 + 1) = sum_j 3^{suffix M} 2^{prefix A + M_j} (2^{b_j-1}-1)`,
  which for `m = 1` is the Paper 19 factorization and for `m = 2` the Paper 20
  coupled equation.
* `single_circuit_valley_ratio_bound` and
  `multi_circuit_four_thirds_pow_bound`: every non-trivial `m`-circuit cycle
  (all valleys `>= 3`) satisfies `3^M < 2^A` and `2^A * 3^m < 3^M * 4^m`,
  i.e. `1 < 2^A/3^M < (4/3)^m`.
* `no_three_circuit_cycle_up_to_M20`: no non-trivial 3-circuit cycle exists
  for `3 <= M <= 20`, proved by one kernel `by decide` certificate over the
  circuit shape only -- the starting value is never enumerated.

All theorems use only Lean's core axioms: no `sorry`, no custom axioms.
Python verification: `analysis/multi_circuit_obstruction.py`,
`artifacts/multi_circuit_obstruction.json`.
-/

namespace CollatzAdicBase

namespace MultiCircuitObstruction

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
open CircuitDecomposition

-- =========================================================================
-- Section 1 -- m-circuit specifications and their valuation sequence
-- =========================================================================

/-- A circuit specification `(k, b)`: `k` unit ascents then a descent of
    valuation `b`. -/
abbrev CircuitSpec := Nat × Nat

/-- The valuation block of one circuit specification. -/
def circuitBlock (s : CircuitSpec) : List Nat := circuit s.1 s.2

/-- The odd-step count of a circuit: `M_j = k_j + 1`. -/
def circuitLen (s : CircuitSpec) : Nat := s.1 + 1

/-- The valuation sum of a circuit: `A_j = k_j + b_j`. -/
def circuitVal (s : CircuitSpec) : Nat := s.1 + s.2

/-- The flattened valuation sequence of an `m`-circuit cycle. -/
def multiCircuit : List CircuitSpec → List Nat
  | [] => []
  | s :: rest => circuitBlock s ++ multiCircuit rest

@[simp] lemma circuitBlock_length (s : CircuitSpec) :
    (circuitBlock s).length = s.1 + 1 := by
  simp [circuitBlock]

@[simp] lemma circuitBlock_sum (s : CircuitSpec) :
    (circuitBlock s).sum = s.1 + s.2 := by
  simp [circuitBlock]

@[simp] lemma multiCircuit_nil : multiCircuit [] = [] := rfl

@[simp] lemma multiCircuit_cons (s : CircuitSpec) (rest : List CircuitSpec) :
    multiCircuit (s :: rest) = circuitBlock s ++ multiCircuit rest := rfl

lemma multiCircuit_length_cons (s : CircuitSpec) (rest : List CircuitSpec) :
    (multiCircuit (s :: rest)).length = (s.1 + 1) + (multiCircuit rest).length := by
  rw [multiCircuit_cons, List.length_append, circuitBlock_length]

lemma multiCircuit_sum_cons (s : CircuitSpec) (rest : List CircuitSpec) :
    (multiCircuit (s :: rest)).sum = (s.1 + s.2) + (multiCircuit rest).sum := by
  rw [multiCircuit_cons, List.sum_append, circuitBlock_sum]

lemma multiCircuit_length_pos (cs : List CircuitSpec) (hne : cs ≠ []) :
    1 ≤ (multiCircuit cs).length := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons s rest =>
      have h := multiCircuit_length_cons s rest
      omega

/-- `2^{k+b} = 2^{k+1} 2^{b-1}` for `b >= 2`. -/
lemma two_pow_val_eq (k b : Nat) (hb : 2 ≤ b) :
    2 ^ (k + b) = 2 ^ (k + 1) * 2 ^ (b - 1) := by
  rw [← pow_add]
  congr 1
  omega

-- =========================================================================
-- Section 2 -- the universal m-circuit telescoping identity
-- =========================================================================

/-- The circuit-side numerator
`W_m = sum_j 3^{sum_{r>j} M_r} 2^{sum_{r<j} A_r + M_j} (2^{b_j-1}-1)`,
defined recursively as `W_m = 3^{M_rest} 2^{M_0} c_0 + 2^{A_0} W_rest`. -/
def valleyWeightSum : List CircuitSpec → Nat
  | [] => 0
  | s :: rest =>
      3 ^ (multiCircuit rest).length * 2 ^ (s.1 + 1) * (2 ^ (s.2 - 1) - 1)
        + 2 ^ (s.1 + s.2) * valleyWeightSum rest

/-- The carry numerator of a concatenation:
`C(as ++ bs) = 3^{|bs|} C(as) + 2^{sum as} C(bs)`. -/
lemma syracuseCarryNum_append (as bs : List Nat) :
    syracuseCarryNum (as ++ bs) =
      3 ^ bs.length * syracuseCarryNum as + 2 ^ as.sum * syracuseCarryNum bs := by
  induction bs generalizing as with
  | nil => simp [syracuseCarryNum]
  | cons b bs ih =>
      have hassoc : as ++ (b :: bs) = (as ++ [b]) ++ bs := by simp
      rw [hassoc, ih (as ++ [b]), syracuseCarryNum_append_singleton]
      simp only [List.length_cons, List.sum_cons, List.sum_append, List.sum_singleton,
        List.sum_nil]
      rw [syracuseCarryNum, pow_succ, pow_add]
      ring

/-- **Universal carry form of the valley identity.**
`C(flatten) + 2^A = W_m + 3^M`, with no cycle assumption. -/
theorem carry_add_pow_eq_valleyWeightSum (cs : List CircuitSpec)
    (hb : ∀ s ∈ cs, 2 ≤ s.2) :
    syracuseCarryNum (multiCircuit cs) + 2 ^ (multiCircuit cs).sum =
      valleyWeightSum cs + 3 ^ (multiCircuit cs).length := by
  induction cs with
  | nil => simp [multiCircuit, valleyWeightSum, syracuseCarryNum]
  | cons s rest ih =>
      have hbs : 2 ≤ s.2 := hb s (by simp)
      have hbrest : ∀ t ∈ rest, 2 ≤ t.2 := fun t ht => hb t (by simp [ht])
      have ih' := ih hbrest
      have hC : syracuseCarryNum (multiCircuit (s :: rest)) =
          3 ^ (multiCircuit rest).length * syracuseCarryNum (circuitBlock s) +
            2 ^ (circuitBlock s).sum * syracuseCarryNum (multiCircuit rest) := by
        rw [multiCircuit_cons, syracuseCarryNum_append]
      have hC0 : syracuseCarryNum (circuitBlock s) =
          3 ^ (s.1 + 1) - 2 ^ (s.1 + 1) := by
        simpa [circuitBlock] using syracuseCarryNum_circuit_all_k s.1 s.2
      have hA0 : 2 ^ (s.1 + s.2) = 2 ^ (s.1 + 1) * 2 ^ (s.2 - 1) :=
        two_pow_val_eq s.1 s.2 hbs
      have hsub : 2 ^ (s.1 + s.2) - 2 ^ (s.1 + 1) =
          2 ^ (s.1 + 1) * (2 ^ (s.2 - 1) - 1) := by
        rw [hA0, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 2 ^ (s.1 + 1) ≤ 2 ^ (s.1 + s.2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle32 : 2 ^ (s.1 + 1) ≤ 3 ^ (s.1 + 1) :=
        Nat.pow_le_pow_left (by norm_num) _
      -- `2^{A0} = 2^{M0} c0 + 2^{M0}`
      have hA0eq : 2 ^ (s.1 + s.2) =
          2 ^ (s.1 + 1) * (2 ^ (s.2 - 1) - 1) + 2 ^ (s.1 + 1) := by
        omega
      -- `C0 + 2^{A0} = 3^{M0} + 2^{M0} c0`
      have hC0add : syracuseCarryNum (circuitBlock s) + 2 ^ (s.1 + s.2) =
          3 ^ (s.1 + 1) + 2 ^ (s.1 + 1) * (2 ^ (s.2 - 1) - 1) := by
        rw [hC0]
        omega
      have h2 : 2 ^ ((s.1 + s.2) + (multiCircuit rest).sum) =
          2 ^ (s.1 + s.2) * 2 ^ (multiCircuit rest).sum := pow_add _ _ _
      have h3 : 3 ^ ((s.1 + 1) + (multiCircuit rest).length) =
          3 ^ (s.1 + 1) * 3 ^ (multiCircuit rest).length := pow_add _ _ _
      calc
        syracuseCarryNum (multiCircuit (s :: rest)) + 2 ^ (multiCircuit (s :: rest)).sum
            = 3 ^ (multiCircuit rest).length * syracuseCarryNum (circuitBlock s) +
                2 ^ (s.1 + s.2) * syracuseCarryNum (multiCircuit rest) +
                2 ^ ((s.1 + s.2) + (multiCircuit rest).sum) := by
              rw [hC, multiCircuit_sum_cons, circuitBlock_sum]
        _ = 3 ^ (multiCircuit rest).length * syracuseCarryNum (circuitBlock s) +
              2 ^ (s.1 + s.2) *
                (syracuseCarryNum (multiCircuit rest) + 2 ^ (multiCircuit rest).sum) := by
              rw [h2]
              ring
        _ = 3 ^ (multiCircuit rest).length * syracuseCarryNum (circuitBlock s) +
              2 ^ (s.1 + s.2) *
                (valleyWeightSum rest + 3 ^ (multiCircuit rest).length) := by
              rw [ih']
        _ = 3 ^ (multiCircuit rest).length *
                (syracuseCarryNum (circuitBlock s) + 2 ^ (s.1 + s.2)) +
              2 ^ (s.1 + s.2) * valleyWeightSum rest := by
              ring
        _ = 3 ^ (multiCircuit rest).length *
                (3 ^ (s.1 + 1) + 2 ^ (s.1 + 1) * (2 ^ (s.2 - 1) - 1)) +
              2 ^ (s.1 + s.2) * valleyWeightSum rest := by
              rw [hC0add]
        _ = valleyWeightSum (s :: rest) + 3 ^ (multiCircuit (s :: rest)).length := by
              rw [show (multiCircuit (s :: rest)).length =
                  (s.1 + 1) + (multiCircuit rest).length from multiCircuit_length_cons s rest,
                h3]
              simp only [valleyWeightSum]
              ring

/-- **Theorem (universal `m`-circuit telescoping identity).**  For a closed
    `m`-circuit orbit (`x_m = x_0`) with `m >= 1`,
    `(2^A - 3^M)(x_0 + 1) = W_m`. -/
theorem multi_circuit_valley_telescope (n : Nat) (cs : List CircuitSpec)
    (hval : ValSeq n (multiCircuit cs))
    (hcyc : syracuseOrbit n (multiCircuit cs).length = n)
    (hnpos : 0 < n) (hne : cs ≠ []) (hb : ∀ s ∈ cs, 2 ≤ s.2) :
    (2 ^ (multiCircuit cs).sum - 3 ^ (multiCircuit cs).length) * (n + 1) =
      valleyWeightSum cs := by
  have hM : 1 ≤ (multiCircuit cs).length := multiCircuit_length_pos cs hne
  have hcarry := syracuse_cycle_carry_eq n (multiCircuit cs) hval hcyc hnpos hM
  have hident := carry_add_pow_eq_valleyWeightSum cs hb
  have hle : 3 ^ (multiCircuit cs).length ≤ 2 ^ (multiCircuit cs).sum :=
    Nat.le_of_lt hcarry.2
  rw [Nat.mul_add, Nat.mul_one, hcarry.1]
  omega

-- =========================================================================
-- Section 3 -- specializations m = 1 and m = 2
-- =========================================================================

lemma valleyWeightSum_singleton (s : CircuitSpec) :
    valleyWeightSum [s] = 2 ^ (s.1 + 1) * (2 ^ (s.2 - 1) - 1) := by
  simp [valleyWeightSum]

lemma valleyWeightSum_pair (s0 s1 : CircuitSpec) :
    valleyWeightSum [s0, s1] =
      3 ^ (s1.1 + 1) * 2 ^ (s0.1 + 1) * (2 ^ (s0.2 - 1) - 1)
        + 2 ^ (s0.1 + s0.2) * 2 ^ (s1.1 + 1) * (2 ^ (s1.2 - 1) - 1) := by
  simp [valleyWeightSum]
  ring

/-- **`m = 1` specialization**: exactly the Paper 19 factorization
    `(2^A - 3^M)(n+1) = 2^M (2^{b-1}-1)` (valid for `k = 0` too). -/
theorem single_circuit_telescope_specialization (n k b : Nat) (hb : 2 ≤ b)
    (hval : ValSeq n (circuit k b))
    (hcyc : syracuseOrbit n (k + 1) = n) (hnpos : 0 < n) :
    (2 ^ (k + b) - 3 ^ (k + 1)) * (n + 1) = 2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by
  have hb' : ∀ s ∈ [(k, b)], 2 ≤ s.2 := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact hb
  have h := multi_circuit_valley_telescope n [(k, b)]
    (by simpa [multiCircuit, circuitBlock] using hval)
    (by simpa [multiCircuit, circuitBlock] using hcyc) hnpos (by simp) hb'
  simpa [multiCircuit, valleyWeightSum] using h

/-- **`m = 2` specialization**: exactly the Paper 20 equation
    `two_circuit_cycle_eq_start` (the mirror of `two_circuit_cycle_eq`; the two
    are cyclically equivalent). -/
theorem two_circuit_telescope_specialization (n k1 b1 k2 b2 : Nat)
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hval : ValSeq n (twoCircuit k1 b1 k2 b2))
    (hcyc : syracuseOrbit n ((k1 + 1) + (k2 + 1)) = n) :
    (2 ^ ((k1 + b1) + (k2 + b2)) - 3 ^ ((k1 + 1) + (k2 + 1))) * (n + 1) =
      2 ^ (k1 + 1) * 3 ^ (k2 + 1) * (2 ^ (b1 - 1) - 1) +
        2 ^ ((k1 + b1) + (k2 + 1)) * (2 ^ (b2 - 1) - 1) := by
  have hnpos : 0 < n := by
    have hodd := cycle_start_odd_of_periodic n ((k1 + 1) + (k2 + 1)) hcyc (by omega)
    omega
  have hb' : ∀ s ∈ [(k1, b1), (k2, b2)], 2 ≤ s.2 := by
    intro s hs
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hb1
    · exact hb2
  have h := multi_circuit_valley_telescope n [(k1, b1), (k2, b2)]
    (by simpa [multiCircuit, twoCircuit, circuitBlock] using hval)
    (by simpa [multiCircuit, circuitBlock] using hcyc) hnpos (by simp) hb'
  rw [valleyWeightSum_pair] at h
  have hpow : 2 ^ (k1 + b1) * 2 ^ (k2 + 1) = 2 ^ ((k1 + b1) + (k2 + 1)) :=
    (pow_add _ _ _).symm
  rw [hpow] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

-- =========================================================================
-- Section 4 -- the (4/3)^m valley ratio envelope
-- =========================================================================

/-- **Single-circuit ratio bound.**  For a circuit `(k, b)` with exit valley
    `x' >= 3`, `3 * 2^{k+b} (x'+1) < 4 * 3^{k+1} (x+1)`. -/
theorem single_circuit_valley_ratio_bound (x k b : Nat) (hb : 2 ≤ b)
    (hval : ValSeq x (circuit k b))
    (hx' : 3 ≤ syracuseOrbit x (k + 1)) :
    3 * 2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1) <
      4 * 3 ^ (k + 1) * (x + 1) := by
  have hshift := circuit_valley_shift_eq x k b hb hval
  have hy' : 4 ≤ syracuseOrbit x (k + 1) + 1 := by omega
  have h2b : 0 < 2 ^ (b - 1) := by positivity
  have hpowk : 0 < 2 ^ (k + 1) := by positivity
  -- key inequality `4 * 2^{k+1} * c < 2^{k+b} * (x'+1)`
  have hkey : 4 * 2 ^ (k + 1) * (2 ^ (b - 1) - 1) <
      2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1) := by
    rw [two_pow_val_eq k b hb]
    have h4c : 4 * (2 ^ (b - 1) - 1) < 2 ^ (b - 1) * (syracuseOrbit x (k + 1) + 1) := by
      have h1 : 4 * (2 ^ (b - 1) - 1) < 4 * 2 ^ (b - 1) := by
        have := h2b; omega
      have h2 : 4 * 2 ^ (b - 1) ≤ 2 ^ (b - 1) * (syracuseOrbit x (k + 1) + 1) := by
        rw [mul_comm 4 (2 ^ (b - 1))]
        exact Nat.mul_le_mul_left _ hy'
      exact lt_of_lt_of_le h1 h2
    calc
      4 * 2 ^ (k + 1) * (2 ^ (b - 1) - 1)
          = 2 ^ (k + 1) * (4 * (2 ^ (b - 1) - 1)) := by ring
      _ < 2 ^ (k + 1) * (2 ^ (b - 1) * (syracuseOrbit x (k + 1) + 1)) :=
            Nat.mul_lt_mul_of_pos_left h4c hpowk
      _ = 2 ^ (k + 1) * 2 ^ (b - 1) * (syracuseOrbit x (k + 1) + 1) := by ring
  have hpos : 2 ^ (k + 1) * (2 ^ (b - 1) - 1) ≤
      2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1) := by
    rw [two_pow_val_eq k b hb]
    have hle1 : 2 ^ (b - 1) - 1 ≤ 2 ^ (b - 1) := by
      have := h2b; omega
    have hle2 : 0 < syracuseOrbit x (k + 1) + 1 := by omega
    calc
      2 ^ (k + 1) * (2 ^ (b - 1) - 1) ≤ 2 ^ (k + 1) * 2 ^ (b - 1) :=
        Nat.mul_le_mul_left _ hle1
      _ ≤ 2 ^ (k + 1) * 2 ^ (b - 1) * (syracuseOrbit x (k + 1) + 1) :=
        Nat.le_mul_of_pos_right _ hle2
  have h3y : 3 ^ (k + 1) * (x + 1) =
      2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1) -
        2 ^ (k + 1) * (2 ^ (b - 1) - 1) := by
    omega
  have hZm : 4 * (2 ^ (k + 1) * (2 ^ (b - 1) - 1)) <
      2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1) := by
    rw [← mul_assoc]
    exact hkey
  calc
    3 * 2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1)
        = 3 * (2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1)) := by ring
    _ < 4 * (2 ^ (k + b) * (syracuseOrbit x (k + 1) + 1)) -
          4 * (2 ^ (k + 1) * (2 ^ (b - 1) - 1)) := by omega
    _ = 4 * (3 ^ (k + 1) * (x + 1)) := by
          rw [h3y]
          omega
    _ = 4 * 3 ^ (k + 1) * (x + 1) := by ring

/-- The list of valleys `y_j = x_j + 1`, `j < m`. -/
def valleyList (n : Nat) : List CircuitSpec → List Nat
  | [] => []
  | s :: rest => (n + 1) :: valleyList (syracuseOrbit n (s.1 + 1)) rest

/-- The list of exit valleys `y_{j+1}`, `j < m`. -/
def exitList (n : Nat) : List CircuitSpec → List Nat
  | [] => []
  | s :: rest =>
      (syracuseOrbit n (s.1 + 1) + 1) :: exitList (syracuseOrbit n (s.1 + 1)) rest

/-- Product of the valleys `y_j = x_j + 1`. -/
def valleyProd (n : Nat) : List CircuitSpec → Nat
  | [] => 1
  | s :: rest => (n + 1) * valleyProd (syracuseOrbit n (s.1 + 1)) rest

/-- Product of the exit valleys `y_{j+1}`. -/
def exitProd (n : Nat) : List CircuitSpec → Nat
  | [] => 1
  | s :: rest =>
      (syracuseOrbit n (s.1 + 1) + 1) * exitProd (syracuseOrbit n (s.1 + 1)) rest

lemma valleyProd_eq_prod (n : Nat) (cs : List CircuitSpec) :
    valleyProd n cs = (valleyList n cs).prod := by
  induction cs generalizing n with
  | nil => rfl
  | cons s rest ih => simp [valleyList, valleyProd, ih]

lemma exitProd_eq_prod (n : Nat) (cs : List CircuitSpec) :
    exitProd n cs = (exitList n cs).prod := by
  induction cs generalizing n with
  | nil => rfl
  | cons s rest ih => simp [exitList, exitProd, ih]

lemma valleyProd_pos (n : Nat) (cs : List CircuitSpec) : 0 < valleyProd n cs := by
  induction cs generalizing n with
  | nil => simp [valleyProd]
  | cons s rest ih =>
      have h : 0 < n + 1 := by omega
      simpa [valleyProd] using Nat.mul_pos h (ih (syracuseOrbit n (s.1 + 1)))

/-- A non-empty valley list starts with `n + 1`. -/
lemma valleyList_cons_tail (n : Nat) (cs : List CircuitSpec) (hne : cs ≠ []) :
    valleyList n cs = (n + 1) :: (valleyList n cs).tail := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons s rest =>
      cases h : valleyList (syracuseOrbit n (s.1 + 1)) rest with
      | nil => simp [valleyList, h]
      | cons z zs => simp [valleyList, h]

lemma valleyList_rotate_one (n : Nat) (cs : List CircuitSpec) (hne : cs ≠ []) :
    (valleyList n cs).rotate 1 = (valleyList n cs).tail ++ [n + 1] := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons s rest =>
      dsimp only [valleyList]
      rw [show (1 : Nat) = 0 + 1 by norm_num, List.rotate_cons_succ]
      simp

/-- The exit-valley list is the tail of the valley list followed by the
    closing valley. -/
lemma exitList_eq_tail_append (n : Nat) (cs : List CircuitSpec) (hne : cs ≠ []) :
    exitList n cs =
      (valleyList n cs).tail ++ [syracuseOrbit n (multiCircuit cs).length + 1] := by
  induction cs generalizing n with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
      by_cases hrest : rest = []
      · subst hrest
        simp [exitList, valleyList, multiCircuit]
      · have horb : syracuseOrbit (syracuseOrbit n (s.1 + 1)) (multiCircuit rest).length =
            syracuseOrbit n (multiCircuit (s :: rest)).length := by
          rw [multiCircuit_length_cons]
          exact (DiophantineCycleGap.orbit_add n (s.1 + 1) (multiCircuit rest).length).symm
        have hvl := valleyList_cons_tail (syracuseOrbit n (s.1 + 1)) rest hrest
        simp only [exitList, valleyList]
        rw [ih (syracuseOrbit n (s.1 + 1)) hrest, horb, hvl]
        simp

lemma exitProd_eq_valleyProd (n : Nat) (cs : List CircuitSpec) (hne : cs ≠ [])
    (hcyc : syracuseOrbit n (multiCircuit cs).length = n) :
    exitProd n cs = valleyProd n cs := by
  rw [exitProd_eq_prod, valleyProd_eq_prod]
  have h1 : exitList n cs = (valleyList n cs).tail ++ [n + 1] := by
    rw [exitList_eq_tail_append n cs hne, hcyc]
  have h2 : (valleyList n cs).rotate 1 = (valleyList n cs).tail ++ [n + 1] :=
    valleyList_rotate_one n cs hne
  rw [h1, ← h2]
  exact List.prod_rotate (valleyList n cs) 1

/-- Per-circuit numerator product `prod_j 3 * 2^{A_j} * y_{j+1}`. -/
def ratioNum (n : Nat) : List CircuitSpec → Nat
  | [] => 1
  | s :: rest =>
      3 * 2 ^ (s.1 + s.2) * (syracuseOrbit n (s.1 + 1) + 1) *
        ratioNum (syracuseOrbit n (s.1 + 1)) rest

/-- Per-circuit denominator product `prod_j 4 * 3^{M_j} * y_j`. -/
def ratioDen (n : Nat) : List CircuitSpec → Nat
  | [] => 1
  | s :: rest =>
      4 * 3 ^ (s.1 + 1) * (n + 1) * ratioDen (syracuseOrbit n (s.1 + 1)) rest

lemma ratioNum_eq (n : Nat) (cs : List CircuitSpec) :
    ratioNum n cs = 3 ^ cs.length * 2 ^ (multiCircuit cs).sum * exitProd n cs := by
  induction cs generalizing n with
  | nil => simp [ratioNum, multiCircuit, exitProd]
  | cons s rest ih =>
      have h2 : 2 ^ ((s.1 + s.2) + (multiCircuit rest).sum) =
          2 ^ (s.1 + s.2) * 2 ^ (multiCircuit rest).sum := pow_add _ _ _
      have h3 : 3 ^ (s :: rest).length = 3 * 3 ^ rest.length := by
        rw [show (s :: rest).length = rest.length + 1 by simp, pow_succ, Nat.mul_comm]
      rw [ratioNum, ih, multiCircuit_sum_cons, exitProd, h2, h3]
      ring

lemma ratioDen_eq (n : Nat) (cs : List CircuitSpec) :
    ratioDen n cs = 4 ^ cs.length * 3 ^ (multiCircuit cs).length * valleyProd n cs := by
  induction cs generalizing n with
  | nil => simp [ratioDen, multiCircuit, valleyProd]
  | cons s rest ih =>
      have h3 : 3 ^ ((s.1 + 1) + (multiCircuit rest).length) =
          3 ^ (s.1 + 1) * 3 ^ (multiCircuit rest).length := pow_add _ _ _
      have h4 : 4 ^ (s :: rest).length = 4 * 4 ^ rest.length := by
        rw [show (s :: rest).length = rest.length + 1 by simp, pow_succ, Nat.mul_comm]
      rw [ratioDen, ih, multiCircuit_length_cons, valleyProd, h3, h4]
      ring

lemma ratioNum_pos (n : Nat) (cs : List CircuitSpec) : 0 < ratioNum n cs := by
  induction cs generalizing n with
  | nil => simp [ratioNum]
  | cons s rest ih =>
      have h : 0 < 3 * 2 ^ (s.1 + s.2) * (syracuseOrbit n (s.1 + 1) + 1) := by positivity
      simpa [ratioNum] using Nat.mul_pos h (ih (syracuseOrbit n (s.1 + 1)))

/-- Multiplying the per-circuit inequalities: `ratioNum <= ratioDen`. -/
lemma ratioNum_le_ratioDen (n : Nat) (cs : List CircuitSpec)
    (hval : ValSeq n (multiCircuit cs))
    (hb : ∀ s ∈ cs, 2 ≤ s.2)
    (hval3 : ∀ r, r ≤ (multiCircuit cs).length → 3 ≤ syracuseOrbit n r) :
    ratioNum n cs ≤ ratioDen n cs := by
  induction cs generalizing n with
  | nil => simp [ratioNum, ratioDen]
  | cons s rest ih =>
      have hsplit := (valSeq_append_blocks n (circuitBlock s) (multiCircuit rest)).mp
        (by simpa [multiCircuit] using hval)
      have hb_s : 2 ≤ s.2 := hb s (by simp)
      have hb_rest : ∀ t ∈ rest, 2 ≤ t.2 := fun t ht => hb t (by simp [ht])
      have hx3 : 3 ≤ syracuseOrbit n (s.1 + 1) := by
        apply hval3 (s.1 + 1)
        rw [multiCircuit_length_cons]
        omega
      have hpc := single_circuit_valley_ratio_bound n s.1 s.2 hb_s
        (by simpa [circuitBlock] using hsplit.1) hx3
      have hval3' : ∀ r, r ≤ (multiCircuit rest).length →
          3 ≤ syracuseOrbit (syracuseOrbit n (s.1 + 1)) r := by
        intro r hr
        rw [← DiophantineCycleGap.orbit_add n (s.1 + 1) r]
        apply hval3
        rw [multiCircuit_length_cons]
        omega
      have hval2 : ValSeq (syracuseOrbit n (s.1 + 1)) (multiCircuit rest) := by
        simpa using hsplit.2
      have hih := ih (syracuseOrbit n (s.1 + 1)) hval2 hb_rest hval3'
      calc
        ratioNum n (s :: rest) =
            (3 * 2 ^ (s.1 + s.2) * (syracuseOrbit n (s.1 + 1) + 1)) *
              ratioNum (syracuseOrbit n (s.1 + 1)) rest := by simp [ratioNum]
        _ ≤ (4 * 3 ^ (s.1 + 1) * (n + 1)) *
              ratioDen (syracuseOrbit n (s.1 + 1)) rest :=
            Nat.mul_le_mul hpc.le hih
        _ = ratioDen n (s :: rest) := by simp [ratioDen]

/-- **Theorem (universal `(4/3)^m` valley ratio envelope).**  Every closed
    `m`-circuit Syracuse cycle with all valleys `x_j >= 3` satisfies
    `3^M < 2^A` and `2^A * 3^m < 3^M * 4^m`. -/
theorem multi_circuit_four_thirds_pow_bound (n : Nat) (cs : List CircuitSpec)
    (hval : ValSeq n (multiCircuit cs))
    (hcyc : syracuseOrbit n (multiCircuit cs).length = n)
    (hnpos : 0 < n) (hne : cs ≠ [])
    (hb : ∀ s ∈ cs, 2 ≤ s.2)
    (hval3 : ∀ r, r ≤ (multiCircuit cs).length → 3 ≤ syracuseOrbit n r) :
    3 ^ (multiCircuit cs).length < 2 ^ (multiCircuit cs).sum ∧
      2 ^ (multiCircuit cs).sum * 3 ^ cs.length <
        3 ^ (multiCircuit cs).length * 4 ^ cs.length := by
  have hM : 1 ≤ (multiCircuit cs).length := multiCircuit_length_pos cs hne
  have hcarry := syracuse_cycle_carry_eq n (multiCircuit cs) hval hcyc hnpos hM
  have hstrict : ratioNum n cs < ratioDen n cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons s rest =>
        have hsplit := (valSeq_append_blocks n (circuitBlock s) (multiCircuit rest)).mp
          (by simpa [multiCircuit] using hval)
        have hx3 : 3 ≤ syracuseOrbit n (s.1 + 1) := by
          apply hval3 (s.1 + 1)
          rw [multiCircuit_length_cons]
          omega
        have hpc := single_circuit_valley_ratio_bound n s.1 s.2 (hb s (by simp))
          (by simpa [circuitBlock] using hsplit.1) hx3
        have hrest : ratioNum (syracuseOrbit n (s.1 + 1)) rest ≤
            ratioDen (syracuseOrbit n (s.1 + 1)) rest := by
          have hval3' : ∀ r, r ≤ (multiCircuit rest).length →
              3 ≤ syracuseOrbit (syracuseOrbit n (s.1 + 1)) r := by
            intro r hr
            rw [← DiophantineCycleGap.orbit_add n (s.1 + 1) r]
            apply hval3
            rw [multiCircuit_length_cons]
            omega
          have hval2 : ValSeq (syracuseOrbit n (s.1 + 1)) (multiCircuit rest) := by
            simpa using hsplit.2
          exact ratioNum_le_ratioDen (syracuseOrbit n (s.1 + 1)) rest hval2
            (fun t ht => hb t (by simp [ht])) hval3'
        calc
          ratioNum n (s :: rest) =
              (3 * 2 ^ (s.1 + s.2) * (syracuseOrbit n (s.1 + 1) + 1)) *
                ratioNum (syracuseOrbit n (s.1 + 1)) rest := by simp [ratioNum]
          _ < (4 * 3 ^ (s.1 + 1) * (n + 1)) *
                ratioNum (syracuseOrbit n (s.1 + 1)) rest :=
              Nat.mul_lt_mul_of_pos_right hpc (ratioNum_pos _ _)
          _ ≤ (4 * 3 ^ (s.1 + 1) * (n + 1)) *
                ratioDen (syracuseOrbit n (s.1 + 1)) rest :=
              Nat.mul_le_mul_left _ hrest
          _ = ratioDen n (s :: rest) := by simp [ratioDen]
  rw [ratioNum_eq, ratioDen_eq, exitProd_eq_valleyProd n cs hne hcyc] at hstrict
  have hcancel := Nat.lt_of_mul_lt_mul_right hstrict
  constructor
  · exact hcarry.2
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hcancel

-- =========================================================================
-- Section 5 -- non-enumerative 3-circuit exclusion for 3 <= M <= 20
-- =========================================================================

/-- The 3-circuit right-hand side `W_3 = U_3`, written directly in terms of the
    three circuit lengths `M_j`, the three valuation sums `A_j` and the three
    descent valuations `b_j`.  This is the closed form of `valleyWeightSum` on
    three circuits, kept in explicit form so the kernel certificate below is
    cheap to evaluate. -/
def threeCircuitWB (M1 M2 M3 A1 A2 b1 b2 b3 : Nat) : Nat :=
  3 ^ (M2 + M3) * 2 ^ M1 * (2 ^ (b1 - 1) - 1)
    + 3 ^ M3 * 2 ^ (A1 + M2) * (2 ^ (b2 - 1) - 1)
    + 2 ^ (A1 + A2 + M3) * (2 ^ (b3 - 1) - 1)

/-- Parameter-only necessary conditions for a non-trivial 3-circuit cycle.
    `M1, M2` are two circuit lengths and `b1, b2` their descent valuations;
    the third circuit is forced by `M = sum M_j` and `A = sum A_j`.  The
    starting value is never a parameter. -/
def threeCircuitCandidateB (M A M1 M2 b1 b2 : Nat) : Bool :=
  let M3 := M - M1 - M2
  let b3 := A - M + 3 - b1 - b2
  let D := 2 ^ A - 3 ^ M
  let W := threeCircuitWB M1 M2 M3 (M1 + b1 - 1) (M2 + b2 - 1) b1 b2 b3
  decide (1 ≤ M1) && decide (1 ≤ M2) && decide (1 ≤ M3) &&
    decide (2 ≤ b1) && decide (2 ≤ b2) && decide (2 ≤ b3) &&
    decide (3 ^ M < 2 ^ A) && decide (27 * 2 ^ A < 64 * 3 ^ M) &&
    decide (D ∣ W) && decide (4 ≤ W / D)

/-- `true` iff some circuit shape `(A, M1, M2, b1, b2)` passes the
    parameter-only test.  `A < 2M+1` is justified by
    `OrbitProductBound.cycle_two_pow_le_four_pow` (`A <= 2M`). -/
def threeCircuitFeasibleB (M : Nat) : Bool :=
  (List.range (2 * M + 1)).any fun A =>
    if decide (3 ^ M < 2 ^ A) then
      if decide (27 * 2 ^ A < 64 * 3 ^ M) then
        (List.range M).any fun M1 =>
          (List.range M).any fun M2 =>
            (List.range (A - M + 3)).any fun b1 =>
              (List.range (A - M + 3)).any fun b2 =>
                threeCircuitCandidateB M A M1 M2 b1 b2
      else false
    else false

/-- Kernel certificate: no 3-circuit shape survives for `3 <= M <= 20`. -/
lemma threeCircuitFeasibleB_3_le_20 (M : Nat) (h3 : 3 ≤ M) (h20 : M ≤ 20) :
    threeCircuitFeasibleB M = false := by
  interval_cases M <;> decide

/-- **Theorem (3-circuit exclusion, `3 <= M <= 20`).**  No non-trivial
    3-circuit Syracuse cycle exists with total odd steps `M <= 20`, whatever
    the starting value: all three exit valleys are `>= 3`, yet the coupled
    divisibility `(2^A-3^M) | U_3` inside the window
    `27 * 2^A < 64 * 3^M` is impossible.  The starting value is never
    enumerated. -/
theorem no_three_circuit_cycle_up_to_M20 (n : Nat) (s0 s1 s2 : CircuitSpec)
    (hval : ValSeq n (multiCircuit [s0, s1, s2]))
    (hcyc : syracuseOrbit n (multiCircuit [s0, s1, s2]).length = n)
    (hnpos : 0 < n)
    (hval3 : ∀ r, r ≤ (multiCircuit [s0, s1, s2]).length → 3 ≤ syracuseOrbit n r)
    (hb : ∀ s ∈ [s0, s1, s2], 2 ≤ s.2)
    (hMle : (multiCircuit [s0, s1, s2]).length ≤ 20) : False := by
  let M := (multiCircuit [s0, s1, s2]).length
  let A := (multiCircuit [s0, s1, s2]).sum
  let Wc := threeCircuitWB (s0.1 + 1) (s1.1 + 1) (s2.1 + 1)
    (s0.1 + s0.2) (s1.1 + s1.2) s0.2 s1.2 s2.2
  have hne : [s0, s1, s2] ≠ [] := by simp
  have hb0 : 2 ≤ s0.2 := hb s0 (by simp)
  have hb1 : 2 ≤ s1.2 := hb s1 (by simp)
  have hb2 : 2 ≤ s2.2 := hb s2 (by simp)
  have hMval : M = (s0.1 + 1) + (s1.1 + 1) + (s2.1 + 1) := by
    simp only [M, multiCircuit, circuitBlock_length, List.length_append,
      List.length_cons, List.length_nil]
    omega
  have hAval : A = (s0.1 + s0.2) + (s1.1 + s1.2) + (s2.1 + s2.2) := by
    simp only [A, multiCircuit, circuitBlock_sum, List.sum_append,
      List.sum_cons, List.sum_nil]
    omega
  have henv := multi_circuit_four_thirds_pow_bound n [s0, s1, s2] hval hcyc hnpos hne
    hb hval3
  have h3M : 3 ^ M < 2 ^ A := henv.1
  have h27 : 27 * 2 ^ A < 64 * 3 ^ M := by
    have h := henv.2
    have h3 : ([s0, s1, s2]).length = 3 := rfl
    rw [h3] at h
    norm_num at h
    simpa [M, A, mul_comm] using h
  have hDpos : 0 < 2 ^ A - 3 ^ M := Nat.sub_pos_iff_lt.mpr h3M
  have htel := multi_circuit_valley_telescope n [s0, s1, s2] hval hcyc hnpos hne hb
  -- bridge from the recursive `valleyWeightSum` to the explicit `W_3`
  have hW : valleyWeightSum [s0, s1, s2] = Wc := by
    simp only [Wc, valleyWeightSum, multiCircuit, circuitBlock, circuit,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
      nsmul_eq_mul, Nat.mul_one, threeCircuitWB]
    simp only [pow_add, pow_one]
    ring
  have hdvd : (2 ^ A - 3 ^ M) ∣ Wc := ⟨n + 1, by rw [← hW]; exact htel.symm⟩
  have hVeq : Wc = (2 ^ A - 3 ^ M) * (n + 1) := by rw [← hW]; exact htel.symm
  have hquot : Wc / (2 ^ A - 3 ^ M) = n + 1 := by
    rw [hVeq]
    exact Nat.mul_div_right _ hDpos
  have hn3 : 3 ≤ n := by
    have h := hval3 0 (by omega)
    simpa [syracuseOrbit] using h
  have h4 : 4 ≤ Wc / (2 ^ A - 3 ^ M) := by
    rw [hquot]
    omega
  have hA2M : A ≤ 2 * M := by
    have h := (cycle_two_pow_le_four_pow n M A (multiCircuit [s0, s1, s2])
      hval rfl rfl hnpos hcyc).2
    simpa [M, A] using h
  have hcand : threeCircuitCandidateB M A (s0.1 + 1) (s1.1 + 1) s0.2 s1.2 = true := by
    unfold threeCircuitCandidateB
    dsimp only
    rw [show M - (s0.1 + 1) - (s1.1 + 1) = s2.1 + 1 by omega]
    rw [show A - M + 3 - s0.2 - s1.2 = s2.2 by omega]
    rw [show (s0.1 + 1) + s0.2 - 1 = s0.1 + s0.2 by omega]
    rw [show (s1.1 + 1) + s1.2 - 1 = s1.1 + s1.2 by omega]
    have h1a : 1 ≤ s0.1 + 1 := by omega
    have h1b : 1 ≤ s1.1 + 1 := by omega
    have h1c : 1 ≤ s2.1 + 1 := by omega
    simp [Wc, h1a, h1b, h1c, hb0, hb1, hb2, h3M, h27, hdvd, h4]
  have hfeas : threeCircuitFeasibleB M = true := by
    have h3Mb : decide (3 ^ M < 2 ^ A) = true := decide_eq_true_eq.mpr h3M
    have h27b : decide (27 * 2 ^ A < 64 * 3 ^ M) = true := decide_eq_true_eq.mpr h27
    simp only [threeCircuitFeasibleB, List.any_eq_true]
    refine ⟨A, List.mem_range.mpr (by omega), ?_⟩
    simp only [h3Mb, h27b, ite_true, List.any_eq_true]
    exact ⟨s0.1 + 1, List.mem_range.mpr (by omega),
      s1.1 + 1, List.mem_range.mpr (by omega),
      s0.2, List.mem_range.mpr (by omega),
      s1.2, List.mem_range.mpr (by omega), hcand⟩
  have hfalse : threeCircuitFeasibleB M = false :=
    threeCircuitFeasibleB_3_le_20 M (by omega) (by simpa [M] using hMle)
  rw [hfalse] at hfeas
  cases hfeas

-- =========================================================================
-- Section 6 -- axiom audit
-- =========================================================================

#print axioms syracuseCarryNum_append
#print axioms carry_add_pow_eq_valleyWeightSum
#print axioms multi_circuit_valley_telescope
#print axioms single_circuit_telescope_specialization
#print axioms two_circuit_telescope_specialization
#print axioms single_circuit_valley_ratio_bound
#print axioms multi_circuit_four_thirds_pow_bound
#print axioms threeCircuitFeasibleB_3_le_20
#print axioms no_three_circuit_cycle_up_to_M20

end MultiCircuitObstruction
end CollatzAdicBase
