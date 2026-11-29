import CollatzAdicBase.CarryCycleObstruction
import CollatzAdicBase.SyracuseLogDrift

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# Endgame Wall B: Diophantine gaps and cycle minima

This module couples the extremal carry-cycle window

    3^M - 2^M <= (2^A - 3^M) n_0 <= C_max(M,A)

with the cycle-minimum envelope and the continued-fraction structure of
`log_2 3`.  The three main results are

* `cycle_gap_upper_of_min` -- positive Diophantine gap and the upper window;
* `cycle_exponent_ratio_window` -- the cleared-denominator inequality directly
  linking `2^A` and `3^M` to `n_0`;
* `no_nontrivial_cycle_small_M` -- kernel-verified exclusion of every
  non-trivial accelerated Syracuse cycle with `1 <= M <= 12`, obtained from
  the carry-cycle divisibility/window constraints plus the elementary product
  bound `2^A * 3^M <= 10^M` (valid for a cycle whose minimum is at least 3).

All theorems use only core Lean axioms: no `sorry`, no `admit`, no custom
axioms.  The finite exclusion is `by decide` (kernel reduction), not
`native_decide` and not an external search oracle.
-/

namespace CollatzAdicBase

namespace DiophantineCycleGap

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw
open CarryCouplingObstruction
open CycleExclusion
open CarryBlockRigidity
open CarryCycleObstruction

-- =========================================================================
-- Section 1 -- the closed-form extremal envelope
-- =========================================================================

/-- The extremal upper envelope `C_max(M,A)`. -/
def cMax (M A : Nat) : Nat :=
  3 ^ (M - 1) + 2 ^ (A - M + 1) * (3 ^ (M - 1) - 2 ^ (M - 1))

/-- `cMax` agrees with the carry numerator of the front-loaded profile. -/
lemma cMax_eq_frontloaded (M A : Nat) (hM : 1 ≤ M) (hMA : M ≤ A) :
    cMax M A = syracuseCarryNum ((A - M + 1) :: List.replicate (M - 1) 1) := by
  symm
  exact carryNum_frontloaded_closed M A hM hMA

-- =========================================================================
-- Section 2 -- gap-to-minimum reciprocity
-- =========================================================================

/-- **Theorem 1 (gap upper bound).**  On any cycle the Diophantine gap is
    positive and `N * n_0 <= C_max(M,A)`. -/
theorem cycle_gap_upper_of_min (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) (hpos : ∀ x ∈ as, 1 ≤ x) :
    0 < 2 ^ as.sum - 3 ^ as.length ∧
    (2 ^ as.sum - 3 ^ as.length) * n ≤ cMax as.length as.sum := by
  have hwin := syracuse_cycle_window n as hval hcyc hnpos hM hpos
  have hcy := syracuse_cycle_carry_eq n as hval hcyc hnpos hM
  exact ⟨Nat.sub_pos_iff_lt.mpr hcy.2, by simpa [cMax] using hwin.2.1⟩

/- The cleared-denominator form of the reciprocity in Phase 1 is exactly the
   second conjunct above.  Dividing by `n` (positive) gives the stated upper
   bound `N <= C_max / n`, and in particular with `n = n_min >= N_min`. -/

/-- Upper bound on the gap after dividing by a positive cycle minimum. -/
theorem gap_le_cmax_div_nmin (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) (hpos : ∀ x ∈ as, 1 ≤ x) :
    2 ^ as.sum - 3 ^ as.length ≤ cMax as.length as.sum / n := by
  have h := (cycle_gap_upper_of_min n as hval hcyc hnpos hM hpos).2
  exact (Nat.le_div_iff_mul_le hnpos).2 (by simpa [mul_comm] using h)

/-- The carry-cycle divisibility filter in cleared form:
    `(2^A - 3^M) ∣ C(a)`, witnessed by the cycle element itself. -/
theorem cycle_gap_dvd_carry (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) :
    2 ^ as.sum - 3 ^ as.length ∣ syracuseCarryNum as := by
  exact ⟨n, (syracuse_cycle_carry_eq n as hval hcyc hnpos hM).1.symm⟩

-- =========================================================================
-- Section 3 -- cleared exponent-ratio window
-- =========================================================================

/-- `3^(M-1)(3n+1) = 3^M n + 3^(M-1)` for `M >= 1`. -/
lemma three_pow_mul_succ (M n : Nat) (hM : 1 ≤ M) :
    3 ^ (M - 1) * (3 * n + 1) = 3 ^ M * n + 3 ^ (M - 1) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [show L + 1 - 1 = L by omega, pow_succ]
  ring

/-- **Theorem 2 (exponent-ratio window).**  The exact inequality
    `3^M < 2^A` and the cleared-denominator form
    `2^A n_0 <= 3^(M-1)(3n_0+1) + 2^(A-M+1)(3^(M-1)-2^(M-1))`. -/
theorem cycle_exponent_ratio_window (n : Nat) (as : List Nat) (hval : ValSeq n as)
    (hcyc : syracuseOrbit n as.length = n) (hnpos : 0 < n)
    (hM : 1 ≤ as.length) (hpos : ∀ x ∈ as, 1 ≤ x) :
    3 ^ as.length < 2 ^ as.sum ∧
    2 ^ as.sum * n ≤
      3 ^ (as.length - 1) * (3 * n + 1) +
        2 ^ (as.sum - as.length + 1) *
          (3 ^ (as.length - 1) - 2 ^ (as.length - 1)) := by
  have heq := syracuse_cycle_carry_eq n as hval hcyc hnpos hM
  have hmax := syracuseCarryNum_max_bound as hpos (by intro hnil; subst as; simp at hM)
  constructor
  · exact heq.2
  · have hle : (2 ^ as.sum - 3 ^ as.length) * n ≤ cMax as.length as.sum := by
      rw [heq.1]
      simpa [cMax] using hmax
    calc
      2 ^ as.sum * n
          = ((2 ^ as.sum - 3 ^ as.length) + 3 ^ as.length) * n := by
              rw [Nat.sub_add_cancel (Nat.le_of_lt heq.2)]
      _ = 3 ^ as.length * n + (2 ^ as.sum - 3 ^ as.length) * n := by ring
      _ ≤ 3 ^ as.length * n + cMax as.length as.sum := Nat.add_le_add_left hle _
      _ = 3 ^ (as.length - 1) * (3 * n + 1) +
            2 ^ (as.sum - as.length + 1) *
              (3 ^ (as.length - 1) - 2 ^ (as.length - 1)) := by
              rw [three_pow_mul_succ as.length n hM]
              simp [cMax, add_assoc]

-- =========================================================================
-- Section 4 -- product bounds for a cycle with a large minimum
-- =========================================================================

/-- Product of the starting points of the `M` accelerated steps. -/
def orbitProd (n : Nat) : List Nat → Nat
  | [] => 1
  | _ :: as => n * orbitProd (syracuseStep n) as

/-- Product of the numerators `3 n_t + 1` of the `M` accelerated steps. -/
def stepProd (n : Nat) : List Nat → Nat
  | [] => 1
  | _ :: as => (3 * n + 1) * stepProd (syracuseStep n) as

/-- `orbitProd` is positive for a positive start. -/
lemma orbitProd_pos (n : Nat) (hn : 0 < n) (as : List Nat) : 0 < orbitProd n as := by
  induction as generalizing n with
  | nil => simp [orbitProd]
  | cons a as ih =>
      have hstep : 0 < syracuseStep n := by
        have h := syracuseStep_mul_pow_v2 n
        nlinarith [show 0 < 3 * n + 1 by omega,
                   show 0 < 2 ^ v2 (3 * n + 1) by positivity]
      simpa [orbitProd] using Nat.mul_pos hn (ih (syracuseStep n) hstep)

/-- Each step numerator is `2^{a_t}` times the next orbit point, so
    `stepProd = 2^A * orbitProd` of the tail. -/
lemma stepProd_eq (n : Nat) (as : List Nat) (hval : ValSeq n as) :
    stepProd n as = 2 ^ as.sum * orbitProd (syracuseStep n) as := by
  induction as generalizing n with
  | nil => simp [stepProd, orbitProd]
  | cons a as ih =>
      simp only [ValSeq] at hval
      have hv : v2 (3 * n + 1) = a := hval.1
      have hval' : ValSeq (syracuseStep n) as := hval.2
      have ih' := ih (syracuseStep n) hval'
      have hstep : 2 ^ a * syracuseStep n = 3 * n + 1 := by
        have h0 := syracuseStep_mul_pow_v2 n
        rw [hv] at h0
        nlinarith
      simp only [stepProd, orbitProd, List.sum_cons]
      rw [ih', ← hstep]
      calc
        (2 ^ a * syracuseStep n) *
              (2 ^ as.sum * orbitProd (syracuseStep (syracuseStep n)) as)
            = (2 ^ a * 2 ^ as.sum) *
              (syracuseStep n * orbitProd (syracuseStep (syracuseStep n)) as) := by ring
        _ = 2 ^ (a + as.sum) *
              (syracuseStep n * orbitProd (syracuseStep (syracuseStep n)) as) := by rw [pow_add]

/-- Rotating a finite orbit by one step preserves the product of orbit points
    when the orbit closes. -/
lemma orbitProd_rotate (n : Nat) (as : List Nat) :
    orbitProd n as * syracuseOrbit n as.length =
      orbitProd (syracuseStep n) as * n := by
  induction as generalizing n with
  | nil => simp [orbitProd, syracuseOrbit]
  | cons a as ih =>
      have ih' := ih (syracuseStep n)
      simp only [orbitProd, List.length_cons]
      rw [syracuseOrbit_succ]
      calc
        (n * orbitProd (syracuseStep n) as) * syracuseOrbit (syracuseStep n) as.length
            = n * (orbitProd (syracuseStep n) as *
                 syracuseOrbit (syracuseStep n) as.length) := by ring
        _ = n * (orbitProd (syracuseStep (syracuseStep n)) as * syracuseStep n) := by rw [ih']
        _ = (syracuseStep n * orbitProd (syracuseStep (syracuseStep n)) as) * n := by ring

/-- If every orbit point is at least `nmin`, every step numerator is at most
    `(3 nmin + 1)/nmin` times that point; clearing denominators gives the
    product inequality. -/
lemma stepProd_min_bound (nmin n : Nat) (as : List Nat)
    (hmin : ∀ t, t ≤ as.length → nmin ≤ syracuseOrbit n t) :
    stepProd n as * nmin ^ as.length ≤ (3 * nmin + 1) ^ as.length * orbitProd n as := by
  induction as generalizing n with
  | nil => simp [stepProd, orbitProd]
  | cons a as ih =>
      have hnle : nmin ≤ n := by simpa [syracuseOrbit] using hmin 0 (by omega)
      have hstepineq : (3 * n + 1) * nmin ≤ (3 * nmin + 1) * n := by
        calc
          (3 * n + 1) * nmin = 3 * n * nmin + nmin := by ring
          _ ≤ 3 * n * nmin + n := Nat.add_le_add_left hnle _
          _ = (3 * nmin + 1) * n := by ring
      have htail : ∀ t, t ≤ as.length → nmin ≤ syracuseOrbit (syracuseStep n) t := by
        intro t ht
        have h' : nmin ≤ syracuseOrbit n (t + 1) :=
          hmin (t + 1) (by simpa using Nat.succ_le_succ ht)
        simpa [syracuseOrbit_succ] using h'
      have ih' := ih (syracuseStep n) htail
      simp only [stepProd, orbitProd, List.length_cons, pow_succ]
      calc
        (3 * n + 1) * stepProd (syracuseStep n) as * (nmin ^ as.length * nmin)
            = ((3 * n + 1) * nmin) *
                (stepProd (syracuseStep n) as * nmin ^ as.length) := by ring
        _ ≤ ((3 * nmin + 1) * n) *
                (stepProd (syracuseStep n) as * nmin ^ as.length) :=
              Nat.mul_le_mul_right _ hstepineq
        _ = (3 * nmin + 1) * n *
                (stepProd (syracuseStep n) as * nmin ^ as.length) := by ring
        _ ≤ (3 * nmin + 1) * n *
                ((3 * nmin + 1) ^ as.length * orbitProd (syracuseStep n) as) :=
              Nat.mul_le_mul_left _ ih'
        _ = ((3 * nmin + 1) ^ as.length * (3 * nmin + 1)) *
                (n * orbitProd (syracuseStep n) as) := by ring

/-- For a closed orbit with minimum at least `nmin >= 3`, the product bound
    specializes to `2^A nmin^M <= (3 nmin + 1)^M`. -/
lemma cycle_pow_bound_aux (n nmin M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hval : ValSeq n as)
    (hlen : as.length = M) (hsum : as.sum = A)
    (hcyc : syracuseOrbit n M = n) (hnmin3 : 3 ≤ nmin)
    (hmin : ∀ t, t ≤ M → nmin ≤ syracuseOrbit n t) :
    2 ^ A * nmin ^ M ≤ (3 * nmin + 1) ^ M := by
  subst M
  subst A
  have hcyc' : syracuseOrbit n as.length = n := by simpa using hcyc
  have hrot := orbitProd_rotate n as
  rw [hcyc'] at hrot
  have hrot' : orbitProd n as = orbitProd (syracuseStep n) as :=
    Nat.eq_of_mul_eq_mul_right hnpos hrot
  have hA := stepProd_eq n as hval
  rw [← hrot'] at hA
  have hC := stepProd_min_bound nmin n as (by intro t ht; exact hmin t ht)
  rw [hA] at hC
  have hOp : 0 < orbitProd n as := orbitProd_pos n hnpos as
  have hC' : orbitProd n as * (2 ^ as.sum * nmin ^ as.length) ≤
      orbitProd n as * (3 * nmin + 1) ^ as.length := by
    calc
      orbitProd n as * (2 ^ as.sum * nmin ^ as.length)
          = (2 ^ as.sum * orbitProd n as) * nmin ^ as.length := by ring
      _ ≤ (3 * nmin + 1) ^ as.length * orbitProd n as := hC
      _ = orbitProd n as * (3 * nmin + 1) ^ as.length := by ring
  exact Nat.le_of_mul_le_mul_left hC' hOp

/-- With `nmin >= 3` one has `3(3 nmin + 1) <= 10 nmin`, hence
    `2^A 3^M <= 10^M`: the key finiteness bound for small `M`. -/
lemma cycle_gap_power_bound (n nmin M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hval : ValSeq n as)
    (hlen : as.length = M) (hsum : as.sum = A)
    (hcyc : syracuseOrbit n M = n) (hnmin3 : 3 ≤ nmin)
    (hmin : ∀ t, t ≤ M → nmin ≤ syracuseOrbit n t) :
    2 ^ A * 3 ^ M ≤ 10 ^ M := by
  have hp := cycle_pow_bound_aux n nmin M A as hnpos hval hlen hsum hcyc hnmin3 hmin
  have hbase : 3 * (3 * nmin + 1) ≤ 10 * nmin := by nlinarith
  have hp3 : 3 ^ M * (3 * nmin + 1) ^ M ≤ 10 ^ M * nmin ^ M := by
    have h := Nat.pow_le_pow_left hbase M
    simpa [mul_pow] using h
  have hmul : (2 ^ A * nmin ^ M) * 3 ^ M ≤ (3 * nmin + 1) ^ M * 3 ^ M :=
    Nat.mul_le_mul_right _ hp
  have hchain : (2 ^ A * 3 ^ M) * nmin ^ M ≤ 10 ^ M * nmin ^ M := by
    calc
      (2 ^ A * 3 ^ M) * nmin ^ M = (2 ^ A * nmin ^ M) * 3 ^ M := by ring
      _ ≤ (3 * nmin + 1) ^ M * 3 ^ M := hmul
      _ = 3 ^ M * (3 * nmin + 1) ^ M := by ring
      _ ≤ 10 ^ M * nmin ^ M := hp3
  exact Nat.le_of_mul_le_mul_right hchain (by positivity : 0 < nmin ^ M)

-- =========================================================================
-- Section 5 -- kernel-checked exclusion for small cycle lengths
-- =========================================================================

/-- Kernel-reducible decomposition `n = 2^k * l` with `l` odd.  `padicValNat`
    is opaque to kernel reduction, so the finite `decide` sweep uses this
    explicit recursion instead; `v2fast_eq_v2` below identifies the two. -/
def v2decompFuel : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | k + 1, n =>
      if n = 0 then (0, 0)
      else if n % 2 = 1 then (0, n)
      else
        let p := v2decompFuel k (n / 2)
        (p.1 + 1, p.2)

/-- The kernel-reducible 2-adic decomposition (fuel `n` always suffices). -/
def v2decomp (n : Nat) : Nat × Nat := v2decompFuel n n

/-- The kernel-reducible 2-adic valuation. -/
def v2fast (n : Nat) : Nat := (v2decomp n).1

/-- Correctness of the fuel-indexed decomposition. -/
lemma v2decompFuel_spec (k n : Nat) (henough : n < 2 ^ (k + 1)) (hn : n ≠ 0) :
    2 ^ (v2decompFuel k n).1 * (v2decompFuel k n).2 = n ∧
      (v2decompFuel k n).2 % 2 = 1 := by
  induction k generalizing n with
  | zero =>
      have hn1 : n = 1 := by omega
      subst n
      simp [v2decompFuel]
  | succ k ih =>
      by_cases hodd : n % 2 = 1
      · simp [v2decompFuel, hn, hodd]
      · have hn2dvd : 2 ∣ n := by
          have hm := Nat.mod_two_eq_zero_or_one n
          exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hn2 : n / 2 ≠ 0 := by
          have hm := Nat.mod_two_eq_zero_or_one n
          omega
        have hhalf : n / 2 < 2 ^ (k + 1) := by
          apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).2
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using henough
        have ih' := ih (n / 2) hhalf hn2
        have hdecomp : n / 2 * 2 = n := Nat.div_mul_cancel hn2dvd
        simp only [v2decompFuel, hn, hodd, ↓reduceDIte, ite_false]
        constructor
        · rw [pow_succ]
          calc
            2 ^ (v2decompFuel k (n / 2)).1 * 2 * (v2decompFuel k (n / 2)).2
                = (2 ^ (v2decompFuel k (n / 2)).1 * (v2decompFuel k (n / 2)).2) * 2 := by ring
            _ = (n / 2) * 2 := by rw [ih'.1]
            _ = n := hdecomp
        · exact ih'.2

/-- Correctness of the decomposition. -/
lemma v2decomp_spec (n : Nat) (hn : n ≠ 0) :
    2 ^ (v2decomp n).1 * (v2decomp n).2 = n ∧ (v2decomp n).2 % 2 = 1 := by
  unfold v2decomp
  apply v2decompFuel_spec n n
  · exact lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega))
  · exact hn

/-- The fast valuation agrees with `SyracuseLogDrift.v2`. -/
lemma v2fast_eq_v2 (n : Nat) (hn : n ≠ 0) : v2fast n = v2 n := by
  have hs := v2decomp_spec n hn
  have hl : ¬ 2 ∣ (v2decomp n).2 := by
    intro h
    have hmod : (v2decomp n).2 % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have hm := Nat.maxPowDvdDiv_of_pow_mul_eq hn hs.1 hl
  have hfst := congrArg Prod.fst hm
  dsimp [v2fast]
  simpa [v2, padicValNat] using hfst.symm

/-- Kernel-reducible accelerated Syracuse step. -/
def syracuseStepFast (n : Nat) : Nat := (3 * n + 1) / 2 ^ v2fast (3 * n + 1)

/-- The fast step agrees with `syracuseStep`. -/
lemma syracuseStepFast_eq (n : Nat) : syracuseStepFast n = syracuseStep n := by
  have hn : 3 * n + 1 ≠ 0 := by omega
  rw [syracuseStepFast, v2fast_eq_v2 (3 * n + 1) hn]
  have h := syracuseStep_mul_pow_v2 n
  rw [mul_comm] at h
  nth_rewrite 1 [← h]
  exact Nat.mul_div_right _ (by positivity)

/-- Simulate `M` accelerated steps, returning the endpoint and valuations. -/
def stepVals (n : Nat) : Nat → List Nat × Nat
  | 0 => ([], n)
  | M + 1 =>
      let a := v2fast (3 * n + 1)
      let p := stepVals (syracuseStepFast n) M
      (a :: p.1, p.2)

/-- The simulation reproduces any genuine valuation sequence. -/
lemma stepVals_eq_of_valSeq (n M : Nat) (as : List Nat) (hval : ValSeq n as)
    (hlen : as.length = M) : stepVals n M = (as, syracuseOrbit n M) := by
  induction as generalizing n M with
  | nil =>
      simp at hlen
      subst M
      simp [stepVals, syracuseOrbit]
  | cons a as ih =>
      simp only [ValSeq] at hval
      have hv : v2 (3 * n + 1) = a := hval.1
      have hval' : ValSeq (syracuseStep n) as := hval.2
      have hvalfast : ValSeq (syracuseStepFast n) as := by
        simpa [syracuseStepFast_eq] using hval'
      have hvfast : v2fast (3 * n + 1) = a := by
        rw [v2fast_eq_v2 (3 * n + 1) (by omega)]
        exact hv
      have hMeq : M = as.length + 1 := by
        rw [← hlen]
        simp
      rw [hMeq]
      simp only [stepVals]
      rw [hvfast]
      rw [ih (syracuseStepFast n) as.length hvalfast rfl]
      simp only [Prod.mk.injEq, true_and]
      rw [syracuseStepFast_eq n]
      rw [syracuseOrbit_succ]

/-- A decidable exhaustive filter for one parameter pair.  A non-trivial
    cycle element obeys `n <= cMax M A / (2^A - 3^M)`, so testing every odd
    `n` up to that bound is complete. -/
def noNontrivialCycleAt (M A : Nat) : Bool :=
  let N := 2 ^ A - 3 ^ M
  if N = 0 then true else
  let U := cMax M A / N
  (List.range (U + 1)).all fun n =>
    !(2 ≤ n && n % 2 == 1 &&
      let p := stepVals n M
      p.2 == n && p.1.sum == A)

/-- Kernel-verified sweep over `1 <= M <= 12`, `M <= A <= 20`. -/
def noNontrivialCycleSmallM : Bool :=
  (List.range 13).all fun Mi =>
    let M := Mi + 1
    (List.range (21 - M)).all fun dA =>
      noNontrivialCycleAt M (M + dA)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
lemma noNontrivialCycleSmallM_true : noNontrivialCycleSmallM = true := by
  decide

/-- The accelerated orbit from `1` is stationary. -/
lemma orbit_one : ∀ k : Nat, syracuseOrbit 1 k = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [syracuseOrbit, ih]
      have hv : v2 (3 * 1 + 1) = 2 := by
        apply (v2_eq_iff (by norm_num)).mpr
        constructor <;> norm_num
      have h := syracuseStep_mul_pow_v2 1
      rw [hv] at h
      norm_num at h
      rw [show syracuseStep 1 = 1 by omega]

/-- The accelerated orbit composes additively. -/
lemma orbit_add (m k l : Nat) :
    syracuseOrbit m (k + l) = syracuseOrbit (syracuseOrbit m k) l := by
  induction l generalizing m k with
  | zero => rfl
  | succ l ih =>
      change syracuseStep (syracuseOrbit m (k + l)) =
        syracuseStep (syracuseOrbit (syracuseOrbit m k) l)
      rw [ih]

/-- **Theorem 3 (small cycle lengths).**  No non-trivial accelerated Syracuse
    cycle exists with `1 <= M <= 12`.  The proof is algebraic (the product
    bound) plus a kernel reduction of a finite decidable sweep; there are no
    search axioms and no `native_decide`. -/
theorem no_nontrivial_cycle_small_M (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn2 : 2 ≤ n)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hpos : ∀ x ∈ as, 1 ≤ x)
    (hM : 1 ≤ M) (hMle : M ≤ 12) (hleA : M ≤ A)
    (hcyc : syracuseOrbit n M = n) : False := by
  -- every cycle element is odd
  have hodd : n % 2 = 1 := by
    cases as with
    | nil => simp at hlen; omega
    | cons a as' =>
        simp only [ValSeq] at hval
        have ha1 : 1 ≤ a := hpos a (by simp)
        have hv : v2 (3 * n + 1) = a := hval.1
        have hdvd : 2 ^ a ∣ 3 * n + 1 := (v2_eq_iff (by omega)).mp (by simpa [hv]) |>.1
        have h2pow : 2 ∣ 2 ^ a := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          simp [pow_succ]
        have h2dvd : 2 ∣ 3 * n + 1 := dvd_trans h2pow hdvd
        have hmod : (3 * n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
        omega
  -- the minimum orbit element
  let s : Finset Nat := (Finset.range M).image (fun t => syracuseOrbit n t)
  have hsne : s.Nonempty := by
    refine ⟨syracuseOrbit n 0, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hM, rfl⟩
  let nmin := s.min' hsne
  have hmin_le : ∀ t, t < M → nmin ≤ syracuseOrbit n t := by
    intro t ht
    exact Finset.min'_le s (syracuseOrbit n t)
      (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  have horbit_ge3 : ∀ t, t < M → 3 ≤ syracuseOrbit n t := by
    intro t ht
    have hod := syracuseOrbit_odd n hodd t
    have hne1 : syracuseOrbit n t ≠ 1 := by
      intro h1
      have hdecomp : M = t + (M - t) := by omega
      have htail : syracuseOrbit n M = syracuseOrbit (syracuseOrbit n t) (M - t) := by
        calc
          syracuseOrbit n M = syracuseOrbit n (t + (M - t)) :=
            congrArg (syracuseOrbit n) hdecomp
          _ = syracuseOrbit (syracuseOrbit n t) (M - t) := orbit_add n t (M - t)
      have htail1 : syracuseOrbit n M = 1 := by
        rw [htail, h1, orbit_one]
      rw [hcyc] at htail1
      omega
    omega
  have hnmin3 : 3 ≤ nmin := by
    dsimp [nmin]
    apply Finset.le_min'
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    exact horbit_ge3 t (Finset.mem_range.mp ht)
  -- finiteness bound A <= 20 from 2^A 3^M <= 10^M
  have hmin_all : ∀ t, t ≤ M → nmin ≤ syracuseOrbit n t := by
    intro t ht
    by_cases hlt : t < M
    · exact hmin_le t hlt
    · have htM : t = M := by omega
      subst t
      rw [hcyc]
      exact hmin_le 0 hM
  have hpow := cycle_gap_power_bound n nmin M A as hnpos hval hlen hsum hcyc hnmin3 hmin_all
  have hA_le : A ≤ 20 := by
    by_contra hnot
    have hA21 : 21 ≤ A := by omega
    have h2A : 2 ^ 21 ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA21
    interval_cases M <;> norm_num at hpow h2A ⊢ <;> nlinarith
  -- the window bound on individual cycle elements
  have hNpos : 0 < 2 ^ A - 3 ^ M := by
    have heq := syracuse_cycle_carry_eq n as hval (by simpa [hlen] using hcyc) hnpos (by omega)
    rw [hlen, hsum] at heq
    exact Nat.sub_pos_iff_lt.mpr heq.2
  have hwin := cycle_gap_upper_of_min n as hval (by simpa [hlen] using hcyc)
      hnpos (by omega) hpos
  have hle_n : n ≤ cMax M A / (2 ^ A - 3 ^ M) := by
    have h' : (2 ^ A - 3 ^ M) * n ≤ cMax M A := by
      simpa [hlen, hsum] using hwin.2
    exact (Nat.le_div_iff_mul_le hNpos).2 (by simpa [mul_comm] using h')
  -- read the kernel-verified sweep result
  have hall1 : (List.range 13).all (fun Mi =>
      let M' := Mi + 1
      (List.range (21 - M')).all fun dA => noNontrivialCycleAt M' (M' + dA)) = true := by
    simpa [noNontrivialCycleSmallM] using noNontrivialCycleSmallM_true
  have hrow := List.all_eq_true.mp hall1 (M - 1) (by simp; omega)
  have hcell := List.all_eq_true.mp hrow (A - M) (by simp; omega)
  have hbool : noNontrivialCycleAt M A = true := by
    have hM1 : M - 1 + 1 = M := by omega
    have hMA : M + (A - M) = A := by omega
    simpa [hM1, hMA] using hcell
  have hallN : (List.range (cMax M A / (2 ^ A - 3 ^ M) + 1)).all (fun m =>
      !(2 ≤ m && m % 2 == 1 &&
        let p := stepVals m M
        p.2 == m && p.1.sum == A)) = true := by
    simpa [noNontrivialCycleAt, Nat.ne_of_gt hNpos] using hbool
  have hnmem : n ∈ List.range (cMax M A / (2 ^ A - 3 ^ M) + 1) := by
    simp [hle_n]
  have helem := List.all_eq_true.mp hallN n hnmem
  have hsim : stepVals n M = (as, n) := by
    rw [stepVals_eq_of_valSeq n M as hval hlen]
    rw [hcyc]
  simp [hn2, hodd, hsim, hsum] at helem

-- =========================================================================
-- Section 6 -- axiom audit
-- =========================================================================

#print axioms cMax_eq_frontloaded
#print axioms cycle_gap_upper_of_min
#print axioms gap_le_cmax_div_nmin
#print axioms cycle_gap_dvd_carry
#print axioms three_pow_mul_succ
#print axioms cycle_exponent_ratio_window
#print axioms orbitProd_pos
#print axioms stepProd_eq
#print axioms orbitProd_rotate
#print axioms stepProd_min_bound
#print axioms cycle_pow_bound_aux
#print axioms cycle_gap_power_bound
#print axioms v2decompFuel_spec
#print axioms v2decomp_spec
#print axioms v2fast_eq_v2
#print axioms syracuseStepFast_eq
#print axioms stepVals_eq_of_valSeq
#print axioms noNontrivialCycleSmallM_true
#print axioms orbit_one
#print axioms orbit_add
#print axioms no_nontrivial_cycle_small_M

end DiophantineCycleGap
end CollatzAdicBase
