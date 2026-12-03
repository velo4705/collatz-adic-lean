import CollatzAdicBase.ConvergentCycleExclusion

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# Multiplicative Syracuse orbit-product bounds (Paper 18)

This module extends the verified `CollatzAdicBase` v1.10.0 library.

Along a periodic Syracuse orbit $(n_0,\dots,n_{M-1})$ with valuations
$a_r = v_2(3n_r+1)$, total $A=\sum_r a_r$, the exact closed-orbit product
identity is

    2^A * prod_{r<M} n_r = prod_{r<M} (3 n_r + 1).

Two unconditional step-wise factor bounds follow:

* $3n+1 \le 4n$ for every positive $n$, hence $2^A \le 4^M$ and $A \le 2M$
  for every periodic orbit, with equality exactly on the trivial cycle;
* $3(3n+1) \le 10n$ for every $n \ge 3$, hence for every **non-trivial**
  periodic orbit (all $n_r$ odd and $>1$, so $n_r\ge3$)
  $3^M 2^A \le 10^M$ for **every** $M \ge 1$.  This replaces the additive
  $M\ge3$ window sign-flip obstruction by a multiplicative all-$M$ envelope.

Coupling $3^M < 2^A$ with $3^M 2^A \le 10^M$ and the cycle-minimum
reciprocity extends the zero-trust `by decide` exclusion from $M\le20$ to
$1\le M\le25$.

All theorems use only core Lean axioms: no `sorry`, no custom axioms.
-/

namespace CollatzAdicBase

namespace OrbitProductBound

open SyracuseLogDrift
open SyracuseRenewal
open ExcursionTail
open FuelLaw
open CarryCouplingObstruction
open CycleExclusion
open CarryBlockRigidity
open CarryCycleObstruction
open CarryCouplingObstruction
open DiophantineCycleGap
open ConvergentCycleExclusion

-- =========================================================================
-- Section 1 -- elementary positivity and per-step factor bounds
-- =========================================================================

/-- `stepProd` is positive at every positive start. -/
lemma stepProd_pos (n : Nat) (as : List Nat) : 0 < stepProd n as := by
  induction as generalizing n with
  | nil => simp [stepProd]
  | cons a as ih =>
      have h1 : 0 < 3 * n + 1 := by omega
      have h2 : 0 < stepProd (syracuseStep n) as := ih (syracuseStep n)
      simpa [stepProd] using Nat.mul_pos h1 h2

/-- The universal factor bound `3n + 1 <= 4n` (needs `n >= 1`). -/
lemma three_mul_add_one_le_four_mul (n : Nat) (hn : 1 ≤ n) :
    3 * n + 1 ≤ 4 * n := by omega

/-- The strict factor bound `3n + 1 < 4n` for `n >= 2`. -/
lemma three_mul_add_one_lt_four_mul (n : Nat) (hn : 2 ≤ n) :
    3 * n + 1 < 4 * n := by omega

/-- The non-trivial factor bound `3(3n+1) <= 10n` for `n >= 3`. -/
lemma three_mul_three_mul_add_one_le_ten_mul (n : Nat) (hn : 3 ≤ n) :
    3 * (3 * n + 1) ≤ 10 * n := by nlinarith

/-- Multiply `3n+1 <= 4n` across an accelerated valuation sequence. -/
lemma stepProd_le_four_pow_mul_orbitProd (n : Nat) (hn : 0 < n) (as : List Nat) :
    stepProd n as ≤ 4 ^ as.length * orbitProd n as := by
  induction as generalizing n with
  | nil => simp [stepProd, orbitProd]
  | cons a as ih =>
      have hstep : 3 * n + 1 ≤ 4 * n := three_mul_add_one_le_four_mul n hn
      have ih' := ih (syracuseStep n) (syracuseStep_pos n hn)
      simp only [stepProd, orbitProd, List.length_cons, pow_succ]
      calc
        (3 * n + 1) * stepProd (syracuseStep n) as
            ≤ (4 * n) * stepProd (syracuseStep n) as :=
              Nat.mul_le_mul_right _ hstep
        _ ≤ (4 * n) * (4 ^ as.length * orbitProd (syracuseStep n) as) :=
              Nat.mul_le_mul_left _ ih'
        _ = (4 ^ as.length * 4) * (n * orbitProd (syracuseStep n) as) := by ring

/-- Strict version: one step at `n >= 2` (in a nonempty sequence) makes the
    whole product strictly smaller than `4^M * orbitProd`. -/
lemma stepProd_lt_four_pow_mul_orbitProd_of_two_le (n : Nat) (hn : 2 ≤ n)
    (as : List Nat) (has : 1 ≤ as.length) :
    stepProd n as < 4 ^ as.length * orbitProd n as := by
  cases as with
  | nil => simp at has
  | cons a bs =>
      have hstep : 3 * n + 1 < 4 * n := three_mul_add_one_lt_four_mul n hn
      have hle := stepProd_le_four_pow_mul_orbitProd (syracuseStep n)
        (syracuseStep_pos n (by omega)) bs
      have hpos : 0 < stepProd (syracuseStep n) bs := stepProd_pos _ _
      simp only [stepProd, orbitProd, List.length_cons, pow_succ]
      calc
        (3 * n + 1) * stepProd (syracuseStep n) bs
            < (4 * n) * stepProd (syracuseStep n) bs :=
              Nat.mul_lt_mul_of_pos_right hstep hpos
        _ ≤ (4 * n) * (4 ^ bs.length * orbitProd (syracuseStep n) bs) :=
              Nat.mul_le_mul_left _ hle
        _ = (4 ^ bs.length * 4) * (n * orbitProd (syracuseStep n) bs) := by ring

/-- A closed orbit of positive length starts at an odd integer. -/
lemma cycle_start_odd_of_periodic (n M : Nat) (hcyc : syracuseOrbit n M = n)
    (hM : 1 ≤ M) : n % 2 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  change syracuseStep (syracuseOrbit n k) = n at hcyc
  rw [← hcyc]
  exact syracuseStep_odd _

-- =========================================================================
-- Section 2 -- the exact closed-orbit product identity
-- =========================================================================

/-- **Theorem 1 (`syracuse_orbit_prod_eq`).**  For a closed orbit,
    ``2^A * prod_{r<M} n_r = prod_{r<M} (3 n_r + 1)``.  Here `orbitProd n as`
    is `prod_{r < as.length} n_r` and `stepProd n as` is
    `prod_{r < as.length} (3 n_r+1)`. -/
theorem syracuse_orbit_prod_eq (n M A : Nat) (as : List Nat)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hnpos : 0 < n) (hcyc : syracuseOrbit n M = n) :
    2 ^ A * orbitProd n as = stepProd n as := by
  have hcyc' : syracuseOrbit n as.length = n := by simpa [hlen] using hcyc
  have hrot := orbitProd_rotate n as
  rw [hcyc'] at hrot
  have hrot' : orbitProd n as = orbitProd (syracuseStep n) as :=
    Nat.eq_of_mul_eq_mul_right hnpos hrot
  have hA := stepProd_eq n as hval
  rw [hA, hsum, hrot']

-- =========================================================================
-- Section 3 -- the unconditional all-M bound 2^A <= 4^M
-- =========================================================================

/-- **Theorem 2 (`cycle_two_pow_le_four_pow`).**  Every periodic Syracuse
    orbit of length `M >= 1` satisfies `2^A <= 4^M` and `A <= 2M`. -/
theorem cycle_two_pow_le_four_pow (n M A : Nat) (as : List Nat)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hnpos : 0 < n) (hcyc : syracuseOrbit n M = n) :
    2 ^ A ≤ 4 ^ M ∧ A ≤ 2 * M := by
  have hprod := syracuse_orbit_prod_eq n M A as hval hlen hsum hnpos hcyc
  have hle := stepProd_le_four_pow_mul_orbitProd n hnpos as
  rw [← hprod, hlen] at hle
  have hOp : 0 < orbitProd n as := orbitProd_pos n hnpos as
  have hmain : 2 ^ A ≤ 4 ^ M := Nat.le_of_mul_le_mul_right hle hOp
  constructor
  · exact hmain
  · have h4 : 4 ^ M = 2 ^ (2 * M) := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, pow_mul]
    rw [h4] at hmain
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hmain

/-- If every orbit point in `as` is `1`, then `orbitProd n as = 1`. -/
lemma orbitProd_eq_one_of_all_one (n : Nat) (as : List Nat)
    (hall : ∀ r, r < as.length → syracuseOrbit n r = 1) :
    orbitProd n as = 1 := by
  induction as generalizing n with
  | nil => simp [orbitProd]
  | cons a as ih =>
      have hn : n = 1 := hall 0 (by simp)
      have htail : ∀ r, r < as.length → syracuseOrbit (syracuseStep n) r = 1 := by
        intro r hr
        simpa [syracuseOrbit_succ, hn] using hall (r + 1) (by simp; omega)
      simpa [orbitProd, hn] using ih (syracuseStep n) htail

/-- If every orbit point in `as` is `1`, then `stepProd n as = 4^length`. -/
lemma stepProd_eq_four_pow_of_all_one (n : Nat) (as : List Nat)
    (hall : ∀ r, r < as.length → syracuseOrbit n r = 1) :
    stepProd n as = 4 ^ as.length := by
  induction as generalizing n with
  | nil => simp [stepProd]
  | cons a as ih =>
      have hn : n = 1 := hall 0 (by simp)
      subst n
      have htail : ∀ r, r < as.length → syracuseOrbit (syracuseStep 1) r = 1 := by
        intro r hr
        simpa [syracuseOrbit_succ] using hall (r + 1) (by simp; omega)
      have ih' := ih (syracuseStep 1) htail
      simp only [stepProd, List.length_cons, pow_succ]
      rw [ih']
      ring

/-- **Theorem 3 (`cycle_two_pow_eq_four_pow_iff`).**  Equality in
    `2^A <= 4^M` holds exactly on the trivial cycle `n_r = 1` for all `r<M`. -/
theorem cycle_two_pow_eq_four_pow_iff (n M A : Nat) (as : List Nat)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hnpos : 0 < n) (hM : 1 ≤ M) (hcyc : syracuseOrbit n M = n) :
    2 ^ A = 4 ^ M ↔ ∀ r, r < M → syracuseOrbit n r = 1 := by
  constructor
  · intro heq r hr
    by_contra hne
    have hodd := cycle_start_odd_of_periodic n M hcyc hM
    have hnne : n ≠ 1 := by
      intro hn1
      subst n
      have hr1 := orbit_one r
      exact hne hr1
    have hn2 : 2 ≤ n := by omega
    have hge3 : 3 ≤ syracuseOrbit n r :=
      cycle_orbit_ge_three n M hn2 hodd hcyc hM r hr
    have hcyc' : syracuseOrbit n as.length = n := by simpa [hlen] using hcyc
    have hvalr : ValSeq (syracuseOrbit n r) (as.rotate r) :=
      valSeq_rotate n r as hval hcyc'
    have hcycr : syracuseOrbit (syracuseOrbit n r) (as.rotate r).length =
        syracuseOrbit n r := by
      simpa [List.length_rotate] using orbit_periodic_at n r as.length hcyc'
    have hprod := syracuse_orbit_prod_eq (syracuseOrbit n r) (as.rotate r).length
      (as.rotate r).sum (as.rotate r) hvalr rfl rfl
      (syracuseOrbit_pos n r hnpos) hcycr
    have hstrict := stepProd_lt_four_pow_mul_orbitProd_of_two_le
      (syracuseOrbit n r) (by omega) (as.rotate r)
      (by simpa [List.length_rotate, hlen] using hM)
    rw [← hprod] at hstrict
    have hlt : 2 ^ (as.rotate r).sum < 4 ^ (as.rotate r).length := by
      by_contra hnot
      have hge : 4 ^ (as.rotate r).length ≤ 2 ^ (as.rotate r).sum :=
        Nat.le_of_not_gt hnot
      have hge_mul : 4 ^ (as.rotate r).length * orbitProd (syracuseOrbit n r) (as.rotate r) ≤
          2 ^ (as.rotate r).sum * orbitProd (syracuseOrbit n r) (as.rotate r) :=
        Nat.mul_le_mul_right _ hge
      omega
    have hsumr : (as.rotate r).sum = A := by
      rw [(List.rotate_perm as r).sum_eq, hsum]
    have hlenr : (as.rotate r).length = M := by
      rw [List.length_rotate, hlen]
    have hlt' : 2 ^ A < 4 ^ M := by simpa [hsumr, hlenr] using hlt
    omega
  · intro hall
    have hall' : ∀ r, r < as.length → syracuseOrbit n r = 1 := by
      simpa [hlen] using hall
    have hop := orbitProd_eq_one_of_all_one n as hall'
    have hsp := stepProd_eq_four_pow_of_all_one n as hall'
    have hprod := syracuse_orbit_prod_eq n M A as hval hlen hsum hnpos hcyc
    rw [hop, hsp] at hprod
    simpa [hlen] using hprod

-- =========================================================================
-- Section 4 -- the unconditional all-M bound 3^M 2^A <= 10^M
-- =========================================================================

/-- **Theorem 4 (`nontrivial_cycle_three_two_pow_le_ten_pow`).**  Every
    non-trivial periodic Syracuse orbit (`n > 1`, `M >= 1`) satisfies
    `3^M * 2^A <= 10^M` for every `M`, with no additive-window obstruction. -/
theorem nontrivial_cycle_three_two_pow_le_ten_pow (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn1 : 1 < n) (hval : ValSeq n as)
    (hlen : as.length = M) (hsum : as.sum = A)
    (hM : 1 ≤ M) (hcyc : syracuseOrbit n M = n) :
    3 ^ M * 2 ^ A ≤ 10 ^ M := by
  have hodd := cycle_start_odd_of_periodic n M hcyc hM
  have hn2 : 2 ≤ n := by omega
  have hge3 : ∀ t, t < M → 3 ≤ syracuseOrbit n t :=
    cycle_orbit_ge_three n M hn2 hodd hcyc hM
  have hmin : ∀ t, t ≤ as.length → 3 ≤ syracuseOrbit n t := by
    intro t ht
    by_cases hlt : t < M
    · exact hge3 t hlt
    · have htM : t = M := by omega
      subst t
      rw [hcyc]
      omega
  have hprod := syracuse_orbit_prod_eq n M A as hval hlen hsum hnpos hcyc
  have hle := stepProd_min_bound 3 n as hmin
  norm_num at hle
  have hle' : (2 ^ A * orbitProd n as) * 3 ^ M ≤ 10 ^ M * orbitProd n as := by
    simpa [← hprod, hlen] using hle
  have hOp : 0 < orbitProd n as := orbitProd_pos n hnpos as
  have hcancel : 2 ^ A * 3 ^ M ≤ 10 ^ M := by
    apply Nat.le_of_mul_le_mul_right ?_ hOp
    calc
      (2 ^ A * 3 ^ M) * orbitProd n as = (2 ^ A * orbitProd n as) * 3 ^ M := by ring
      _ ≤ 10 ^ M * orbitProd n as := hle'
  simpa [mul_comm] using hcancel

-- =========================================================================
-- Section 5 -- finite kernel-verified envelope machinery for M <= 25
-- =========================================================================

/-- Smallest exponent with `3^M < 2^A` for `1 <= M <= 25` (the exponent is
    unique in the window `3^M < 2^A < 2*3^M`). -/
def uniqueExpM25 : Nat → Nat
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
  | 21 => 34
  | 22 => 35
  | 23 => 37
  | 24 => 39
  | 25 => 40
  | _ => 0

/-- `3^M < 2^u < 2*3^M` for `u = uniqueExpM25 M`, `1 <= M <= 25`. -/
lemma uniqueExpM25_spec (M : Nat) (hM : 1 ≤ M) (hMle : M ≤ 25) :
    3 ^ M < 2 ^ uniqueExpM25 M ∧ 2 ^ uniqueExpM25 M < 2 * 3 ^ M := by
  interval_cases M <;> norm_num [uniqueExpM25]

/-- From `2^A 3^M <= 10^M` and `M <= 25` one gets `A <= 43`. -/
lemma exponent_le_43_of_product_bound (M A : Nat) (hMle : M ≤ 25)
    (hbound : 2 ^ A * 3 ^ M ≤ 10 ^ M) : A ≤ 43 := by
  by_contra hnot
  have hA44 : 44 ≤ A := by omega
  have h2A : 2 ^ 44 ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA44
  interval_cases M <;> norm_num at hbound h2A ⊢ <;> nlinarith

/-- For `1 <= M <= 25` and `3^M < 2^A`, the product bound at the cycle
    minimum forces that minimum to be at most `200`. -/
lemma cycle_min_le_200_M25 (n M A : Nat) (hnpos : 0 < n)
    (hM : 1 ≤ M) (hMle : M ≤ 25) (hMleA : M ≤ A) (hAle43 : A ≤ 43)
    (hgaplo : 3 ^ M < 2 ^ A)
    (hbound : 2 ^ A * n ^ M ≤ (3 * n + 1) ^ M) : n ≤ 200 := by
  by_contra hnot
  have hn201 : 201 ≤ n := by omega
  have hspec := uniqueExpM25_spec M hM hMle
  have hpowlt : 2 ^ uniqueExpM25 M < 2 ^ (A + 1) := by
    calc
      2 ^ uniqueExpM25 M < 2 * 3 ^ M := hspec.2
      _ < 2 * 2 ^ A := Nat.mul_lt_mul_of_pos_left hgaplo (by norm_num)
      _ = 2 ^ (A + 1) := by rw [pow_succ]; ring
  have hule : uniqueExpM25 M ≤ A := by
    by_contra hbad
    have hAlt : A + 1 ≤ uniqueExpM25 M := by omega
    have hp : 2 ^ (A + 1) ≤ 2 ^ uniqueExpM25 M :=
      Nat.pow_le_pow_right (by norm_num) hAlt
    omega
  have hExpLe : 2 ^ uniqueExpM25 M ≤ 2 ^ A :=
    Nat.pow_le_pow_right (by norm_num) hule
  have hbad_u : (3 * 201 + 1) ^ M < 2 ^ uniqueExpM25 M * 201 ^ M := by
    interval_cases M <;> norm_num [uniqueExpM25]
  have hbad : (3 * 201 + 1) ^ M < 2 ^ A * 201 ^ M :=
    lt_of_lt_of_le hbad_u (Nat.mul_le_mul_right (201 ^ M) hExpLe)
  exact (product_bound_forces_small n A 201 M hnpos hbound hbad hn201).elim

/-- Full sweep on the two-sided envelope for `1 <= M <= 25`, `1 <= A <= 44`:
    every odd `n <= 200` is probed as a possible cycle minimum. -/
def noMinCycleM25 : Bool :=
  (List.range 25).all fun Mi =>
    let M := Mi + 1
    (List.range 44).all fun Ai =>
      let A := Ai + 1
      if 3 ^ M < 2 ^ A ∧ 3 ^ M * 2 ^ A ≤ 10 ^ M then
        (List.range 201).all fun n =>
          !(2 ≤ n && n % 2 == 1 && minCycleProbe n M A)
      else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noMinCycleM25_true : noMinCycleM25 = true := by
  decide

/-- **Theorem 5 (`no_nontrivial_cycle_up_to_M25`).**  No non-trivial
    accelerated Syracuse cycle exists with `1 <= M <= 25`.  The kernel-reduced
    `by decide` sweep uses `3^M < 2^A` and `3^M 2^A <= 10^M` to bound `A <= 43`
    and the cycle minimum by `200`. -/
theorem no_nontrivial_cycle_up_to_M25 (n M A : Nat) (as : List Nat)
    (hnpos : 0 < n) (hn2 : 2 ≤ n)
    (hval : ValSeq n as) (hlen : as.length = M) (hsum : as.sum = A)
    (hpos : ∀ x ∈ as, 1 ≤ x)
    (hM : 1 ≤ M) (hMle : M ≤ 25) (hleA : M ≤ A)
    (hcyc : syracuseOrbit n M = n) : False := by
  obtain ⟨nmin, hnmin3, hnminodd, hmin, hnmin_idx, hbound⟩ :=
    cycle_nontrivial_product_bound n M A as hnpos hn2 hval hlen hsum hpos hM hcyc
  have hbound' : 3 ^ M * 2 ^ A ≤ 10 ^ M := by simpa [mul_comm] using hbound
  have hAle43 := exponent_le_43_of_product_bound M A hMle hbound
  have hgaplo : 3 ^ M < 2 ^ A := by
    have hgt := (syracuse_cycle_carry_eq n as hval
      (by simpa [hlen] using hcyc) hnpos (by simpa [hlen] using hM)).2
    simpa [hlen, hsum] using hgt
  have hall : (List.range 25).all (fun Mi =>
      let M' := Mi + 1
      (List.range 44).all fun Ai =>
        let A' := Ai + 1
        if 3 ^ M' < 2 ^ A' ∧ 3 ^ M' * 2 ^ A' ≤ 10 ^ M' then
          (List.range 201).all fun m =>
            !(2 ≤ m && m % 2 == 1 && minCycleProbe m M' A')
        else true) = true := by
    simpa [noMinCycleM25] using noMinCycleM25_true
  have hrow := List.all_eq_true.mp hall (M - 1) (by simp; omega)
  have hApos : 1 ≤ A := le_trans hM hleA
  have hcell := List.all_eq_true.mp hrow (A - 1) (by simp; omega)
  have hscan : (List.range 201).all (fun m =>
      !(2 ≤ m && m % 2 == 1 && minCycleProbe m M A)) = true := by
    have hM1 : M - 1 + 1 = M := by omega
    have hA1 : A - 1 + 1 = A := by omega
    simpa [hM1, hA1, hgaplo, hbound'] using hcell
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
    cycle_min_le_200_M25 nmin M A (by omega) hM hMle hleA hAle43 hgaplo hprodmin
  have hnmem : nmin ∈ List.range 201 := Finset.mem_range.mpr (Nat.lt_succ_of_le hnmin_le200)
  have helem := List.all_eq_true.mp hscan nmin hnmem
  have hnmin_ge2 : 2 ≤ nmin := by omega
  simp [hnmin_ge2, hnminodd, hprob] at helem

-- =========================================================================
-- Section 6 -- axiom audit
-- =========================================================================

#print axioms stepProd_pos
#print axioms three_mul_add_one_le_four_mul
#print axioms three_mul_add_one_lt_four_mul
#print axioms three_mul_three_mul_add_one_le_ten_mul
#print axioms stepProd_le_four_pow_mul_orbitProd
#print axioms stepProd_lt_four_pow_mul_orbitProd_of_two_le
#print axioms cycle_start_odd_of_periodic
#print axioms syracuse_orbit_prod_eq
#print axioms cycle_two_pow_le_four_pow
#print axioms orbitProd_eq_one_of_all_one
#print axioms stepProd_eq_four_pow_of_all_one
#print axioms cycle_two_pow_eq_four_pow_iff
#print axioms nontrivial_cycle_three_two_pow_le_ten_pow
#print axioms uniqueExpM25_spec
#print axioms exponent_le_43_of_product_bound
#print axioms cycle_min_le_200_M25
#print axioms noMinCycleM25_true
#print axioms no_nontrivial_cycle_up_to_M25

end OrbitProductBound
end CollatzAdicBase
