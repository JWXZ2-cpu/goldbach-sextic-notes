import Mathlib
import Conjectures.Goldbach.RamanujanSumBounds

open scoped BigOperators
open Conjectures.Goldbach.RamanujanSumBasics_aux
open Filter

namespace SexticRamanujanTail

theorem gcd_target (q n : ℕ) (hq : Squarefree q) :
    Nat.gcd q (2 * n ^ 6) = Nat.gcd q (2 * n) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hs := hq.squarefree_of_dvd (Nat.gcd_dvd_left q (2 * n ^ 6))
    apply (hs.dvd_pow_iff_dvd (by decide : (6 : ℕ) ≠ 0)).mp
    apply (Nat.gcd_dvd_right _ _).trans
    rw [mul_pow]
    exact Nat.mul_dvd_mul (by decide : (2 : ℕ) ∣ (2 : ℕ) ^ 6) dvd_rfl
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (Nat.gcd_dvd_right _ _).trans
      (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by decide : (6 : ℕ) ≠ 0)))

theorem ramanujan_target (q n : ℕ) (hq : 2 ≤ q) (hs : Squarefree q) :
    cR q (2 * n ^ 6) = cR q (2 * n) := by
  rw [(Conjectures.Goldbach.RamanujanSumBounds q (2 * n ^ 6) hq).1,
    (Conjectures.Goldbach.RamanujanSumBounds q (2 * n) hq).1, gcd_target q n hs]

private def primeFactorLoss (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 2 else 1

private theorem prime_cubic_le (p : ℕ) (hp : Nat.Prime p) :
    p ^ 3 ≤ primeFactorLoss p * (p - 1) ^ 4 := by
  by_cases h2 : p = 2
  · subst p; decide
  by_cases h3 : p = 3
  · subst p; decide
  have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have h5 : 5 ≤ p := by have := hp.two_le; omega
  have hId : p = p - 5 + 5 := by omega
  have hId' : p - 1 = p - 5 + 4 := by omega
  simp only [primeFactorLoss, ite_eq_right h2, ite_eq_right h3, one_mul]
  rw [hId']
  conv_lhs => rw [hId]
  set t := p - 5
  have heq : (t + 4) ^ 4 = (t + 5) ^ 3 +
      (t ^ 4 + 15 * t ^ 3 + 81 * t ^ 2 + 181 * t + 131) := by ring
  rw [heq]
  exact Nat.le_add_right _ _

private theorem prod_loss_le (s : Finset ℕ) : ∏ p ∈ s, primeFactorLoss p ≤ 16 := by
  let small : Finset ℕ := {2, 3}
  have hf : ∏ p ∈ s, primeFactorLoss p = ∏ p ∈ s ∩ small, primeFactorLoss p := by
    have hfilter : s ∩ small = s.filter (· ∈ small) := by ext p; simp
    rw [hfilter]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ hp
    by_contra h
    have h2 : p ≠ 2 := fun he => h (by simp [small, he])
    have h3 : p ≠ 3 := fun he => h (by simp [small, he])
    exact hp (by simp [primeFactorLoss, h2, h3])
  rw [hf, show (16 : ℕ) = ∏ p ∈ small, primeFactorLoss p by decide]
  apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
  intro p _ _
  unfold primeFactorLoss
  split_ifs <;> decide

theorem cubic_le_totient_fourth (q : ℕ) (hq : Squarefree q) :
    q ^ 3 ≤ 16 * q.totient ^ 4 := by
  have hprod := Nat.prod_primeFactors_of_squarefree hq
  have htot : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero),
      one_mul]
  calc
    q ^ 3 = ∏ p ∈ q.primeFactors, p ^ 3 := by rw [Finset.prod_pow, hprod]
    _ ≤ ∏ p ∈ q.primeFactors, (primeFactorLoss p * (p - 1) ^ 4) :=
      Finset.prod_le_prod fun p hp => prime_cubic_le p (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ q.primeFactors, primeFactorLoss p) * q.totient ^ 4 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, htot]
    _ ≤ 16 * q.totient ^ 4 := Nat.mul_le_mul_right _ (prod_loss_le _)

private theorem prod_self_le_card_mul_pred (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) → (∏ p ∈ s, p) ≤ (s.card + 1) * (∏ p ∈ s, (p - 1)) := by
  refine Finset.induction_on_max s (by simp) ?_
  intro a s hmax ih hsize
  have ha := hsize a (Finset.mem_insert_self _ _)
  have hs : ∀ p ∈ s, 2 ≤ p := fun p hp => hsize p (Finset.mem_insert_of_mem hp)
  have hna : a ∉ s := fun ha => (lt_irrefl a) (hmax a ha)
  have hcard : s.card ≤ a - 2 := by
    rw [← Nat.card_Ico 2 a]
    apply Finset.card_le_card
    exact fun p hp => Finset.mem_Ico.2 ⟨hs p hp, hmax p hp⟩
  have hmul : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
    have haeq : a = a - 1 + 1 := by omega
    conv_lhs => rw [haeq]
    nlinarith only [show s.card + 1 ≤ a - 1 by omega]
  rw [Finset.prod_insert hna, Finset.prod_insert hna, Finset.card_insert_of_notMem hna]
  calc
    _ ≤ a * ((s.card + 1) * (∏ p ∈ s, (p - 1))) := Nat.mul_le_mul_left _ (ih hs)
    _ = (a * (s.card + 1)) * (∏ p ∈ s, (p - 1)) := by ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hmul

/-- A logarithmic totient bound proved by ordering the distinct prime factors. -/
theorem le_log_mul_totient (q : ℕ) (hq : 0 < q) :
    q ≤ (Nat.log 2 q + 1) * q.totient := by
  let s := q.primeFactors
  have hprime (p : ℕ) (hp : p ∈ s) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hprodPos : 0 < ∏ p ∈ s, (p - 1) :=
    Finset.prod_pos fun p hp => by have := hprime p hp; omega
  have hcard : s.card ≤ Nat.log 2 q := by
    apply (Nat.le_log_iff_pow_le (by decide) hq.ne').2
    calc
      2 ^ s.card = ∏ _p ∈ s, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod hprime
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  refine Nat.le_of_mul_le_mul_right ?_ hprodPos
  calc
    _ = q.totient * (∏ p ∈ s, p) := (Nat.totient_mul_prod_primeFactors q).symm
    _ ≤ q.totient * ((s.card + 1) * (∏ p ∈ s, (p - 1))) :=
      Nat.mul_le_mul_left _ (prod_self_le_card_mul_pred s hprime)
    _ ≤ q.totient * ((Nat.log 2 q + 1) * (∏ p ∈ s, (p - 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1))
    _ = _ := by ring

noncomputable def coefficient (q n : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 *
    cR q (2 * n ^ 6)

theorem norm_coefficient_le (q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    ‖coefficient q n‖ ≤ 8 * (n : ℝ) / (Real.sqrt q) ^ 3 := by
  by_cases hs : Squarefree q
  · have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have htot : 0 < (q.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
    have hcubic : (q : ℝ) ^ 3 ≤ 16 * (q.totient : ℝ) ^ 4 := by
      exact_mod_cast cubic_le_totient_fourth q hs
    have hroot : (Real.sqrt q) ^ 2 = (q : ℝ) := Real.sq_sqrt hqpos.le
    have hsq : ((Real.sqrt q) ^ 3) ^ 2 ≤ (4 * (q.totient : ℝ) ^ 2) ^ 2 := by
      calc
        _ = ((Real.sqrt q) ^ 2) ^ 3 := by ring
        _ ≤ _ := by rw [hroot]; nlinarith only [hcubic]
    have hphi : (Real.sqrt q) ^ 3 ≤ 4 * (q.totient : ℝ) ^ 2 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hm : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
    have hcg : ‖cR q (2 * n ^ 6)‖ ≤ 2 * (n : ℝ) := by
      rw [ramanujan_target q n hq hs]
      refine (Conjectures.Goldbach.RamanujanSumBounds q (2 * n) hq).2.1.trans ?_
      exact_mod_cast (Nat.gcd_le_right q (show 0 < 2 * n by omega))
    rw [coefficient, norm_mul, norm_pow, norm_div, Complex.norm_natCast,
      div_pow, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ (1 : ℝ) ^ 2 * (2 * n) * (Real.sqrt q) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm _)
            hcg (norm_nonneg _) (by positivity)) (by positivity)
      _ ≤ _ := by
        norm_num only [one_pow, one_mul]
        nlinarith only [mul_le_mul_of_nonneg_left hphi (show (0 : ℝ) ≤ 2 * n by positivity)]
  · rw [coefficient, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp
    positivity

private theorem reciprocal_cube_telescopes (j : ℕ) (hj : 0 < j) :
    1 / (Real.sqrt (j + 1 : ℕ)) ^ 3 ≤
      2 * (1 / Real.sqrt j - 1 / Real.sqrt (j + 1 : ℕ)) := by
  let x := Real.sqrt j
  let y := Real.sqrt (j + 1 : ℕ)
  have hx : 0 < x := Real.sqrt_pos.2 (by exact_mod_cast hj)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ j))
  have hy : 0 < y := hx.trans_le hxy
  have hxs : x ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  have hys : y ^ 2 = (j : ℝ) + 1 := by
    simpa [y, Nat.cast_add] using
      (Real.sq_sqrt (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity))
  have hgap : (y - x) * (y + x) = 1 := by nlinarith only [hxs, hys]
  have hdiff : y - x = 1 / (y + x) := (eq_div_iff (by positivity)).2 hgap
  have hrecip : 1 / x - 1 / y = (y - x) / (x * y) := by
    field_simp
  change 1 / y ^ 3 ≤ 2 * (1 / x - 1 / y)
  rw [hrecip, hdiff, div_div, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hprod : x * y * (y + x) ≤ y * y * (y + y) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hxy hy.le)
      (add_le_add_right hxy y) (by positivity) (by positivity)
  nlinarith only [hprod]

theorem finite_weighted_tail (n D K : ℕ) (hn : 0 < n) (hD : 0 < D)
    (W : ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hW : ∀ q > D, ‖W q‖ ≤ L) :
    (∑ k ∈ Finset.range K, ‖coefficient (D + k + 1) n * W (D + k + 1)‖) ≤
      16 * (n : ℝ) * L / Real.sqrt D := by
  let c : ℝ := 16 * (n : ℝ) * L
  have hterm (k : ℕ) :
      ‖coefficient (D + k + 1) n * W (D + k + 1)‖ ≤
      c * (1 / Real.sqrt (D + k : ℕ) - 1 / Real.sqrt (D + k + 1 : ℕ)) := by
    rw [norm_mul]
    calc
      _ ≤ (8 * (n : ℝ) / (Real.sqrt (D + k + 1 : ℕ)) ^ 3) * L :=
        mul_le_mul (norm_coefficient_le _ _ (by omega) hn) (hW _ (by omega))
          (norm_nonneg _) (by positivity)
      _ = (8 * (n : ℝ) * L) * (1 / (Real.sqrt (D + k + 1 : ℕ)) ^ 3) := by ring
      _ ≤ (8 * (n : ℝ) * L) *
          (2 * (1 / Real.sqrt (D + k : ℕ) - 1 / Real.sqrt (D + k + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left (reciprocal_cube_telescopes (D + k) (by omega)) (by positivity)
      _ = _ := by unfold c; ring
  have hsum (m : ℕ) :
      (∑ k ∈ Finset.range m, ‖coefficient (D + k + 1) n * W (D + k + 1)‖) ≤
        c * (1 / Real.sqrt D - 1 / Real.sqrt (D + m : ℕ)) := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [Finset.sum_range_succ]
      apply (add_le_add hm (hterm m)).trans_eq
      simp only [Nat.add_succ]
      ring
  apply (hsum K).trans
  rw [mul_sub, mul_one_div]
  exact sub_le_self _ (by dsimp [c]; positivity)

/-- The denominator cutoff in the original arc decomposition, evaluated at the sextic target. -/
noncomputable def cutoff (n : ℕ) : ℕ :=
  ⌊Real.sqrt ((2 * n ^ 6 : ℕ) : ℝ) / ((Nat.log 2 (2 * n ^ 6 + 2) : ℝ) ^ 4)⌋₊

theorem eventually_mul_sq_le_cutoff (M : ℕ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * n ^ 2 ≤ cutoff n := by
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hε : (0 : ℝ) < 1 / ((M : ℝ) * 16 ^ 4) := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop 2]
    with n hlogSmall hn
  let T : ℕ := 2 * n ^ 6
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (T + 2 : ℕ) ≤ n ^ 8 := by
    have hn6 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
    have hn2 : 4 ≤ n ^ 2 := by nlinarith
    calc
      T + 2 ≤ 4 * n ^ 6 := by dsimp [T]; omega
      _ ≤ n ^ 2 * n ^ 6 := Nat.mul_le_mul_right _ hn2
      _ = n ^ 8 := by rw [← pow_add]
  have htpos : (0 : ℝ) < (T + 2 : ℕ) := by positivity
  have htlog := Real.log_le_log htpos (by exact_mod_cast ht : ((T + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 8)
  rw [Real.log_pow] at htlog
  simp only [Nat.cast_ofNat] at htlog
  have hbin : (Nat.log 2 (T + 2) : ℝ) ≤ 16 * Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (T + 2) ≤ (T + 2 : ℕ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (show T + 2 ≠ 0 by omega))
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hl : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (T + 2)))
    linarith
  have hlogn := Real.log_natCast_nonneg n
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    at hlogSmall
  have hbinPow : (M : ℝ) * (Nat.log 2 (T + 2) : ℝ) ^ 4 ≤ n := by
    calc
      _ ≤ (M : ℝ) * (16 * Real.log (n : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbin _) hMreal.le
      _ = ((M : ℝ) * 16 ^ 4) * Real.log (n : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) := by
        rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) * 16 ^ 4)]
        simpa only [one_div_mul_eq_div] using hlogSmall
  have hsqrt : (n : ℝ) ^ 3 ≤ Real.sqrt ((T : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    push_cast [T]
    rw [← pow_mul]
    change (n : ℝ) ^ 6 ≤ 2 * (n : ℝ) ^ 6
    nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6]
  have hdenom : 0 < (Nat.log 2 (T + 2) : ℝ) ^ 4 := by
    have h : 0 < Nat.log 2 (T + 2) := Nat.log_pos (by decide) (by omega)
    positivity
  apply Nat.le_floor
  push_cast
  apply (le_div_iff₀ hdenom).2
  calc
    _ = ((M : ℝ) * (Nat.log 2 (T + 2) : ℝ) ^ 4) * (n : ℝ) ^ 2 := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hbinPow (by positivity)
    _ = (n : ℝ) ^ 3 := by ring
    _ ≤ Real.sqrt ((T : ℕ) : ℝ) := hsqrt
    _ = _ := by simp [T]

theorem eventually_normalized_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (W : ℕ → ℂ), (∀ q > cutoff n, ‖W q‖ ≤ 1) →
      (∑ k ∈ Finset.range K, ‖coefficient (cutoff n + k + 1) n * W (cutoff n + k + 1)‖) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (16 / ε)
  have hmpos : 0 < m := by
    exact_mod_cast ((show (0 : ℝ) < 16 / ε by positivity).trans hm)
  filter_upwards [eventually_mul_sq_le_cutoff (m ^ 2) (by positivity), eventually_ge_atTop 1]
    with n hnCut hn K W hW
  have hD : 0 < cutoff n := (Nat.mul_pos (by positivity) (by positivity)).trans_le hnCut
  have hbound : (m : ℝ) * n ≤ Real.sqrt (cutoff n) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact_mod_cast hnCut
  refine (finite_weighted_tail n (cutoff n) K (by omega) hD W zero_le_one hW).trans ?_
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hD))).2
  have hm' := (div_lt_iff₀ hε).1 hm
  rw [mul_one]
  calc
    16 * (n : ℝ) ≤ ((m : ℝ) * ε) * n := mul_le_mul_of_nonneg_right hm'.le (by positivity)
    _ = ε * ((m : ℝ) * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hε.le

end SexticRamanujanTail
