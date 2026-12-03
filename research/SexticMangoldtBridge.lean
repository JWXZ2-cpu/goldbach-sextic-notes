import SexticPrimePowerBudget

open Filter Finset
open scoped ArithmeticFunction
open SexticPrimePairReduction
  (primePairs primePowerPairs sexticTarget weightedPrimePairs primeLogWeight)

namespace SexticMangoldtBridge

noncomputable def mangoldtPairs (T : ℕ) : ℝ :=
  ∑ p ∈ range (T + 1), Λ p * Λ (T - p)

private theorem mangoldt_le_log_bound {p T : ℕ} (hp : p ≤ T) :
    Λ p ≤ Real.log T := by
  by_cases hp0 : p = 0
  · subst p
    simpa using Real.log_natCast_nonneg T
  · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (Nat.pos_of_ne_zero hp0)) (by exact_mod_cast hp))

private theorem pair_weight_le (T p : ℕ) (hp : p ∈ range (T + 1)) :
    Λ p * Λ (T - p) ≤ Real.log T ^ 2 := by
  rw [sq]
  exact mul_le_mul (mangoldt_le_log_bound (Nat.le_of_lt_succ (mem_range.mp hp)))
    (mangoldt_le_log_bound (Nat.sub_le _ _))
    ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)

theorem mangoldtPairs_eq_sum (T : ℕ) :
    mangoldtPairs T = ∑ p ∈ primePowerPairs T, Λ p * Λ (T - p) := by
  unfold mangoldtPairs primePowerPairs
  symm
  apply sum_filter_of_ne
  intro p _ hp
  exact ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp
      (fun h => hp (by rw [h, zero_mul])),
    ArithmeticFunction.vonMangoldt_ne_zero_iff.mp
      (fun h => hp (by rw [h, mul_zero]))⟩

theorem mangoldtPairs_le (T : ℕ) :
    mangoldtPairs T ≤ ((primePowerPairs T).card : ℝ) * Real.log T ^ 2 := by
  rw [mangoldtPairs_eq_sum]
  calc
    _ ≤ ∑ _p ∈ primePowerPairs T, Real.log T ^ 2 :=
      sum_le_sum fun p hp => pair_weight_le T p (mem_filter.mp hp).1
    _ = _ := by simp [nsmul_eq_mul]

theorem weightedPrimePairs_eq_sum (T : ℕ) :
    weightedPrimePairs T = ∑ p ∈ primePairs T, Λ p * Λ (T - p) := by
  unfold weightedPrimePairs primePairs
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases hq : (T - p).Prime <;>
    simp [primeLogWeight, hp, hq, ArithmeticFunction.vonMangoldt_apply_prime]

theorem mangoldtPairs_sub_weighted_eq (T : ℕ) :
    mangoldtPairs T - weightedPrimePairs T =
      ∑ p ∈ primePowerPairs T \ primePairs T, Λ p * Λ (T - p) := by
  classical
  rw [mangoldtPairs_eq_sum, weightedPrimePairs_eq_sum]
  have hsplit := sum_sdiff (f := fun p => Λ p * Λ (T - p))
    (SexticPrimePairReduction.primePairs_subset T)
  linarith only [hsplit]

/-- A finite bound for the difference between the weighted coefficients,
uniform in all sextic targets above the stated index. -/
theorem mangoldtPairs_sub_weighted_le (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    let T := sexticTarget n
    0 ≤ mangoldtPairs T - weightedPrimePairs T ∧
      mangoldtPairs T - weightedPrimePairs T ≤ 3 * (T.sqrt : ℝ) * Real.log T ^ 2 := by
  classical
  let T := sexticTarget n
  change 0 ≤ mangoldtPairs T - weightedPrimePairs T ∧
    mangoldtPairs T - weightedPrimePairs T ≤ 3 * (T.sqrt : ℝ) * Real.log T ^ 2
  rw [mangoldtPairs_sub_weighted_eq]
  constructor
  · exact sum_nonneg fun _ _ => by positivity
  · have hCard := SexticPrimePowerBudget.nonprimeRepresentations_le_three_sqrt n hn
    change (primePowerPairs T \ primePairs T).card ≤ 3 * T.sqrt at hCard
    calc
      _ ≤ ∑ _p ∈ primePowerPairs T \ primePairs T, Real.log T ^ 2 :=
        sum_le_sum fun p hp => pair_weight_le T p (mem_filter.mp (mem_sdiff.mp hp).1).1
      _ = (((primePowerPairs T \ primePairs T).card : ℝ) * Real.log T ^ 2) := by
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (sq_nonneg _)

theorem task_of_mangoldt_threshold
    (h : ∀ᶠ n : ℕ in atTop, let T := sexticTarget n
      (((2 * T.sqrt * Nat.log 2 T : ℕ) : ℝ) * Real.log T ^ 2 < mangoldtPairs T)) :
    ∃ bound : ℕ, ∀ n ≥ bound, (10 : ℕ) ^ 12 < n →
      2 * (sexticTarget n).sqrt * Nat.log 2 (sexticTarget n) <
        (primePowerPairs (sexticTarget n)).card := by
  obtain ⟨bound, hBound⟩ := eventually_atTop.mp h
  refine ⟨bound, fun n hn _ => ?_⟩
  let T := sexticTarget n
  let B := 2 * T.sqrt * Nat.log 2 T
  change B < (primePowerPairs T).card
  by_contra! hFail
  have hFailReal : ((primePowerPairs T).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hFail
  exact (not_le_of_gt (hBound n hn)) ((mangoldtPairs_le T).trans
    (mul_le_mul_of_nonneg_right hFailReal (sq_nonneg _)))

theorem threshold_le_sqrt_logCube {T : ℕ} (hT : 0 < T) :
    ((2 * T.sqrt * Nat.log 2 T : ℕ) : ℝ) * Real.log T ^ 2 ≤
      (2 / Real.log 2) * Real.sqrt T * Real.log T ^ 3 := by
  have hsqrt : (T.sqrt : ℝ) ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.le_sqrt.mp (show T.sqrt ≤ T.sqrt from le_rfl)
  have hlog2 : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log T := by
    have hp : (2 : ℝ) ^ Nat.log 2 T ≤ (T : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hT.ne'
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog := Real.log_natCast_nonneg T
  push_cast
  calc
    _ ≤ (2 * Real.sqrt T) * (Real.log T / Real.log 2) * Real.log T ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
          ((le_div_iff₀ hlog₂).mpr hlog2) (Nat.cast_nonneg _) (by positivity))
        (sq_nonneg _)
    _ = _ := by ring

/-- The input can be sublinear. Any fixed exponent above one half
dominates the frozen weighted threshold. -/
theorem eventual_threshold_lt_rpow {c s : ℝ} (hc : 0 < c) (hs : 1 / 2 < s) :
    ∀ᶠ T : ℕ in atTop,
      ((2 * T.sqrt * Nat.log 2 T : ℕ) : ℝ) * Real.log T ^ 2 < c * (T : ℝ) ^ s := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (sub_pos.mpr hs)).bound (show 0 < c / 8 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop (2 : ℕ)]
    with T hsmallT hT
  have hTpos : 0 < T := by omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hLog := Real.log_natCast_nonneg T
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hLog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hTr.le _)] at hsmallT
  have hh : 0 < (T : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hTr _
  have hr : (T : ℝ) ^ s = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (s - 1 / 2) := by
    rw [← Real.rpow_add hTr]
    congr 1
    ring
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoeff : 2 / Real.log 2 ≤ 4 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    linarith
  calc
    _ ≤ (2 / Real.log 2) * Real.sqrt T * Real.log T ^ 3 := threshold_le_sqrt_logCube hTpos
    _ ≤ 4 * Real.sqrt T * Real.log T ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
        (pow_nonneg hLog _)
    _ = (T : ℝ) ^ (1 / 2 : ℝ) * (4 * Real.log T ^ 3) := by rw [Real.sqrt_eq_rpow]; ring
    _ ≤ (T : ℝ) ^ (1 / 2 : ℝ) * (c / 2 * (T : ℝ) ^ (s - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsmallT]) hh.le
    _ = c / 2 * (T : ℝ) ^ s := by rw [hr]; ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hTr _)

theorem task_of_mangoldt_rpow {c s : ℝ} (hc : 0 < c) (hs : 1 / 2 < s)
    (h : ∀ᶠ n : ℕ in atTop, c * (sexticTarget n : ℝ) ^ s ≤ mangoldtPairs (sexticTarget n)) :
    ∃ bound : ℕ, ∀ n ≥ bound, (10 : ℕ) ^ 12 < n →
      2 * (sexticTarget n).sqrt * Nat.log 2 (sexticTarget n) <
        (primePowerPairs (sexticTarget n)).card := by
  have htMono : Tendsto sexticTarget atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (max m 1)] with n hn
    have hn' : 0 < n := (le_max_right m 1).trans hn
    have hnpow : n ≤ n ^ 6 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hn' (show 1 ≤ 6 by decide)
    unfold sexticTarget
    omega
  apply task_of_mangoldt_threshold
  filter_upwards [htMono.eventually (eventual_threshold_lt_rpow hc hs), h] with n hT hn
  exact hT.trans_le hn

/-- A concrete sufficient estimate at the square-root scale. -/
theorem task_of_mangoldt_sqrt_logCube
    (h : ∀ᶠ n : ℕ in atTop, let T := sexticTarget n
      3 * Real.sqrt T * Real.log T ^ 3 ≤ mangoldtPairs T) :
    ∃ bound : ℕ, ∀ n ≥ bound, (10 : ℕ) ^ 12 < n →
      2 * (sexticTarget n).sqrt * Nat.log 2 (sexticTarget n) <
        (primePowerPairs (sexticTarget n)).card := by
  apply task_of_mangoldt_threshold
  filter_upwards [eventually_ge_atTop (1 : ℕ), h] with n hn hW
  let T := sexticTarget n
  have hT : 1 < T := by
    unfold T sexticTarget
    have hPow : 0 < n ^ 6 := pow_pos hn _
    omega
  have hTr : (1 : ℝ) < T := by exact_mod_cast hT
  have hcoeff : 2 / Real.log 2 < 3 := by
    have h₂ : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  have hs := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hcoeff (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < T)))
    (pow_pos (Real.log_pos hTr) 3)
  exact ((threshold_le_sqrt_logCube (zero_lt_one.trans hT)).trans_lt hs).trans_le hW

end SexticMangoldtBridge

#print axioms SexticMangoldtBridge.mangoldtPairs_sub_weighted_le
#print axioms SexticMangoldtBridge.task_of_mangoldt_rpow
#print axioms SexticMangoldtBridge.task_of_mangoldt_sqrt_logCube
