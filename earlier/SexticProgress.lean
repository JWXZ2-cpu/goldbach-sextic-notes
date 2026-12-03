import Mathlib

/- Checked intermediate theorems for L-goldbach-cut-38f18a53df46c47e0eb4ef79. -/

open Filter

namespace SexticPrimePairReduction

def primePairs (target : ℕ) : Finset ℕ :=
  (Finset.range (target + 1)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (target - p))

def primePowerPairs (target : ℕ) : Finset ℕ :=
  (Finset.range (target + 1)).filter
    (fun p => IsPrimePow p ∧ IsPrimePow (target - p))

theorem primePairs_subset (target : ℕ) : primePairs target ⊆ primePowerPairs target := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpRange, hpPrime, hComplementPrime⟩
  exact Finset.mem_filter.mpr ⟨hpRange, hpPrime.isPrimePow, hComplementPrime.isPrimePow⟩

noncomputable def primeLogWeight (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

noncomputable def weightedPrimePairs (target : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (target + 1), primeLogWeight p * primeLogWeight (target - p)

theorem weightedPrimePairs_le (target : ℕ) :
    weightedPrimePairs target ≤ ((primePairs target).card : ℝ) * (Real.log target) ^ 2 := by
  have hRestrict : weightedPrimePairs target =
      ∑ p ∈ primePairs target, Real.log (p : ℝ) * Real.log ((target - p : ℕ) : ℝ) := by
    unfold weightedPrimePairs primePairs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p <;> by_cases hq : Nat.Prime (target - p) <;>
      simp [primeLogWeight, hp, hq]
  rw [hRestrict]
  calc
    _ ≤ ∑ _p ∈ primePairs target, (Real.log (target : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hMem
      rcases Finset.mem_filter.mp hMem with ⟨hRange, hp, hq⟩
      have hpLe : p ≤ target := by have := Finset.mem_range.mp hRange; omega
      have hpLog := Real.log_le_log (show 0 < (p : ℝ) by exact_mod_cast hp.pos)
        (show (p : ℝ) ≤ target by exact_mod_cast hpLe)
      have hqLog := Real.log_le_log (show 0 < ((target - p : ℕ) : ℝ) by exact_mod_cast hq.pos)
        (show ((target - p : ℕ) : ℝ) ≤ target by exact_mod_cast Nat.sub_le target p)
      have hqNonneg := Real.log_nonneg
        (show (1 : ℝ) ≤ ((target - p : ℕ) : ℝ) by exact_mod_cast hq.one_lt.le)
      have hTargetNonneg := Real.log_nonneg
        (show (1 : ℝ) ≤ target by exact_mod_cast hp.one_lt.le.trans hpLe)
      rw [pow_two]
      exact mul_le_mul hpLog hqLog hqNonneg hTargetNonneg
    _ = _ := by simp [nsmul_eq_mul]

def sexticTarget (index : ℕ) : ℕ := 2 * index ^ 6

end SexticPrimePairReduction

section


open Filter Finset
open SexticPrimePairReduction (sexticTarget primePairs primePowerPairs primePairs_subset)

namespace SexticPrimePowerBudget

/-- The second powers have only one exponent; all higher powers have
a base bounded by twice the square of the sextic index. -/
theorem nonprimeRepresentations_le (n : ℕ) :
    let T := sexticTarget n
    ((primePowerPairs T) \ (primePairs T)).card ≤
      2 * T.sqrt + 4 * n ^ 2 * Nat.log 2 T := by
  classical
  let T := sexticTarget n
  let squares := (Icc 1 T.sqrt).image (fun p : ℕ => p ^ 2)
  let higherBox := (Icc 1 (2 * n ^ 2)) ×ˢ (Icc 1 (Nat.log 2 T))
  let higher := higherBox.image (fun z : ℕ × ℕ => z.1 ^ z.2)
  let powers := squares ∪ higher
  have hCover (k : ℕ) (hk : k ≤ T) (hpow : IsPrimePow k) (hnp : ¬ k.Prime) : k ∈ powers := by
    obtain ⟨a, haLog, ha, p, _, he, hp⟩ := (isPrimePow_nat_iff_bounded_log k).mp hpow
    have ha₂ : 2 ≤ a := by
      by_contra! h
      have ha₁ : a = 1 := by omega
      simp [ha₁] at he
      exact hnp (he ▸ hp)
    have hpk : p ^ a ≤ T := he.symm.le.trans hk
    rcases eq_or_lt_of_le ha₂ with rfl | ha₃
    · apply mem_union_left
      exact mem_image.mpr ⟨p, mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt'.mpr hpk⟩, he.symm⟩
    · have hCube : p ^ 3 ≤ T := (Nat.pow_le_pow_right hp.pos ha₃).trans hpk
      have hBase : p ≤ 2 * n ^ 2 := by
        apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
        calc
          p ^ 3 ≤ T := hCube
          _ ≤ (2 * n ^ 2) ^ 3 := by
            dsimp [T, sexticTarget]
            rw [mul_pow, ← pow_mul]
            exact Nat.mul_le_mul_right _ (by decide)
      apply mem_union_right
      exact mem_image.mpr ⟨(p,a), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.pos, hBase⟩, mem_Icc.mpr ⟨ha, haLog.trans (Nat.log_mono_right hk)⟩⟩, he.symm⟩
  have hPowers : powers.card ≤ T.sqrt + 2 * n ^ 2 * Nat.log 2 T := by
    calc
      _ ≤ squares.card + higher.card := card_union_le _ _
      _ ≤ (Icc 1 T.sqrt).card + higherBox.card := add_le_add card_image_le card_image_le
      _ = _ := by simp [higherBox]
  change ((primePowerPairs T) \ (primePairs T)).card ≤ _
  calc
    _ ≤ (powers ∪ powers.image (fun k => T - k)).card := by
      apply card_le_card
      intro k hk
      obtain ⟨hpw, hnot⟩ := mem_sdiff.mp hk
      obtain ⟨hrange, hkpow, hkrest⟩ := mem_filter.mp hpw
      have hkT : k ≤ T := Nat.le_of_lt_succ (mem_range.mp hrange)
      by_cases hp : k.Prime
      · have hRest : ¬ (T - k).Prime := fun h => hnot (mem_filter.mpr ⟨hrange, hp, h⟩)
        apply mem_union_right
        exact mem_image.mpr ⟨T - k, hCover _ (Nat.sub_le _ _) hkrest hRest, by omega⟩
      · exact mem_union_left _ (hCover k hkT hkpow hp)
    _ ≤ powers.card + (powers.image (fun k => T - k)).card := card_union_le _ _
    _ ≤ (T.sqrt + 2 * n ^ 2 * Nat.log 2 T) + (T.sqrt + 2 * n ^ 2 * Nat.log 2 T) :=
      add_le_add hPowers (card_image_le.trans hPowers)
    _ = _ := by ring

private theorem sixtyFour_mul_succ_le_pow_two (k : ℕ) (hk : 16 ≤ k) :
    64 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

private theorem binaryLogSextic_le_index (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    4 * Nat.log 2 (sexticTarget n) ≤ n := by
  let k := Nat.log 2 n
  have hk : 16 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hn0 : n ≠ 0 := by omega
  have hLower : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  have hUpper : n ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hSextic : sexticTarget n ≤ 2 ^ (1 + 6 * (k + 1)) := by
    unfold sexticTarget
    calc
      _ ≤ 2 * (2 ^ (k + 1)) ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUpper 6)
      _ = _ := by rw [← pow_mul, pow_add, pow_one, Nat.mul_comm (k + 1) 6]
  have hl := Nat.log_mono_right (b := 2) hSextic
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  have hSize := (sixtyFour_mul_succ_le_pow_two k hk).trans hLower
  omega

/-- At large sextic indices the prime-power correction is at most three
square roots, with no logarithmic factor. -/
theorem nonprimeRepresentations_le_three_sqrt (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    let T := sexticTarget n
    ((primePowerPairs T) \ (primePairs T)).card ≤ 3 * T.sqrt := by
  let T := sexticTarget n
  have hS : n ^ 3 ≤ T.sqrt := by
    apply Nat.le_sqrt'.mpr
    dsimp [T, sexticTarget]
    rw [← pow_mul]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have hExp : 4 * n ^ 2 * Nat.log 2 T ≤ T.sqrt := by
    calc
      _ = (4 * Nat.log 2 T) * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (binaryLogSextic_le_index n hn)
      _ = n ^ 3 := by ring
      _ ≤ _ := hS
  have h := nonprimeRepresentations_le n
  change ((primePowerPairs T) \ (primePairs T)).card ≤ 2 * T.sqrt + 4 * n ^ 2 * Nat.log 2 T at h
  change ((primePowerPairs T) \ (primePairs T)).card ≤ 3 * T.sqrt
  omega

/-- Crossing the task's threshold forces a quantitative binary Goldbach
count, losing at most three square roots. -/
theorem task_threshold_forces_primePairs (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    let T := sexticTarget n
    2 * T.sqrt * Nat.log 2 T < (primePowerPairs T).card →
      2 * T.sqrt * Nat.log 2 T < (primePairs T).card + 3 * T.sqrt := by
  let T := sexticTarget n
  change 2 * T.sqrt * Nat.log 2 T < (primePowerPairs T).card → _
  intro h
  have hSplit := card_sdiff_add_card_eq_card (primePairs_subset T)
  have hBad := nonprimeRepresentations_le_three_sqrt n hn
  change ((primePowerPairs T) \ (primePairs T)).card ≤ 3 * T.sqrt at hBad
  change 2 * T.sqrt * Nat.log 2 T < (primePairs T).card + 3 * T.sqrt
  omega

theorem task_threshold_forces_rich_primePairs (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    let T := sexticTarget n
    2 * T.sqrt * Nat.log 2 T < (primePowerPairs T).card →
      T.sqrt * Nat.log 2 T < (primePairs T).card := by
  let T := sexticTarget n
  change 2 * T.sqrt * Nat.log 2 T < (primePowerPairs T).card → _
  intro h
  have hPrime := task_threshold_forces_primePairs n hn h
  change 2 * T.sqrt * Nat.log 2 T < (primePairs T).card + 3 * T.sqrt at hPrime
  have hT : 2 ^ 3 ≤ T := by
    have hIndex : 2 ≤ n := by omega
    have hPow := Nat.pow_le_pow_left hIndex 6
    dsimp [T, sexticTarget]
    omega
  have hLog : 3 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by decide) hT
  have hMul := Nat.mul_le_mul_right T.sqrt hLog
  rw [Nat.mul_comm (Nat.log 2 T)] at hMul
  change T.sqrt * Nat.log 2 T < (primePairs T).card
  rw [Nat.mul_assoc] at hPrime
  omega

/-- In particular the frozen task implies the eventual fixed-shift
binary Goldbach statement for sixth powers. -/
theorem fixedShiftSexticGoldbach_of_task
    (task : ∃ bound : ℕ, ∀ n ≥ bound, (10 : ℕ) ^ 12 < n →
      2 * (sexticTarget n).sqrt * Nat.log 2 (sexticTarget n) < (primePowerPairs (sexticTarget n)).card) :
    ∃ bound : ℕ, ∀ n ≥ bound, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ^ 6 := by
  obtain ⟨bound, hBound⟩ := task
  refine ⟨bound + 10 ^ 12 + 2 ^ 16 + 1, fun n hn => ?_⟩
  let T := sexticTarget n
  have hp := task_threshold_forces_rich_primePairs n (by omega) (hBound n (by omega) (by omega))
  have hPos : 0 < (primePairs T).card := Nat.zero_le _ |>.trans_lt hp
  obtain ⟨p, hp⟩ := card_pos.mp hPos
  obtain ⟨hrange, hp, hq⟩ := mem_filter.mp hp
  have hpT : p ≤ T := Nat.le_of_lt_succ (mem_range.mp hrange)
  exact ⟨p, T - p, hp, hq, Nat.add_sub_of_le hpT⟩

open SexticPrimePairReduction (weightedPrimePairs weightedPrimePairs_le)

/-- A pointwise weighted prime-pair estimate at the size of the frozen
threshold suffices. No linear lower bound is required for this transfer. -/
theorem task_of_eventual_weighted_threshold
    (hWeighted : ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      (((2 * T.sqrt * Nat.log 2 T : ℕ) : ℝ) * Real.log T ^ 2 < weightedPrimePairs T)) :
    ∃ bound : ℕ, ∀ n ≥ bound, (10 : ℕ) ^ 12 < n →
      2 * (sexticTarget n).sqrt * Nat.log 2 (sexticTarget n) < (primePowerPairs (sexticTarget n)).card := by
  obtain ⟨bound, hBound⟩ := eventually_atTop.mp hWeighted
  refine ⟨bound, fun n hn _ => ?_⟩
  let T := sexticTarget n
  let B := 2 * T.sqrt * Nat.log 2 T
  have h := (hBound n hn).trans_le (weightedPrimePairs_le T)
  change (B : ℝ) * Real.log T ^ 2 < ((primePairs T).card : ℝ) * Real.log T ^ 2 at h
  have hCard : B < (primePairs T).card := by
    by_contra! hBad
    have hBad' : ((primePairs T).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBad
    exact (not_le_of_gt h) (mul_le_mul_of_nonneg_right hBad' (sq_nonneg _))
  exact hCard.trans_le (card_le_card (primePairs_subset T))

end SexticPrimePowerBudget

#print axioms SexticPrimePowerBudget.nonprimeRepresentations_le_three_sqrt
#print axioms SexticPrimePowerBudget.task_threshold_forces_rich_primePairs
#print axioms SexticPrimePowerBudget.fixedShiftSexticGoldbach_of_task
#print axioms SexticPrimePowerBudget.task_of_eventual_weighted_threshold

end

section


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

end

section


open Finset

namespace SexticReflection

/-- Removing powers of two from unequal binary summands of a doubled sixth
power would give an odd sixth power of the form 1 + 2^d. -/
private theorem not_one_add_two_pow_sixth {d m : ℕ} (hm : Odd m) :
    1 + 2 ^ d ≠ m ^ 6 := by
  intro he
  have hmpos : 0 < m := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hm
  let u := m ^ 2
  have hu : 1 ≤ u := pow_pos hmpos _
  have huOdd : Odd u := hm.pow
  let f := u ^ 2 + u + 1
  have hfOdd : Odd f := ((show Odd (u ^ 2) from huOdd.pow).add_odd huOdd).add_one
  have hf : 1 < f := by dsimp [f]; nlinarith
  have hprod : (u - 1) * f = 2 ^ d := by
    have hs : u - 1 + 1 = u := Nat.sub_add_cancel hu
    have he' : 1 + 2 ^ d = u ^ 3 := by simpa [u, ← pow_mul] using he
    dsimp [f]
    nlinarith only [congrArg (fun t : ℕ => t * (u ^ 2 + u + 1)) hs, he']
  have hdvd : f ∣ 2 ^ d := ⟨u - 1, by rw [← hprod, mul_comm]⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases j with
  | zero => simp [hj] at hf
  | succ j =>
    have hEven : 2 ∣ f := by rw [hj, pow_succ]; exact dvd_mul_left _ _
    exact (Nat.not_even_iff_odd.mpr hfOdd) (even_iff_two_dvd.mpr hEven)

private theorem no_ordered_binary_powers {a b n : ℕ} (hab : a < b) :
    2 ^ a + 2 ^ b ≠ 2 * n ^ 6 := by
  intro he
  have hn : n ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hb : b = a + d := by dsimp [d]; omega
  have hnorm : 2 ^ a * (1 + 2 ^ d) = 2 ^ (k * 6 + 1) * m ^ 6 := by
    simpa only [hb, pow_add, pow_one, mul_add, mul_one, mul_pow,
      ← pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
  have hdvd : 2 ∣ (2 : ℕ) ^ d := dvd_pow_self 2 hd.ne'
  have hleft : ¬ 2 ∣ 1 + 2 ^ d := by omega
  have hright : ¬ 2 ∣ m ^ 6 := fun h =>
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h))
  have hodd := congrArg (fun t : ℕ => ordCompl[2] t) hnorm
  change ordCompl[2] (2 ^ a * (1 + 2 ^ d)) = ordCompl[2] (2 ^ (k * 6 + 1) * m ^ 6) at hodd
  rw [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hleft,
    Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hright] at hodd
  exact not_one_add_two_pow_sixth hm hodd

theorem binary_powers_eq_midpoint {a b n : ℕ} (he : 2 ^ a + 2 ^ b = 2 * n ^ 6) :
    2 ^ a = n ^ 6 ∧ 2 ^ b = n ^ 6 := by
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (no_ordered_binary_powers h he).elim
    · exact h
    · exact (no_ordered_binary_powers h ((Nat.add_comm _ _).trans he)).elim
  subst b
  omega

private theorem even_prime_power {k : ℕ} (hk : IsPrimePow k) (he : Even k) :
    ∃ a : ℕ, k = 2 ^ a := by
  obtain ⟨p, a, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hk
  have hp₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp he))
  exact ⟨a, by rw [hp₂]⟩

theorem even_representation_eq_midpoint {u v n : ℕ}
    (hu : IsPrimePow u) (hv : IsPrimePow v) (hSum : u + v = 2 * n ^ 6)
    (hEven : Even u) : u = n ^ 6 ∧ v = n ^ 6 := by
  have hvEven : Even v := by
    rw [even_iff_two_dvd] at hEven ⊢
    omega
  obtain ⟨a, rfl⟩ := even_prime_power hu hEven
  obtain ⟨b, rfl⟩ := even_prime_power hv hvEven
  exact binary_powers_eq_midpoint hSum

def allPairs (n : ℕ) : Finset ℕ :=
  (range (2 * n ^ 6 + 1)).filter (fun x => IsPrimePow x ∧ IsPrimePow (2 * n ^ 6 - x))

def oddLeft (n : ℕ) : Finset ℕ :=
  (range (n ^ 6)).filter (fun x => Odd x ∧ IsPrimePow x ∧ IsPrimePow (2 * n ^ 6 - x))

private theorem left_mem {n x : ℕ} (hm : x ∈ allPairs n) (hx : x < n ^ 6) :
    x ∈ oddLeft n := by
  obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hm
  apply mem_filter.mpr
  refine ⟨mem_range.mpr hx, Nat.not_even_iff_odd.mp ?_, h₁, h₂⟩
  intro he
  have hsum : x + (2 * n ^ 6 - x) = 2 * n ^ 6 := by omega
  exact hx.ne (even_representation_eq_midpoint h₁ h₂ hsum he).1

private theorem mem_reflection {n x : ℕ} (hx : x ∈ allPairs n) :
    2 * n ^ 6 - x ∈ allPairs n := by
  obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hx
  have hb := mem_range.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), h₂, by
    rwa [show 2 * n ^ 6 - (2 * n ^ 6 - x) = x by omega]⟩

theorem count_eq_twice_oddLeft_add_midpoint (n : ℕ) :
    (allPairs n).card = 2 * (oddLeft n).card + (if IsPrimePow n then 1 else 0) := by
  classical
  let L := oddLeft n
  let R := L.image (fun x => 2 * n ^ 6 - x)
  let M : Finset ℕ := if IsPrimePow n then {n ^ 6} else ∅
  have hL {x : ℕ} (hx : x ∈ L) : x < n ^ 6 := mem_range.mp (mem_filter.mp hx).1
  have hR {x : ℕ} (hx : x ∈ R) : n ^ 6 < x := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have := hL hu
    omega
  have hM {x : ℕ} (hx : x ∈ M) : x = n ^ 6 ∧ IsPrimePow n := by
    dsimp [M] at hx
    split_ifs at hx with h
    · exact ⟨mem_singleton.mp hx, h⟩
    · simp at hx
  have hLsub : L ⊆ allPairs n := by
    intro x hx
    obtain ⟨_, _, h₁, h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hL hx; omega), h₁, h₂⟩
  have hset : allPairs n = (L ∪ R) ∪ M := by
    ext x
    constructor
    · intro hx
      obtain ⟨hrange, h₁, _⟩ := mem_filter.mp hx
      have hb := mem_range.mp hrange
      rcases lt_trichotomy x (n ^ 6) with ht | ht | ht
      · exact mem_union_left _ (mem_union_left _ (left_mem hx ht))
      · subst x
        have hn : IsPrimePow n := (isPrimePow_pow_iff (by decide : (6 : ℕ) ≠ 0)).mp h₁
        apply mem_union_right
        simp [M, hn]
      · apply mem_union_left
        apply mem_union_right
        exact mem_image.mpr ⟨2 * n ^ 6 - x, left_mem (mem_reflection hx) (by omega), by omega⟩
    · intro hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h
        · exact hLsub h
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
          exact mem_reflection (hLsub hu)
      · obtain ⟨rfl, hn⟩ := hM h
        have hpow := (isPrimePow_pow_iff (by decide : (6 : ℕ) ≠ 0)).mpr hn
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpow, by
          rwa [show 2 * n ^ 6 - n ^ 6 = n ^ 6 by omega]⟩
  have hLR : Disjoint L R := disjoint_left.mpr fun _ hl hr => (hL hl).asymm (hR hr)
  have hLM : Disjoint (L ∪ R) M := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨rfl, _⟩ := hM hm
    rcases mem_union.mp hx with h | h
    · exact (hL h).false
    · exact (hR h).false
  have hRc : R.card = L.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have h₁ := hL hx
    have h₂ := hL hy
    change 2 * n ^ 6 - x = 2 * n ^ 6 - y at he
    omega
  have hMc : M.card = (if IsPrimePow n then 1 else 0) := by by_cases h : IsPrimePow n <;> simp [M,h]
  rw [hset, card_union_of_disjoint hLM, card_union_of_disjoint hLR, hRc, hMc]
  change (oddLeft n).card + (oddLeft n).card + _ = _
  omega

theorem threshold_iff (n : ℕ) :
    let T := 2 * n ^ 6
    let K := T.sqrt * Nat.log 2 T
    2 * T.sqrt * Nat.log 2 T < (allPairs n).card ↔
      (if IsPrimePow n then K ≤ (oddLeft n).card else K < (oddLeft n).card) := by
  dsimp only
  rw [count_eq_twice_oddLeft_add_midpoint, Nat.mul_assoc]
  split_ifs <;> omega

/-- For unequal powers of the same prime, the smaller summand is the entire
p-primary part of their sum. -/
private theorem ordProj_sum_unequal {p a b : ℕ} (hp : p.Prime) (hab : a < b) :
    ordProj[p] (p ^ a + p ^ b) = p ^ a := by
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hdiv : p ∣ p ^ d := dvd_pow_self p hd.ne'
  have hnd : ¬p ∣ 1 + p ^ d := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_left hdiv).2 h)
  have hfac : p ^ a + p ^ b = p ^ a * (1 + p ^ d) := by
    rw [show b = a + d by dsimp [d]; omega, pow_add, mul_add, mul_one]
  rw [hfac, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by positivity),
    Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

def primitiveLeft (n : ℕ) : Finset ℕ :=
  (oddLeft n).filter (fun x => x.Coprime n)

/-- Each left-hand representation with a common prime factor comes from
a single explicitly determined candidate per prime divisor of the index. -/
theorem nonprimitive_left_subset (n : ℕ) :
    oddLeft n \ primitiveLeft n ⊆
      n.primeFactors.image (fun p => ordProj[p] (2 * n ^ 6)) := by
  intro x hx
  obtain ⟨hL, hnot⟩ := mem_sdiff.mp hx
  have hncp : ¬x.Coprime n := fun hc => hnot (mem_filter.mpr ⟨hL,hc⟩)
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
  obtain ⟨hlo, _, hxpow, hypow⟩ := mem_filter.mp hL
  have hxlt := mem_range.mp hlo
  have hn0 : n ≠ 0 := by rintro rfl; simp at hxlt
  have hpT : p ∣ 2 * n ^ 6 := dvd_mul_of_dvd_right (dvd_pow hpn (by decide : (6 : ℕ) ≠ 0)) _
  have hpy : p ∣ 2 * n ^ 6 - x := Nat.dvd_sub hpT hpx
  obtain ⟨q, a, hq, _, ha⟩ := (isPrimePow_nat_iff _).mp hxpow
  obtain ⟨r, b, hr, _, hb⟩ := (isPrimePow_nat_iff _).mp hypow
  rw [← ha] at hpx
  rw [← hb] at hpy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpx)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpy)
  have hab : a < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega)
  have hsum : p ^ a + p ^ b = 2 * n ^ 6 := by omega
  exact mem_image.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩,
    by rw [← hsum, ordProj_sum_unequal hp hab, ha]⟩

theorem nonprimitive_left_budget (n : ℕ) :
    (oddLeft n).card ≤ (primitiveLeft n).card + n.primeFactors.card := by
  have hB := (card_le_card (nonprimitive_left_subset n)).trans card_image_le
  have hsplit := card_sdiff_add_card_eq_card (show primitiveLeft n ⊆ oddLeft n from filter_subset _ _)
  omega

theorem frozen_iff_oddLeft :
    (∃ N : ℕ, ∀ n ≥ N, (10 : ℕ)^12 < n →
      let T := 2 * n ^ 6
      2 * T.sqrt * Nat.log 2 T <
        {x ∈ range (T+1) | IsPrimePow x ∧ IsPrimePow (T-x)}.card) ↔
    (∃ N : ℕ, ∀ n ≥ N, (10 : ℕ)^12 < n →
      let T := 2 * n ^ 6
      let K := T.sqrt * Nat.log 2 T
      (if IsPrimePow n then K ≤ (oddLeft n).card else K < (oddLeft n).card)) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun n hn hcut => (threshold_iff n).mp (h n hn hcut)⟩
  · rintro ⟨N,h⟩
    exact ⟨N,fun n hn hcut => (threshold_iff n).mpr (h n hn hcut)⟩

end SexticReflection

#print axioms SexticReflection.binary_powers_eq_midpoint
#print axioms SexticReflection.threshold_iff
#print axioms SexticReflection.nonprimitive_left_budget
#print axioms SexticReflection.frozen_iff_oddLeft

end

