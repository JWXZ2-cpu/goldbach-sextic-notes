import SexticPrimePairReduction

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
