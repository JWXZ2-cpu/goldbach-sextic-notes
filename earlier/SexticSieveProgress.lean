import Conjectures.Goldbach.FareyInitialSieveLower
import SexticProgress

/- The initial sieve and its main-term floor come from the local community
   module Conjectures.Goldbach.FareyInitialSieveLower. -/
namespace SexticSievedPairs

open Filter Finset FareyBrun
open SexticPrimePairReduction (primePowerPairs sexticTarget)

private theorem mainTerm_antitone (T : ℕ) {z y : ℕ} (hzy : z ≤ y) :
    mainTerm T y ≤ mainTerm T z := by
  unfold mainTerm
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (good_mono T hzy)
  · intro p hp
    have hp2 := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    exact sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < p)).mpr hp2')
  · intro p _ _
    exact sub_le_self _ (by positivity)

noncomputable def roughPairs (T U : ℕ) : Finset ℕ :=
  (window T).filter (fun x => x.Coprime T ∧ cut T U < (x * (T-x)).minFac)

theorem initial_population :
    ∃ U : ℕ, 8 ≤ U ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, 64 ≤ T₀ ∧
      ∀ T ≥ T₀, Even T → c * (T : ℝ) ^ (7/8 : ℝ) ≤ ((roughPairs T U).card : ℝ) := by
  obtain ⟨U, hU, hinit⟩ := initial_sieve
  obtain ⟨T₀, hT₀, hcount⟩ := hinit U le_rfl
  obtain ⟨C,hC,hfloor⟩ := terminal_floor_power
  refine ⟨U,hU,7/8*C,by positivity,T₀,hT₀,?_⟩
  intro T hT he
  have h := hcount T hT he
  have hl := hfloor T (hT₀.trans hT) he
  have hm := mainTerm_antitone T (cut_le_sqrt T U (by omega) (by omega))
  change _ ≤ (sift T (cut T U) : ℝ)
  linarith only [h,hl,hm]

private theorem factors_prod_lower (l : List ℕ) (b : ℕ) (h : ∀ p ∈ l, b ≤ p) :
    b ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, List.prod_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem few_factors {T U m k : ℕ} (hT : 1 < T) (hU : 0 < U)
    (hm : 2 ≤ m) (hmT : m ≤ T) (hmk : m ∣ k) (hrough : cut T U < k.minFac) :
    m.primeFactorsList.length < U := by
  let b := cut T U + 1
  have hb (p : ℕ) (hp : p ∈ m.primeFactorsList) : b ≤ p := by
    have hdvd := Nat.dvd_trans (Nat.dvd_of_mem_primeFactorsList hp) hmk
    have hl := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le hdvd
    exact hrough.trans_le hl
  have hprod := factors_prod_lower m.primeFactorsList b hb
  rw [Nat.prod_primeFactorsList (by omega)] at hprod
  by_contra! hlen
  have hlow := (Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) hlen).trans (hprod.trans hmT)
  have hTr : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hUr : (0 : ℝ) < U := by exact_mod_cast hU
  have hroot : (T : ℝ) ^ (1 / (U : ℝ)) < (b : ℝ) := by
    simpa [b,cut] using Nat.lt_floor_add_one ((T : ℝ) ^ (1 / (U : ℝ)))
  have hstrict := pow_lt_pow_left₀ hroot (Real.rpow_nonneg hTr.le _) hU.ne'
  have hident : ((T : ℝ) ^ (1 / (U : ℝ))) ^ U = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTr.le, one_div_mul_cancel hUr.ne', Real.rpow_one]
  rw [hident] at hstrict
  exact (not_le_of_gt hstrict) (by exact_mod_cast hlow)

theorem factors_on_both_sides {T U x : ℕ} (hT : 64 ≤ T) (hU : 0 < U) (hx : x ∈ roughPairs T U) :
    x.primeFactorsList.length < U ∧ (T-x).primeFactorsList.length < U := by
  obtain ⟨hI, _, hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hI
  exact ⟨few_factors (by omega) hU (by omega) (by omega) (dvd_mul_right _ _) hr,
    few_factors (by omega) hU (by omega) (Nat.sub_le _ _) (dvd_mul_left _ _) hr⟩

noncomputable def mixedPairs (T U : ℕ) : Finset ℕ :=
  (roughPairs T U).filter (fun x => x.primeFactors.Nontrivial ∨ (T-x).primeFactors.Nontrivial)

private theorem surviving_good_subset {T U : ℕ} (hT : 64 ≤ T) :
    roughPairs T U \ mixedPairs T U ⊆ primePowerPairs T := by
  intro x hx
  obtain ⟨hr,hm⟩ := mem_sdiff.mp hx
  obtain ⟨hL,hR⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have hg : ¬(x.primeFactors.Nontrivial ∨ (T-x).primeFactors.Nontrivial) :=
    fun h => hm (mem_filter.mpr ⟨hr,h⟩)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩
  · by_contra h
    exact hg (.inl ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp h))
  · by_contra h
    exact hg (.inr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp h))

/-- If the frozen threshold fails, the mixed survivors account for a
power-sized population even after all primes up to the cutoff were removed. -/
theorem pointwise_bad_population :
    ∃ U : ℕ, 8 ≤ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, Even T →
      (c * (T : ℝ) ^ (7/8 : ℝ) ≤ ((roughPairs T U).card : ℝ)) ∧
      (2 * T.sqrt * Nat.log 2 T < (roughPairs T U).card) ∧
      ((primePowerPairs T).card ≤ 2 * T.sqrt * Nat.log 2 T →
        c / 2 * (T : ℝ) ^ (7/8 : ℝ) < ((mixedPairs T U).card : ℝ)) := by
  obtain ⟨U,hU,c,hc,T₀,hT₀,hinit⟩ := initial_population
  refine ⟨U,hU,c,hc,?_⟩
  have ha := SexticMangoldtBridge.eventual_threshold_lt_rpow
    (show 0 < c/2 by positivity) (show 1/2 < (7/8:ℝ) by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [ha, hlog, eventually_ge_atTop T₀] with T haT hlT hT he
  change 1 ≤ Real.log (T : ℝ) at hlT
  let B := 2 * T.sqrt * Nat.log 2 T
  have hB : (B : ℝ) < c/2 * (T : ℝ) ^ (7/8 : ℝ) :=
    (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (Real.log T - 1)] :
      1 ≤ Real.log T ^ 2)).trans_lt haT
  have hI := hinit T hT he
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) T) (7/8 : ℝ)
  have hh : (B : ℝ) < ((roughPairs T U).card : ℝ) := by
    linarith only [hB,hI,mul_nonneg hc.le hpow]
  refine ⟨hI,by exact_mod_cast hh,?_⟩
  intro hfail
  have hcard := card_le_card (surviving_good_subset (U := U) (hT₀.trans hT))
  have hsplit := card_sdiff_add_card_eq_card (show mixedPairs T U ⊆ roughPairs T U from filter_subset _ _)
  have hnat : (roughPairs T U).card ≤ B + (mixedPairs T U).card := by dsimp [B]; omega
  have hreal : ((roughPairs T U).card : ℝ) ≤ (B : ℝ) + ((mixedPairs T U).card : ℝ) := by exact_mod_cast hnat
  linarith only [hreal,hI,hB]

end SexticSievedPairs

#print axioms SexticSievedPairs.pointwise_bad_population
#print axioms SexticSievedPairs.factors_on_both_sides
