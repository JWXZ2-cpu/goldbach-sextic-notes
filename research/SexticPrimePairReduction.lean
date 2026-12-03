import Mathlib
import Conjectures.Goldbach.ArcCoefficientSum
import Conjectures.Goldbach.MajorFixed144
import Conjectures.Goldbach.FiniteMajorSincMass
import Conjectures.Goldbach.FrontierGrhMediumResidualFloor
import Conjectures.Goldbach.DeepArcSecondMomentFloor
import Conjectures.Goldbach.SqrtArcSeparationScale
import Conjectures.Cuts.Task82241387be599407eb3b592e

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

theorem threshold_lt_logarithmic_lower_bound {c : ℝ} (hc : 0 < c) :
    ∀ᶠ target : ℕ in atTop,
      ((2 * target.sqrt * Nat.log 2 target : ℕ) : ℝ) <
        c * (target : ℝ) / (Real.log target) ^ 2 := by
  have hLittleO := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).def (show 0 < c / 8 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hLittleO, eventually_ge_atTop 2]
    with target hSmall hTarget
  have hTargetPos : 0 < (target : ℝ) := by exact_mod_cast (show 0 < target by omega)
  have hLogPos : 0 < Real.log (target : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < target by omega))
  have hSqrtPos : 0 < Real.sqrt (target : ℝ) := Real.sqrt_pos.2 hTargetPos
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLogPos.le (3 : ℝ)),
    Real.norm_of_nonneg (Real.rpow_nonneg hTargetPos.le (1 / 2 : ℝ)),
    ← Real.sqrt_eq_rpow,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hSmall
  have hSqrt : (target.sqrt : ℝ) ≤ Real.sqrt (target : ℝ) := by
    have hNat : target.sqrt * target.sqrt ≤ target := Nat.le_sqrt.mp le_rfl
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast hNat
  have hLog : (Nat.log 2 target : ℝ) ≤ 2 * Real.log (target : ℝ) := by
    have hPow : (2 : ℝ) ^ Nat.log 2 target ≤ (target : ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (show target ≠ 0 by omega))
    have hPowLog := Real.log_le_log (by positivity) hPow
    rw [Real.log_pow] at hPowLog
    have hLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hScaled := mul_le_mul_of_nonneg_left hLogTwo
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 target))
    linarith
  have hThreshold : ((2 * target.sqrt * Nat.log 2 target : ℕ) : ℝ) ≤
      4 * Real.sqrt (target : ℝ) * Real.log (target : ℝ) := by
    push_cast
    calc
      2 * (target.sqrt : ℝ) * (Nat.log 2 target : ℝ) ≤
          (2 * Real.sqrt (target : ℝ)) * (2 * Real.log (target : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSqrt (by norm_num)) hLog
          (Nat.cast_nonneg _) (by positivity)
      _ = 4 * Real.sqrt (target : ℝ) * Real.log (target : ℝ) := by ring
  refine hThreshold.trans_lt ((lt_div_iff₀ (sq_pos_of_pos hLogPos)).2 ?_)
  have hCPos : 0 < c * Real.sqrt (target : ℝ) := mul_pos hc hSqrtPos
  have hStrict : 4 * Real.log (target : ℝ) ^ 3 < c * Real.sqrt (target : ℝ) := by
    linarith
  calc
    (4 * Real.sqrt (target : ℝ) * Real.log (target : ℝ)) *
        (Real.log (target : ℝ)) ^ 2 =
        (4 * Real.log (target : ℝ) ^ 3) * Real.sqrt (target : ℝ) := by ring
    _ < (c * Real.sqrt (target : ℝ)) * Real.sqrt (target : ℝ) :=
      mul_lt_mul_of_pos_right hStrict hSqrtPos
    _ = c * (target : ℝ) := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hTargetPos.le]

theorem sufficient_for_frozen_statement {c : ℝ} (hc : 0 < c)
    (hPairs : ∀ᶠ target : ℕ in atTop, Even target →
      c * (target : ℝ) / (Real.log target) ^ 2 ≤ ((primePairs target).card : ℝ)) :
    ∃ x1 : ℕ, ∀ x2 ≥ x1, (10 : ℕ) ^ (12 : ℕ) < x2 →
      have x5 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ)
      (2 : ℕ) * x5.sqrt * Nat.log (2 : ℕ) x5 <
        {x6 ∈ Finset.range (x5 + (1 : ℕ)) | IsPrimePow x6 ∧ IsPrimePow (x5 - x6)}.card := by
  have hEventually : ∀ᶠ target : ℕ in atTop, Even target →
      2 * target.sqrt * Nat.log 2 target < (primePowerPairs target).card := by
    filter_upwards [threshold_lt_logarithmic_lower_bound hc, hPairs]
      with target hThreshold hLower hEven
    have hCard : (primePairs target).card ≤ (primePowerPairs target).card :=
      Finset.card_le_card (primePairs_subset target)
    have hCast : ((primePairs target).card : ℝ) ≤ ((primePowerPairs target).card : ℝ) := by
      exact_mod_cast hCard
    exact_mod_cast hThreshold.trans_le ((hLower hEven).trans hCast)
  obtain ⟨bound, hBound⟩ := eventually_atTop.mp hEventually
  refine ⟨max bound 1, fun n hn _ => ?_⟩
  change 2 * (2 * n ^ 6).sqrt * Nat.log 2 (2 * n ^ 6) < (primePowerPairs (2 * n ^ 6)).card
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right bound 1).trans hn)
  have hPow : n ≤ n ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hnPos (show 1 ≤ 6 by decide)
  have hTarget : bound ≤ 2 * n ^ 6 := by
    have hb : bound ≤ n := (le_max_left bound 1).trans hn
    omega
  exact hBound (2 * n ^ 6) hTarget ⟨n ^ 6, by omega⟩

theorem dyadic_exception_transfer (fails : ℕ → Prop) [DecidablePred fails]
    (limit scale : ℕ) :
    ((Finset.range (limit + 1)).filter (fun n =>
      scale ≤ 2 * n ^ 6 ∧ 2 * n ^ 6 ≤ 2 * scale ∧ fails (2 * n ^ 6))).card ≤
      ((Finset.Icc scale (2 * scale)).filter (fun target => Even target ∧ fails target)).card := by
  refine Finset.card_le_card_of_injOn (fun n : ℕ => 2 * n ^ 6) ?_ ?_
  · intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨hLower, hUpper, hFails⟩
    change 2 * n ^ 6 ∈ (Finset.Icc scale (2 * scale)).filter
      (fun target => Even target ∧ fails target)
    have hEven : Even (2 * n ^ 6) := ⟨n ^ 6, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLower, hUpper⟩, hEven, hFails⟩
  · intro n _ m _ hEq
    apply Nat.pow_left_injective (show (6 : ℕ) ≠ 0 by decide)
    change 2 * n ^ 6 = 2 * m ^ 6 at hEq
    change n ^ 6 = m ^ 6
    omega

def missesFrozenBound (target : ℕ) : Prop :=
  (primePowerPairs target).card ≤ 2 * target.sqrt * Nat.log 2 target

def hasFewPrimePairs (c : ℝ) (target : ℕ) : Prop :=
  ((primePairs target).card : ℝ) < c * (target : ℝ) / (Real.log target) ^ 2

theorem frozen_failure_log_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ target : ℕ in atTop, missesFrozenBound target →
      ((primePairs target).card : ℝ) * (Real.log target) ^ 2 < ε * (target : ℝ) := by
  filter_upwards [threshold_lt_logarithmic_lower_bound hε, eventually_ge_atTop (2 : ℕ)]
    with target hThreshold hTarget hMiss
  have hCount : (primePairs target).card ≤ 2 * target.sqrt * Nat.log 2 target :=
    (Finset.card_le_card (primePairs_subset target)).trans hMiss
  have hCountCast : ((primePairs target).card : ℝ) ≤
      ((2 * target.sqrt * Nat.log 2 target : ℕ) : ℝ) := by exact_mod_cast hCount
  have hLog : 0 < Real.log (target : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < target by omega))
  exact (lt_div_iff₀ (sq_pos_of_pos hLog)).mp (hCountCast.trans_lt hThreshold)

theorem frozen_failures_bounded_by_few_prime_pairs {c : ℝ} (hc : 0 < c) :
    by
      classical
      exact ∃ bound : ℕ, ∀ (scale limit : ℕ), bound ≤ scale →
        ((Finset.range (limit + 1)).filter (fun n =>
          scale ≤ 2 * n ^ 6 ∧ 2 * n ^ 6 ≤ 2 * scale ∧ missesFrozenBound (2 * n ^ 6))).card ≤
          ((Finset.Icc scale (2 * scale)).filter
            (fun target => Even target ∧ hasFewPrimePairs c target)).card := by
  classical
  obtain ⟨bound, hBound⟩ := eventually_atTop.mp (threshold_lt_logarithmic_lower_bound hc)
  refine ⟨bound, fun scale limit hScale => ?_⟩
  refine (dyadic_exception_transfer missesFrozenBound limit scale).trans ?_
  apply Finset.card_le_card
  intro target hMem
  rcases Finset.mem_filter.mp hMem with ⟨hIcc, hEven, hMiss⟩
  refine Finset.mem_filter.mpr ⟨hIcc, hEven, ?_⟩
  have hFar := hScale.trans (Finset.mem_Icc.mp hIcc).1
  have hCard : (primePairs target).card ≤ 2 * target.sqrt * Nat.log 2 target :=
    (Finset.card_le_card (primePairs_subset target)).trans hMiss
  have hCast : ((primePairs target).card : ℝ) ≤
      ((2 * target.sqrt * Nat.log 2 target : ℕ) : ℝ) := by exact_mod_cast hCard
  exact hCast.trans_lt (hBound target hFar)

open MeasureTheory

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

private theorem le_sexticTarget {index : ℕ} (hIndex : 1 ≤ index) :
    index ≤ sexticTarget index := by
  have hPow : index ≤ index ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < index)
      (show 1 ≤ 6 by decide)
  unfold sexticTarget
  omega

noncomputable def narrowArcs (target : ℕ) : Set ℝ :=
  let cutoff := (Nat.log 2 (target + 2)) ^ 2
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cutoff ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (cutoff : ℝ) / ((q : ℝ) * target)}

noncomputable def wideArcs (target : ℕ) : Set ℝ :=
  let cutoff := ⌊(target : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let radius : ℕ := 256 * cutoff * (Nat.log 2 (target + 2)) ^ 2
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cutoff ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (radius : ℝ) / ((q : ℝ) * target)}

noncomputable def integrand (target : ℕ) : ℝ → ℂ := fun t =>
  let phase := Conjectures.Goldbach.ArcCoefficientSum.E
  (∑ k ∈ Finset.range (target + 1), (primeLogWeight k : ℂ) * phase ((k : ℝ) * t)) ^ 2 *
    phase (-(target : ℝ) * t)

noncomputable def majorIntegral (target : ℕ) : ℂ :=
  intervalIntegral ((narrowArcs target).indicator (integrand target)) 0 1 volume

noncomputable def minorIntegral (target : ℕ) : ℂ :=
  intervalIntegral ((narrowArcs target)ᶜ.indicator (integrand target)) 0 1 volume

noncomputable def deepMinorIntegral (target : ℕ) : ℂ :=
  intervalIntegral ((wideArcs target)ᶜ.indicator (integrand target)) 0 1 volume

noncomputable def sqrtArcs (target : ℕ) : Set ℝ :=
  let cutoff := ⌊Real.sqrt (target : ℝ) / ((Nat.log 2 (target + 2) : ℝ) ^ 4)⌋₊
  let radius : ℕ := 256 * cutoff * (Nat.log 2 (target + 2)) ^ 2
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cutoff ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (radius : ℝ) / ((q : ℝ) * target)}

noncomputable def sqrtShellIntegral (target : ℕ) : ℂ :=
  intervalIntegral ((sqrtArcs target \ wideArcs target).indicator (integrand target)) 0 1 volume

noncomputable def sqrtDeepIntegral (target : ℕ) : ℂ :=
  intervalIntegral ((sqrtArcs target)ᶜ.indicator (integrand target)) 0 1 volume

private theorem measurable_arc_family (cutoff radius n : ℕ) : MeasurableSet
    {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cutoff ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ (radius : ℝ) / ((q : ℝ) * n)} := by
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1 ≤ q ∧ q ≤ cutoff ∧ a ≤ q ∧ Nat.Coprime a q
  · have hm : MeasurableSet {t : ℝ | |t - (a : ℝ) / q| ≤ (radius : ℝ) / ((q : ℝ) * n)} :=
      measurableSet_le (show Continuous (fun t : ℝ => |t - (a : ℝ) / q|) by fun_prop).measurable
        measurable_const
    convert hm using 1
    ext t
    constructor
    · exact fun hx => hx.2.2.2.2
    · exact fun hx => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hx⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h₁, h₂, h₃, h₄, _⟩
    exact h ⟨h₁, h₂, h₃, h₄⟩

private theorem eventual_wide_subset_sqrt : ∃ N : ℕ, ∀ n ≥ N, wideArcs n ⊆ sqrtArcs n := by
  obtain ⟨N, hscale⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨N, fun n hn t ht => ?_⟩
  obtain ⟨q, a, hq, hqcut, ha, hcop, hdist⟩ := ht
  have hc := (hscale n hn).1.le
  refine ⟨q, a, hq, hqcut.trans hc, ha, hcop, hdist.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 hc)

/-- Split the original deep minor arc at the larger, square-root denominator cutoff. -/
theorem deepMinor_eq_sqrt_shell_add : ∃ N : ℕ, ∀ n ≥ N,
    deepMinorIntegral n = sqrtShellIntegral n + sqrtDeepIntegral n := by
  obtain ⟨N, hN⟩ := eventual_wide_subset_sqrt
  refine ⟨N, fun n hn => ?_⟩
  have hwide : MeasurableSet (wideArcs n) := measurable_arc_family _ _ _
  have hsqrt : MeasurableSet (sqrtArcs n) := measurable_arc_family _ _ _
  have hContinuous : Continuous (integrand n) := by
    unfold integrand Conjectures.Goldbach.ArcCoefficientSum.E
    fun_prop
  have hInt := hContinuous.intervalIntegrable (μ := volume) 0 1
  have hInt' : IntervalIntegrable ((wideArcs n)ᶜ.indicator (integrand n)) volume (0 : ℝ) 1 :=
    ⟨hInt.1.indicator hwide.compl, hInt.2.indicator hwide.compl⟩
  have hSplit := Conjectures.Goldbach.ArcCoefficientSum.indicator_integral_split hsqrt hInt'
  have hCompl : (sqrtArcs n)ᶜ ∩ (wideArcs n)ᶜ = (sqrtArcs n)ᶜ :=
    Set.inter_eq_left.mpr (Set.compl_subset_compl.mpr (hN n hn))
  rw [Set.indicator_indicator, Set.indicator_indicator, hCompl] at hSplit
  exact hSplit.symm

private theorem weightedPrimePairs_eq_integrals (target : ℕ) :
    (majorIntegral target).re + (minorIntegral target).re = weightedPrimePairs target := by
  have hArcs : MeasurableSet (narrowArcs target) :=
    Conjectures.Goldbach.ArcCoefficientSum.measurable_rational_arcs
      ((Nat.log 2 (target + 2)) ^ 2) target
  have hContinuous : Continuous (integrand target) := by
    unfold integrand Conjectures.Goldbach.ArcCoefficientSum.E
    fun_prop
  have hSplit := Conjectures.Goldbach.ArcCoefficientSum.indicator_integral_split hArcs
    (hContinuous.intervalIntegrable 0 1)
  have hCoefficient : (∫ t in (0 : ℝ)..1, integrand target t) =
      (weightedPrimePairs target : ℂ) :=
    Conjectures.Goldbach.ArcCoefficientSum.coefficient primeLogWeight target
  simpa only [Complex.add_re, Complex.ofReal_re, majorIntegral, minorIntegral]
    using congrArg Complex.re (hSplit.trans hCoefficient)

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
private theorem scaled_sinc_le_kernel (n : ℕ) (t : ℝ) :
    ((n : ℝ) + 1) * |Real.sinc (Real.pi * (((n : ℝ) + 1) * t))| ≤ ‖kernel n t‖ := by
  have hphasePow (k : ℕ) : phase ((k : ℝ) * t) = (phase t) ^ k := by
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hphaseNorm (x : ℝ) : ‖phase x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
    have harg : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := mul_comm _ _
    rw [phase, harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  by_cases ht : t = 0
  · subst t
    simp [kernel, phase]
    simpa using Complex.re_le_norm ((n : ℂ) + 1)
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hGeom : kernel n t * (phase t - 1) = phase (((n : ℝ) + 1) * t) - 1 := by
    have hlast := hphasePow (n + 1)
    push_cast at hlast
    rw [hlast]
    simpa only [kernel, hphasePow] using geom_sum_mul (phase t) (n + 1)
  have hNorm := congrArg norm hGeom
  rw [norm_mul, hphaseNorm, hphaseNorm] at hNorm
  have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := Real.pi * t))
    (norm_nonneg (kernel n t))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  have hsin : |Real.sin (Real.pi * (((n : ℝ) + 1) * t))| ≤
      ‖kernel n t‖ * (Real.pi * |t|) := by linarith
  have htpos : 0 < |t| := abs_pos.mpr ht
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero hN.ne' ht)), abs_div,
    abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hN]
  calc
    _ = |Real.sin (Real.pi * (((n : ℝ) + 1) * t))| / (Real.pi * |t|) := by field_simp
    _ ≤ _ := (div_le_iff₀ (mul_pos Real.pi_pos htpos)).mpr hsin

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
private theorem kernelMass_sinc_floor (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ((n : ℝ) + 1) * (1 - 2 / (9 * h)) ≤ kernelMass n (h / ((n : ℝ) + 1)) := by
  let c := (n : ℝ) + 1
  let f : ℝ → ℝ := fun u => Real.sinc (Real.pi * u) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hF : Continuous f := (Real.continuous_sinc.comp (by fun_prop)).pow 2
  have hK : Continuous (fun t => ‖kernel n t‖ ^ 2) := by unfold kernel phase; fun_prop
  let w := h / c
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hscale (t : ℝ) : (c * |Real.sinc (Real.pi * (c * t))|) ^ 2 = c ^ 2 * f (c * t) := by
    rw [mul_pow, sq_abs]
  have hwidth : c * w = h := by dsimp [w]; field_simp
  calc
    _ ≤ c * ∫ u in -h..h, f u := mul_le_mul_of_nonneg_left
      (Conjectures.Goldbach.FiniteMajorSincMass h hh).2.2 hc.le
    _ = ∫ t in -w..w, (c * |Real.sinc (Real.pi * (c * t))|) ^ 2 := by
      simp_rw [hscale]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc.ne',
        mul_neg, hwidth, smul_eq_mul]
      field_simp
    _ ≤ _ := by
      unfold kernelMass
      have hcont : Continuous (fun t : ℝ => (c * |Real.sinc (Real.pi * (c * t))|) ^ 2) := by
        simp_rw [hscale]
        exact continuous_const.mul (hF.comp (continuous_const.mul continuous_id))
      refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        (hK.intervalIntegrable _ _) ?_
      intro t _
      exact pow_le_pow_left₀ (mul_nonneg hc.le (abs_nonneg _)) (scaled_sinc_le_kernel n t) 2

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
private theorem strengthened_model_floor {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (7 / 27 : ℝ) * ((n : ℝ) + 1) ≤ (modeledContribution n).re := by
  let W (q : ℕ) := if q ≤ cutoff n then kernelMass n (width n q) else 0
  have hW_nonneg (q : ℕ) : 0 ≤ W q := by
    unfold W
    split_ifs
    · exact intervalIntegral.integral_nonneg (by linarith [width_nonneg n q]) fun _ _ => sq_nonneg _
    · exact le_rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hW_mono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    by_cases hj : j ≤ cutoff n
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply kernelMass_mono (width_nonneg _ _)
      have hiR : (0 : ℝ) < i := by exact_mod_cast hi
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hiR hnR)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hnR.le)
    · rw [show W j = 0 from ite_eq_right hj]
      exact hW_nonneg i
  have hFloor := arithmetic_floor (Q := cutoff n) heven W hW_nonneg hW_mono
    (fun q hq => by simp [W, not_le.mpr hq])
  have hModel : (modeledContribution n).re = ∑ q ∈ Finset.Icc 1 (cutoff n), (coefficient q n).re * W q := by
    rw [modeledContribution, Complex.re_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    simp [W, (Finset.mem_Icc.mp hq).2, Complex.mul_re]
  have hQ : (1 : ℝ) ≤ cutoff n := by exact_mod_cast cutoff_positive n
  have hWidth : 1 / ((n : ℝ) + 1) ≤ width n 1 := by
    rw [width, Nat.cast_one, one_mul]
    exact (div_le_div_of_nonneg_left zero_le_one hnR (by linarith)).trans
      (div_le_div_of_nonneg_right hQ hnR.le)
  have hMass := (kernelMass_sinc_floor n (by norm_num : (0 : ℝ) < 1)).trans
    (kernelMass_mono (by positivity) hWidth n)
  rw [show W 1 = kernelMass n (width n 1) from ite_eq_left (cutoff_positive n), ← hModel] at hFloor
  norm_num at hMass
  linarith

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
/-- A larger unconditional margin for the same narrow arcs. -/
theorem major_quarter : ∃ N : ℕ, ∀ n ≥ N, Even n → (n : ℝ) / 4 ≤ (majorIntegral n).re := by
  have hSmall := totalArcError_sublinear.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 108)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (cutoff_separated.and hSmall)
  refine ⟨N, ?_⟩
  intro n hn he
  change (n : ℝ) / 4 ≤ (majorContribution n).re
  obtain ⟨hSep, hError⟩ := hN n hn
  have hnPos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hError' := (div_lt_iff₀ hnR).mp hError
  have hDiff := Complex.re_le_norm (modeledContribution n - majorContribution n)
  rw [Complex.sub_re, norm_sub_rev] at hDiff
  linarith [strengthened_model_floor hnPos he, major_error hSep]

theorem sufficient_for_frozen_statement_of_sextic_deep_minor_floor
    {majorMargin : ℝ}
    (hMajor : ∃ bound : ℕ, ∀ target ≥ bound, Even target →
      majorMargin * (target : ℝ) ≤ (majorIntegral target).re)
    (hMedium : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ target ≥ bound, Even target →
      -(ε * (target : ℝ)) ≤ (minorIntegral target).re - (deepMinorIntegral target).re)
    (hDeep : ∃ δ : ℝ, 0 < δ ∧ ∃ bound : ℕ, ∀ index ≥ bound,
      -((majorMargin - δ) * (sexticTarget index : ℝ)) ≤
        (deepMinorIntegral (sexticTarget index)).re) :
    ∃ x1 : ℕ, ∀ x2 ≥ x1, (10 : ℕ) ^ (12 : ℕ) < x2 →
      have x5 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ)
      (2 : ℕ) * x5.sqrt * Nat.log (2 : ℕ) x5 <
        {x6 ∈ Finset.range (x5 + (1 : ℕ)) | IsPrimePow x6 ∧ IsPrimePow (x5 - x6)}.card := by
  obtain ⟨δ, hδ, deepBound, hDeep⟩ := hDeep
  obtain ⟨majorBound, hMajor⟩ := hMajor
  obtain ⟨mediumBound, hMedium⟩ := hMedium (δ / 2) (by positivity)
  obtain ⟨logBound, hLog⟩ := eventually_atTop.mp
    (threshold_lt_logarithmic_lower_bound (show 0 < δ / 2 by positivity))
  refine ⟨majorBound + mediumBound + deepBound + logBound + 2, fun index hIndex _ => ?_⟩
  let target := sexticTarget index
  change 2 * target.sqrt * Nat.log 2 target < (primePowerPairs target).card
  have hIndexLe : index ≤ target := le_sexticTarget (by omega)
  have hEven : Even target := by unfold target sexticTarget; exact ⟨index ^ 6, by omega⟩
  have hMajor := hMajor target (by omega) hEven
  have hMedium := hMedium target (by omega) hEven
  have hDeep : -((majorMargin - δ) * (target : ℝ)) ≤ (deepMinorIntegral target).re :=
    hDeep index (by omega)
  have hWeighted : (δ / 2) * (target : ℝ) ≤ weightedPrimePairs target := by
    linarith [weightedPrimePairs_eq_integrals target]
  have hTargetTwo : (1 : ℝ) < target := by exact_mod_cast (show 1 < target by omega)
  have hCount : (δ / 2) * (target : ℝ) / (Real.log target) ^ 2 ≤
      ((primePairs target).card : ℝ) :=
    (div_le_iff₀ (sq_pos_of_pos (Real.log_pos hTargetTwo))).2
      (hWeighted.trans (weightedPrimePairs_le target))
  have hCard : (primePairs target).card ≤ (primePowerPairs target).card :=
    Finset.card_le_card (primePairs_subset target)
  have hCardCast : ((primePairs target).card : ℝ) ≤ ((primePowerPairs target).card : ℝ) := by
    exact_mod_cast hCard
  have hThreshold := hLog target (by omega)
  exact_mod_cast hThreshold.trans_le (hCount.trans hCardCast)

/-- The library supplies the major arcs and, given GRH, the medium arcs.
The signed deep-arc bound is required only at the frozen sixth-power targets. -/
theorem sufficient_for_frozen_statement_under_grh
    (hGRH : ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hDeep : ∃ δ : ℝ, 0 < δ ∧ ∃ bound : ℕ, ∀ index ≥ bound,
      -((1 / 4 - δ) * (sexticTarget index : ℝ)) ≤
        (deepMinorIntegral (sexticTarget index)).re) :
    ∃ bound : ℕ, ∀ index ≥ bound, (10 : ℕ) ^ 12 < index →
      2 * (sexticTarget index).sqrt * Nat.log 2 (sexticTarget index) <
        (primePowerPairs (sexticTarget index)).card := by
  have hMajor : ∃ bound : ℕ, ∀ target ≥ bound, Even target →
      (1 / 4 : ℝ) * (target : ℝ) ≤ (majorIntegral target).re := by
    obtain ⟨bound, hbound⟩ := major_quarter
    exact ⟨bound, fun target hTarget hEven => by linarith [hbound target hTarget hEven]⟩
  have hMedium : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ target ≥ bound, Even target →
      -(ε * (target : ℝ)) ≤ (minorIntegral target).re - (deepMinorIntegral target).re :=
    Conjectures.Goldbach.FrontierGrhMediumResidualFloor hGRH
  exact sufficient_for_frozen_statement_of_sextic_deep_minor_floor hMajor hMedium hDeep

/-- The two outer-arc bounds can be joined without losing more than a chosen part of the margin. -/
theorem sufficient_for_frozen_statement_on_sqrt_complement
    (hGRH : ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ target ≥ bound, Even target →
      -(ε * (target : ℝ)) ≤ (sqrtShellIntegral target).re)
    (hSqrt : ∃ δ : ℝ, 0 < δ ∧ ∃ bound : ℕ, ∀ index ≥ bound,
      -((1 / 4 - δ) * (sexticTarget index : ℝ)) ≤ (sqrtDeepIntegral (sexticTarget index)).re) :
    ∃ bound : ℕ, ∀ index ≥ bound, (10 : ℕ) ^ 12 < index →
      2 * (sexticTarget index).sqrt * Nat.log 2 (sexticTarget index) <
        (primePowerPairs (sexticTarget index)).card := by
  apply sufficient_for_frozen_statement_under_grh hGRH
  obtain ⟨δ, hδ, boundSqrt, hSqrt⟩ := hSqrt
  obtain ⟨boundShell, hShell⟩ := hShell (δ / 2) (by positivity)
  obtain ⟨boundSplit, hSplit⟩ := deepMinor_eq_sqrt_shell_add
  refine ⟨δ / 2, by positivity, boundSqrt + boundShell + boundSplit + 1, ?_⟩
  intro index hIndex
  let target := sexticTarget index
  have hLe : index ≤ target := le_sexticTarget (by omega)
  have hEven : Even target := ⟨index ^ 6, by unfold target sexticTarget; ring⟩
  have hEq := congrArg Complex.re (hSplit target (by omega))
  rw [Complex.add_re] at hEq
  have hShell := hShell target (by omega) hEven
  have hSqrt : -((1 / 4 - δ) * (target : ℝ)) ≤ (sqrtDeepIntegral target).re := hSqrt index (by omega)
  change -((1 / 4 - δ / 2) * (target : ℝ)) ≤ (deepMinorIntegral target).re
  linarith

noncomputable def deepArcEnergy (target : ℕ) : ℝ :=
  intervalIntegral ((wideArcs target)ᶜ.indicator (fun t =>
    ‖∑ k ∈ Finset.range (target + 1), (primeLogWeight k : ℂ) *
      Conjectures.Goldbach.ArcCoefficientSum.E ((k : ℝ) * t)‖ ^ 2)) 0 1 volume

/-- Taking absolute values before integrating cannot yield a bound below a fixed
multiple of the target. The unsigned integrand has at least logarithmic excess. -/
theorem deepArcEnergy_eventually_gt_linear (C : ℝ) :
    ∀ᶠ target : ℕ in atTop, C * (target : ℝ) < deepArcEnergy target := by
  have hFloor : ∃ c : ℝ, 0 < c ∧ ∃ bound : ℕ, ∀ target ≥ bound,
      c * (target : ℝ) * Real.log target ≤ deepArcEnergy target :=
    Conjectures.Goldbach.DeepArcSecondMomentFloor
  obtain ⟨c, hc, bound, hFloor⟩ := hFloor
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (C / c)
  filter_upwards [hLog, eventually_ge_atTop bound, eventually_ge_atTop (1 : ℕ)]
    with target hLog hBound hPos
  have hPos' : 0 < (target : ℝ) := by exact_mod_cast (show 0 < target by omega)
  have hMul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).1 hLog) hPos'
  exact (show C * (target : ℝ) < c * (target : ℝ) * Real.log target by
    calc
      _ < (Real.log (target : ℝ) * c) * (target : ℝ) := hMul
      _ = _ := by ring).trans_le (hFloor target hBound)

/-- Exceeding the frozen threshold forces a representation by two primes. -/
theorem goldbach_of_frozen_count (target : ℕ)
    (hCount : 2 * target.sqrt * Nat.log 2 target < (primePowerPairs target).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = target := by
  by_contra hNone
  have hBound := Conjectures.Cuts.Task82241387be599407eb3b592e target
  refine (not_lt_of_ge ((Finset.card_le_card ?_).trans hBound)) hCount
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpRange, hpPower, hqPower⟩
  have hpLe : p ≤ target := Nat.le_of_lt_succ (Finset.mem_range.mp hpRange)
  apply Finset.mem_filter.mpr
  refine ⟨hpRange, hpPower, hqPower, ?_⟩
  exact fun ⟨hpPrime, hqPrime⟩ =>
    hNone ⟨p, target - p, hpPrime, hqPrime, Nat.add_sub_of_le hpLe⟩

private def sixthDifferenceFactor (gap base : ℕ) : ℕ :=
  6 * base ^ 5 + 15 * base ^ 4 * gap + 20 * base ^ 3 * gap ^ 2 +
    15 * base ^ 2 * gap ^ 3 + 6 * base * gap ^ 4 + gap ^ 5

private theorem sixthDifference_factor (gap base : ℕ) :
    (base + gap) ^ 6 - base ^ 6 = gap * sixthDifferenceFactor gap base := by
  have h : (base + gap) ^ 6 = base ^ 6 + gap * sixthDifferenceFactor gap base := by
    unfold sixthDifferenceFactor
    ring
  rw [h, Nat.add_sub_cancel_left]

private theorem sixthDifferenceFactor_strictMono {gap : ℕ} (hGap : 0 < gap) :
    StrictMono (sixthDifferenceFactor gap) := by
  intro a b hab
  have hab' : a ≤ b := hab.le
  have hStrict : 6 * a * gap ^ 4 < 6 * b * gap ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hab (by decide))
      (pow_pos hGap _)
  have h₁ : 6 * a ^ 5 ≤ 6 * b ^ 5 := by gcongr
  have h₂ : 15 * a ^ 4 * gap ≤ 15 * b ^ 4 * gap := by gcongr
  have h₃ : 20 * a ^ 3 * gap ^ 2 ≤ 20 * b ^ 3 * gap ^ 2 := by gcongr
  have h₄ : 15 * a ^ 2 * gap ^ 3 ≤ 15 * b ^ 2 * gap ^ 3 := by gcongr
  unfold sixthDifferenceFactor
  omega

/-- A positive sixth-power difference has at most one representation for each
positive divisor assigned to the gap between the bases. -/
theorem card_sixth_power_differences_le_divisors (indices : Finset ℕ)
    {delta : ℕ} (hDelta : 0 < delta) :
    ((indices ×ˢ indices).filter (fun ab => ab.1 ^ 6 - ab.2 ^ 6 = delta)).card ≤
      delta.divisors.card := by
  classical
  let pairs := (indices ×ˢ indices).filter (fun ab => ab.1 ^ 6 - ab.2 ^ 6 = delta)
  have hData (ab : ℕ × ℕ) (hMem : ab ∈ pairs) :
      ab.2 < ab.1 ∧ delta = (ab.1 - ab.2) * sixthDifferenceFactor (ab.1 - ab.2) ab.2 := by
    have hDiff := (Finset.mem_filter.mp hMem).2
    have hOrder : ab.2 < ab.1 := by
      by_contra! h
      have hPow := Nat.pow_le_pow_left h 6
      omega
    have hAdd := Nat.add_sub_of_le hOrder.le
    have hFactor := sixthDifference_factor (ab.1 - ab.2) ab.2
    rw [hAdd, hDiff] at hFactor
    exact ⟨hOrder, hFactor⟩
  refine Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => ab.1 - ab.2) ?_ ?_
  · intro ab hMem
    exact Nat.mem_divisors.mpr ⟨⟨_, (hData ab hMem).2⟩, hDelta.ne'⟩
  · intro ab hAb cd hCd hGapEq
    obtain ⟨hAbLt, hAbEq⟩ := hData ab hAb
    obtain ⟨hCdLt, hCdEq⟩ := hData cd hCd
    change ab.1 - ab.2 = cd.1 - cd.2 at hGapEq
    have hGap : 0 < ab.1 - ab.2 := by omega
    rw [← hGapEq] at hCdEq
    have hBase := (sixthDifferenceFactor_strictMono hGap).injective
      (Nat.eq_of_mul_eq_mul_left hGap (hAbEq.symm.trans hCdEq))
    exact Prod.ext (by omega) hBase

/-!
### Quantitative consequence of the sixth-power difference bound

Let `A` be any finite set of values `2 * n^6` in `[X, 2X]`, and let `r(d)`
count ordered pairs in `A × A` of signed difference `d`. The zero fiber has
size `|A|`. For nonzero even `d`, the Lean bound above and swapping the pair
if necessary give `r(d) ≤ τ(|d|/2)`, where `τ` counts divisors. Odd fibers
are empty. Since `sum r(d) = |A|^2`, the elementary divisor bound gives
`E₂(A) = sum r(d)^2 ≪_ε |A|^2 X^ε`.

If `A` consists of Goldbach exceptions, combine this with Droll,
Theorem 1.2 (or Theorem 9.2), to obtain `|A| ≪_ε X^(29/450 + ε)`.
Summing over dyadic `X` up to `2 * N^6` gives `O_ε(N^(29/75 + ε))`
indices up to `N` without a prime-pair representation. This deduction
uses the preprint's analytic result and is recorded here as mathematics.
The difference-fiber bound is checked in Lean above.

The stronger task counts failures of the frozen threshold. For this version,
the guarded comparison of Droll §8.4 still gives a linear negative gap:
the terms off the prime-prime atom are nonpositive, and the contribution
on that atom is at most `O(r₀(n) (log X)^2)`. Its coefficients and scores
are fixed, with both trapezoids bounded by 1. On frozen failures this is
`O(√X (log X)^3) = o(X)`, as in `frozen_failure_log_budget`. The model
lower bound in (8.12) is unchanged.
Consequently the mixed Fourier estimates of Proposition 5.1(1), used in
Theorem 9.2, yield the same energy lower bound on a lower quarter with
half the original fixed gap. Summing the quarter estimates gives the
same power for frozen failures. This analytic extension has not been
formalized. In both arguments the energy inequality allows a singleton
exception at arbitrarily large scales.

Preprint. https://hexagonmath.org/pdf/2611.01394v1
-/

end SexticPrimePairReduction

#print axioms SexticPrimePairReduction.sufficient_for_frozen_statement
#print axioms SexticPrimePairReduction.frozen_failure_log_budget
#print axioms SexticPrimePairReduction.frozen_failures_bounded_by_few_prime_pairs
#print axioms SexticPrimePairReduction.major_quarter
#print axioms SexticPrimePairReduction.sufficient_for_frozen_statement_on_sqrt_complement
#print axioms SexticPrimePairReduction.sufficient_for_frozen_statement_of_sextic_deep_minor_floor
#print axioms SexticPrimePairReduction.sufficient_for_frozen_statement_under_grh
#print axioms SexticPrimePairReduction.deepArcEnergy_eventually_gt_linear
#print axioms SexticPrimePairReduction.goldbach_of_frozen_count
#print axioms SexticPrimePairReduction.card_sixth_power_differences_le_divisors
