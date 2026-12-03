import SexticPrimePairReduction

open Filter Finset MeasureTheory
open SexticPrimePairReduction (primeLogWeight weightedPrimePairs sexticTarget missesFrozenBound)
open Conjectures.Goldbach.ArcCoefficientSum (E phase_add fourier_mode indicator_integral_split)

namespace SexticSmoothedExceptions

noncomputable def weightedCount (weight : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ range (m + 1), (weight p * primeLogWeight p) *
    (weight (m - p) * primeLogWeight (m - p))

theorem weightedCount_le (weight : ℕ → ℝ) (hWeight : ∀ k, 0 ≤ weight k ∧ weight k ≤ 1)
    (m : ℕ) : weightedCount weight m ≤ weightedPrimePairs m := by
  have hLog (p : ℕ) : 0 ≤ primeLogWeight p := by
    unfold primeLogWeight
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have hUpper (p : ℕ) : weight p * primeLogWeight p ≤ primeLogWeight p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hWeight p).2 (hLog p)
  exact sum_le_sum fun p _ =>
    mul_le_mul (hUpper p) (hUpper (m - p))
      (mul_nonneg (hWeight (m - p)).1 (hLog _)) (hLog _)

/-- Uniform in the choice of smoothing profile, including a profile
that varies with the window. -/
theorem eventually_weightedCount_lt_of_miss (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, missesFrozenBound m → ∀ weight : ℕ → ℝ,
      (∀ k, 0 ≤ weight k ∧ weight k ≤ 1) → weightedCount weight m < c * (m : ℝ) := by
  filter_upwards [SexticPrimePairReduction.frozen_failure_log_budget hc] with m h mBad weight hw
  exact ((weightedCount_le weight hw m).trans (SexticPrimePairReduction.weightedPrimePairs_le m)).trans_lt
    (h mBad)

noncomputable def spectrum (X : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (X + 1), (w k : ℂ) * E ((k : ℝ) * t)

noncomputable def coefficientIntegrand (X m : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  spectrum X w t ^ 2 * E (-(m : ℝ) * t)

theorem coefficientIntegrand_continuous (X m : ℕ) (w : ℕ → ℝ) :
    Continuous (coefficientIntegrand X m w) := by
  unfold coefficientIntegrand spectrum E
  fun_prop

/-- One common Fourier sum with cutoff X extracts all convolution
coefficients at m ≤ X, using the same weights for every m. -/
theorem coefficient_le_cutoff (X m : ℕ) (hm : m ≤ X) (w : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, coefficientIntegrand X m w t) =
      ((∑ p ∈ range (m + 1), w p * w (m - p) : ℝ) : ℂ) := by
  let I := range (X + 1)
  let term (k j : ℕ) (t : ℝ) : ℂ :=
    ((w k : ℂ) * (w j : ℂ)) * E (((((k : ℤ) + j - m) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by unfold term E; fun_prop
  have hpoint (t : ℝ) : coefficientIntegrand X m w t = ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    unfold coefficientIntegrand spectrum
    simp only [sq, sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - m) * t = ((k : ℝ) * t + j * t) + -(m : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  have hrow (k : ℕ) :
      (∫ t in (0 : ℝ)..1, ∑ j ∈ I, term k j t) =
        if k ≤ m then (w k : ℂ) * (w (m - k) : ℂ) else 0 := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont k j).intervalIntegrable _ _]
    simp only [term, intervalIntegral.integral_const_mul, fourier_mode]
    by_cases hk : k ≤ m
    · have hsub : m - k ∈ I := mem_range.mpr (by omega)
      rw [ite_eq_left hk, sum_eq_single_of_mem (m - k) hsub]
      · simp [show (k : ℤ) + ((m - k : ℕ) : ℤ) - m = 0 by omega]
      · intro j _ hne
        simp [show (k : ℤ) + j - m ≠ 0 by omega]
    · rw [ite_eq_right hk]
      refine sum_eq_zero fun j _ => ?_
      simp [show (k : ℤ) + j - m ≠ 0 by omega]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_finsetSum I fun j _ => hcont k j).intervalIntegrable _ _]
  simp_rw [hrow, ← sum_filter]
  have hFilter : I.filter (fun k => k ≤ m) = range (m + 1) := by
    ext k
    simp only [I, mem_filter, mem_range]
    omega
  rw [hFilter]
  push_cast
  rfl

noncomputable def signedArc (X m : ℕ) (w : ℕ → ℝ) (arc : Set ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, arc.indicator (coefficientIntegrand X m w) t

noncomputable def primeWeight (weight : ℕ → ℝ) (p : ℕ) : ℝ :=
  weight p * primeLogWeight p

/-- At every sufficiently large target that misses the frozen bound, a
smoothed major-arc floor of c X forces a minor coefficient at most −c X/2. -/
theorem eventually_negative_minor (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ (X : ℕ), m ≤ X → missesFrozenBound m →
      ∀ (weight : ℕ → ℝ) (arcs : Set ℝ), MeasurableSet arcs →
      (∀ k, 0 ≤ weight k ∧ weight k ≤ 1) →
      c * (X : ℝ) ≤ (signedArc X m (primeWeight weight) arcs).re →
      (signedArc X m (primeWeight weight) arcsᶜ).re ≤ -(c / 2) * (X : ℝ) := by
  filter_upwards [eventually_weightedCount_lt_of_miss (c / 2) (half_pos hc)] with m h mCut hm bad weight arcs hArc hw hMajor
  have hSmall := h bad weight hw
  have hSplit := indicator_integral_split hArc
    ((coefficientIntegrand_continuous mCut m (primeWeight weight)).intervalIntegrable (0 : ℝ) 1)
  rw [coefficient_le_cutoff mCut m hm (primeWeight weight)] at hSplit
  have hReal := congrArg Complex.re hSplit
  change (signedArc mCut m (primeWeight weight) arcs +
    signedArc mCut m (primeWeight weight) arcsᶜ).re = ((weightedCount weight m : ℝ) : ℂ).re at hReal
  rw [Complex.add_re, Complex.ofReal_re] at hReal
  have hScale : (c / 2) * (m : ℝ) ≤ (c / 2) * (mCut : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (half_pos hc).le
  linarith only [hSmall, hReal, hMajor, hScale]

noncomputable def indexSpectrum (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ A, E (-(sexticTarget n : ℝ) * t)

noncomputable def mixedIntegral (X : ℕ) (weight : ℕ → ℝ) (arcs : Set ℝ) (A : Finset ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    arcsᶜ.indicator (fun u => ‖spectrum X (primeWeight weight) u‖ ^ 2 * ‖indexSpectrum A u‖) t

/-- Equation (4.3) of Althöfer, Chen, Perelli and Pintz applies to failures
of the frozen counting threshold as well as targets with no prime pair. -/
theorem frozen_failures_mixedIntegral_lower (c : ℝ) (hc : 0 < c) :
    ∃ bound : ℕ, ∀ (X : ℕ) (A : Finset ℕ) (weight : ℕ → ℝ) (arcs : Set ℝ),
      MeasurableSet arcs → (∀ k, 0 ≤ weight k ∧ weight k ≤ 1) →
      (∀ n ∈ A, bound ≤ sexticTarget n ∧ sexticTarget n ≤ X ∧ missesFrozenBound (sexticTarget n)) →
      (∀ n ∈ A, c * (X : ℝ) ≤ (signedArc X (sexticTarget n) (primeWeight weight) arcs).re) →
      (c / 2) * (X : ℝ) * (A.card : ℝ) ≤ mixedIntegral X weight arcs A := by
  obtain ⟨bound, hBound⟩ := eventually_atTop.mp (eventually_negative_minor c hc)
  refine ⟨bound, ?_⟩
  intro X A weight arcs hArc hw hBad hMajor
  let S := spectrum X (primeWeight weight)
  let F (n : ℕ) := coefficientIntegrand X (sexticTarget n) (primeWeight weight)
  let G (t : ℝ) := arcsᶜ.indicator (fun u => S u ^ 2 * indexSpectrum A u) t
  have hsum : (∫ t in (0 : ℝ)..1, G t) =
      ∑ n ∈ A, signedArc X (sexticTarget n) (primeWeight weight) arcsᶜ := by
    have he (t : ℝ) : G t = ∑ n ∈ A, arcsᶜ.indicator (F n) t := by
      by_cases ht : t ∈ arcsᶜ
      · simp only [G, Set.indicator_of_mem ht, indexSpectrum, mul_sum]
        rfl
      · simp [G, ht]
    simp_rw [he]
    refine intervalIntegral.integral_finsetSum fun n _ => ?_
    have hI : IntervalIntegrable (coefficientIntegrand X (sexticTarget n) (primeWeight weight))
        volume 0 1 := (coefficientIntegrand_continuous X (sexticTarget n) (primeWeight weight)).intervalIntegrable _ _
    exact ⟨hI.1.indicator hArc.compl, hI.2.indicator hArc.compl⟩
  have hNeg : (∫ t in (0 : ℝ)..1, G t).re ≤ -((c / 2) * (X : ℝ) * (A.card : ℝ)) := by
    rw [hsum, Complex.re_sum]
    calc
      _ ≤ ∑ _n ∈ A, -(c / 2) * (X : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hLarge, hCut, hMiss⟩ := hBad n hn
        exact hBound _ hLarge X hCut hMiss weight arcs hArc hw (hMajor n hn)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hgnorm (t : ℝ) : ‖G t‖ =
      arcsᶜ.indicator (fun u => ‖S u‖ ^ 2 * ‖indexSpectrum A u‖) t := by
    by_cases ht : t ∈ arcsᶜ
    · simp [G, ht, norm_pow]
    · simp [G, ht]
  calc
    _ ≤ -(∫ t in (0 : ℝ)..1, G t).re := by linarith only [hNeg]
    _ ≤ ‖∫ t in (0 : ℝ)..1, G t‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ∫ t in (0 : ℝ)..1, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = _ := by simp_rw [hgnorm]; rfl

/-- The exponent in the mixed-integral estimate doubles after dividing out
the square root of the exceptional-set size. -/
theorem exception_count_from_mixed_budget {X M : ℕ} {A : Finset ℕ} (hX : 0 < X)
    {c C ε I : ℝ} (hc : 0 < c)
    (hLower : (c / 2) * (X : ℝ) * (A.card : ℝ) ≤ I)
    (hUpper : I ≤ C * (X : ℝ) * (M : ℝ) ^ (3 / 7 + ε / 2) * Real.sqrt (A.card : ℝ)) :
    (A.card : ℝ) ≤ (2 * C / c) ^ 2 * (M : ℝ) ^ (6 / 7 + ε) := by
  have hM : (0 : ℝ) ≤ M := by positivity
  have hRoot : 0 ≤ Real.sqrt (A.card : ℝ) := Real.sqrt_nonneg _
  have hSq : Real.sqrt (A.card : ℝ) ^ 2 = (A.card : ℝ) := Real.sq_sqrt (by positivity)
  by_cases hEmpty : A.card = 0
  · rw [hEmpty, Nat.cast_zero]
    positivity
  · have hx : (0 : ℝ) < X := by exact_mod_cast hX
    have hPos : 0 < Real.sqrt (A.card : ℝ) := by
      exact Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hEmpty)
    have hProd : (c / 2) * (X : ℝ) * Real.sqrt (A.card : ℝ) ^ 2 ≤
        C * (X : ℝ) * (M : ℝ) ^ (3 / 7 + ε / 2) * Real.sqrt (A.card : ℝ) := by
      simpa only [hSq] using hLower.trans hUpper
    have hRootLe : Real.sqrt (A.card : ℝ) ≤ (2 * C / c) * (M : ℝ) ^ (3 / 7 + ε / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      apply le_of_mul_le_mul_right _ (show 0 < (X : ℝ) * Real.sqrt (A.card : ℝ) by positivity)
      nlinarith only [hProd]
    calc
      _ = Real.sqrt (A.card : ℝ) ^ 2 := hSq.symm
      _ ≤ ((2 * C / c) * (M : ℝ) ^ (3 / 7 + ε / 2)) ^ 2 := pow_le_pow_left₀ hRoot hRootLe 2
      _ = _ := by
        have hPow : ((M : ℝ) ^ (3 / 7 + ε / 2)) ^ (2 : ℕ) =
            (M : ℝ) ^ (6 / 7 + ε) := by
          rw [← Real.rpow_natCast (x := (M : ℝ) ^ (3 / 7 + ε / 2)) 2, ← Real.rpow_mul hM]
          congr 1
          norm_num
          ring
        rw [mul_pow, hPow]

/-- The paper's mixed moment bound transfers to a window of failures of
the numerical threshold, using the same main term and the same exponent. -/
theorem frozen_failures_window_bound (c : ℝ) (hc : 0 < c) :
    ∃ bound : ℕ, ∀ (X M : ℕ) (A : Finset ℕ) (weight : ℕ → ℝ) (arcs : Set ℝ),
      0 < X → MeasurableSet arcs → (∀ k, 0 ≤ weight k ∧ weight k ≤ 1) →
      (∀ n ∈ A, bound ≤ sexticTarget n ∧ sexticTarget n ≤ X ∧ missesFrozenBound (sexticTarget n)) →
      (∀ n ∈ A, c * (X : ℝ) ≤ (signedArc X (sexticTarget n) (primeWeight weight) arcs).re) →
      ∀ C ε : ℝ, mixedIntegral X weight arcs A ≤
        C * (X : ℝ) * (M : ℝ) ^ (3 / 7 + ε / 2) * Real.sqrt (A.card : ℝ) →
      (A.card : ℝ) ≤ (2 * C / c) ^ 2 * (M : ℝ) ^ (6 / 7 + ε) := by
  obtain ⟨bound, hBound⟩ := frozen_failures_mixedIntegral_lower c hc
  refine ⟨bound, fun X M A weight arcs hX hArc hw hBad hMajor C ε hUpper => ?_⟩
  exact exception_count_from_mixed_budget hX hc (hBound X A weight arcs hArc hw hBad hMajor) hUpper

/-- Taking the absolute value of the single-index exponential erases
the target frequency from the mixed-integral upper bound. -/
theorem mixedIntegral_singleton (X n : ℕ) (weight : ℕ → ℝ) (arcs : Set ℝ) :
    mixedIntegral X weight arcs {n} =
      ∫ t in (0 : ℝ)..1, arcsᶜ.indicator (fun u => ‖spectrum X (primeWeight weight) u‖ ^ 2) t := by
  have hnorm (t : ℝ) : ‖indexSpectrum {n} t‖ = 1 := by
    rw [indexSpectrum, sum_singleton]
    exact Complex.norm_exp_ofReal_mul_I _
  unfold mixedIntegral
  simp_rw [hnorm, mul_one]

end SexticSmoothedExceptions

#print axioms SexticSmoothedExceptions.coefficient_le_cutoff
#print axioms SexticSmoothedExceptions.eventually_negative_minor
#print axioms SexticSmoothedExceptions.frozen_failures_mixedIntegral_lower
#print axioms SexticSmoothedExceptions.exception_count_from_mixed_budget
#print axioms SexticSmoothedExceptions.frozen_failures_window_bound
#print axioms SexticSmoothedExceptions.mixedIntegral_singleton
