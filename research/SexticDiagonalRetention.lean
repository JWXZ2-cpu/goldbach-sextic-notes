import SexticShiftMean

open Filter MeasureTheory
open scoped ENNReal
open SexticFareySpectrum
open SexticFareyClipping (signedResidual cutoff fareyModelRow)
open SexticFareyTransfer (order HasCellEstimate)
open SexticPrimePairReduction (primeLogWeight weightedPrimePairs sexticTarget sqrtDeepIntegral)

namespace SexticDiagonalRetention

/-- The matching frequency retains the full weighted convolution times the
measure of the high-denominator cells. -/
theorem primePairSpectrum_eq_offTarget_add_diagonal (T P D : ℕ) :
    primePairSpectrum T P D = offTargetSpectrum T P D +
      (weightedPrimePairs T : ℂ) * highKernel P D 0 := by
  classical
  unfold primePairSpectrum offTargetSpectrum weightedPrimePairs
  let U := Finset.range (T + 1)
  let W (u v : ℕ) :=
    (GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ) *
      highKernel P D ((u : ℤ) + (v : ℤ) - (T : ℤ))
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  change (∑ v ∈ U, W u v) =
    (∑ v ∈ U.filter (fun v => u + v ≠ T), W u v) +
      (primeLogWeight u : ℂ) * (primeLogWeight (T - u) : ℂ) * highKernel P D 0
  rw [← Finset.sum_filter_add_sum_filter_not U (fun v => u + v ≠ T) (W u)]
  have hUT : u ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  have hfilter : U.filter (fun v => ¬ u + v ≠ T) = {T - u} := by
    ext v
    simp only [U, Finset.mem_filter, Finset.mem_range, not_not, Finset.mem_singleton]
    omega
  rw [hfilter, Finset.sum_singleton]
  have hz : (u : ℤ) + ((T - u : ℕ) : ℤ) - (T : ℤ) = 0 := by omega
  simp only [W, hz]
  rfl

theorem signedResidual_re_eq_offTarget_add_diagonal_sub_model (T P D : ℕ) (hD : 0 < D) :
    (signedResidual T P D).re = (offTargetSpectrum T P D).re +
      weightedPrimePairs T * (highKernel P D 0).re -
        (∑ q ∈ Finset.Ioc D P, fareyModelRow T P q).re := by
  rw [signedResidual_eq_sub T P D hD, primePairSpectrum_eq_offTarget_add_diagonal,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem primePairSpectrum_eq_highIntegral (T P D : ℕ) (hD : 0 < D) :
    primePairSpectrum T P D =
      ∑ i ∈ (SexticFareyClipping.centers P).filter (fun i => D < i.1),
        ∫ x in SexticFareyClipping.fareyCell P i, GoldbachFourthMoment.primeSum T x ^ 2 *
          Conjectures.Goldbach.ArcCoefficientSum.E (-(T : ℝ) * x) := by
  rw [SexticFareyClipping.high_farey_prime_decomposition,
    SexticFareyClipping.highFareyModel_eq_sum_rows T D P hD, signedResidual_eq_sub T P D hD]
  abel

open Set SexticFareyClipping
open Conjectures.Goldbach.ArcCoefficientSum (E)

noncomputable def lowIntegral (T P D : ℕ) : ℂ :=
  ∑ i ∈ centers D, ∫ x in fareyCell P i,
    GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)

/-- The off-target spectrum on the high cells is exactly the diagonal
contribution on the low cells minus the low cells' full prime integral. -/
theorem offTarget_re_add_lowIntegral_re (T P D : ℕ) (hD : 0 < D) (hDP : D ≤ P) :
    (offTargetSpectrum T P D).re + (lowIntegral T P D).re =
      weightedPrimePairs T * (1 - (highKernel P D 0).re) := by
  classical
  let F := fun x : ℝ => GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)
  have hF : Continuous F := by
    unfold F GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase E
    fun_prop
  have hInt : (∫ x in Ioc (0 : ℝ) 1, F x) = (weightedPrimePairs T : ℂ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Conjectures.Goldbach.ArcCoefficientSum.coefficient primeLogWeight T
  have hAll : (∫ x in Ioc (0 : ℝ) 1, F x) =
      ∑ i ∈ centers P, ∫ x in fareyCell P i, F x := by
    rw [← fareyCell_cover (hD.trans_le hDP)]
    exact integral_biUnion_finset _ (fun i _ => measurable_fareyCell _ _)
      (fareyCell_disjoint P) (fun _ _ => hF.integrableOn_Icc.mono_set
        (fun _ hx => Ioc_subset_Icc_self hx.1))
  have hlo : (centers P).filter (fun i => ¬ D < i.1) = centers D := by
    ext i
    simp only [Finset.mem_filter, centers_eq_grh, GoldbachGRHArcs.mem_centers, not_lt]
    exact ⟨fun ⟨⟨h₁, _, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₄, h₂, h₃⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, h₂.trans hDP, h₃, h₄⟩, h₂⟩⟩
  have hSplit := Finset.sum_filter_add_sum_filter_not (centers P) (fun i => D < i.1)
    (fun i => ∫ x in fareyCell P i, F x)
  rw [hlo, ← hAll, hInt] at hSplit
  change (∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i, F x) +
    lowIntegral T P D = (weightedPrimePairs T : ℂ) at hSplit
  rw [← primePairSpectrum_eq_highIntegral T P D hD,
    primePairSpectrum_eq_offTarget_add_diagonal] at hSplit
  have hRe := congrArg Complex.re hSplit
  rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hRe
  linarith only [hRe]

/-- The retained diagonal has all but the volume of the low cells. -/
theorem one_sub_highKernel_zero_re (P D : ℕ) (hD : 0 < D) (hDP : D ≤ P) :
    1 - (highKernel P D 0).re = ∑ i ∈ centers D, volume.real (fareyCell P i) := by
  classical
  let mass (i : ℕ × ℕ) := volume.real (fareyCell P i)
  let high := (centers P).filter (fun i => D < i.1)
  have hrow : (highKernel P D 0).re =
      ∑ q ∈ Finset.Ioc D P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), mass (q, a) := by
    unfold highKernel row
    simp [Complex.re_sum, E, Algebra.smul_def, mass]
  have hmaps (i : ℕ × ℕ) (hi : i ∈ high) : i.1 ∈ Finset.Ioc D P := by
    obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Ioc.mpr ⟨hd, (GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hc)).2.1⟩
  have hhigh : (∑ i ∈ high, mass i) = (highKernel P D 0).re := by
    rw [hrow, ← Finset.sum_fiberwise_of_maps_to hmaps mass]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqD, hqP⟩ := Finset.mem_Ioc.mp hq
    refine Finset.sum_nbij' Prod.snd (fun a => (q, a)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hS, hqEq⟩ := Finset.mem_filter.mp hi
      obtain ⟨hc, _⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, _, ha, hcop⟩ := GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hc)
      have halt : i.2 < i.1 := by
        by_contra! hn
        have he := le_antisymm ha hn
        rw [he, Nat.coprime_self] at hcop
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hqEq ▸ halt), hqEq ▸ hcop⟩
    · intro a ha
      obtain ⟨haq, hac⟩ := Finset.mem_filter.mp ha
      have hc : (q, a) ∈ centers P := by
        rw [centers_eq_grh, GoldbachGRHArcs.mem_centers]
        exact ⟨by omega, hqP, (Finset.mem_range.mp haq).le, hac⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hqD⟩, rfl⟩
    · intro i hi
      exact Prod.ext (Finset.mem_filter.mp hi).2.symm rfl
    · intro a _
      rfl
    · intro i hi
      have he : (q, i.2) = i := Prod.ext (Finset.mem_filter.mp hi).2.symm rfl
      exact (congrArg mass he).symm
  have hall : (∑ i ∈ centers P, mass i) = 1 := by
    have hf (i : ℕ × ℕ) : volume (fareyCell P i) ≠ ∞ :=
      ne_top_of_le_ne_top (show volume (Ioc (0 : ℝ) 1) ≠ ∞ from by simp)
        (measure_mono fun _ h => h.1)
    rw [← measureReal_biUnion_finset (fareyCell_disjoint P)
      (fun i _ => measurable_fareyCell _ _) (fun i _ => hf i),
      fareyCell_cover (hD.trans_le hDP), Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hlo : (centers P).filter (fun i => ¬ D < i.1) = centers D := by
    ext i
    simp only [Finset.mem_filter, centers_eq_grh, GoldbachGRHArcs.mem_centers, not_lt]
    exact ⟨fun ⟨⟨h₁, _, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₄, h₂, h₃⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, h₂.trans hDP, h₃, h₄⟩, h₂⟩⟩
  have hs := Finset.sum_filter_add_sum_filter_not (centers P) (fun i => D < i.1) mass
  change (∑ i ∈ high, mass i) + _ = _ at hs
  rw [hhigh, hlo, hall] at hs
  linarith only [hs]

/-- The low cells' total length is at most four times the cutoff divided
by the Farey order plus one. -/
theorem one_sub_highKernel_zero_re_le (P D : ℕ) (hD : 0 < D) (hDP : D ≤ P) :
    1 - (highKernel P D 0).re ≤ 4 * (D : ℝ) / ((P : ℝ) + 1) := by
  let B : ℝ := (P : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hcell (i : ℕ × ℕ) (hi : i ∈ centers D) :
      volume.real (fareyCell P i) ≤ 2 / ((i.1 : ℝ) * B) := by
    have hiP := GoldbachGRHArcs.centers_mono hDP (centers_eq_grh D ▸ hi)
    have hq : (0 : ℝ) < i.1 := by exact_mod_cast
      (GoldbachGRHArcs.mem_centers.mp hiP).1
    let r := 1 / ((i.1 : ℝ) * B)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hsub : fareyCell P i ⊆ Icc (center i - r) (center i + r) := by
      intro x hx
      have h := abs_le.mp (fareyCell_outer (centers_eq_grh P ▸ hiP) hx)
      change -r ≤ x - center i ∧ x - center i ≤ r at h
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    calc
      _ ≤ volume.real (Icc (center i - r) (center i + r)) :=
        measureReal_mono hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      _ = _ := by rw [Real.volume_real_Icc_of_le (by linarith only [hr])]; dsimp [r]; ring
  rw [one_sub_highKernel_zero_re P D hD hDP]
  calc
    _ ≤ ∑ i ∈ centers D, 2 / ((i.1 : ℝ) * B) := Finset.sum_le_sum hcell
    _ = ∑ q ∈ Finset.Icc 1 D, ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          2 / ((q : ℝ) * B) := by
      rw [centers_eq_grh]
      exact GoldbachGRHArcs.sum_centers_eq D (fun i => 2 / ((i.1 : ℝ) * B))
    _ ≤ ∑ _q ∈ Finset.Icc 1 D, 4 / B := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hn := Finset.card_filter_le (Finset.range (q + 1)) (fun a => a.Coprime q)
      rw [Finset.card_range] at hn
      have hc : (((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card : ℝ) ≤
          2 * (q : ℝ) := by
        exact_mod_cast (show ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card ≤
          2 * q by omega)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2 * (q : ℝ)) * (2 / ((q : ℝ) * B)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by field_simp; norm_num
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; dsimp [B]; ring

private theorem weightedPrimePairs_nonneg (T : ℕ) : 0 ≤ weightedPrimePairs T := by
  have hw (p : ℕ) : 0 ≤ primeLogWeight p := by
    unfold primeLogWeight
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (hw (T - p))

/-- Even the trivial bound on the weighted pair count makes the diagonal
contribution on the low cells sublinear. -/
theorem eventually_low_diagonal_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      weightedPrimePairs T * (1 - (highKernel (order T) (cutoff T) 0).re) ≤ ε * (T : ℝ) := by
  let log₂ (T : ℕ) := Nat.log 2 (T + 2)
  have hLog : Tendsto log₂ atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2 ^ k)] with T hT
    exact Nat.le_log_of_pow_le (by decide) (hT.trans (Nat.le_add_right _ _))
  have hLC := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hLog
  filter_upwards [SexticFareyTransfer.clipping_geometry, eventually_ge_atTop (1 : ℕ),
    hLC.eventually_ge_atTop (max 1 (8192 / ε))] with T hGeo hT hBig
  let L : ℝ := log₂ T
  let D := cutoff T
  let H := SexticFareyTransfer.radius T
  let P := order T
  change max (1 : ℝ) (8192 / ε) ≤ L at hBig
  have hL : 1 ≤ L := (le_max_left _ _).trans hBig
  have hL₀ : 0 < L := by linarith only [hL]
  have hN : 0 < GoldbachGRHBudget.narrow T := by
    unfold GoldbachGRHBudget.narrow
    exact pow_pos (Nat.log_pos (by decide) (by omega)) _
  have hH : 0 < H := by
    change 0 < 256 * D * GoldbachGRHBudget.narrow T
    exact Nat.mul_pos (Nat.mul_pos (by decide) hGeo.1) hN
  have hDP : D ≤ P := (order_scales hGeo.1 hN hGeo.2).2.1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTr₀ : (0 : ℝ) < T := by linarith only [hTr]
  have hP : 0 < (P : ℝ) + 1 := by positivity
  have hCover : (T : ℝ) ≤ ((P : ℝ) + 1) * (H : ℝ) := by
    have h := Nat.lt_mul_div_succ T hH
    have hh : T ≤ (P + 1) * H := by
      change T < H * P at h
      rw [Nat.mul_comm H P] at h
      exact h.le.trans (Nat.mul_le_mul_right H (Nat.le_succ P))
    exact_mod_cast hh
  have hDFloor : (D : ℝ) ≤ Real.sqrt T / L ^ 4 := Nat.floor_le (by positivity)
  have hDsq : (D : ℝ) ^ 2 * L ^ 8 ≤ T := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ) * L ^ 4)
      ((le_div_iff₀ (by positivity : 0 < L ^ 4)).1 hDFloor) 2
    rw [Real.sq_sqrt hTr₀.le] at h
    convert h using 1; ring
  have hHcast : (H : ℝ) = 256 * (D : ℝ) * L ^ 2 := by
    dsimp [H, L, log₂, SexticFareyTransfer.radius, GoldbachGRHBudget.narrow]
    push_cast
    rfl
  have hRatio : 4 * (D : ℝ) / ((P : ℝ) + 1) ≤ 1024 / L ^ 6 := by
    calc
      _ ≤ 4 * (D : ℝ) * (H : ℝ) / (T : ℝ) := by
        rw [div_le_div_iff₀ hP hTr₀]
        have h := mul_le_mul_of_nonneg_left hCover (by positivity : 0 ≤ 4 * (D : ℝ))
        nlinarith only [h]
      _ ≤ _ := by
        rw [hHcast, div_le_div_iff₀ hTr₀ (by positivity : 0 < L ^ 6)]
        linear_combination 1024 * hDsq
  have hlog : Real.log (T : ℝ) ≤ 2 * L := by
    have h : (T : ℝ) ≤ (2 : ℝ) ^ (log₂ T + 1) := by
      exact_mod_cast (Nat.le_add_right T 2).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T + 2)).le
    have hl := Real.log_le_log hTr₀ h
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
    have h2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L + 1)
    linarith only [hl, hm, hL]
  have hWeight : weightedPrimePairs T ≤ 8 * (T : ℝ) * L ^ 2 := by
    let S := SexticPrimePairReduction.primePairs T
    have hCard : (S.card : ℝ) ≤ (T : ℝ) + 1 := by
      have hS : S ⊆ Finset.range (T + 1) := Finset.filter_subset _ _
      exact_mod_cast (Finset.card_le_card hS).trans_eq (Finset.card_range _)
    refine (SexticPrimePairReduction.weightedPrimePairs_le T).trans ?_
    have hLogSq := pow_le_pow_left₀ (Real.log_natCast_nonneg T) hlog 2
    have h := mul_le_mul (hCard.trans (by linarith only [hTr] : (T : ℝ) + 1 ≤ 2 * (T : ℝ)))
      hLogSq (sq_nonneg _) (by positivity : 0 ≤ 2 * (T : ℝ))
    nlinarith only [h]
  have hBudget : 8192 / L ^ 4 ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < L ^ 4)]
    have hl4 : L ≤ L ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (4 : ℕ))
    have hLarge : 8192 / ε ≤ L := (le_max_right _ _).trans hBig
    simpa only [mul_comm ε] using (div_le_iff₀ hε).1 (hLarge.trans hl4)
  calc
    _ ≤ weightedPrimePairs T * (1024 / L ^ 6) := mul_le_mul_of_nonneg_left
      ((one_sub_highKernel_zero_re_le P D hGeo.1 hDP).trans hRatio) (weightedPrimePairs_nonneg T)
    _ ≤ (8 * (T : ℝ) * L ^ 2) * (1024 / L ^ 6) :=
      mul_le_mul_of_nonneg_right hWeight (by positivity)
    _ = (8192 / L ^ 4) * (T : ℝ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBudget hTr₀.le

open SexticPrimePairReduction (majorIntegral minorIntegral deepMinorIntegral sqrtShellIntegral)
open SexticFareyTransfer (sexticTarget_tendsto)

/-- With the arc inputs used by the reduction, the off-target spectrum
alone cannot supply a positive margin over minus one quarter of the target. -/
theorem eventually_offTarget_upper
    (hGRH : Goldbach.GRH)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      ((offTargetSpectrum T (order T) (cutoff T)).re ≤ -(1 / 4 - ε) * (T : ℝ)) := by
  let η := ε / 5
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B₁, hMajor⟩ := SexticPrimePairReduction.major_quarter
  have hMed : ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(η * (T : ℝ)) ≤ (minorIntegral T).re - (deepMinorIntegral T).re :=
    Conjectures.Goldbach.FrontierGrhMediumResidualFloor hGRH η hη
  obtain ⟨B₂, hMed⟩ := hMed
  obtain ⟨B₃, hShell⟩ := hShell η hη
  obtain ⟨B₄, hSplit⟩ := SexticPrimePairReduction.deepMinor_eq_sqrt_shell_add
  filter_upwards [sexticTarget_tendsto.eventually (eventually_ge_atTop (B₁ + B₂ + B₃ + B₄)),
    sexticTarget_tendsto.eventually SexticFareyTransfer.clipping_geometry,
    sexticTarget_tendsto.eventually (eventually_low_diagonal_le η hη),
    SexticFareyTransfer.eventually_sqrtDeepIntegral_sub_signedResidual_le hCell η hη,
    SexticFareyClipping.eventually_highFareyModel_le η hη] with n hN hGeo hDiag hApprox hModel
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  change B₁ + B₂ + B₃ + B₄ ≤ T at hN
  have hEven : Even T := ⟨n ^ 6, by unfold T sexticTarget; ring⟩
  have hNarrow : 0 < GoldbachGRHBudget.narrow T := by
    unfold GoldbachGRHBudget.narrow
    exact pow_pos (Nat.log_pos (by decide) (by omega)) _
  have hD : 0 < D := hGeo.1
  have hDP : D ≤ P := (order_scales hD hNarrow hGeo.2).2.1
  have hMaj := hMajor T (by omega) hEven
  have hMed := hMed T (by omega) hEven
  have hSh := hShell T (by omega) hEven
  have hSpl := congrArg Complex.re (hSplit T (by omega))
  rw [Complex.add_re] at hSpl
  have hWhole : (majorIntegral T).re + (minorIntegral T).re = weightedPrimePairs T := by
    have he := congrArg Complex.re (Conjectures.Goldbach.ArcCoefficientSum T)
    rw [Complex.add_re, Complex.ofReal_re] at he
    exact he
  change ‖sqrtDeepIntegral T - signedResidual T P D‖ ≤ η * (T : ℝ) at hApprox
  change ‖∑ i ∈ (centers P).filter (fun i => D < i.1),
    ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      η * (T : ℝ) at hModel
  rw [highFareyModel_eq_sum_rows T D P hD] at hModel
  have hA := (abs_le.mp ((Complex.abs_re_le_norm _).trans hApprox)).1
  rw [Complex.sub_re] at hA
  have hM := (Complex.re_le_norm _).trans hModel
  change weightedPrimePairs T * (1 - (highKernel P D 0).re) ≤ η * (T : ℝ) at hDiag
  have hOff := signedResidual_re_eq_offTarget_add_diagonal_sub_model T P D hD
  change (offTargetSpectrum T P D).re ≤ -(1 / 4 - ε) * (T : ℝ)
  dsimp only [η] at hA hM hMed hSh hDiag
  nlinarith only [hA, hM, hMed, hSh, hDiag, hMaj, hWhole, hSpl, hOff]

open SexticNearShifts (nearSpectrum farSpectrum offTargetSpectrum_eq_near_add_far)

/-- The same obstruction survives removal of all shifts of size at most the
index, since their total contribution is sublinear. -/
theorem eventually_farSpectrum_upper
    (hGRH : Goldbach.GRH)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      ((farSpectrum T (order T) (cutoff T) n).re ≤ -(1 / 4 - ε) * (T : ℝ)) := by
  filter_upwards [eventually_offTarget_upper hGRH hShell hCell (ε / 2) (half_pos hε),
    SexticShiftMean.eventually_nearSpectrum_index_le (ε / 2) (half_pos hε)] with n hOff hNear
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  change (offTargetSpectrum T P D).re ≤ -(1 / 4 - ε / 2) * (T : ℝ) at hOff
  change ‖nearSpectrum T P D n‖ ≤ ε / 2 * (T : ℝ) at hNear
  change (farSpectrum T P D n).re ≤ -(1 / 4 - ε) * (T : ℝ)
  rw [offTargetSpectrum_eq_near_add_far T P D n, Complex.add_re] at hOff
  have hNearLower := (abs_le.mp ((Complex.abs_re_le_norm _).trans hNear)).1
  linarith only [hOff, hNearLower]

theorem not_farSpectrum_margin
    (hGRH : Goldbach.GRH)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate) :
    ¬ (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      (-((1 / 4 - δ) * (T : ℝ)) ≤ (farSpectrum T (order T) (cutoff T) n).re)) := by
  rintro ⟨δ, hδ, hLower⟩
  have hImpossible : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hLower, eventually_farSpectrum_upper hGRH hShell hCell (δ / 2) (half_pos hδ),
      eventually_ge_atTop (1 : ℕ)] with n hLo hHi hn
    let T := sexticTarget n
    have hT : (0 : ℝ) < T := by
      exact_mod_cast (show 0 < T by dsimp [T, sexticTarget]; positivity)
    have hpos := mul_pos hδ hT
    change -((1 / 4 - δ) * (T : ℝ)) ≤ (farSpectrum T (order T) (cutoff T) n).re at hLo
    change (farSpectrum T (order T) (cutoff T) n).re ≤ -(1 / 4 - δ / 2) * (T : ℝ) at hHi
    linarith only [hLo, hHi, hpos]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hImpossible
  exact hN N le_rfl

end SexticDiagonalRetention

#print axioms SexticDiagonalRetention.primePairSpectrum_eq_offTarget_add_diagonal
#print axioms SexticDiagonalRetention.signedResidual_re_eq_offTarget_add_diagonal_sub_model
#print axioms SexticDiagonalRetention.offTarget_re_add_lowIntegral_re
#print axioms SexticDiagonalRetention.one_sub_highKernel_zero_re
#print axioms SexticDiagonalRetention.one_sub_highKernel_zero_re_le
#print axioms SexticDiagonalRetention.eventually_low_diagonal_le
#print axioms SexticDiagonalRetention.eventually_offTarget_upper
#print axioms SexticDiagonalRetention.not_farSpectrum_margin
