import SexticFareyClipping
import SexticPrimePairReduction

open Filter MeasureTheory
open Conjectures.Goldbach.ArcCoefficientSum (E)

namespace SexticFareyTransfer

open SexticPrimePairReduction
open SexticFareyClipping (cutoff signedResidual)

noncomputable def radius (T : ℕ) : ℕ := 256 * cutoff T * GoldbachGRHBudget.narrow T

noncomputable def order (T : ℕ) : ℕ := T / radius T + 1

private theorem sexticTarget_ge_self {index : ℕ} (hIndex : 1 ≤ index) :
    index ≤ sexticTarget index := by
  have hPow : index ≤ index ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < index)
      (show 1 ≤ 6 by decide)
  unfold sexticTarget
  omega

theorem sexticTarget_tendsto : Tendsto sexticTarget atTop atTop :=
  tendsto_atTop.2 (fun bound => by
    filter_upwards [eventually_ge_atTop (max bound 1)] with n hn
    exact ((le_max_left _ _).trans hn).trans
      (sexticTarget_ge_self ((le_max_right _ _).trans hn)))

theorem clipping_geometry :
    ∀ᶠ T : ℕ in atTop, 0 < cutoff T ∧ 2 * radius T * cutoff T < T := by
  obtain ⟨bound, hbound⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  filter_upwards [eventually_ge_atTop bound] with T hT
  exact ⟨(Nat.zero_le _).trans_lt (hbound T hT).1, (hbound T hT).2⟩

/-- The input is the square-root-level cell estimate in the trusted
square-root modulus arc band module. -/
def HasCellEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
    (∑ i ∈ GoldbachGRHArcs.centers (cutoff T),
      ∫ x in GoldbachGRHArcs.cell T (GoldbachGRHBudget.narrow T) (radius T) i,
        ‖GoldbachFourthMoment.primeSum T x - GoldbachGRHModel.model T i x‖ ^ 2) ≤
      K * (T : ℝ) / (Real.log T) ^ 2

private theorem clipping_budget_small (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      2 * (K * (T : ℝ) / (Real.log T) ^ 2) +
        576 * (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 6) ≤ ε * (T : ℝ) := by
  have hLog : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNatLog : Tendsto (fun T : ℕ => Nat.log 2 (T + 2)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2 ^ k)] with T hT
    exact Nat.le_log_of_pow_le (by decide) (hT.trans (Nat.le_add_right _ _))
  have hLogCast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hNatLog
  filter_upwards [hLog.eventually_ge_atTop (max 1 (4 * K / ε)),
    hLogCast.eventually_ge_atTop (max 1 (1152 / ε))] with T h₁ h₂
  let L : ℝ := Nat.log 2 (T + 2)
  have hlg : 1 ≤ Real.log (T : ℝ) := (le_max_left _ _).trans h₁
  have hlg' : 4 * K / ε ≤ Real.log (T : ℝ) := (le_max_right _ _).trans h₁
  have hL : 1 ≤ L := (le_max_left _ _).trans h₂
  have hL' : 1152 / ε ≤ L := (le_max_right _ _).trans h₂
  have hlg2 : Real.log (T : ℝ) ≤ (Real.log T) ^ 2 := by
    simpa using (pow_le_pow_right₀ hlg (show 1 ≤ (2 : ℕ) by decide))
  have hL6 : L ≤ L ^ 6 := by
    simpa using (pow_le_pow_right₀ hL (show 1 ≤ (6 : ℕ) by decide))
  have hA : 2 * (K * (T : ℝ) / (Real.log T) ^ 2) ≤ (ε / 2) * (T : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h := ((div_le_iff₀ hε).1 (hlg'.trans hlg2))
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T)
    nlinarith only [h']
  have hB : 576 * (T : ℝ) / L ^ 6 ≤ (ε / 2) * (T : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h := ((div_le_iff₀ hε).1 (hL'.trans hL6))
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T)
    nlinarith only [h']
  change _ + 576 * (T : ℝ) / L ^ 6 ≤ _
  linarith only [hA, hB]

/-- The high-denominator signed residual and the original square-root
complement have a sublinear difference at sextic targets. -/
theorem eventually_sqrtDeepIntegral_sub_signedResidual_le
    (hCell : HasCellEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      ‖sqrtDeepIntegral T - signedResidual T (order T) (cutoff T)‖ ≤ ε * (T : ℝ) := by
  obtain ⟨K, _, hEstimate⟩ := hCell
  filter_upwards [sexticTarget_tendsto.eventually clipping_geometry,
    sexticTarget_tendsto.eventually (eventually_ge_atTop (1 : ℕ)),
    sexticTarget_tendsto.eventually hEstimate,
    sexticTarget_tendsto.eventually (clipping_budget_small K (ε / 2) (half_pos hε)),
    SexticFareyClipping.eventually_highFareyModel_le (ε / 2) (half_pos hε)]
    with n hGeometry hT hEstimate hClipping hPrincipal
  let T := sexticTarget n
  have h := SexticFareyClipping.outerIntegral_sub_signedResidual_le T
    (by exact hT) hGeometry.1 hGeometry.2 K ((ε / 2) * (T : ℝ)) hEstimate hPrincipal
  change ‖sqrtDeepIntegral T - signedResidual T (order T) (cutoff T)‖ ≤ ε * (T : ℝ)
  change ‖sqrtDeepIntegral T - signedResidual T (order T) (cutoff T)‖ ≤ _ at h
  linarith only [h, hClipping]

/-- A signed lower bound with any positive margin transfers to the
original deep integral and implies the frozen statement. -/
theorem sufficient_for_frozen_statement_of_signedResidual
    (hGRH : ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate)
    (hResidual : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      (-((1 / 4 - δ) * (T : ℝ)) ≤ (signedResidual T (order T) (cutoff T)).re)) :
    ∃ bound : ℕ, ∀ index ≥ bound, (10 : ℕ) ^ 12 < index →
      2 * (sexticTarget index).sqrt * Nat.log 2 (sexticTarget index) <
        (primePowerPairs (sexticTarget index)).card := by
  apply sufficient_for_frozen_statement_on_sqrt_complement hGRH hShell
  obtain ⟨δ, hδ, hResidual⟩ := hResidual
  refine ⟨δ / 2, half_pos hδ, eventually_atTop.1 ?_⟩
  filter_upwards [hResidual,
    eventually_sqrtDeepIntegral_sub_signedResidual_le hCell (δ / 2) (half_pos hδ)]
    with n hFloor hApprox
  let T := sexticTarget n
  have hLoss := (Complex.abs_re_le_norm _).trans hApprox
  rw [Complex.sub_re] at hLoss
  linarith only [hFloor, (abs_le.mp hLoss).1]

end SexticFareyTransfer

#print axioms SexticFareyTransfer.sufficient_for_frozen_statement_of_signedResidual
