import Mathlib
import Conjectures.Goldbach.ArcCoefficientSum
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.EulerLossLogPrimeBudget

open MeasureTheory Filter
open Conjectures.Goldbach.ArcCoefficientSum (E)

namespace SexticPrimeError

noncomputable def weight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

noncomputable def primeSum (T : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (T + 1), (weight k : ℂ) * E ((k : ℝ) * x)

/-- On a cell the denominator is fixed. A measurable selector also allows a
    partition with overlaps resolved by any measurable rule. -/
noncomputable def nonunitSum (T : ℕ) (Q : ℝ → ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (T + 1), if ¬ k.Coprime (Q x) ∧ k.Prime then
    (Real.log k : ℂ) * E ((k : ℝ) * x) else 0

private theorem norm_phase (x : ℝ) : ‖E x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_primeSum (T : ℕ) : Continuous (primeSum T) := by
  unfold primeSum E
  fun_prop

private theorem measurable_nonunitSum (T : ℕ) {Q : ℝ → ℕ} (hQ : Measurable Q) :
    Measurable (nonunitSum T Q) := by
  unfold nonunitSum
  apply Finset.measurable_sum
  intro k _
  apply Measurable.ite
  · exact hQ ((Set.to_countable {q : ℕ | ¬ k.Coprime q ∧ k.Prime}).measurableSet)
  · unfold E
    fun_prop
  · exact measurable_const

theorem norm_nonunitSum_le (T : ℕ) (Q : ℝ → ℕ) (x : ℝ) (hq : 0 < Q x) :
    ‖nonunitSum T Q x‖ ≤ Real.log (Q x : ℝ) := by
  unfold nonunitSum
  rw [← Finset.sum_filter]
  refine (norm_sum_le _ _).trans ?_
  have hsub : ((Finset.range (T + 1)).filter (fun k => ¬ k.Coprime (Q x) ∧ k.Prime)) ⊆
      (Q x).primeFactors := by
    intro k hk
    obtain ⟨_, hn, hp⟩ := Finset.mem_filter.mp hk
    exact Nat.mem_primeFactors.mpr ⟨hp, not_not.mp (hp.coprime_iff_not_dvd.not.mp hn), hq.ne'⟩
  calc
    _ = ∑ p ∈ ((Finset.range (T + 1)).filter (fun k => ¬ k.Coprime (Q x) ∧ k.Prime)),
        Real.log (p : ℝ) := by
      simp_rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_natCast_nonneg _)]
    _ ≤ ∑ p ∈ (Q x).primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Real.log_natCast_nonneg k)
    _ ≤ _ := Conjectures.Goldbach.EulerLossLogPrimeBudget (Q x) hq

private theorem integral_norm_primeSum_le (T : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖primeSum T x‖) ≤ Real.sqrt ((T : ℝ) + 1) * Real.log T := by
  let F : ℝ → ℝ := fun x => ‖primeSum T x‖
  let A : ℝ := ∫ x in (0 : ℝ)..1, F x
  have hF : Continuous F := (continuous_primeSum T).norm
  have h := Conjectures.Goldbach.ContinuousParseval
  dsimp only at h
  have hparse : (∫ x in (0 : ℝ)..1, F x ^ 2) = ∑ k ∈ Finset.range (T + 1), weight k ^ 2 :=
    h T weight
  have hweights : (∑ k ∈ Finset.range (T + 1), weight k ^ 2) ≤
      ((T : ℝ) + 1) * Real.log T ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (T + 1), Real.log T ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        unfold weight
        split_ifs with hprime
        · apply pow_le_pow_left₀ (Real.log_natCast_nonneg _)
          exact Real.log_le_log (by exact_mod_cast hprime.pos)
            (by exact_mod_cast (show k ≤ T by simpa using (Finset.mem_range.mp hk)))
        · simp [sq_nonneg]
      _ = _ := by simp [nsmul_eq_mul]
  have hcs : A ^ 2 ≤ ∫ x in (0 : ℝ)..1, F x ^ 2 := by
    have h₀ := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1) (by norm_num)
      (f := fun x => F x ^ 2 - (2 * A) * F x + A ^ 2)
      (fun x _ => by nlinarith [sq_nonneg (F x - A)])
    have hi := hF.intervalIntegrable (μ := volume) (0 : ℝ) 1
    have hi₂ : IntervalIntegrable (fun x => F x ^ 2) volume 0 1 :=
      (hF.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
    rw [intervalIntegral.integral_add (hi₂.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi₂ (hi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at h₀
    simp only [sub_zero, one_smul] at h₀
    change 0 ≤ _ - 2 * A * A + A ^ 2 at h₀
    nlinarith only [h₀]
  have hsq : A ^ 2 ≤ (Real.sqrt ((T : ℝ) + 1) * Real.log T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs.trans (hparse.le.trans hweights)
  apply le_of_pow_le_pow_left₀ two_ne_zero
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _)
  · exact hsq

/-- Removing primes that divide the assigned denominators costs
    at most `(2√(T+1)+1) (log T)^2` in the signed integral. -/
theorem removal_bound (T : ℕ) (Q : ℝ → ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    (hQ : Measurable Q) (hQrange : ∀ x ∈ A, 0 < Q x ∧ Q x ≤ T) :
    ‖(∫ x in (0 : ℝ)..1, A.indicator
          (fun x => primeSum T x ^ 2 * E (-(T : ℝ) * x)) x) -
      (∫ x in (0 : ℝ)..1, A.indicator
          (fun x => (primeSum T x - nonunitSum T Q x) ^ 2 * E (-(T : ℝ) * x)) x)‖ ≤
      (2 * Real.sqrt ((T : ℝ) + 1) + 1) * Real.log T ^ 2 := by
  let S := primeSum T
  let N := nonunitSum T Q
  let V := fun x : ℝ => E (-(T : ℝ) * x)
  let L := Real.log (T : ℝ)
  let f := A.indicator (fun x => S x ^ 2 * V x)
  let g := A.indicator (fun x => (S x - N x) ^ 2 * V x)
  let maj := fun x : ℝ => 2 * L * ‖S x‖ + L ^ 2
  have hS := continuous_primeSum T
  have hN := measurable_nonunitSum T hQ
  have hV : Continuous V := by unfold V E; fun_prop
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hNb {x : ℝ} (hx : x ∈ A) : ‖N x‖ ≤ L :=
    (norm_nonunitSum_le T Q x (hQrange x hx).1).trans
      (Real.log_le_log (by exact_mod_cast (hQrange x hx).1)
        (by exact_mod_cast (hQrange x hx).2))
  have hf : IntervalIntegrable f volume 0 1 := by
    have hi := ((hS.pow 2).mul hV).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have hg : IntervalIntegrable g volume 0 1 := by
    have hgMeas : Measurable g := (((hS.measurable.sub hN).pow_const 2).mul hV.measurable).indicator hA
    have hcont : Continuous (fun x => (‖S x‖ + L) ^ 2) := by fun_prop
    apply (hcont.intervalIntegrable (μ := volume) (0 : ℝ) 1).mono_fun' hgMeas.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · dsimp only [g]
      rw [Set.indicator_of_mem hx, norm_mul, norm_pow, norm_phase, mul_one]
      have hn : ‖S x - N x‖ ≤ ‖S x‖ + L := (norm_sub_le (S x) (N x)).trans
        (add_le_add_right (hNb hx) ‖S x‖)
      exact pow_le_pow_left₀ (norm_nonneg (S x - N x)) hn 2
    · dsimp only [g]
      rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hmaj : Continuous maj := by unfold maj; fun_prop
  have hdiff (x : ℝ) : ‖f x - g x‖ ≤ maj x := by
    by_cases hx : x ∈ A
    · dsimp only [f, g]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← sub_mul, norm_mul,
        norm_phase, mul_one]
      rw [show S x ^ 2 - (S x - N x) ^ 2 = 2 * S x * N x - N x ^ 2 by ring]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      have hmul := mul_le_mul_of_nonneg_left (hNb hx) (show 0 ≤ 2 * ‖S x‖ by positivity)
      have hsq := pow_le_pow_left₀ (norm_nonneg (N x)) (hNb hx) 2
      unfold maj
      nlinarith only [hmul, hsq]
    · dsimp only [f, g]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_self, norm_zero]
      unfold maj
      positivity
  change ‖(∫ x in (0 : ℝ)..1, f x) - (∫ x in (0 : ℝ)..1, g x)‖ ≤ _
  rw [← intervalIntegral.integral_sub hf hg]
  calc
    _ ≤ (∫ x in (0 : ℝ)..1, maj x) := intervalIntegral.norm_integral_le_of_norm_le
      (by norm_num) (Filter.Eventually.of_forall fun x _ => hdiff x) (hmaj.intervalIntegrable _ _)
    _ = 2 * L * (∫ x in (0 : ℝ)..1, ‖S x‖) + L ^ 2 := by
      unfold maj
      rw [intervalIntegral.integral_add ((hS.norm.intervalIntegrable (μ := volume) 0 1).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [S]
    _ ≤ _ := by
      have hbound := mul_le_mul_of_nonneg_left (integral_norm_primeSum_le T)
        (show 0 ≤ 2 * L by positivity)
      change 2 * L * (∫ x in (0 : ℝ)..1, ‖S x‖) ≤ 2 * L * _ at hbound
      unfold L at *
      nlinarith only [hbound]

/-- With any fixed error budget, the removal bound is eventually smaller
    than that fraction of the target. The threshold is uniform in the cells. -/
theorem removal_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (T : ℕ) in atTop, ∀ (Q : ℝ → ℕ) (A : Set ℝ), MeasurableSet A → Measurable Q →
      (∀ x ∈ A, 0 < Q x ∧ Q x ≤ T) →
      ‖(∫ x in (0 : ℝ)..1, A.indicator
            (fun x => primeSum T x ^ 2 * E (-(T : ℝ) * x)) x) -
        (∫ x in (0 : ℝ)..1, A.indicator
            (fun x => (primeSum T x - nonunitSum T Q x) ^ 2 * E (-(T : ℝ) * x)) x)‖ ≤
        ε * (T : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < ε / 5 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop (1 : ℕ)]
    with T hlog hT Q A hA hQ hQr
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hroot₁ : 1 ≤ Real.sqrt (T : ℝ) := by
    simpa using Real.sqrt_le_sqrt hTreal
  have hroot₂ : Real.sqrt ((T : ℝ) + 1) ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * (T : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hlog' : Real.log (T : ℝ) ^ 2 ≤ ε / 5 * Real.sqrt T := by
    have hsq : Real.log (T : ℝ) ^ (2 : ℝ) = Real.log (T : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log (T : ℝ)) 2
    rw [hsq, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
    exact hlog
  refine (removal_bound T Q hA hQ hQr).trans ?_
  calc
    _ ≤ (5 * Real.sqrt T) * (ε / 5 * Real.sqrt T) :=
      mul_le_mul (by linarith) hlog' (sq_nonneg _) (by positivity)
    _ = ε * (T : ℝ) := by
      rw [show 5 * Real.sqrt (T : ℝ) * (ε / 5 * Real.sqrt T) =
        ε * (Real.sqrt (T : ℝ)) ^ 2 by ring, Real.sq_sqrt (by positivity)]

end SexticPrimeError
