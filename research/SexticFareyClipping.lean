import Mathlib
import Conjectures.Goldbach.ArcCoefficientSum
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.B13InnerLowNearAndEndpointSaving
import SexticRamanujanTail

open MeasureTheory Set Filter
open scoped ENNReal
open Conjectures.Goldbach.ArcCoefficientSum (E)
open Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux
  (expSum_norm_le_inv totient_ratio_le)

namespace SexticFareyClipping

noncomputable def innerRadius (P q : ℕ) : ℝ :=
  1 / ((q : ℝ) * ((P : ℝ) + q))

noncomputable def outerRadius (P q : ℕ) : ℝ :=
  1 / ((q : ℝ) * ((P : ℝ) - 1))

noncomputable def center (i : ℕ × ℕ) : ℝ := (i.2 : ℝ) / i.1

def edge (P : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {x | innerRadius P i.1 ≤ |x - center i| ∧ |x - center i| ≤ outerRadius P i.1}

noncomputable def model (T : ℕ) (i : ℕ × ℕ) (x : ℝ) : ℂ :=
  (((ArithmeticFunction.moebius i.1 : ℤ) : ℂ) / (i.1.totient : ℂ)) *
    ∑ k ∈ Finset.range (T + 1), E ((k : ℝ) * (x - center i))

private theorem continuous_model (T : ℕ) (i : ℕ × ℕ) : Continuous (model T i) := by
  unfold model E
  fun_prop

private theorem kernel_translate (N : ℕ) (β : ℝ) :
    (∑ k ∈ Finset.Icc 1 N, E ((k : ℝ) * β)) =
      E β * ∑ k ∈ Finset.range N, E ((k : ℝ) * β) := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, hN, mul_add]
    congr 1
    rw [← Conjectures.Goldbach.ArcCoefficientSum.phase_add]
    congr 1
    push_cast
    ring

private theorem radii_bounds {P q : ℕ} (hP : 3 ≤ P) (hq : 0 < q) :
    0 < innerRadius P q ∧ innerRadius P q ≤ outerRadius P q ∧
      outerRadius P q ≤ 1 / 2 ∧ outerRadius P q - innerRadius P q ≤ 4 / (P : ℝ) ^ 2 := by
  have hp : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hb : 0 < (q : ℝ) := by linarith
  have hp₁ : 0 < (P : ℝ) - 1 := by linarith
  have hpq : 0 < (P : ℝ) + q := by positivity
  have hposl := mul_pos hb hpq
  have hposu := mul_pos hb hp₁
  unfold innerRadius outerRadius
  refine ⟨by positivity, one_div_le_one_div_of_le hposu ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  · apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqr) hp₁.le, hp]
  · have hdiff : 1 / ((q : ℝ) * ((P : ℝ) - 1)) - 1 / ((q : ℝ) * ((P : ℝ) + q)) =
        ((q : ℝ) + 1) / ((q : ℝ) * (((P : ℝ) - 1) * ((P : ℝ) + q))) := by
      field_simp
      ring
    rw [hdiff, div_mul_eq_div_div]
    have hqratio : ((q : ℝ) + 1) / (q : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hb).2
      linarith
    calc
      _ ≤ 2 / (((P : ℝ) - 1) * ((P : ℝ) + q)) :=
        div_le_div_of_nonneg_right hqratio (by positivity)
      _ ≤ 2 / (((P : ℝ) / 2) * P) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul (by linarith) (by linarith) (by positivity) hp₁.le
      _ = _ := by ring

private theorem edge_eq {P : ℕ} {i : ℕ × ℕ} (hl : 0 ≤ innerRadius P i.1) :
    edge P i =
      Icc (center i - outerRadius P i.1) (center i - innerRadius P i.1) ∪
      Icc (center i + innerRadius P i.1) (center i + outerRadius P i.1) := by
  ext x
  simp only [edge, mem_ofPred_eq, mem_union, mem_Icc]
  by_cases hx : x ≤ center i
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    constructor
    · exact fun h => Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hx))]
    constructor
    · exact fun h => Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]

theorem edge_volume {P : ℕ} {i : ℕ × ℕ} (hP : 3 ≤ P) (hq : 0 < i.1) :
    volume.real (edge P i) ≤ 8 / (P : ℝ) ^ 2 := by
  obtain ⟨hl, hlu, _, hw⟩ := radii_bounds hP hq
  rw [edge_eq hl.le]
  refine (measureReal_union_le _ _).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  calc
    _ = 2 * (outerRadius P i.1 - innerRadius P i.1) := by ring
    _ ≤ 2 * (4 / (P : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hw (by norm_num)
    _ = _ := by ring

/-- Uniform pointwise bound on the edges. The geometric sum gains the
    reciprocal of the distance from the rational center. -/
theorem norm_model_le {T P D : ℕ} {i : ℕ × ℕ} {x : ℝ} (hP : 3 ≤ P)
    (hq : 0 < i.1) (hqD : i.1 ≤ D) (hDP : D ≤ P) (hx : x ∈ edge P i) :
    ‖model T i x‖ ≤ (1 + Real.log D / Real.log 2) * (P : ℝ) := by
  let β := x - center i
  obtain ⟨hl, _, hu, _⟩ := radii_bounds hP hq
  have hxl : innerRadius P i.1 ≤ |β| := hx.1
  have hxu : |β| ≤ 1 / 2 := hx.2.trans hu
  have hβ : β ≠ 0 := fun h => by rw [h, abs_zero] at hxl; linarith
  have hφ : (0 : ℝ) < i.1.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hμ : ‖((ArithmeticFunction.moebius i.1 : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := i.1))
  have hK₁ : ‖∑ k ∈ Finset.range (T + 1), E ((k : ℝ) * β)‖ ≤ 1 / (2 * |β|) := by
    have h := expSum_norm_le_inv (T + 1) β hβ hxu
    change ‖∑ k ∈ Finset.Icc 1 (T + 1), E ((k : ℝ) * β)‖ ≤ _ at h
    rwa [kernel_translate, norm_mul, show ‖E β‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      one_mul] at h
  have hK : ‖∑ k ∈ Finset.range (T + 1), E ((k : ℝ) * β)‖ ≤
      (i.1 : ℝ) * ((P : ℝ) + i.1) / 2 := by
    refine hK₁.trans ((one_div_le_one_div_of_le (by positivity : 0 < 2 * innerRadius P i.1)
      (mul_le_mul_of_nonneg_left hxl (by norm_num))).trans_eq ?_)
    rw [innerRadius, show 2 * (1 / ((i.1 : ℝ) * ((P : ℝ) + i.1))) =
      2 / ((i.1 : ℝ) * ((P : ℝ) + i.1)) by ring, one_div_div]
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htot : (i.1 : ℝ) / i.1.totient ≤ 1 + Real.log D / Real.log 2 := by
    refine (totient_ratio_le i.1 hq).trans (add_le_add_right ?_ _)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqD)) hlogpos.le
  rw [model, norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (1 / (i.1.totient : ℝ)) * ((i.1 : ℝ) * ((P : ℝ) + i.1) / 2) :=
      mul_le_mul (div_le_div_of_nonneg_right hμ hφ.le) hK (norm_nonneg _) (by positivity)
    _ = ((i.1 : ℝ) / i.1.totient) * (((P : ℝ) + i.1) / 2) := by ring
    _ ≤ _ := mul_le_mul htot (by
      have hqP : (i.1 : ℝ) ≤ P := by exact_mod_cast hqD.trans hDP
      linarith) (by positivity) (by positivity)

theorem model_energy_on_edge {T P D : ℕ} {i : ℕ × ℕ} {Z : Set ℝ} (hP : 3 ≤ P)
    (hq : 0 < i.1) (hqD : i.1 ≤ D) (hDP : D ≤ P)
    (hZ : MeasurableSet Z) (hZunit : Z ⊆ Icc (0 : ℝ) 1) (hEdge : Z ⊆ edge P i) :
    ∫ x in Z, ‖model T i x‖ ^ 2 ≤ 8 * (1 + Real.log D / Real.log 2) ^ 2 := by
  let L := 1 + Real.log (D : ℝ) / Real.log 2
  let C := (L * (P : ℝ)) ^ 2
  have hcont := (continuous_model T i).norm.pow 2
  have hInt : IntegrableOn (fun x => ‖model T i x‖ ^ 2) Z :=
    (hcont.integrableOn_Icc (μ := volume)).mono_set hZunit
  have hFinite : volume Z < ∞ := (measure_mono hZunit).trans_lt measure_Icc_lt_top
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hEdgeF : volume (edge P i) ≠ ∞ := by
    rw [edge_eq (radii_bounds hP hq).1.le]
    exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)).ne
  calc
    _ ≤ ∫ x in Z, C := setIntegral_mono_on hInt (integrableOn_const hFinite.ne) hZ
      (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (norm_model_le hP hq hqD hDP (hEdge hx)) _)
    _ = volume.real Z * C := by simp [Measure.real, smul_eq_mul]
    _ ≤ (8 / (P : ℝ) ^ 2) * C :=
      mul_le_mul_of_nonneg_right ((measureReal_mono hEdge hEdgeF).trans (edge_volume hP hq)) (by positivity)
    _ = _ := by dsimp [C, L]; field_simp

/-- The Farey centers at or below a denominator cutoff, including both endpoints. -/
def centers (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 D) ×ˢ Finset.range (D + 1)).filter
    (fun i => i.2 ≤ i.1 ∧ i.2.Coprime i.1)

private theorem center_bounds {D : ℕ} {i : ℕ × ℕ} (hi : i ∈ centers D) :
    0 < i.1 ∧ i.1 ≤ D := Finset.mem_Icc.mp
  (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1

private theorem card_centers_le (D : ℕ) : (centers D).card ≤ (D + 1) ^ 2 := by
  have h : centers D ⊆ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := (center_bounds hi).2; omega),
      (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2⟩
  simpa only [Finset.card_product, Finset.card_range, pow_two] using Finset.card_le_card h

/-- The total true squared amplitude on any measurable portions of the edges
    is bounded by the model edge energy and the errors on larger arc regions. -/
theorem true_energy_on_edges (T P D : ℕ) (S : ℝ → ℂ) (hS : Continuous S)
    (Z W : ℕ × ℕ → Set ℝ) (hP : 3 ≤ P) (hDP : D ≤ P)
    (hZ : ∀ i ∈ centers D, MeasurableSet (Z i))
    (hZW : ∀ i ∈ centers D, Z i ⊆ W i)
    (hW : ∀ i ∈ centers D, W i ⊆ Icc (0 : ℝ) 1)
    (hEdge : ∀ i ∈ centers D, Z i ⊆ edge P i) :
    (∑ i ∈ centers D, ∫ x in Z i, ‖S x‖ ^ 2) ≤
      2 * (∑ i ∈ centers D, ∫ x in W i, ‖S x - model T i x‖ ^ 2) +
        16 * ((D : ℝ) + 1) ^ 2 * (1 + Real.log D / Real.log 2) ^ 2 := by
  let L := 1 + Real.log (D : ℝ) / Real.log 2
  have hterm (i : ℕ × ℕ) (hi : i ∈ centers D) :
      (∫ x in Z i, ‖S x‖ ^ 2) ≤ (2 * (∫ x in W i, ‖S x - model T i x‖ ^ 2)) + 16 * L ^ 2 := by
    let J := fun x => ‖S x - model T i x‖ ^ 2
    let M := fun x => ‖model T i x‖ ^ 2
    have hJu : IntegrableOn J (Icc (0 : ℝ) 1) :=
      (((hS.sub (continuous_model T i)).norm).pow 2).integrableOn_Icc
    have hZunit := (hZW i hi).trans (hW i hi)
    have hJi := hJu.mono_set hZunit
    have hMu : IntegrableOn M (Icc (0 : ℝ) 1) :=
      ((continuous_model T i).norm.pow 2).integrableOn_Icc
    have hSi : IntegrableOn (fun x => ‖S x‖ ^ 2) (Z i) :=
      (hS.norm.pow 2).integrableOn_Icc.mono_set hZunit
    have hJiBound : (∫ x in Z i, J x) ≤ ∫ x in W i, J x :=
      setIntegral_mono_set (hJu.mono_set (hW i hi)) (Eventually.of_forall fun _ => sq_nonneg _)
        (hZW i hi).eventuallySubset
    have hMiBound : (∫ x in Z i, M x) ≤ 8 * L ^ 2 :=
      model_energy_on_edge hP (center_bounds hi).1 (center_bounds hi).2 hDP
        (hZ i hi) hZunit (hEdge i hi)
    have hbound (x : ℝ) : ‖S x‖ ^ 2 ≤ 2 * J x + 2 * M x := by
      have htri : ‖S x‖ ≤ ‖S x - model T i x‖ + ‖model T i x‖ := by
        simpa using norm_add_le (S x - model T i x) (model T i x)
      have hsq := pow_le_pow_left₀ (norm_nonneg (S x)) htri 2
      dsimp [J, M]
      nlinarith only [hsq, sq_nonneg (‖S x - model T i x‖ - ‖model T i x‖)]
    calc
      _ ≤ (∫ x in Z i, 2 * J x + 2 * M x) := setIntegral_mono_on hSi
        ((hJi.const_mul 2).add ((hMu.mono_set hZunit).const_mul 2)) (hZ i hi) (fun x _ => hbound x)
      _ = 2 * (∫ x in Z i, J x) + 2 * (∫ x in Z i, M x) := by
        rw [integral_add (hJi.const_mul 2) ((hMu.mono_set hZunit).const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := by change _ ≤ 2 * (∫ x in W i, J x) + 16 * L ^ 2; linarith
  calc
    _ ≤ ∑ i ∈ centers D, ((2 * (∫ x in W i, ‖S x - model T i x‖ ^ 2)) + 16 * L ^ 2) :=
      Finset.sum_le_sum hterm
    _ = 2 * (∑ i ∈ centers D, ∫ x in W i, ‖S x - model T i x‖ ^ 2) +
          ((centers D).card : ℝ) * (16 * L ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hcard : ((centers D).card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
        exact_mod_cast card_centers_le D
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 16 * L ^ 2 by positivity)
      change _ ≤ _ + 16 * ((D : ℝ) + 1) ^ 2 * L ^ 2
      nlinarith only [h]

def disk (i : ℕ × ℕ) (r : ℝ) : Set ℝ := {x | |x - center i| ≤ r}

private theorem measurable_disk (i : ℕ × ℕ) (r : ℝ) : MeasurableSet (disk i r) :=
  measurableSet_le (show Continuous (fun x : ℝ => |x - center i|) by fun_prop).measurable
    measurable_const

noncomputable def radius (T H q : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * T)

/-- Excess of a symmetric small arc beyond its assigned Farey cell. Every
    assigned cell must contain the standard inner radius, clipped to the interval. -/
noncomputable def excess (T H : ℕ) (C : ℕ × ℕ → Set ℝ) (i : ℕ × ℕ) : Set ℝ :=
  (disk i (radius T H i.1) ∩ Ioc 0 1) \ C i

/-- The outer annulus on which the established square-root arc error is measured. -/
noncomputable def errorRegion (T H R : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  (disk i (radius T H i.1) \ (if i.1 ≤ R then disk i (radius T R i.1) else ∅)) ∩ Ioc 0 1

private theorem radius_le_outer {T H P q : ℕ}
    (hT : 0 < T) (hP : 3 ≤ P) (hq : 0 < q) (hScale : H * (P - 1) ≤ T) :
    radius T H q ≤ outerRadius P q := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hP₁ : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : (H : ℝ) * ((P - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hScale
  rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one] at h
  apply (div_le_div_iff₀ (mul_pos hqR ht) (mul_pos hqR (sub_pos.mpr hP₁))).2
  nlinarith only [mul_le_mul_of_nonneg_left h hqR.le]

private theorem narrow_le_inner {T R P D q : ℕ} (hT : 0 < T) (hP : 3 ≤ P)
    (hq : 0 < q) (hqD : q ≤ D) (hScale : R * (P + D) < T) :
    radius T R q < innerRadius P q := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h : (R : ℝ) * ((P : ℝ) + q) < (T : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left R (Nat.add_le_add_left hqD P)).trans_lt hScale
  apply (div_lt_div_iff₀ (mul_pos hqR ht) (mul_pos hqR (by positivity : 0 < (P : ℝ) + q))).2
  nlinarith only [mul_lt_mul_of_pos_left h hqR]

/-- On the excess set the true prime integral is controlled by the already
    available small-arc model error and a term that is quadratic in the cutoff. -/
theorem clipping_bound (T H R P D : ℕ) (S : ℝ → ℂ) (hS : Continuous S)
    (C : ℕ × ℕ → Set ℝ) (hT : 0 < T) (hP : 3 ≤ P) (hDP : D ≤ P)
    (hScale : H * (P - 1) ≤ T) (hNarrow : R * (P + D) < T)
    (hMeas : ∀ i ∈ centers D, MeasurableSet (C i))
    (hCore : ∀ i ∈ centers D, ∀ x ∈ Ioc (0 : ℝ) 1, |x - center i| < innerRadius P i.1 → x ∈ C i) :
    ‖∑ i ∈ centers D, ∫ x in excess T H C i, S x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      2 * (∑ i ∈ centers D, ∫ x in errorRegion T H R i, ‖S x - model T i x‖ ^ 2) +
        16 * ((D : ℝ) + 1) ^ 2 * (1 + Real.log D / Real.log 2) ^ 2 := by
  have hZmeas (i : ℕ × ℕ) (hi : i ∈ centers D) : MeasurableSet (excess T H C i) :=
    ((measurable_disk _ _).inter measurableSet_Ioc).diff (hMeas i hi)
  have hout (i : ℕ × ℕ) (hi : i ∈ centers D) : excess T H C i ⊆ edge P i := by
    intro x hx
    have hdist : |x - center i| ≤ radius T H i.1 := hx.1.1
    refine ⟨le_of_not_gt (fun hl => hx.2 (hCore i hi x hx.1.2 hl)), ?_⟩
    exact hdist.trans (radius_le_outer hT hP (center_bounds hi).1 hScale)
  have hsup (i : ℕ × ℕ) (hi : i ∈ centers D) :
      excess T H C i ⊆ errorRegion T H R i := by
    intro x hx
    refine ⟨⟨hx.1.1, ?_⟩, hx.1.2⟩
    split_ifs with hR
    · intro hxR
      have hc : |x - center i| < innerRadius P i.1 :=
        (show |x - center i| ≤ radius T R i.1 from hxR).trans_lt
          (narrow_le_inner hT hP (center_bounds hi).1 (center_bounds hi).2 hNarrow)
      exact hx.2 (hCore i hi x hx.1.2 hc)
    · exact notMem_empty _
  have hunit (i : ℕ × ℕ) (_ : i ∈ centers D) : errorRegion T H R i ⊆ Icc (0 : ℝ) 1 :=
    inter_subset_right.trans Ioc_subset_Icc_self
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (true_energy_on_edges T P D S hS _ _ hP hDP hZmeas hsup hunit hout))
  intro i hi
  have hint : IntegrableOn (fun x => ‖S x‖ ^ 2) (excess T H C i) :=
    (hS.norm.pow 2).integrableOn_Icc.mono_set ((hsup i hi).trans (hunit i hi))
  apply MeasureTheory.norm_integral_le_of_norm_le hint
  apply Filter.Eventually.of_forall
  intro x
  simp only [norm_mul, norm_pow, show ‖E (-(T : ℝ) * x)‖ = 1 from
    Complex.norm_exp_ofReal_mul_I _, mul_one, le_refl]

noncomputable def cutoff (T : ℕ) : ℕ :=
  ⌊Real.sqrt (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 4)⌋₊

theorem cutoff_edge_budget (T : ℕ) (hD : 0 < cutoff T) :
    16 * ((cutoff T : ℝ) + 1) ^ 2 * (1 + Real.log (cutoff T : ℝ) / Real.log 2) ^ 2 ≤
      576 * (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 6) := by
  let D := cutoff T
  let L : ℝ := Nat.log 2 (T + 2)
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL₁ : (1 : ℝ) ≤ L := by
    have hLn : 1 ≤ Nat.log 2 (T + 2) :=
      Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ T + 2)
    change (1 : ℝ) ≤ (Nat.log 2 (T + 2) : ℝ)
    exact_mod_cast hLn
  have hLpos : 0 < L := by linarith
  have hloor : (D : ℝ) ≤ Real.sqrt T / L ^ 4 := Nat.floor_le (by positivity)
  have hroot₁ : 1 ≤ Real.sqrt T := by
    have hDroot := (le_div_iff₀ (show 0 < L ^ 4 by positivity)).1 hloor
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL₁
    exact (one_le_mul_of_one_le_of_one_le hD₁ hL4).trans hDroot
  have hT₁ : (1 : ℝ) ≤ T := by
    rw [← Real.sqrt_one] at hroot₁
    exact (Real.sqrt_le_sqrt_iff (by positivity)).1 hroot₁
  have hDle : (D : ℝ) ≤ (T : ℝ) := by
    refine hloor.trans ((div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hL₁)).trans ?_)
    apply (Real.sqrt_le_iff).2
    have hProd := mul_nonneg (sub_nonneg.mpr hT₁) (Nat.cast_nonneg (α := ℝ) T)
    exact ⟨by positivity, by nlinarith only [hProd]⟩
  have hlt : ((T + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (T + 2) + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T + 2)).le
  have hlogT : Real.log (D : ℝ) ≤ (L + 1) * Real.log 2 := by
    have h₁ : (D : ℝ) ≤ ((T + 2 : ℕ) : ℝ) :=
      hDle.trans (by push_cast; linarith)
    have h := Real.log_le_log (show 0 < (D : ℝ) by linarith) (h₁.trans hlt)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hpos2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 1 + Real.log (D : ℝ) / Real.log 2 ≤ 3 * L := by
    have h := (div_le_iff₀ hpos2).2 hlogT
    linarith
  have hstart : 0 ≤ 1 + Real.log (D : ℝ) / Real.log 2 :=
    add_nonneg (by norm_num) (div_nonneg (Real.log_natCast_nonneg _) hpos2.le)
  change 16 * ((D : ℝ) + 1) ^ 2 * (1 + Real.log (D : ℝ) / Real.log 2) ^ 2 ≤ _
  calc
    _ ≤ 16 * (2 * (Real.sqrt T / L ^ 4)) ^ 2 * (3 * L) ^ 2 := by
      have hD' : (D : ℝ) + 1 ≤ 2 * (Real.sqrt T / L ^ 4) := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD' _) (by norm_num))
        (pow_le_pow_left₀ hstart hlog _) (by positivity) (by positivity)
    _ = 576 * (T : ℝ) / L ^ 6 := by
      have hLne : L ≠ 0 := hLpos.ne'
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring

/-- At the square-root cutoff the natural Farey order satisfies the scale
    conditions for the clipping estimate. -/
theorem order_scales {T D R : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hBudget : 2 * (256 * D * R) * D < T) :
    let H := 256 * D * R
    let P := T / H + 1
    3 ≤ P ∧ D ≤ P ∧ H * (P - 1) ≤ T ∧ R * (P + D) < T := by
  intro H P
  have hH : 0 < H := by dsimp [H]; positivity
  have hTwoHD : 2 * H * D < T := hBudget
  have hTwoH : 2 * H ≤ T := by
    have h := Nat.le_mul_of_pos_right (2 * H) hD
    omega
  have hDdiv : D ≤ T / H := by
    apply (Nat.le_div_iff_mul_le hH).2
    calc
      D * H ≤ D * (2 * H) := by gcongr; omega
      _ ≤ T := by simpa [mul_comm] using hTwoHD.le
  have hTwo : 2 ≤ T / H := (Nat.le_div_iff_mul_le hH).2 hTwoH
  have hm : H * (T / H) ≤ T := Nat.mul_div_le T H
  have hA : 256 * (R * (T / H)) ≤ T := by
    have hRD : 256 * R ≤ H := by
      calc
        _ ≤ 256 * R * D := Nat.le_mul_of_pos_right _ hD
        _ = _ := by dsimp [H]; ring
    calc
      _ = (256 * R) * (T / H) := by ring
      _ ≤ H * (T / H) := Nat.mul_le_mul_right _ hRD
      _ ≤ _ := hm
  have hB : 256 * (R * (1 + D)) ≤ T := by
    have h1D : 1 + D ≤ 2 * D := by omega
    calc
      _ = (256 * R) * (1 + D) := by ring
      _ ≤ (256 * R) * (2 * D) := Nat.mul_le_mul_left _ h1D
      _ = 2 * H := by dsimp [H]; ring
      _ ≤ _ := hTwoH
  refine ⟨by dsimp [P]; omega, by dsimp [P]; omega, ?_, ?_⟩
  · dsimp only [P]
    simpa using hm
  · have hEq : 256 * (R * (P + D)) = 256 * (R * (T / H)) + 256 * (R * (1 + D)) := by
      dsimp [P]
      ring
    have hT : 0 < T := by omega
    omega

/-- Quantitative bound for the true oscillatory integral on the parts of the
    small arcs that extend beyond their assigned Farey cells. -/
theorem clipping_bound_at_cutoff (T : ℕ) (S : ℝ → ℂ) (hS : Continuous S)
    (C : ℕ × ℕ → Set ℝ) (hT : 0 < T) (hD : 0 < cutoff T)
    (hBudget : 2 * (256 * cutoff T * (Nat.log 2 (T + 2)) ^ 2) * cutoff T < T)
    (K : ℝ) :
    let D := cutoff T
    let R := (Nat.log 2 (T + 2)) ^ 2
    let H := 256 * D * R
    let P := T / H + 1
    (∀ i ∈ centers D, MeasurableSet (C i)) →
    (∀ i ∈ centers D, ∀ x ∈ Ioc (0 : ℝ) 1, |x - center i| < innerRadius P i.1 → x ∈ C i) →
    (∑ i ∈ centers D, ∫ x in errorRegion T H R i, ‖S x - model T i x‖ ^ 2)
      ≤ K * (T : ℝ) / (Real.log T) ^ 2 →
    ‖∑ i ∈ centers D, ∫ x in excess T H C i, S x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      2 * (K * (T : ℝ) / (Real.log T) ^ 2) + 576 * (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 6) := by
  intro D R H P hMeas hCore hError
  have hR : 0 < R := pow_pos (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ T + 2)) _
  obtain ⟨hP, hDP, hScale, hNarrow⟩ := order_scales hD hR hBudget
  refine (clipping_bound T H R P D S hS C hT hP hDP hScale hNarrow hMeas hCore).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hError (by norm_num)) (cutoff_edge_budget T hD)

theorem centers_eq_grh (D : ℕ) : centers D = GoldbachGRHArcs.centers D := rfl

theorem model_eq_grh (T : ℕ) (i : ℕ × ℕ) (x : ℝ) :
    model T i x = GoldbachGRHModel.model T i x := by
  rw [model, GoldbachGRHModel.model, GoldbachGRHKernel.kernel_eq_sum]
  rfl

theorem errorRegion_eq_grh (T H R : ℕ) (i : ℕ × ℕ) :
    errorRegion T H R i = GoldbachGRHArcs.cell T R H i := rfl

/-- The GRH cell error hypothesis is in exactly the normalization of the
    square-root modulus estimate in `FrontierSqrtModulusArcBand`. -/
theorem clipping_bound_for_primeSum (T : ℕ) (C : ℕ × ℕ → Set ℝ)
    (hT : 0 < T) (hD : 0 < cutoff T)
    (hBudget : 2 * (256 * cutoff T * (Nat.log 2 (T + 2)) ^ 2) * cutoff T < T)
    (K : ℝ) :
    let D := cutoff T
    let R := GoldbachGRHBudget.narrow T
    let H := 256 * D * R
    let P := T / H + 1
    (∀ i ∈ GoldbachGRHArcs.centers D, MeasurableSet (C i)) →
    (∀ i ∈ GoldbachGRHArcs.centers D, ∀ x ∈ Ioc (0 : ℝ) 1,
      |x - center i| < innerRadius P i.1 → x ∈ C i) →
    (∑ i ∈ GoldbachGRHArcs.centers D, ∫ x in GoldbachGRHArcs.cell T R H i,
      ‖GoldbachFourthMoment.primeSum T x - GoldbachGRHModel.model T i x‖ ^ 2)
      ≤ K * (T : ℝ) / (Real.log T) ^ 2 →
    ‖∑ i ∈ centers D, ∫ x in excess T H C i,
        GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      2 * (K * (T : ℝ) / (Real.log T) ^ 2) +
      576 * (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 6) := by
  intro D R H P hMeas hCore hError
  have hS : Continuous (GoldbachFourthMoment.primeSum T) := by
    unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase
    fun_prop
  apply clipping_bound_at_cutoff T _ hS C hT hD hBudget K hMeas hCore
  simpa only [centers_eq_grh, errorRegion_eq_grh, model_eq_grh, D, R, H,
    GoldbachGRHBudget.narrow] using hError

/-! The partition minimizes the denominator-weighted distance. Between
consecutive Farey centers the two weighted distances agree at their mediant.
The smaller center wins ties. -/

noncomputable def distance (i : ℕ × ℕ) (x : ℝ) : ℝ :=
  (i.1 : ℝ) * |x - center i|

private theorem continuous_distance (i : ℕ × ℕ) : Continuous (distance i) := by
  unfold distance
  fun_prop

def fareyCell (P : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {x ∈ Ioc 0 1 | ∀ j ∈ centers P,
    distance i x ≤ distance j x ∧ (distance i x = distance j x → center i ≤ center j)}

theorem measurable_fareyCell (P : ℕ) (i : ℕ × ℕ) : MeasurableSet (fareyCell P i) := by
  have h : fareyCell P i = Ioc 0 1 ∩ ⋂ j : ℕ × ℕ, ⋂ (_ : j ∈ centers P),
      ({x | distance i x ≤ distance j x} ∩
        ({x | distance i x ≠ distance j x} ∪ {x | center i ≤ center j})) := by
    ext x
    simp only [fareyCell, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    simp only [ne_eq, or_iff_not_imp_left, not_not]
  rw [h]
  refine measurableSet_Ioc.inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_)
  have hi := (continuous_distance i).measurable
  have hj := (continuous_distance j).measurable
  exact (measurableSet_le hi hj).inter ((measurableSet_eq_fun hi hj).compl.union
    (measurableSet_le (measurable_const : Measurable fun _ : ℝ => center i) measurable_const))

private theorem separation {P : ℕ} {i j : ℕ × ℕ}
    (hi : i ∈ centers P) (hj : j ∈ centers P) (hne : i ≠ j) :
    1 ≤ ((i.1 : ℝ) * j.1) * |center i - center j| := by
  obtain ⟨hiq, _, _, hic⟩ := GoldbachGRHArcs.mem_centers.mp ((centers_eq_grh P ▸ hi))
  obtain ⟨hjq, _, _, hjc⟩ := GoldbachGRHArcs.mem_centers.mp ((centers_eq_grh P ▸ hj))
  have hiR : (0 : ℝ) < i.1 := by exact_mod_cast hiq
  have hjR : (0 : ℝ) < j.1 := by exact_mod_cast hjq
  have hcross : i.2 * j.1 ≠ j.2 * i.1 := by
    intro he
    have h₁ : i.1 ∣ j.1 := hic.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left i.1 j.2)
    have h₂ : j.1 ∣ i.1 := hjc.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left j.1 i.2)
    have hq := Nat.dvd_antisymm h₁ h₂
    have ha : i.2 = j.2 := Nat.eq_of_mul_eq_mul_right hiq (hq ▸ he)
    exact hne (Prod.ext hq ha)
  have heq : ((i.1 : ℝ) * j.1) * (center i - center j) =
      (i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1 := by
    unfold center
    field_simp
  rw [← abs_of_pos (mul_pos hiR hjR), ← abs_mul, heq]
  rcases lt_or_gt_of_ne hcross with hab | hba
  · have hgap : (i.2 : ℝ) * j.1 + 1 ≤ (j.2 : ℝ) * i.1 := by exact_mod_cast hab
    linarith [neg_le_abs ((i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1)]
  · have hgap : (j.2 : ℝ) * i.1 + 1 ≤ (i.2 : ℝ) * j.1 := by exact_mod_cast hba
    linarith [le_abs_self ((i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1)]

theorem fareyCell_core {P : ℕ} {i : ℕ × ℕ} (hi : i ∈ centers P)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hd : |x - center i| < innerRadius P i.1) :
    x ∈ fareyCell P i := by
  refine ⟨hx, fun j hj => ?_⟩
  by_cases h : i = j
  · subst j
    exact ⟨le_rfl, fun _ => le_rfl⟩
  have hiR : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have hjR : (0 : ℝ) < j.1 := by exact_mod_cast (center_bounds hj).1
  have hP : (j.1 : ℝ) ≤ P := by exact_mod_cast (center_bounds hj).2
  have hc : ((i.1 : ℝ) * ((P : ℝ) + i.1)) * |x - center i| < 1 := by
    rw [innerRadius] at hd
    linarith [(lt_div_iff₀ (by positivity : 0 < (i.1 : ℝ) * ((P : ℝ) + i.1))).1 hd]
  have hlt : distance i x < distance j x := by
    by_contra! hn
    have hsum := mul_le_mul_of_nonneg_left (abs_sub_le (center i) x (center j))
      (mul_nonneg hiR.le hjR.le)
    rw [abs_sub_comm (center i) x] at hsum
    have hs := (separation hi hj h).trans hsum
    have hn' := mul_le_mul_of_nonneg_left hn hiR.le
    unfold distance at hn'
    have hP' := mul_le_mul_of_nonneg_right hP
      (mul_nonneg hiR.le (abs_nonneg (x - center i)))
    nlinarith only [hs, hn', hP', hc]
  exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

theorem fareyCell_disjoint (P : ℕ) :
    (↑(centers P) : Set (ℕ × ℕ)).PairwiseDisjoint (fareyCell P) := by
  intro i hi j hj hne
  refine disjoint_left.mpr fun x hxi hxj => ?_
  obtain ⟨hij, hit⟩ := hxi.2 j hj
  obtain ⟨hji, hjt⟩ := hxj.2 i hi
  have hdist := le_antisymm hij hji
  have hcenter := le_antisymm (hit hdist) (hjt hdist.symm)
  have hs := separation hi hj hne
  rw [hcenter, sub_self, abs_zero, mul_zero] at hs
  norm_num at hs

theorem fareyCell_cover {P : ℕ} (hP : 0 < P) :
    (⋃ i ∈ centers P, fareyCell P i) = Ioc 0 1 := by
  classical
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, _, hi⟩
    exact hi.1
  · intro hx
    have h₀ : (1, 0) ∈ centers P := by
      rw [centers_eq_grh, GoldbachGRHArcs.mem_centers]
      have hP₁ : 1 ≤ P := by omega
      simp [hP₁]
    obtain ⟨k, hk, hmin⟩ := (centers P).exists_min_image (fun i => distance i x) ⟨_, h₀⟩
    let s := (centers P).filter (fun j => distance j x = distance k x)
    have hks : k ∈ s := Finset.mem_filter.mpr ⟨hk, rfl⟩
    obtain ⟨i, hi, hleft⟩ := s.exists_min_image center ⟨k, hks⟩
    obtain ⟨hiP, hit⟩ := Finset.mem_filter.mp hi
    refine ⟨i, hiP, hx, fun j hj => ⟨hit.trans_le (hmin j hj), fun he => ?_⟩⟩
    exact hleft j (Finset.mem_filter.mpr ⟨hj, he.symm.trans hit⟩)

private theorem dirichlet_center {P : ℕ} (hP : 0 < P) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ i ∈ centers P, distance i x ≤ 1 / ((P : ℝ) + 1) := by
  obtain ⟨r, hr, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le x hP
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hs : (0 : ℝ) < (P : ℝ) + 1 := by positivity
  have hprod : (r.den : ℝ) * |x - (r.num : ℝ) / r.den| ≤ 1 / ((P : ℝ) + 1) := by
    rw [Rat.cast_def] at hr
    calc
      _ ≤ (r.den : ℝ) * (1 / (((P : ℝ) + 1) * r.den)) :=
        mul_le_mul_of_nonneg_left hr hq.le
      _ = _ := by field_simp
  have hpR : (0 : ℝ) < P := by exact_mod_cast hP
  have hsmall : 1 / ((P : ℝ) + 1) < 1 := (div_lt_iff₀ hs).2 (by linarith)
  have hclose : |(r.den : ℝ) * x - (r.num : ℝ)| < 1 := by
    have he : (r.den : ℝ) * (x - (r.num : ℝ) / r.den) =
        (r.den : ℝ) * x - (r.num : ℝ) := by field_simp
    rw [← he, abs_mul, abs_of_pos hq]
    exact hprod.trans_lt hsmall
  have hinterval := abs_lt.mp hclose
  have hlo : 0 ≤ r.num := by
    by_contra! h
    have h' : (r.num : ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    linarith [mul_nonneg hq.le hx.1]
  have hhi : r.num ≤ (r.den : ℤ) := by
    by_contra! h
    have h' : (r.den : ℝ) + 1 ≤ (r.num : ℝ) := by
      exact_mod_cast (show (r.den : ℤ) + 1 ≤ r.num by omega)
    linarith [mul_le_of_le_one_right hq.le hx.2]
  have hnum : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hlo
  have hden : r.num.toNat ≤ r.den := by omega
  have hcop : r.num.toNat.Coprime r.den := by
    have habs : r.num.toNat = r.num.natAbs := by omega
    simpa only [habs] using r.reduced
  refine ⟨(r.den, r.num.toNat), ?_, ?_⟩
  · rw [centers_eq_grh, GoldbachGRHArcs.mem_centers]
    exact ⟨r.den_pos, hrden, hden, hcop⟩
  · have hcast : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast hnum
    simpa only [distance, center, hcast] using hprod

/-- Every cell is contained in its symmetric arc at the Dirichlet radius. -/
theorem fareyCell_outer {P : ℕ} {i : ℕ × ℕ} (hi : i ∈ centers P)
    {x : ℝ} (hx : x ∈ fareyCell P i) :
    |x - center i| ≤ 1 / ((i.1 : ℝ) * ((P : ℝ) + 1)) := by
  have hP : 0 < P := (center_bounds hi).1.trans_le (center_bounds hi).2
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  obtain ⟨j, hj, hd⟩ := dirichlet_center hP (Ioc_subset_Icc_self hx.1)
  have hb : distance i x ≤ 1 / ((P : ℝ) + 1) := (hx.2 j hj).1.trans hd
  unfold distance at hb
  rw [mul_comm, ← div_div]
  exact (le_div_iff₀ hq).2 (by linarith)

theorem fareyCell_subset_wide {T H P : ℕ} (hT : 0 < T) (hScale : T ≤ (P + 1) * H)
    {i : ℕ × ℕ} (hi : i ∈ centers P) :
    fareyCell P i ⊆ disk i (radius T H i.1) ∩ Ioc 0 1 := by
  intro x hx
  refine ⟨(fareyCell_outer hi hx).trans ?_, hx.1⟩
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : (T : ℝ) ≤ ((P : ℝ) + 1) * H := by exact_mod_cast hScale
  unfold radius
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_left hs hq.le]

theorem trueIntegral_on_farey_complement (T H D P : ℕ) (F : ℝ → ℂ)
    (hF : Continuous F) (hT : 0 < T) (hP : 0 < P) (hDP : D ≤ P)
    (hScale : T ≤ (P + 1) * H) (hBudget : 2 * H * D < T) :
    (∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i, F x) -
        (∫ x in Ioc (0 : ℝ) 1 \ GoldbachGRHArcs.cap T D H, F x) =
      ∑ i ∈ centers D, ∫ x in excess T H (fareyCell P) i, F x := by
  classical
  let A (i : ℕ × ℕ) := disk i (radius T H i.1) ∩ Ioc 0 1
  have hAmeas (i : ℕ × ℕ) : MeasurableSet (A i) :=
    (measurable_disk i _).inter measurableSet_Ioc
  have hFint : IntegrableOn F (Ioc (0 : ℝ) 1) :=
    hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcap : (⋃ i ∈ centers D, A i) = Ioc (0 : ℝ) 1 ∩ GoldbachGRHArcs.cap T D H := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_inter_iff, A, GoldbachGRHArcs.mem_cap,
      centers_eq_grh]
    constructor
    · rintro ⟨i, hi, ha, hx⟩
      exact ⟨hx, i, hi, ha⟩
    · rintro ⟨hx, i, hi, ha⟩
      exact ⟨i, hi, ha, hx⟩
  have hAdisj : (↑(centers D) : Set (ℕ × ℕ)).PairwiseDisjoint A := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun x hxi hxj => hne ?_
    exact GoldbachGRHArcs.common_arc_unique hBudget
      (centers_eq_grh D ▸ hi) (centers_eq_grh D ▸ hj) hxi.1 hxj.1
  have hAcap :
      (∫ x in Ioc (0 : ℝ) 1 ∩ GoldbachGRHArcs.cap T D H, F x) =
        ∑ i ∈ centers D, ∫ x in A i, F x := by
    rw [← hcap]
    exact integral_biUnion_finset _ (fun i _ => hAmeas i) hAdisj
      (fun _ _ => hFint.mono_set inter_subset_right)
  have hAm : MeasurableSet (Ioc (0 : ℝ) 1 ∩ GoldbachGRHArcs.cap T D H) := by
    rw [← hcap]
    exact (centers D).measurableSet_biUnion (fun i _ => hAmeas i)
  have hminor :
      (∫ x in Ioc (0 : ℝ) 1 \ GoldbachGRHArcs.cap T D H, F x) =
        (∫ x in Ioc (0 : ℝ) 1, F x) - ∑ i ∈ centers D, ∫ x in A i, F x := by
    have he : Ioc (0 : ℝ) 1 \ GoldbachGRHArcs.cap T D H =
        Ioc (0 : ℝ) 1 \ (Ioc (0 : ℝ) 1 ∩ GoldbachGRHArcs.cap T D H) := by
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff]
      tauto
    rw [he, setIntegral_sdiff hAm hFint inter_subset_left, hAcap]
  have hall :
      (∫ x in Ioc (0 : ℝ) 1, F x) = ∑ i ∈ centers P, ∫ x in fareyCell P i, F x := by
    rw [← fareyCell_cover hP]
    exact integral_biUnion_finset _ (fun i _ => measurable_fareyCell _ _)
      (fareyCell_disjoint P) (fun _ _ => hFint.mono_set fun _ h => h.1)
  have hlo : (centers P).filter (fun i => ¬ D < i.1) = centers D := by
    ext i
    simp only [Finset.mem_filter, centers_eq_grh, GoldbachGRHArcs.mem_centers, not_lt]
    constructor
    · rintro ⟨⟨h₁, _, h₂, h₃⟩, h₄⟩
      exact ⟨h₁, h₄, h₂, h₃⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨h₁, h₂.trans hDP, h₃, h₄⟩, h₂⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (centers P) (fun i => D < i.1)
    (fun i => ∫ x in fareyCell P i, F x)
  rw [hlo] at hsplit
  rw [hminor, hall, ← hsplit]
  have hsum : ∀ i ∈ centers D, (∫ x in A i, F x) - (∫ x in fareyCell P i, F x) =
      ∫ x in excess T H (fareyCell P) i, F x := by
    intro i hi
    have hiP : i ∈ centers P := by
      rw [centers_eq_grh] at hi ⊢
      exact GoldbachGRHArcs.centers_mono hDP hi
    exact (setIntegral_sdiff (measurable_fareyCell P i) (hFint.mono_set inter_subset_right)
      (fareyCell_subset_wide hT hScale hiP)).symm
  rw [show ∀ (a b c : ℂ), a - (a + b - c) = c - b from fun a b c => by abel,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hsum

/-- Replacing the true outer-arc integral by the sum over the high-denominator
    cells costs only the low-denominator clipping error. -/
theorem outerIntegral_farey_approx (T : ℕ) (hT : 0 < T) (hD : 0 < cutoff T)
    (hBudget : 2 * (256 * cutoff T * (Nat.log 2 (T + 2)) ^ 2) * cutoff T < T)
    (K : ℝ) :
    let D := cutoff T
    let R := GoldbachGRHBudget.narrow T
    let H := 256 * D * R
    let P := T / H + 1
    let F := fun x => GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)
    (∑ i ∈ GoldbachGRHArcs.centers D, ∫ x in GoldbachGRHArcs.cell T R H i,
      ‖GoldbachFourthMoment.primeSum T x - GoldbachGRHModel.model T i x‖ ^ 2)
      ≤ K * (T : ℝ) / (Real.log T) ^ 2 →
    ‖(∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i, F x) -
        (∫ x in (0 : ℝ)..1, ((GoldbachGRHArcs.cap T D H)ᶜ).indicator F x)‖ ≤
      2 * (K * (T : ℝ) / (Real.log T) ^ 2) +
      576 * (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 6) := by
  intro D R H P F hError
  have hR : 0 < R := pow_pos (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ T + 2)) _
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨hP, hDP, _, _⟩ := order_scales hD hR hBudget
  have hPP : 0 < P := Nat.succ_pos _
  have hs : T < H * P := Nat.lt_mul_div_succ T hH
  have hs' : T ≤ (P + 1) * H := by
    calc
      T ≤ H * P := hs.le
      _ = P * H := Nat.mul_comm _ _
      _ ≤ (P + 1) * H := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hF : Continuous F := by
    unfold F GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase E
    fun_prop
  have hCore : ∀ i ∈ GoldbachGRHArcs.centers D, ∀ x ∈ Ioc (0 : ℝ) 1,
      |x - center i| < innerRadius P i.1 → x ∈ fareyCell P i := by
    intro i hi x hx hd
    apply fareyCell_core _ hx hd
    rw [centers_eq_grh]
    exact GoldbachGRHArcs.centers_mono hDP hi
  have hind :
      (∫ x in (0 : ℝ)..1, ((GoldbachGRHArcs.cap T D H)ᶜ).indicator F x) =
        ∫ x in Ioc (0 : ℝ) 1 \ GoldbachGRHArcs.cap T D H, F x := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_indicator (GoldbachGRHArcs.measurable_cap T D H).compl,
      Set.sdiff_eq, inter_comm]
  rw [hind, trueIntegral_on_farey_complement T H D P F hF hT hPP hDP hs' hBudget]
  exact clipping_bound_for_primeSum T (fareyCell P) hT hD hBudget K
    (fun i _ => measurable_fareyCell P i) hCore hError

private theorem distance_eq_linear {P : ℕ} {i : ℕ × ℕ} (hi : i ∈ centers P) (x : ℝ) :
    distance i x = |(i.1 : ℝ) * x - (i.2 : ℝ)| := by
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  unfold distance center
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
  congr 1
  field_simp

/-- For two reduced fractions of determinant one whose denominators sum to
    more than the order, their mediant is the boundary between the cells.
    No third center minimizes the weighted distance between the fractions. -/
theorem fareyCell_mediant {P : ℕ} {i j : ℕ × ℕ} (hi : i ∈ centers P)
    (hj : j ∈ centers P) (hdet : (j.2 : ℤ) * i.1 - (i.2 : ℤ) * j.1 = 1)
    (horder : P < i.1 + j.1) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hix : center i < x) (hxj : x < center j) :
    let b := ((i.2 : ℝ) + j.2) / ((i.1 : ℝ) + j.1)
    (x ∈ fareyCell P i ↔ x ≤ b) ∧ (x ∈ fareyCell P j ↔ b < x) := by
  intro b
  have hqi : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have hqj : (0 : ℝ) < j.1 := by exact_mod_cast (center_bounds hj).1
  have hcc := hix.trans hxj
  let L := (i.1 : ℝ) * x - i.2
  let R := (j.2 : ℝ) - j.1 * x
  have hL : 0 < L := by
    unfold center at hix
    have h := (div_lt_iff₀ hqi).1 hix
    dsimp [L]
    nlinarith only [h]
  have hR : 0 < R := by
    unfold center at hxj
    have h := (lt_div_iff₀ hqj).1 hxj
    dsimp [R]
    nlinarith only [h]
  have hiL : distance i x = L := (distance_eq_linear hi x).trans (abs_of_pos hL)
  have hjR : distance j x = R := by
    rw [distance_eq_linear hj, ← abs_neg, neg_sub, abs_of_pos hR]
  have hLR : L ≤ R ↔ x ≤ b := by
    rw [show b = ((i.2 : ℝ) + j.2) / ((i.1 : ℝ) + j.1) from rfl,
      le_div_iff₀ (add_pos hqi hqj)]
    dsimp only [L, R]
    constructor <;> intro h <;> nlinarith only [h]
  have hother (k : ℕ × ℕ) (hk : k ∈ centers P) (hki : k ≠ i) (hkj : k ≠ j) :
      L < distance k x ∧ R < distance k x := by
    let m : ℤ := (j.2 : ℤ) * k.1 - (j.1 : ℤ) * k.2
    let n : ℤ := (i.1 : ℤ) * k.2 - (i.2 : ℤ) * k.1
    have hv : (k.1 : ℤ) = m * (i.1 : ℤ) + n * (j.1 : ℤ) := by
      calc
        _ = (k.1 : ℤ) * ((j.2 : ℤ) * i.1 - (i.2 : ℤ) * j.1) := by rw [hdet, mul_one]
        _ = _ := by dsimp [m, n]; ring
    have ha : (k.2 : ℤ) = m * (i.2 : ℤ) + n * (j.2 : ℤ) := by
      calc
        _ = (k.2 : ℤ) * ((j.2 : ℤ) * i.1 - (i.2 : ℤ) * j.1) := by rw [hdet, mul_one]
        _ = _ := by dsimp [m, n]; ring
    have hkq : (0 : ℝ) < k.1 := by exact_mod_cast (center_bounds hk).1
    have hmk : m ≠ 0 := by
      intro hz
      have hvR : (k.1 : ℝ) = (n : ℝ) * j.1 := by
        exact_mod_cast (show (k.1 : ℤ) = n * j.1 by simpa [hz] using hv)
      have haR : (k.2 : ℝ) = (n : ℝ) * j.2 := by
        exact_mod_cast (show (k.2 : ℤ) = n * j.2 by simpa [hz] using ha)
      have he : center k = center j := by
        unfold center
        apply (div_eq_div_iff hkq.ne' hqj.ne').2
        rw [hvR, haR]
        ring
      have hsep := separation hk hj hkj
      rw [he, sub_self, abs_zero, mul_zero] at hsep
      norm_num at hsep
    have hnk : n ≠ 0 := by
      intro hz
      have hvR : (k.1 : ℝ) = (m : ℝ) * i.1 := by
        exact_mod_cast (show (k.1 : ℤ) = m * i.1 by simpa [hz] using hv)
      have haR : (k.2 : ℝ) = (m : ℝ) * i.2 := by
        exact_mod_cast (show (k.2 : ℤ) = m * i.2 by simpa [hz] using ha)
      have he : center k = center i := by
        unfold center
        apply (div_eq_div_iff hkq.ne' hqi.ne').2
        rw [hvR, haR]
        ring
      have hsep := separation hk hi hki
      rw [he, sub_self, abs_zero, mul_zero] at hsep
      norm_num at hsep
    have hvR : (k.1 : ℝ) = (m : ℝ) * i.1 + (n : ℝ) * j.1 := by exact_mod_cast hv
    have haR : (k.2 : ℝ) = (m : ℝ) * i.2 + (n : ℝ) * j.2 := by exact_mod_cast ha
    have hlin : distance k x = |(m : ℝ) * L - (n : ℝ) * R| := by
      rw [distance_eq_linear hk, hvR, haR]
      dsimp [L, R]
      congr 1
      ring
    rcases lt_or_gt_of_ne hmk with hm | hm <;> rcases lt_or_gt_of_ne hnk with hn | hn
    · have hmR : (m : ℝ) < 0 := by exact_mod_cast hm
      have hnR : (n : ℝ) < 0 := by exact_mod_cast hn
      linarith only [hkq, hvR, mul_neg_of_neg_of_pos hmR hqi, mul_neg_of_neg_of_pos hnR hqj]
    · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hmL := mul_le_mul_of_nonneg_right hmR hL.le
      have hnR' := mul_le_mul_of_nonneg_right hnR hR.le
      have hbound := neg_le_abs ((m : ℝ) * L - (n : ℝ) * R)
      rw [hlin]
      constructor <;> linarith only [hmL, hnR', hbound, hL, hR]
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hmL := mul_le_mul_of_nonneg_right hmR hL.le
      have hnR' := mul_le_mul_of_nonneg_right hnR hR.le
      have hbound := le_abs_self ((m : ℝ) * L - (n : ℝ) * R)
      rw [hlin]
      constructor <;> linarith only [hmL, hnR', hbound, hL, hR]
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hqki : (k.1 : ℝ) ≤ P := by exact_mod_cast (center_bounds hk).2
      have hp : (P : ℝ) < (i.1 : ℝ) + j.1 := by exact_mod_cast horder
      linarith only [hvR, hqki, hp, mul_le_mul_of_nonneg_right hmR hqi.le,
        mul_le_mul_of_nonneg_right hnR hqj.le]
  constructor
  · constructor
    · intro h
      apply hLR.1
      simpa only [hiL, hjR] using (h.2 j hj).1
    · intro h
      refine ⟨hx, fun k hk => ?_⟩
      by_cases hki : k = i
      · subst k
        exact ⟨le_rfl, fun _ => le_rfl⟩
      by_cases hkj : k = j
      · subst k
        rw [hiL, hjR]
        exact ⟨hLR.2 h, fun _ => hcc.le⟩
      rw [hiL]
      have h := (hother k hk hki hkj).1
      exact ⟨h.le, fun he => (h.ne he).elim⟩
  · constructor
    · intro h
      apply lt_of_not_ge
      intro hxb
      have hlr := hLR.2 hxb
      have ⟨h₁, h₂⟩ := h.2 i hi
      rw [hjR, hiL] at h₁ h₂
      exact hcc.not_ge (h₂ (le_antisymm h₁ hlr))
    · intro h
      refine ⟨hx, fun k hk => ?_⟩
      by_cases hkj : k = j
      · subst k
        exact ⟨le_rfl, fun _ => le_rfl⟩
      by_cases hki : k = i
      · subst k
        rw [hjR, hiL]
        have hrl := lt_of_not_ge (fun hlr => h.not_ge (hLR.1 hlr))
        exact ⟨hrl.le, fun he => (hrl.ne he).elim⟩
      rw [hjR]
      have h := (hother k hk hki hkj).2
      exact ⟨h.le, fun he => (h.ne he).elim⟩

/-- The right neighbor denominator is the representative in `(P - q, P]`
    of the negative inverse of the center numerator modulo `q`.
    The Bézout construction is adapted from `GrimmeltLogEndpoint.lean`. -/
theorem exists_right_neighbor {P : ℕ} {i : ℕ × ℕ} (hi : i ∈ centers P)
    (hproper : i.2 < i.1) :
    ∃ j ∈ centers P, P < i.1 + j.1 ∧ (j.2 : ℤ) * i.1 - (i.2 : ℤ) * j.1 = 1 ∧
      (i.2 : ℤ) * j.1 ≡ -1 [ZMOD i.1] := by
  obtain ⟨hpositive, hsmall, _, hcop⟩ :=
    GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hi)
  let q := i.1
  let a := i.2
  have hq : (0 : ℤ) < q := by exact_mod_cast hpositive
  have hqP : (q : ℤ) ≤ P := by exact_mod_cast hsmall
  have ha : (0 : ℤ) ≤ a := by positivity
  have haq : (a : ℤ) + 1 ≤ q := by exact_mod_cast hproper
  have hbez : (a : ℤ) * Nat.gcdA a q + (q : ℤ) * Nat.gcdB a q = 1 := by
    have h := Nat.gcd_eq_gcd_ab a q
    have hcop' : a.Coprime q := hcop
    rw [hcop'.gcd_eq_one] at h
    exact h.symm
  let r₀ : ℤ := -Nat.gcdA a q
  let b₀ : ℤ := Nat.gcdB a q
  let t : ℤ := ((P : ℤ) - r₀) / q
  let r : ℤ := r₀ + t * q
  let b : ℤ := b₀ + t * a
  have hdet : b * (q : ℤ) - (a : ℤ) * r = 1 := by
    dsimp [b, r, b₀, r₀]
    linear_combination hbez
  have hrem : (P : ℤ) - r = ((P : ℤ) - r₀) % q := by
    have h := Int.mul_ediv_add_emod ((P : ℤ) - r₀) q
    dsimp [r, t]
    linarith only [h]
  have hlo := Int.emod_nonneg ((P : ℤ) - r₀) hq.ne'
  have hhi := Int.emod_lt_of_pos ((P : ℤ) - r₀) hq
  have hr : 0 < r := by linarith only [hhi, hrem, hqP]
  have hrP : r ≤ P := by linarith only [hlo, hrem]
  have hpqr : (P : ℤ) < (q : ℤ) + r := by linarith only [hhi, hrem]
  have hb : 0 < b := by
    have h := mul_nonneg ha hr.le
    by_contra! hneg
    linarith only [hdet, h, mul_nonpos_of_nonpos_of_nonneg hneg hq.le]
  have hbr : b ≤ r := by
    have h := mul_le_mul_of_nonneg_right haq hr.le
    have hrOne : (1 : ℤ) ≤ r := by omega
    by_contra! hneg
    linarith only [hdet, h, hrOne, mul_lt_mul_of_pos_right hneg hq]
  let j : ℕ × ℕ := (r.toNat, b.toNat)
  have hrj : (j.1 : ℤ) = r := Int.toNat_of_nonneg hr.le
  have hbj : (j.2 : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hc : j.2.Coprime j.1 := by
    refine Nat.coprime_of_dvd fun p hp hp₂ hp₁ => ?_
    have h₁ : (p : ℤ) ∣ r := by rw [← hrj]; exact_mod_cast hp₁
    have h₂ : (p : ℤ) ∣ b := by rw [← hbj]; exact_mod_cast hp₂
    have h := dvd_sub (dvd_mul_of_dvd_left h₂ (q : ℤ)) (dvd_mul_of_dvd_right h₁ (a : ℤ))
    rw [hdet] at h
    exact hp.not_dvd_one (by exact_mod_cast h)
  have hR : (0 : ℕ) < j.1 := by exact_mod_cast (hrj.symm ▸ hr)
  have hQ : j.1 ≤ P := by exact_mod_cast (hrj.symm ▸ hrP)
  have hB : j.2 ≤ j.1 := by exact_mod_cast (hrj.symm ▸ hbj.symm ▸ hbr)
  have hD : P < q + j.1 := by exact_mod_cast (hrj.symm ▸ hpqr)
  refine ⟨j, ?_, hD, ?_, ?_⟩
  · rw [centers_eq_grh, GoldbachGRHArcs.mem_centers]
    exact ⟨hR, hQ, hB, hc⟩
  · rw [hrj, hbj]
    exact hdet
  · rw [hrj, Int.modEq_iff_dvd]
    change (q : ℤ) ∣ -1 - (a : ℤ) * r
    refine ⟨-b, ?_⟩
    linarith only [hdet]

/-- Reflection across the midpoint gives the left neighbor and the positive
    inverse congruence. -/
theorem exists_left_neighbor {P : ℕ} {i : ℕ × ℕ} (hi : i ∈ centers P)
    (hproper : 0 < i.2) :
    ∃ j ∈ centers P, P < i.1 + j.1 ∧ (i.2 : ℤ) * j.1 - (j.2 : ℤ) * i.1 = 1 ∧
      (i.2 : ℤ) * j.1 ≡ 1 [ZMOD i.1] := by
  have hreflect {u : ℕ × ℕ} (hu : u ∈ centers P) :
      (u.1, u.1 - u.2) ∈ centers P := by
    obtain ⟨hq, hP, ha, hc⟩ := GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hu)
    rw [centers_eq_grh, GoldbachGRHArcs.mem_centers]
    exact ⟨hq, hP, Nat.sub_le .., (Nat.coprime_self_sub_left ha).2 hc⟩
  obtain ⟨_, _, ha, _⟩ := GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hi)
  have hi' : (i.1, i.1 - i.2).2 < (i.1, i.1 - i.2).1 := by
    change i.1 - i.2 < i.1
    omega
  obtain ⟨k, hk, hden, hdet, _⟩ := exists_right_neighbor (hreflect hi) hi'
  obtain ⟨_, _, hka, _⟩ := GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hk)
  let j : ℕ × ℕ := (k.1, k.1 - k.2)
  have hdet' : (i.2 : ℤ) * j.1 - (j.2 : ℤ) * i.1 = 1 := by
    change (i.2 : ℤ) * k.1 - ((k.1 - k.2 : ℕ) : ℤ) * i.1 = 1
    change (k.2 : ℤ) * i.1 - ((i.1 - i.2 : ℕ) : ℤ) * k.1 = 1 at hdet
    rw [Nat.cast_sub ha] at hdet
    rw [Nat.cast_sub hka]
    linear_combination hdet
  refine ⟨j, hreflect hk, hden, hdet', ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-(j.2 : ℤ), ?_⟩
  linarith only [hdet']

/-- The right mediant's distance is determined by the two denominators. -/
theorem mediant_sub_center {P : ℕ} {i j : ℕ × ℕ} (hi : i ∈ centers P)
    (hj : j ∈ centers P) (hdet : (j.2 : ℤ) * i.1 - (i.2 : ℤ) * j.1 = 1) :
    ((i.2 : ℝ) + j.2) / ((i.1 : ℝ) + j.1) - center i =
      1 / ((i.1 : ℝ) * ((i.1 : ℝ) + j.1)) := by
  have hiR : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have hjR : (0 : ℝ) < j.1 := by exact_mod_cast (center_bounds hj).1
  have hdetR : (j.2 : ℝ) * i.1 - (i.2 : ℝ) * j.1 = 1 := by exact_mod_cast hdet
  unfold center
  field_simp [hiR.ne', (add_pos hiR hjR).ne']
  linarith only [hdetR]

/-- The cost of moving a single Farey endpoint in the signed principal model.
    This controls the variation when neighboring denominators are enumerated
    in the order used in an incomplete reciprocal sum. -/
theorem farey_kernel_endpoint_variation (T P q : ℕ) (hP : 2 ≤ P)
    (hq : 0 < q) (hqP : q ≤ P) (s : ℝ) (hs : |s| = 1) (r₁ r₂ : ℝ)
    (h₁ : (P : ℝ) - q ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ P) :
    let β (r : ℝ) := 1 / ((q : ℝ) * ((q : ℝ) + r))
    ‖∫ t in β r₂..β r₁, GoldbachGRHKernel.kernel T (s * t) ^ 2 * E (-(T : ℝ) * (s * t))‖ ≤
      (q : ℝ) * (r₂ - r₁) := by
  intro β
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hpR : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hqPR : (q : ℝ) ≤ P := by exact_mod_cast hqP
  have hpr₁ : (P : ℝ) ≤ q + r₁ := by linarith
  have hpr₂ : (P : ℝ) ≤ q + r₂ := by linarith
  have hpos₁ : 0 < (q : ℝ) + r₁ := by linarith
  have hpos₂ : 0 < (q : ℝ) + r₂ := by linarith
  have hβ₁ : 0 < β r₁ := by dsimp [β]; positivity
  have hβ₂ : 0 < β r₂ := by dsimp [β]; positivity
  have hβ : β r₂ ≤ β r₁ := by
    apply one_div_le_one_div_of_le (mul_pos hq₀ hpos₁)
    exact mul_le_mul_of_nonneg_left (by linarith) hq₀.le
  have hβhalf : β r₁ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    nlinarith only [mul_le_mul_of_nonneg_left hpr₁ hq₀.le,
      mul_le_mul_of_nonneg_left hpR hq₀.le, hqR]
  let U := ((q : ℝ) * ((q : ℝ) + r₂)) / 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hnorm (t : ℝ) (ht : t ∈ Set.uIoc (β r₂) (β r₁)) :
      ‖GoldbachGRHKernel.kernel T (s * t) ^ 2 * E (-(T : ℝ) * (s * t))‖ ≤ U ^ 2 := by
    rw [Set.uIoc_of_le hβ] at ht
    have ht₀ : 0 < t := hβ₂.trans ht.1
    have hast : |s * t| = t := by rw [abs_mul, hs, abs_of_pos ht₀, one_mul]
    have hst : s * t ≠ 0 := by intro h; rw [h, abs_zero] at hast; linarith
    have hK := expSum_norm_le_inv (T + 1) (s * t) hst
      (by simpa only [hast] using ht.2.trans hβhalf)
    change ‖∑ k ∈ Finset.Icc 1 (T + 1), E ((k : ℝ) * (s * t))‖ ≤ _ at hK
    rw [kernel_translate, norm_mul, show ‖E (s * t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      one_mul, hast] at hK
    have hkernel : ‖GoldbachGRHKernel.kernel T (s * t)‖ ≤ U := by
      rw [GoldbachGRHKernel.kernel_eq_sum]
      change ‖∑ k ∈ Finset.range (T + 1), E ((k : ℝ) * (s * t))‖ ≤ U
      refine hK.trans ((one_div_le_one_div_of_le (by positivity : 0 < 2 * β r₂)
        (mul_le_mul_of_nonneg_left ht.1.le (by norm_num))).trans_eq ?_)
      dsimp [β, U]
      field_simp
    rw [norm_mul, norm_pow, show ‖E (-(T : ℝ) * (s * t))‖ = 1 from
      Complex.norm_exp_ofReal_mul_I _, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hkernel 2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hnorm).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hβ)]
  have hcancel : U ^ 2 * (β r₁ - β r₂) =
      ((q : ℝ) * (r₂ - r₁)) * (((q : ℝ) + r₂) / (4 * ((q : ℝ) + r₁))) := by
    dsimp [U, β]
    field_simp [hq₀.ne', hpos₁.ne', hpos₂.ne']
    ring
  have hratio : ((q : ℝ) + r₂) / (4 * ((q : ℝ) + r₁)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((q : ℝ) + r₁))).2
    linarith only [hpr₁, hqPR, h₂, hpR]
  rw [hcancel]
  exact mul_le_of_le_one_right (by positivity) hratio

private theorem center_gap {P : ℕ} {i j : ℕ × ℕ} (hi : i ∈ centers P)
    (hj : j ∈ centers P) (hdet : (j.2 : ℤ) * i.1 - (i.2 : ℤ) * j.1 = 1) :
    center j - center i = 1 / ((i.1 : ℝ) * j.1) := by
  have hiR : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have hjR : (0 : ℝ) < j.1 := by exact_mod_cast (center_bounds hj).1
  have hdetR : (j.2 : ℝ) * i.1 - (i.2 : ℝ) * j.1 = 1 := by exact_mod_cast hdet
  unfold center
  field_simp [hiR.ne', hjR.ne']
  linarith only [hdetR]

/-- An interior Farey cell is exactly the interval cut out by the two neighbors.
    This equality uses the same half-open convention as the integral partition. -/
theorem fareyCell_eq_interval {P : ℕ} {l i r : ℕ × ℕ} (hl : l ∈ centers P)
    (hi : i ∈ centers P) (hr : r ∈ centers P)
    (hld : (i.2 : ℤ) * l.1 - (l.2 : ℤ) * i.1 = 1)
    (hrd : (r.2 : ℤ) * i.1 - (i.2 : ℤ) * r.1 = 1)
    (hlo : P < l.1 + i.1) (hro : P < i.1 + r.1) :
    fareyCell P i =
      Ioc (center i - 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + l.1)))
        (center i + 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + r.1))) := by
  let b (a j : ℕ × ℕ) : ℝ := ((a.2 : ℝ) + j.2) / ((a.1 : ℝ) + j.1)
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have hlq : (0 : ℝ) < l.1 := by exact_mod_cast (center_bounds hl).1
  have hrq : (0 : ℝ) < r.1 := by exact_mod_cast (center_bounds hr).1
  have hLle : (l.1 : ℝ) ≤ P := by exact_mod_cast (center_bounds hl).2
  have hRle : (r.1 : ℝ) ≤ P := by exact_mod_cast (center_bounds hr).2
  have hleft := center_gap hl hi hld
  have hright := center_gap hi hr hrd
  have hβl : center i - b l i = 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + l.1)) := by
    have h := mediant_sub_center hl hi hld
    change b l i - center l = _ at h
    calc
      center i - b l i = 1 / ((l.1 : ℝ) * i.1) - 1 / ((l.1 : ℝ) * ((l.1 : ℝ) + i.1)) := by
        linarith only [hleft, h]
      _ = _ := by
        field_simp [hlq.ne', hq.ne', (add_pos hlq hq).ne', (add_pos hq hlq).ne']
        ring
  have hβr : b i r - center i = 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + r.1)) :=
    mediant_sub_center hi hr hrd
  have hc₁ : center l < b l i := by
    have h := mediant_sub_center hl hi hld
    change b l i - center l = _ at h
    linarith only [h, show (0 : ℝ) < 1 / ((l.1 : ℝ) * ((l.1 : ℝ) + i.1)) by positivity]
  have hc₂ : b l i < center i :=
    sub_pos.mp (hβl.symm ▸ (by positivity : (0 : ℝ) < 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + l.1))))
  have hc₃ : center i < b i r :=
    sub_pos.mp (hβr.symm ▸ (by positivity : (0 : ℝ) < 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + r.1))))
  have hc₄ : b i r < center r := by
    have hl' : 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + r.1)) < 1 / ((i.1 : ℝ) * r.1) :=
      one_div_lt_one_div_of_lt (mul_pos hq hrq)
        (mul_lt_mul_of_pos_left (by linarith) hq)
    linarith only [hright, hβr, hl']
  have hz : 0 ≤ center l := by unfold center; positivity
  have ho : center r ≤ 1 := by
    obtain ⟨_, _, h, _⟩ := GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hr)
    exact (div_le_one hrq).2 (by exact_mod_cast h)
  have hbetween {x : ℝ} (hx : x ∈ fareyCell P i) : center l < x ∧ x < center r := by
    have hb := fareyCell_outer hi hx
    have hbl : 1 / ((i.1 : ℝ) * ((P : ℝ) + 1)) < 1 / ((l.1 : ℝ) * i.1) := by
      rw [mul_comm (l.1 : ℝ)]
      exact one_div_lt_one_div_of_lt (mul_pos hq hlq)
        (mul_lt_mul_of_pos_left (by linarith) hq)
    have hbr : 1 / ((i.1 : ℝ) * ((P : ℝ) + 1)) < 1 / ((i.1 : ℝ) * r.1) :=
      one_div_lt_one_div_of_lt (mul_pos hq hrq)
        (mul_lt_mul_of_pos_left (by linarith) hq)
    have habs := abs_le.mp hb
    constructor <;> linarith only [hleft, hright, hbl, hbr, habs.1, habs.2]
  rw [show center i - 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + l.1)) = b l i by linarith only [hβl],
    show center i + 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + r.1)) = b i r by linarith only [hβr]]
  ext x
  constructor
  · intro hx
    obtain ⟨hxl, hxr⟩ := hbetween hx
    rcases lt_trichotomy x (center i) with h | rfl | h
    · have h' := (fareyCell_mediant hl hi hld hlo hx.1 hxl h).2.mp hx
      exact ⟨h', h.le.trans hc₃.le⟩
    · exact ⟨hc₂, hc₃.le⟩
    · have h' := (fareyCell_mediant hi hr hrd hro hx.1 h hxr).1.mp hx
      exact ⟨hc₂.trans h, h'⟩
  · intro hx
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hz.trans_lt (hc₁.trans hx.1), hx.2.trans (hc₄.le.trans ho)⟩
    rcases lt_trichotomy x (center i) with h | rfl | h
    · exact (fareyCell_mediant hl hi hld hlo hx' (hc₁.trans hx.1) h).2.mpr hx.1
    · refine fareyCell_core hi hx' ?_
      rw [sub_self, abs_zero]
      unfold innerRadius
      positivity
    · exact (fareyCell_mediant hi hr hrd hro hx' h (hx.2.trans_lt hc₄)).1.mpr hx.2

noncomputable def endpointWeight (T q : ℕ) (r s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 / ((q : ℝ) * ((q : ℝ) + r))),
    GoldbachGRHKernel.kernel T (s * t) ^ 2 * E (-(T : ℝ) * (s * t))

/-- A cell's signed principal-model integral factors into its rational phase
    and two endpoint weights that depend only on the denominator pair. -/
theorem integral_model_sq_fareyCell {T P : ℕ} {l i r : ℕ × ℕ} (hl : l ∈ centers P)
    (hi : i ∈ centers P) (hr : r ∈ centers P)
    (hld : (i.2 : ℤ) * l.1 - (l.2 : ℤ) * i.1 = 1)
    (hrd : (r.2 : ℤ) * i.1 - (i.2 : ℤ) * r.1 = 1)
    (hlo : P < l.1 + i.1) (hro : P < i.1 + r.1) :
    (∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)) =
      ((ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)) ^ 2 *
        E (-(T : ℝ) * center i) *
          (endpointWeight T i.1 l.1 (-1) + endpointWeight T i.1 r.1 1) := by
  let c := center i
  let β (q' : ℕ) : ℝ := 1 / ((i.1 : ℝ) * ((i.1 : ℝ) + q'))
  let f : ℝ → ℂ := fun t => GoldbachGRHKernel.kernel T t ^ 2 * E (-(T : ℝ) * t)
  let A := ((ArithmeticFunction.moebius i.1 : ℂ) / (i.1.totient : ℂ)) ^ 2 *
    E (-(T : ℝ) * c)
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (center_bounds hi).1
  have hβ (j : ℕ) : 0 < β j := by dsimp [β]; positivity
  have hab : c - β l.1 ≤ c + β r.1 := by linarith only [hβ l.1, hβ r.1]
  rw [fareyCell_eq_interval hl hi hr hld hrd hlo hro]
  change (∫ x in Ioc (c - β l.1) (c + β r.1),
    GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)) = _
  rw [← intervalIntegral.integral_of_le hab]
  have hpoint (x : ℝ) : GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x) =
      A * f (x - c) := by
    unfold GoldbachGRHModel.model
    change (_ * GoldbachGRHKernel.kernel T (x - c)) ^ 2 * E (-(T : ℝ) * x) = _
    rw [show -(T : ℝ) * x = -(T : ℝ) * c + -(T : ℝ) * (x - c) by ring,
      Conjectures.Goldbach.ArcCoefficientSum.phase_add]
    dsimp [A, f]
    ring
  have hEq : (fun x => GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)) =
      (fun x => A * f (x - c)) := funext hpoint
  rw [hEq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  have hsub : c - β l.1 - c = -β l.1 := by ring
  have hadd : c + β r.1 - c = β r.1 := by ring
  rw [hsub, hadd]
  have hf : Continuous f :=
    (GoldbachGRHKernel.kernel_continuous T).pow 2 |>.mul (by unfold E; fun_prop)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-β l.1) 0) (hf.intervalIntegrable 0 (β r.1))
  rw [← hs]
  have hneg : (∫ t in (-β l.1)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..(β l.1), f (-t) := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := β l.1)).symm
  rw [hneg]
  change A * ((∫ t in (0 : ℝ)..(β l.1), f (-t)) + ∫ t in (0 : ℝ)..(β r.1), f t) =
    A * (endpointWeight T i.1 l.1 (-1) + endpointWeight T i.1 r.1 1)
  apply congrArg (fun z : ℂ => A * z)
  simp only [endpointWeight, β, f, neg_one_mul, one_mul]

/-- Subtract the symmetric baseline at neighbor denominator `P`. A bound
    for all prefixes of the reciprocal phases then pays at most `q² B`
    for one side of the resulting numerator-dependent correction. -/
theorem endpoint_correction_bound (T P q : ℕ) (hP : 2 ≤ P)
    (hq : 0 < q) (hqP : q ≤ P) (s : ℝ) (hs : |s| = 1)
    (z : ℕ → ℂ) (B : ℝ) (hB : ∀ k ≤ q, ‖∑ j ∈ Finset.range k, z j‖ ≤ B) :
    ‖∑ k ∈ Finset.range q, z k *
      (endpointWeight T q ((P : ℝ) - q + 1 + k) s - endpointWeight T q P s)‖ ≤
      B * (q : ℝ) ^ 2 := by
  let r (k : ℕ) : ℝ := (P : ℝ) - q + 1 + k
  let w (k : ℕ) : ℂ := endpointWeight T q (r k) s - endpointWeight T q P s
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hlast : w (q - 1) = 0 := by
    have hr : r (q - 1) = (P : ℝ) := by
      dsimp [r]
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      ring
    simp [w, hr]
  have hvar (k : ℕ) (hk : k ∈ Finset.range (q - 1)) :
      ‖w (k + 1) - w k‖ ≤ (q : ℝ) := by
    have hku : k + 1 + 1 ≤ q := by have := Finset.mem_range.mp hk; omega
    have hcast : (k : ℝ) + 1 + 1 ≤ q := by exact_mod_cast hku
    have hr1 : (P : ℝ) - q ≤ r k := by
      dsimp [r]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hrstep : r (k + 1) = r k + 1 := by dsimp [r]; push_cast; ring
    have hr2 : r (k + 1) ≤ P := by rw [hrstep]; dsimp [r]; linarith only [hcast]
    have hr12 : r k ≤ r (k + 1) := by linarith only [hrstep]
    have hb := farey_kernel_endpoint_variation T P q hP hq hqP s hs (r k) (r (k + 1)) hr1 hr12 hr2
    have he : r (k + 1) - r k = 1 := by linarith only [hrstep]
    dsimp only at hb
    rw [he, mul_one] at hb
    have hfun : Continuous (fun t : ℝ => GoldbachGRHKernel.kernel T (s * t) ^ 2 *
        E (-(T : ℝ) * (s * t))) := by
      apply Continuous.mul
      · exact ((GoldbachGRHKernel.kernel_continuous T).comp (by fun_prop)).pow 2
      · unfold E
        fun_prop
    change ‖endpointWeight T q (r (k + 1)) s - endpointWeight T q P s -
      (endpointWeight T q (r k) s - endpointWeight T q P s)‖ ≤ _
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    unfold endpointWeight
    rw [intervalIntegral.integral_interval_sub_left
      (hfun.intervalIntegrable (μ := volume) _ _) (hfun.intervalIntegrable _ _)]
    exact hb
  change ‖∑ k ∈ Finset.range q, z k * w k‖ ≤ _
  have hparts := Finset.sum_range_by_parts' z w q
  simp only [smul_eq_mul] at hparts
  rw [hparts, hlast, mul_zero, zero_sub, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (q - 1), B * (q : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hku : k + 1 ≤ q := by have := Finset.mem_range.mp hk; omega
      rw [norm_mul]
      exact mul_le_mul (hB _ hku) (hvar _ hk) (norm_nonneg _) hBn
    _ = ((q - 1 : ℕ) : ℝ) * (B * q) := by simp [nsmul_eq_mul]
    _ ≤ B * (q : ℝ) ^ 2 := by
      have hq' : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      have hm := mul_le_mul_of_nonneg_right hq' (show 0 ≤ B * (q : ℝ) by positivity)
      nlinarith only [hm]

/-- A determinant-one endpoint congruence converts the rational phase to a
    reciprocal phase. The sign is positive for the left neighbor and negative
    for the right neighbor, before multiplying by the Fourier frequency. -/
theorem phase_eq_reciprocal (T q a r : ℕ) [NeZero q] (sign : ℤ)
    (hSign : sign = 1 ∨ sign = -1) (hMod : (a : ℤ) * r ≡ sign [ZMOD q]) :
    IsUnit (r : ZMod q) ∧
      E (-(T : ℝ) * ((a : ℝ) / q)) =
        ZMod.stdAddChar (((-(T : ℤ) * sign : ℤ) : ZMod q) * (r : ZMod q)⁻¹) := by
  have hProd : (a : ZMod q) * (r : ZMod q) = (sign : ZMod q) := by
    have h := (ZMod.intCast_eq_intCast_iff ((a : ℤ) * r) sign q).2 hMod
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  have hUnit : IsUnit (r : ZMod q) := by
    apply ((Commute.all (a : ZMod q) (r : ZMod q)).isUnit_mul_iff.mp _).2
    rw [hProd]
    rcases hSign with he | he
    · simp [he]
    · simpa only [he, Int.cast_neg, Int.cast_one] using (isUnit_one (M := ZMod q)).neg
  have hInverse : (a : ZMod q) = (sign : ZMod q) * (r : ZMod q)⁻¹ := calc
    _ = (a : ZMod q) * ((r : ZMod q) * (r : ZMod q)⁻¹) := by
      rw [ZMod.mul_inv_of_unit _ hUnit, mul_one]
    _ = _ := by rw [← mul_assoc, hProd]
  refine ⟨hUnit, ?_⟩
  have hChar : E (-(T : ℝ) * ((a : ℝ) / q)) =
      ZMod.stdAddChar ((-(T : ℤ) * a : ℤ) : ZMod q) := by
    rw [ZMod.stdAddChar_coe]
    unfold E
    push_cast
    congr 1
    ring
  rw [hChar]
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  rw [mul_assoc, ← hInverse]

private theorem inverse_unit {q : ℕ} {u : ZMod q} (hu : IsUnit u) : IsUnit u⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  rw [ZMod.inv_coe_unit]
  exact (v⁻¹).isUnit

private theorem signed_reciprocal_involutive {q : ℕ} (s u : ZMod q)
    (hs : IsUnit s) (hu : IsUnit u) : s * (s * u⁻¹)⁻¹ = u := by
  let v := s * u⁻¹
  have hv : IsUnit v := hs.mul (inverse_unit hu)
  have he : u * v = s := by
    calc
      _ = s * (u * u⁻¹) := by dsimp [v]; ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]
  change s * v⁻¹ = u
  rw [← he, mul_assoc, ZMod.mul_inv_of_unit _ hv, mul_one]

noncomputable def neighborIndex (q A : ℕ) (s : ZMod q) (a : ℕ) : ℕ :=
  (s * (a : ZMod q)⁻¹ - (A : ZMod q)).val

noncomputable def reciprocalRow (q : ℕ) [NeZero q] (A : ℕ) (d : ℤ) (k : ℕ) : ℂ := by
  classical
  exact if IsUnit ((A : ZMod q) + (k : ZMod q)) then
    ZMod.stdAddChar ((d : ZMod q) * ((A : ZMod q) + (k : ZMod q))⁻¹)
  else 0

/-- Enumerating the numerator by its neighbor denominator gives a full length
    reciprocal row, with the nonunits filled by zero. -/
theorem sum_numerators_eq_reciprocal (T q A : ℕ) [NeZero q] (sign : ℤ)
    (hSign : sign = 1 ∨ sign = -1) (w : ℕ → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      E (-(T : ℝ) * ((a : ℝ) / q)) * w (neighborIndex q A (sign : ZMod q) a)) =
      ∑ k ∈ Finset.range q, reciprocalRow q A (-(T : ℤ) * sign) k * w k := by
  classical
  let s : ZMod q := sign
  let u (k : ℕ) : ZMod q := (A : ZMod q) + (k : ZMod q)
  let a (k : ℕ) : ℕ := (s * (u k)⁻¹).val
  let k := neighborIndex q A s
  have hs : IsUnit s := by
    rcases hSign with he | he
    · simp [s, he]
    · simp [s, he]
  have hu (b : ℕ) : u (k b) = s * (b : ZMod q)⁻¹ := by
    change (A : ZMod q) + ((s * (b : ZMod q)⁻¹ - (A : ZMod q)).val : ZMod q) = _
    rw [ZMod.natCast_zmod_val]
    abel
  have ha (j : ℕ) : (a j : ZMod q) = s * (u j)⁻¹ :=
    ZMod.natCast_zmod_val _
  have hmemK (b : ℕ) (hb : b ∈ (Finset.range q).filter (fun b => b.Coprime q)) :
      k b ∈ (Finset.range q).filter (fun j => IsUnit (u j)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [hu]
    exact hs.mul (inverse_unit ((ZMod.isUnit_iff_coprime b q).2 (Finset.mem_filter.mp hb).2))
  have hmemA (j : ℕ) (hj : j ∈ (Finset.range q).filter (fun j => IsUnit (u j))) :
      a j ∈ (Finset.range q).filter (fun b => b.Coprime q) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), (ZMod.isUnit_iff_coprime _ _).1 ?_⟩
    rw [ha]
    exact hs.mul (inverse_unit (Finset.mem_filter.mp hj).2)
  have hR : (∑ j ∈ Finset.range q, reciprocalRow q A (-(T : ℤ) * sign) j * w j) =
      ∑ j ∈ (Finset.range q).filter (fun j => IsUnit (u j)),
        ZMod.stdAddChar (( (-(T : ℤ) * sign : ℤ) : ZMod q) * (u j)⁻¹) * w j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if IsUnit (u j) then _ else _) * _ = _
    by_cases hj : IsUnit (u j)
    · simp only [hj, ite_true]; rfl
    · simp only [hj, ite_false, zero_mul]
  rw [hR]
  refine Finset.sum_nbij' k a hmemK hmemA ?_ ?_ ?_
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hv : (a (k b) : ZMod q) = (b : ZMod q) := by
      rw [ha, hu, signed_reciprocal_involutive s _ hs ((ZMod.isUnit_iff_coprime _ _).2 hb'.2)]
    have hv' := congrArg ZMod.val hv
    rwa [ZMod.val_natCast_of_lt (ZMod.val_lt _),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb'.1)] at hv'
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    change (s * ((a j : ZMod q))⁻¹ - (A : ZMod q)).val = j
    rw [ha, signed_reciprocal_involutive s _ hs hj'.2]
    change ((A : ZMod q) + (j : ZMod q) - (A : ZMod q)).val = j
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj'.1)]
  · intro b hb
    have hbUnit := (ZMod.isUnit_iff_coprime b q).2 (Finset.mem_filter.mp hb).2
    have hm : (b : ZMod q) * u (k b) = s := by
      rw [hu, mul_left_comm, ZMod.mul_inv_of_unit _ hbUnit, mul_one]
    have hmod : (b : ℤ) * (A + k b : ℕ) ≡ sign [ZMOD q] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ q).1
      push_cast
      exact hm
    have he := (phase_eq_reciprocal T q b (A + k b) sign hSign hmod).2
    rw [he, Nat.cast_add]

/-- Any actual left or right neighbor has this unique index in the interval
    of length `q` ending at the Farey order. -/
theorem neighbor_denominator_eq (P q a r : ℕ) [NeZero q]
    (hqP : q ≤ P) (hrP : r ≤ P) (hOrder : P < q + r) (ha : a.Coprime q)
    (sign : ℤ) (hMod : (a : ℤ) * r ≡ sign [ZMOD q]) :
    r = (P - q + 1) + neighborIndex q (P - q + 1) (sign : ZMod q) a := by
  let A := P - q + 1
  have hA : A ≤ r := by dsimp [A]; omega
  have hidx : r - A < q := by dsimp [A]; omega
  have hm : (a : ZMod q) * (r : ZMod q) = (sign : ZMod q) := by
    have h := (ZMod.intCast_eq_intCast_iff ((a : ℤ) * r) sign q).2 hMod
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  have hU : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime _ _).2 ha
  have hR : (r : ZMod q) = (sign : ZMod q) * (a : ZMod q)⁻¹ := by
    rw [← hm, mul_comm (a : ZMod q) (r : ZMod q), mul_assoc,
      ZMod.mul_inv_of_unit _ hU, mul_one]
  have he : (r : ZMod q) - (A : ZMod q) = ((r - A : ℕ) : ZMod q) := by
    have hn : r = A + (r - A) := by omega
    conv_lhs => rw [hn, Nat.cast_add]
    abel
  change r = A + ((sign : ZMod q) * (a : ZMod q)⁻¹ - (A : ZMod q)).val
  rw [← hR, he, ZMod.val_natCast_of_lt hidx]
  omega

open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
  (incompleteReciprocal incompleteReciprocal_norm_le_log reciprocalPhase completeKloosterman
    completeKloosterman_weil_zmod)

noncomputable def reciprocalBudget (q : ℕ) (d : ℤ) : ℝ :=
  (3 + 2 * Real.log q) * ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q)

theorem reciprocal_prefix_le (q : ℕ) [NeZero q] (A : ℕ) (d : ℤ) (k : ℕ) (hk : k ≤ q) :
    ‖∑ j ∈ Finset.range k, reciprocalRow q A d j‖ ≤ reciprocalBudget q d := by
  have he : (∑ j ∈ Finset.range k, reciprocalRow q A d j) =
      incompleteReciprocal q d (A : ℤ) k := by
    unfold incompleteReciprocal
    simp only [Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro i _
    unfold reciprocalRow reciprocalPhase
    split_ifs <;> rfl
  rw [he]
  apply incompleteReciprocal_norm_le_log d (A : ℤ) k hk
  intro m
  refine (completeKloosterman_weil_zmod q m d).trans ?_
  have hdiv : q.gcd (m.val.gcd d.natAbs) ∣ q.gcd d.natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d.natAbs (NeZero.pos q)) hdiv
  gcongr

noncomputable def endpointCorrection (T P q : ℕ) [NeZero q] (sign : ℤ) (side : ℝ) : ℂ :=
  ∑ k ∈ Finset.range q, reciprocalRow q (P - q + 1) (-(T : ℤ) * sign) k *
    (endpointWeight T q ((P : ℝ) - q + 1 + k) side - endpointWeight T q P side)

noncomputable def symmetricWeight (T P q : ℕ) : ℂ :=
  endpointWeight T q P (-1) + endpointWeight T q P 1

noncomputable def ramanujanPhase (T q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), E (-(T : ℝ) * ((a : ℝ) / q))

noncomputable def modelScale (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2

noncomputable def fareyModelRow (T P q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ∫ x in fareyCell P (q, a), GoldbachGRHModel.model T (q, a) x ^ 2 * E (-(T : ℝ) * x)

set_option maxHeartbeats 500000 in
/-- A fixed-denominator row splits into a symmetric Ramanujan contribution
    and a reciprocal correction for each endpoint. -/
theorem fareyModelRow_eq (T P q : ℕ) [NeZero q] (hq : 2 ≤ q) (hqP : q ≤ P) :
    fareyModelRow T P q = modelScale q *
      (ramanujanPhase T q * symmetricWeight T P q +
        endpointCorrection T P q 1 (-1) + endpointCorrection T P q (-1) 1) := by
  let S := (Finset.range q).filter (fun a => a.Coprime q)
  let z (a : ℕ) := E (-(T : ℝ) * ((a : ℝ) / q))
  let r (k : ℕ) : ℝ := (P : ℝ) - q + 1 + k
  let wl (k : ℕ) := endpointWeight T q (r k) (-1) - endpointWeight T q P (-1)
  let wr (k : ℕ) := endpointWeight T q (r k) 1 - endpointWeight T q P 1
  let kl := neighborIndex q (P - q + 1) ((1 : ℤ) : ZMod q)
  let kr := neighborIndex q (P - q + 1) ((-1 : ℤ) : ZMod q)
  have hterm (a : ℕ) (ha : a ∈ S) :
      (∫ x in fareyCell P (q, a),
        GoldbachGRHModel.model T (q, a) x ^ 2 * E (-(T : ℝ) * x)) =
        modelScale q * (z a * symmetricWeight T P q + z a * wl (kl a) + z a * wr (kr a)) := by
    obtain ⟨haq, hac⟩ := Finset.mem_filter.mp ha
    have haLt := Finset.mem_range.mp haq
    have haPos : 0 < a := by
      by_contra! h
      have ha0 : a = 0 := by omega
      rw [ha0, Nat.coprime_zero_left] at hac
      omega
    have hi : (q, a) ∈ centers P := by
      rw [centers_eq_grh, GoldbachGRHArcs.mem_centers]
      exact ⟨by omega, hqP, haLt.le, hac⟩
    obtain ⟨l, hl, hlo, hld, hlm⟩ := exists_left_neighbor hi haPos
    obtain ⟨u, hu, huo, hud, hum⟩ := exists_right_neighbor hi haLt
    have hle := neighbor_denominator_eq P q a l.1 hqP (center_bounds hl).2
      (by simpa [Nat.add_comm] using hlo) hac 1 hlm
    have hue := neighbor_denominator_eq P q a u.1 hqP (center_bounds hu).2 huo hac (-1) hum
    have hL : (l.1 : ℝ) = r (kl a) := by
      simpa only [r, kl, Nat.cast_add, Nat.cast_sub hqP, Nat.cast_one] using
        congrArg (fun v : ℕ => (v : ℝ)) hle
    have hR : (u.1 : ℝ) = r (kr a) := by
      simpa only [r, kr, Nat.cast_add, Nat.cast_sub hqP, Nat.cast_one] using
        congrArg (fun v : ℕ => (v : ℝ)) hue
    have hLeftOrder : P < l.1 + (q, a).1 := by omega
    have hcell := integral_model_sq_fareyCell (T := T) hl hi hu hld hud hLeftOrder huo
    change _ = modelScale q * z a *
      (endpointWeight T q l.1 (-1) + endpointWeight T q u.1 1) at hcell
    calc
      _ = modelScale q * z a * (endpointWeight T q l.1 (-1) + endpointWeight T q u.1 1) := hcell
      _ = _ := by
        rw [hL, hR]
        dsimp only [wl, wr, symmetricWeight]
        ring
  have hL := sum_numerators_eq_reciprocal T q (P - q + 1) 1 (Or.inl rfl) wl
  have hR := sum_numerators_eq_reciprocal T q (P - q + 1) (-1) (Or.inr rfl) wr
  change (∑ a ∈ S, z a * wl (kl a)) = endpointCorrection T P q 1 (-1) at hL
  change (∑ a ∈ S, z a * wr (kr a)) = endpointCorrection T P q (-1) 1 at hR
  unfold fareyModelRow
  calc
    _ = ∑ a ∈ S, modelScale q *
        (z a * symmetricWeight T P q + z a * wl (kl a) + z a * wr (kr a)) :=
          Finset.sum_congr rfl hterm
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hL, hR]
      rfl

theorem norm_endpointCorrection_le (T P q : ℕ) [NeZero q] (hP : 2 ≤ P) (hqP : q ≤ P)
    (sign : ℤ) (side : ℝ) (hs : |side| = 1) :
    ‖endpointCorrection T P q sign side‖ ≤ reciprocalBudget q (-(T : ℤ) * sign) * (q : ℝ) ^ 2 :=
  endpoint_correction_bound T P q hP (NeZero.pos q) hqP side hs _ _
    (fun k hk => reciprocal_prefix_le q (P - q + 1) (-(T : ℤ) * sign) k hk)

theorem norm_symmetricWeight_le (T P q : ℕ) (hP : 2 ≤ P) (hq : 0 < q) :
    ‖symmetricWeight T P q‖ ≤ (T : ℝ) + 1 := by
  let β : ℝ := 1 / ((q : ℝ) * ((q : ℝ) + P))
  let F (t : ℝ) := ‖GoldbachGRHKernel.kernel T t‖ ^ 2
  have hF : Continuous F := (GoldbachGRHKernel.kernel_continuous T).norm.pow 2
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP₂ : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ₂ : β ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hqq := mul_le_mul_of_nonneg_right hq₁
      (show (0 : ℝ) ≤ (q : ℝ) + P by positivity)
    nlinarith only [hqq, hq₁, hP₂]
  have hneg :
      (∫ t in (0 : ℝ)..β, F (-t)) = ∫ t in (-β)..(0 : ℝ), F t := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (f := F) (a := (0 : ℝ)) (b := β))
  have hreal (t : ℝ) :
      GoldbachGRHKernel.kernel T t ^ 2 * E (-(T : ℝ) * t) = (F t : ℂ) :=
    GoldbachGRHKernel.reflect T t
  have hL : endpointWeight T q P (-1) = ((∫ t in (-β)..(0 : ℝ), F t) : ℂ) := by
    change (∫ t in (0 : ℝ)..β, GoldbachGRHKernel.kernel T (-1 * t) ^ 2 *
      E (-(T : ℝ) * (-1 * t))) = _
    simp only [neg_one_mul, hreal, intervalIntegral.integral_ofReal, hneg]
  have hR : endpointWeight T q P 1 = ((∫ t in (0 : ℝ)..β, F t) : ℂ) := by
    change (∫ t in (0 : ℝ)..β, GoldbachGRHKernel.kernel T (1 * t) ^ 2 *
      E (-(T : ℝ) * (1 * t))) = _
    simp only [one_mul, hreal, intervalIntegral.integral_ofReal]
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-β) 0) (hF.intervalIntegrable 0 β)
  have he : symmetricWeight T P q = (GoldbachGRHKernel.mass T β : ℂ) := by
    rw [symmetricWeight, hL, hR]
    simp only [intervalIntegral.integral_ofReal]
    exact (Complex.ofReal_add _ _).symm.trans (congrArg Complex.ofReal hsum)
  rw [he, Complex.norm_real, Real.norm_of_nonneg (GoldbachGRHKernel.mass_nonneg T hβ.le)]
  exact sub_nonneg.mp (GoldbachGRHKernel.mass_loss T hβ hβ₂).1

private theorem three_term_norm_bound (x y z : ℂ) (L C B Q : ℝ)
    (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ C * (B * Q ^ 2)) (hz : ‖z‖ ≤ C * (B * Q ^ 2)) :
    ‖x + y + z‖ ≤ L + 2 * C * B * Q ^ 2 := by
  calc
    _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (L + C * (B * Q ^ 2)) + C * (B * Q ^ 2) := add_le_add (add_le_add hx hy) hz
    _ = _ := by ring

theorem norm_fareyModelRow_le (T P q : ℕ) (hq : 2 ≤ q) (hqP : q ≤ P) :
    ‖fareyModelRow T P q‖ ≤
      ‖modelScale q * ramanujanPhase T q‖ * ((T : ℝ) + 1) +
        2 * ‖modelScale q‖ * reciprocalBudget q (T : ℤ) * (q : ℝ) ^ 2 := by
  have hq₀ : 0 < q := by omega
  have hP : 2 ≤ P := hq.trans hqP
  let : NeZero q := ⟨hq₀.ne'⟩
  have hL := norm_endpointCorrection_le T P q hP hqP 1 (-1) (by norm_num)
  have hR := norm_endpointCorrection_le T P q hP hqP (-1) 1 (by norm_num)
  have hsame (d : ℤ) (hd : d = (T : ℤ) ∨ d = -(T : ℤ)) :
      reciprocalBudget q d = reciprocalBudget q (T : ℤ) := by
    rcases hd with h | h <;> simp [h, reciprocalBudget]
  rw [hsame (-(T : ℤ) * 1) (Or.inr (by ring))] at hL
  rw [hsame (-(T : ℤ) * (-1)) (Or.inl (by ring))] at hR
  have hrow := fareyModelRow_eq T P q hq hqP
  rw [hrow, mul_add, mul_add, ← mul_assoc]
  have hb₀ : ‖modelScale q * ramanujanPhase T q * symmetricWeight T P q‖ ≤
      ‖modelScale q * ramanujanPhase T q‖ * ((T : ℝ) + 1) :=
    (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (norm_symmetricWeight_le T P q hP hq₀) (norm_nonneg _))
  have hbₗ : ‖modelScale q * endpointCorrection T P q 1 (-1)‖ ≤
      ‖modelScale q‖ * (reciprocalBudget q (T : ℤ) * (q : ℝ) ^ 2) :=
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  have hbᵣ : ‖modelScale q * endpointCorrection T P q (-1) 1‖ ≤
      ‖modelScale q‖ * (reciprocalBudget q (T : ℤ) * (q : ℝ) ^ 2) :=
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  exact three_term_norm_bound _ _ _ _ _ _ _ hb₀ hbₗ hbᵣ

theorem highFareyModel_eq_sum_rows (T D P : ℕ) (hD : 0 < D) :
    (∑ i ∈ (centers P).filter (fun i => D < i.1),
      ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)) =
      ∑ q ∈ Finset.Ioc D P, fareyModelRow T P q := by
  let S := (centers P).filter (fun i => D < i.1)
  let F (i : ℕ × ℕ) :=
    ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)
  have hmaps (i : ℕ × ℕ) (hi : i ∈ S) : i.1 ∈ Finset.Ioc D P := by
    obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Ioc.mpr ⟨hd, (center_bounds hc).2⟩
  change (∑ i ∈ S, F i) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hqD, hqP⟩ := Finset.mem_Ioc.mp hq
  unfold fareyModelRow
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
    exact (congrArg F he).symm

theorem norm_highFareyModel_le (T D P : ℕ) (hD : 0 < D) :
    ‖∑ i ∈ (centers P).filter (fun i => D < i.1),
      ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      ∑ q ∈ Finset.Ioc D P, (‖modelScale q * ramanujanPhase T q‖ * ((T : ℝ) + 1) +
        2 * ‖modelScale q‖ * reciprocalBudget q (T : ℤ) * (q : ℝ) ^ 2) := by
  rw [highFareyModel_eq_sum_rows T D P hD]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  obtain ⟨hqD, hqP⟩ := Finset.mem_Ioc.mp hq
  exact norm_fareyModelRow_le T P q (by omega) hqP

/-- Counting the pairs `(q,d)` with `d ∣ q` in either order bounds
    the divisor-count contribution in the sum of the Weil budgets. -/
theorem sum_divisor_count_le (P : ℕ) :
    (∑ q ∈ Finset.range P, ((q + 1).divisors.card : ℝ)) ≤ (P : ℝ) * (1 + Real.log P) := by
  have hcount (q : ℕ) (hq : q ∈ Finset.range P) :
      (q + 1).divisors.card = ((Finset.range P).filter (fun d => d + 1 ∣ q + 1)).card := by
    symm
    apply Finset.card_nbij' (fun d : ℕ => d + 1) (fun d : ℕ => d - 1)
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩
    · intro d hd
      have hdv := Nat.dvd_of_mem_divisors hd
      have hdlt := Nat.le_of_dvd (show 0 < q + 1 by omega) hdv
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; have := Finset.mem_range.mp hq; omega), ?_⟩
      simpa only [Nat.sub_add_cancel hd0] using hdv
    · intro d _
      simp
    · intro d hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
      dsimp
      omega
  have hreindex :
      (∑ q ∈ Finset.range P, ((q + 1).divisors.card : ℝ)) =
        ∑ d ∈ Finset.range P, ((P / (d + 1) : ℕ) : ℝ) := by
    calc
      _ = ∑ q ∈ Finset.range P, ∑ d ∈ Finset.range P,
          if d + 1 ∣ q + 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hcount q hq, ← Finset.sum_filter]
        simp
      _ = ∑ d ∈ Finset.range P, ∑ q ∈ Finset.range P,
          if d + 1 ∣ q + 1 then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter]
        simp [Nat.card_multiples]
  have hh : (∑ d ∈ Finset.range P, (1 : ℝ) / ((d : ℝ) + 1)) = (harmonic P : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_nbij' (fun d : ℕ => d + 1) (fun d : ℕ => d - 1) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩
    · intro d hd
      have := Finset.mem_Icc.mp hd
      exact Finset.mem_range.mpr (by omega)
    · intros
      omega
    · intro d hd
      have := Finset.mem_Icc.mp hd
      omega
    · intro d _
      push_cast
      simp [one_div]
  rw [hreindex]
  calc
    _ ≤ ∑ d ∈ Finset.range P, (P : ℝ) * (1 / ((d : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity : 0 < (d : ℝ) + 1)).2
      exact_mod_cast Nat.div_mul_le_self P (d + 1)
    _ = (P : ℝ) * (harmonic P : ℝ) := by rw [← Finset.mul_sum, hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log P) (by positivity)

noncomputable def sexticEndpointFactor (n P : ℕ) : ℝ :=
  2 * (1 + Real.log P / Real.log 2) ^ 2 *
    (3 + 2 * Real.log P) * Real.sqrt (2 * (n : ℝ)) * Real.sqrt P

theorem sextic_endpoint_row_le (n P q : ℕ) (hn : 0 < n) (hq : 0 < q) (hqP : q ≤ P) :
    2 * ‖modelScale q‖ * reciprocalBudget q ((2 * n ^ 6 : ℕ) : ℤ) * (q : ℝ) ^ 2 ≤
      sexticEndpointFactor n P * (q.divisors.card : ℝ) := by
  have hlog := Real.log_le_log (by exact_mod_cast hq : (0 : ℝ) < q) (by exact_mod_cast hqP : (q : ℝ) ≤ P)
  by_cases hsq : Squarefree q
  · have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
    have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio : (q : ℝ) / q.totient ≤ 1 + Real.log P / Real.log 2 :=
      (totient_ratio_le q hq).trans (add_le_add le_rfl (div_le_div_of_nonneg_right hlog hlogtwo.le))
    have hcoeff : ‖modelScale q‖ * (q : ℝ) ^ 2 ≤ (1 + Real.log P / Real.log 2) ^ 2 := by
      unfold modelScale
      rw [norm_pow, norm_div, Complex.norm_natCast, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ hphi.le)
        (Nat.cast_nonneg _)).trans (by rw [one_div_mul_eq_div]; exact hratio)
    have hgcd : (q.gcd (2 * n ^ 6) : ℝ) ≤ 2 * (n : ℝ) := by
      rw [SexticRamanujanTail.gcd_target q n hsq]
      exact_mod_cast Nat.le_of_dvd (show 0 < 2 * n by positivity) (Nat.gcd_dvd_right q (2 * n))
    have hbudget : reciprocalBudget q ((2 * n ^ 6 : ℕ) : ℤ) ≤
        (3 + 2 * Real.log P) * ((q.divisors.card : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.sqrt P) := by
      unfold reciprocalBudget
      rw [Int.natAbs_natCast]
      have hqlog := Real.log_natCast_nonneg q
      gcongr
    have hbudget₀ : 0 ≤ reciprocalBudget q ((2 * n ^ 6 : ℕ) : ℤ) := by
      unfold reciprocalBudget
      have hqlog := Real.log_natCast_nonneg q
      positivity
    calc
      _ = 2 * ((‖modelScale q‖ * (q : ℝ) ^ 2) * reciprocalBudget q ((2 * n ^ 6 : ℕ) : ℤ)) := by ring
      _ ≤ 2 * ((1 + Real.log P / Real.log 2) ^ 2 *
          ((3 + 2 * Real.log P) * ((q.divisors.card : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.sqrt P))) := by
        gcongr
      _ = _ := by unfold sexticEndpointFactor; ring
  · unfold modelScale
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), norm_zero, mul_zero, zero_mul]
    unfold sexticEndpointFactor
    have hlogP := Real.log_natCast_nonneg P
    positivity

theorem sextic_endpoint_sum_le (n D P : ℕ) (hn : 0 < n) :
    (∑ q ∈ Finset.Ioc D P,
      2 * ‖modelScale q‖ * reciprocalBudget q ((2 * n ^ 6 : ℕ) : ℤ) * (q : ℝ) ^ 2) ≤
      sexticEndpointFactor n P * ((P : ℝ) * (1 + Real.log P)) := by
  have hFac : 0 ≤ sexticEndpointFactor n P := by
    unfold sexticEndpointFactor
    have hlog := Real.log_natCast_nonneg P
    positivity
  have hdiv : (∑ q ∈ Finset.Ioc D P, (q.divisors.card : ℝ)) ≤
      ∑ q ∈ Finset.range P, ((q + 1).divisors.card : ℝ) := by
    have he : (∑ q ∈ Finset.Ioc 0 P, (q.divisors.card : ℝ)) =
        ∑ q ∈ Finset.range P, ((q + 1).divisors.card : ℝ) := by
      refine Finset.sum_nbij' (fun q : ℕ => q - 1) (fun q : ℕ => q + 1) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        have := Finset.mem_Ioc.mp hq
        exact Finset.mem_range.mpr (by omega)
      · intro q hq
        have := Finset.mem_range.mp hq
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro q hq
        exact (Nat.sub_add_cancel (Finset.mem_Ioc.mp hq).1)
      · intro q _
        simp
      · intro q hq
        rw [Nat.sub_add_cancel (Finset.mem_Ioc.mp hq).1]
    rw [← he]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun q hq => Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hq).1; omega,
        (Finset.mem_Ioc.mp hq).2⟩
    · intros
      positivity
  calc
    _ ≤ ∑ q ∈ Finset.Ioc D P, sexticEndpointFactor n P * (q.divisors.card : ℝ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hq
      exact sextic_endpoint_row_le n P q hn (by omega) h₂
    _ = sexticEndpointFactor n P * ∑ q ∈ Finset.Ioc D P, (q.divisors.card : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdiv.trans (sum_divisor_count_le P)) hFac

theorem norm_ramanujanPhase_eq (q n : ℕ) (hq : 2 ≤ q) :
    ‖modelScale q * ramanujanPhase (2 * n ^ 6) q‖ =
      ‖SexticRamanujanTail.coefficient q n‖ := by
  let T : ℕ := 2 * n ^ 6
  let S := (Finset.range q).filter (fun a => a.Coprime q)
  have hs : S = (Finset.Icc 0 q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
    constructor
    · rintro ⟨hlt, hc⟩
      exact ⟨hlt.le, hc⟩
    · rintro ⟨hle, hc⟩
      refine ⟨lt_of_le_of_ne hle fun he => ?_, hc⟩
      rw [he, Nat.coprime_self] at hc
      omega
  open scoped ComplexConjugate in
  have hphase : ramanujanPhase T q =
      conj (Conjectures.Goldbach.RamanujanSumBasics_aux.cR q T) := by
    unfold ramanujanPhase Conjectures.Goldbach.RamanujanSumBasics_aux.cR
    rw [← hs, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold E Conjectures.Goldbach.RamanujanSumBasics_aux.E
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  change ‖modelScale q * ramanujanPhase T q‖ = _
  rw [hphase, norm_mul, Complex.norm_conj]
  exact (norm_mul _ _).symm

theorem ramanujan_sum_tail_le (n D P : ℕ) (hn : 0 < n) (hD : 0 < D) :
    (∑ q ∈ Finset.Ioc D P,
      ‖modelScale q * ramanujanPhase (2 * n ^ 6) q‖ * (((2 * n ^ 6 : ℕ) : ℝ) + 1)) ≤
      16 * (n : ℝ) * (((2 * n ^ 6 : ℕ) : ℝ) + 1) / Real.sqrt D := by
  let T : ℕ := 2 * n ^ 6
  let W : ℂ := ((T : ℝ) + 1 : ℝ)
  have hW : ‖W‖ = (T : ℝ) + 1 := by
    change ‖(((T : ℝ) + 1 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hterm (q : ℕ) (hq : q ∈ Finset.Ioc D P) :
      ‖modelScale q * ramanujanPhase T q‖ * ((T : ℝ) + 1) =
      ‖SexticRamanujanTail.coefficient q n * W‖ := by
    have := (Finset.mem_Ioc.mp hq).1
    rw [norm_ramanujanPhase_eq q n (by omega), norm_mul, hW]
  have hreindex :
      (∑ q ∈ Finset.Ioc D P, ‖SexticRamanujanTail.coefficient q n * W‖) =
        ∑ k ∈ Finset.range (P - D), ‖SexticRamanujanTail.coefficient (D + k + 1) n * W‖ := by
    refine Finset.sum_nbij' (fun q : ℕ => q - D - 1) (fun k : ℕ => D + k + 1) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      have := Finset.mem_Ioc.mp hq
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro q hq
      have := Finset.mem_Ioc.mp hq
      omega
    · intro k _
      omega
    · intro q hq
      have := (Finset.mem_Ioc.mp hq).1
      have he : D + (q - D - 1) + 1 = q := by omega
      rw [he]
  change (∑ q ∈ Finset.Ioc D P, ‖modelScale q * ramanujanPhase T q‖ * ((T : ℝ) + 1)) ≤ _
  rw [Finset.sum_congr rfl hterm, hreindex]
  exact SexticRamanujanTail.finite_weighted_tail n D (P - D) hn hD (fun _ => W)
    (by positivity) (fun _ _ => hW.le)

/-- Bound the entire principal-model contribution on cells above the cutoff. -/
theorem sextic_highFareyModel_le (n D P : ℕ) (hn : 0 < n) (hD : 0 < D) :
    let T : ℕ := 2 * n ^ 6
    ‖∑ i ∈ (centers P).filter (fun i => D < i.1),
      ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      16 * (n : ℝ) * ((T : ℝ) + 1) / Real.sqrt D +
        sexticEndpointFactor n P * ((P : ℝ) * (1 + Real.log P)) := by
  intro T
  refine (norm_highFareyModel_le T D P hD).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (ramanujan_sum_tail_le n D P hn hD) (sextic_endpoint_sum_le n D P hn)

/-- The Farey order at the square-root cutoff grows at most as
    a cubic times the square of the binary logarithm. -/
theorem sextic_order_le (n : ℕ) (hn : 0 < n) (hD : 0 < cutoff (2 * n ^ 6)) :
    let T : ℕ := 2 * n ^ 6
    let L : ℕ := Nat.log 2 (T + 2)
    let P : ℕ := T / (256 * cutoff T * L ^ 2) + 1
    P ≤ 5 * n ^ 3 * L ^ 2 := by
  intro T L P
  let D := cutoff T
  let H := 256 * D * L ^ 2
  have hL : 0 < L := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ T + 2)
  have hH : 0 < H := by dsimp [H]; positivity
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hfloor : Real.sqrt T / (L : ℝ) ^ 4 < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrootlt : Real.sqrt T ≤ 2 * (D : ℝ) * (L : ℝ) ^ 4 := by
    have h := (div_lt_iff₀ (by positivity : 0 < (L : ℝ) ^ 4)).1 hfloor
    refine h.le.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hDR]) (by positivity)
  have hroot : Real.sqrt T ≤ 2 * (n : ℝ) ^ 3 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · push_cast [T]
      nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6]
  have hT : (T : ℝ) ≤ 4 * (n : ℝ) ^ 3 * D * (L : ℝ) ^ 4 := by
    have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)
    have hm := mul_le_mul hroot hrootlt (Real.sqrt_nonneg _) (by positivity)
    nlinarith only [he, hm]
  have hdiv : ((T / H : ℕ) : ℝ) * (H : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self T H
  have hdiv' : ((T / H : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 3 * (L : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (H : ℝ) by exact_mod_cast hH)
    refine hdiv.trans (hT.trans ?_)
    push_cast [H]
    nlinarith only [show 0 ≤ (n : ℝ) ^ 3 * (D : ℝ) * (L : ℝ) ^ 4 by positivity]
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hLR
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
  have hprod := one_le_mul_of_one_le_of_one_le hn3 hL2
  have hf : (P : ℝ) ≤ 5 * (n : ℝ) ^ 3 * (L : ℝ) ^ 2 := by
    change ((T / H + 1 : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith only [hdiv', hprod]
  exact_mod_cast hf

theorem sextic_order_log_le (n : ℕ) :
    let T : ℕ := 2 * n ^ 6
    let L : ℕ := Nat.log 2 (T + 2)
    let P : ℕ := T / (256 * cutoff T * L ^ 2) + 1
    Real.log (P : ℝ) ≤ 2 * (L : ℝ) := by
  intro T L P
  have hL : 0 < L := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ T + 2)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hP : 0 < P := Nat.succ_pos _
  have hle : P ≤ T + 2 := by
    have h := Nat.div_le_self T (256 * cutoff T * L ^ 2)
    change T / (256 * cutoff T * L ^ 2) + 1 ≤ T + 2
    omega
  have hpow : ((T + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T + 2)).le
  have h := Real.log_le_log (show (0 : ℝ) < P by exact_mod_cast hP)
    ((show (P : ℝ) ≤ ((T + 2 : ℕ) : ℝ) by exact_mod_cast hle).trans hpow)
  rw [Real.log_pow] at h
  have hl : Real.log (P : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    calc
      _ ≤ (((L + 1 : ℕ) : ℝ)) * Real.log 2 := h
      _ = _ := by push_cast; rfl
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (L : ℝ) + 1 by positivity)
  linarith only [hl, hmul, hLR]

theorem sextic_endpoint_at_order_le (n : ℕ) (hn : 0 < n)
    (hD : 0 < cutoff (2 * n ^ 6)) :
    let T : ℕ := 2 * n ^ 6
    let L : ℕ := Nat.log 2 (T + 2)
    let P : ℕ := T / (256 * cutoff T * L ^ 2) + 1
    sexticEndpointFactor n P * ((P : ℝ) * (1 + Real.log P)) ≤
      31500 * (n : ℝ) ^ 5 * (L : ℝ) ^ 7 := by
  intro T L P
  have hL : 0 < L := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ T + 2)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog := sextic_order_log_le n
  change Real.log (P : ℝ) ≤ 2 * (L : ℝ) at hlog
  have hlog0 := Real.log_natCast_nonneg P
  have hP : (P : ℝ) ≤ 5 * (n : ℝ) ^ 3 * (L : ℝ) ^ 2 := by
    have h := sextic_order_le n hn hD
    exact_mod_cast (show P ≤ 5 * n ^ 3 * L ^ 2 from h)
  have hr : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hr2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hrootP : Real.sqrt P ≤ 3 * (n : ℝ) * Real.sqrt n * (L : ℝ) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, hP.trans ?_⟩
    rw [mul_pow, mul_pow, mul_pow, hr2]
    nlinarith only [show 0 ≤ (n : ℝ) ^ 3 * (L : ℝ) ^ 2 by positivity]
  have hrootn : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hr2]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hroot : Real.sqrt (2 * (n : ℝ)) * Real.sqrt P ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) := by
    refine (mul_le_mul hrootn hrootP (by positivity) (by positivity)).trans_eq ?_
    calc
      _ = 6 * (n : ℝ) * (Real.sqrt n) ^ 2 * (L : ℝ) := by ring
      _ = _ := by rw [hr2]; ring
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hratio : 1 + Real.log P / Real.log 2 ≤ 5 * (L : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogtwo (show 0 ≤ 4 * (L : ℝ) by positivity)
    have hu : Real.log P / Real.log 2 ≤ 4 * (L : ℝ) :=
      (div_le_iff₀ (by linarith : 0 < Real.log 2)).2 (by linarith only [h, hlog])
    linarith only [hu, hLR]
  have hthree : 3 + 2 * Real.log P ≤ 7 * (L : ℝ) := by linarith only [hlog, hLR]
  have hone : 1 + Real.log P ≤ 3 * (L : ℝ) := by linarith only [hlog, hLR]
  unfold sexticEndpointFactor
  calc
    _ = 2 * (1 + Real.log P / Real.log 2) ^ 2 * (3 + 2 * Real.log P) *
        (Real.sqrt (2 * (n : ℝ)) * Real.sqrt P) * (P : ℝ) * (1 + Real.log P) := by ring
    _ ≤ 2 * (5 * (L : ℝ)) ^ 2 * (7 * (L : ℝ)) *
        (6 * (n : ℝ) ^ 2 * (L : ℝ)) * (5 * (n : ℝ) ^ 3 * (L : ℝ) ^ 2) * (3 * (L : ℝ)) := by
      gcongr
    _ = _ := by ring

private theorem sextic_binary_log_le (n : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 (2 * n ^ 6 + 2) : ℝ) ≤ 16 * Real.log (n : ℝ) := by
  let T : ℕ := 2 * n ^ 6
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : T + 2 ≤ n ^ 8 := by
    have hpos : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
    have hnsq : 4 ≤ n ^ 2 := by nlinarith
    calc
      T + 2 ≤ 4 * n ^ 6 := by dsimp [T]; omega
      _ ≤ n ^ 2 * n ^ 6 := Nat.mul_le_mul_right _ hnsq
      _ = n ^ 8 := by rw [← pow_add]
  have hpow : (2 : ℝ) ^ Nat.log 2 (T + 2) ≤ ((T + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show T + 2 ≠ 0 by omega)
  have hp := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hp
  have ht := Real.log_le_log (show (0 : ℝ) < ((T + 2 : ℕ) : ℝ) by positivity)
    (show ((T + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 8 by exact_mod_cast hT)
  rw [Real.log_pow] at ht
  norm_num at ht
  push_cast at hp
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlogtwo
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (T + 2)))
  change (Nat.log 2 (T + 2) : ℝ) ≤ _
  linarith only [hp, ht, hm]

/-- The entire high-denominator principal model is little-oh of the sextic
    target, at the same order and cutoff as the true outer integral. -/
theorem eventually_highFareyModel_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let T : ℕ := 2 * n ^ 6
      let D := cutoff T
      let L : ℕ := Nat.log 2 (T + 2)
      let P : ℕ := T / (256 * D * L ^ 2) + 1
      ‖∑ i ∈ (centers P).filter (fun i => D < i.1),
        ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)‖ ≤
        ε * (T : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (64 / ε)
  have hm₀ : 0 < m := by exact_mod_cast ((show (0 : ℝ) < 64 / ε by positivity).trans hm)
  have hsmall : 0 < ε / (31500 * (16 : ℝ) ^ 7) := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop (7 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound hsmall
  filter_upwards [SexticRamanujanTail.eventually_mul_sq_le_cutoff (m ^ 2) (by positivity),
    tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 2] with n hcut hl hn
  intro T D L P
  have hn₀ : 0 < n := by omega
  have hcut' : m ^ 2 * n ^ 2 ≤ D := hcut
  have hD : 0 < D := (by positivity : 0 < m ^ 2 * n ^ 2).trans_le hcut'
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast (show 0 < T by dsimp [T]; positivity)
  have hroot : (m : ℝ) * (n : ℝ) ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact_mod_cast hcut'
  have hmε : 64 < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hm
  have hmain : 16 * (n : ℝ) * ((T : ℝ) + 1) / Real.sqrt D ≤ (ε / 2) * (T : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hD))).2
    have hmain₁ : 16 * (n : ℝ) * ((T : ℝ) + 1) ≤ 32 * (n : ℝ) * (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show (T : ℝ) + 1 ≤ 2 * (T : ℝ) by linarith)
        (show 0 ≤ 16 * (n : ℝ) by positivity)
      nlinarith only [h]
    have hmain₂ : 32 * (n : ℝ) * (T : ℝ) ≤ (ε / 2) * (T : ℝ) * ((m : ℝ) * (n : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hmε.le (show 0 ≤ (n : ℝ) * T by positivity)
      nlinarith only [h]
    exact hmain₁.trans (hmain₂.trans (mul_le_mul_of_nonneg_left hroot (by positivity)))
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.rpow_one, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hl
  have hL : (L : ℝ) ^ 7 ≤ (16 : ℝ) ^ 7 * Real.log (n : ℝ) ^ 7 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (sextic_binary_log_le n hn) _
  have hlogpow : 31500 * (L : ℝ) ^ 7 ≤ ε * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 31500 by norm_num)
    have hm := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 31500 * 16 ^ 7 by norm_num)
    have hcancel : (31500 * 16 ^ 7 : ℝ) * (ε / (31500 * 16 ^ 7) * (n : ℝ)) =
        ε * (n : ℝ) := by ring_nf
    rw [hcancel] at hm
    nlinarith only [h, hm]
  have hend : sexticEndpointFactor n P * ((P : ℝ) * (1 + Real.log P)) ≤
      (ε / 2) * (T : ℝ) := by
    refine (sextic_endpoint_at_order_le n hn₀ hD).trans ?_
    have hu := mul_le_mul_of_nonneg_left hlogpow (show 0 ≤ (n : ℝ) ^ 5 by positivity)
    change 31500 * (n : ℝ) ^ 5 * (L : ℝ) ^ 7 ≤ _
    push_cast [T]
    nlinarith only [hu]
  refine (sextic_highFareyModel_le n D P hn₀ hD).trans ?_
  linarith only [add_le_add hmain hend]

/-- The signed residual retains the original oscillatory factor in both the
    mixed term and the squared prime-model error. -/
noncomputable def signedResidual (T P D : ℕ) : ℂ :=
  ∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i,
    let M := GoldbachGRHModel.model T i x
    let U := GoldbachFourthMoment.primeSum T x - M
    (2 * M * U + U ^ 2) * E (-(T : ℝ) * x)

theorem high_farey_prime_decomposition (T P D : ℕ) :
    (∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i,
        GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)) =
      (∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i,
        GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)) + signedResidual T P D := by
  unfold signedResidual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S := GoldbachFourthMoment.primeSum T
  let M := GoldbachGRHModel.model T i
  let X (x : ℝ) := E (-(T : ℝ) * x)
  let U (x : ℝ) := S x - M x
  have hS : Continuous S := by
    unfold S GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase
    fun_prop
  have hM : Continuous M := GoldbachGRHModel.model_continuous T i
  have hX : Continuous X := by unfold X E; fun_prop
  have hU : Continuous U := hS.sub hM
  have hsub : fareyCell P i ⊆ Icc (0 : ℝ) 1 :=
    (show fareyCell P i ⊆ Ioc (0 : ℝ) 1 from fun _ h => h.1).trans Ioc_subset_Icc_self
  have hM' : IntegrableOn (fun x => M x ^ 2 * X x) (fareyCell P i) :=
    ((hM.pow 2).mul hX).integrableOn_Icc.mono_set hsub
  have hU' : IntegrableOn (fun x => (2 * M x * U x + U x ^ 2) * X x) (fareyCell P i) :=
    (((continuous_const.mul hM).mul hU).add (hU.pow 2) |>.mul hX).integrableOn_Icc.mono_set hsub
  change (∫ x in fareyCell P i, S x ^ 2 * X x) =
    (∫ x in fareyCell P i, M x ^ 2 * X x) + ∫ x in fareyCell P i, (2 * M x * U x + U x ^ 2) * X x
  rw [← integral_add hM' hU']
  have he : (fun x => S x ^ 2 * X x) =
      (fun x => M x ^ 2 * X x + (2 * M x * U x + U x ^ 2) * X x) := by
    funext x
    dsimp only [U]
    ring
  rw [he]

/-- At the square-root cutoff, the outer integral differs from the signed
    residual by the principal-model budget and the clipping budget. -/
theorem outerIntegral_sub_signedResidual_le (T : ℕ) (hT : 0 < T) (hD : 0 < cutoff T)
    (hBudget : 2 * (256 * cutoff T * (Nat.log 2 (T + 2)) ^ 2) * cutoff T < T)
    (K B : ℝ) :
    let D := cutoff T
    let R := GoldbachGRHBudget.narrow T
    let H := 256 * D * R
    let P := T / H + 1
    let F := fun x => GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)
    (∑ i ∈ GoldbachGRHArcs.centers D, ∫ x in GoldbachGRHArcs.cell T R H i,
      ‖GoldbachFourthMoment.primeSum T x - GoldbachGRHModel.model T i x‖ ^ 2)
      ≤ K * (T : ℝ) / (Real.log T) ^ 2 →
    ‖∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i,
      GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)‖ ≤ B →
    ‖(∫ x in (0 : ℝ)..1, ((GoldbachGRHArcs.cap T D H)ᶜ).indicator F x) -
      signedResidual T P D‖ ≤
      B + (2 * (K * (T : ℝ) / (Real.log T) ^ 2) +
        576 * (T : ℝ) / ((Nat.log 2 (T + 2) : ℝ) ^ 6)) := by
  intro D R H P F hE hM
  let outer := ∫ x in (0 : ℝ)..1, ((GoldbachGRHArcs.cap T D H)ᶜ).indicator F x
  let full := ∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i, F x
  let principal := ∑ i ∈ (centers P).filter (fun i => D < i.1), ∫ x in fareyCell P i,
    GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)
  have he : full = principal + signedResidual T P D := high_farey_prime_decomposition T P D
  have ha := outerIntegral_farey_approx T hT hD hBudget K hE
  change ‖full - outer‖ ≤ _ at ha
  change ‖principal‖ ≤ B at hM
  change ‖outer - signedResidual T P D‖ ≤ _
  rw [show outer - signedResidual T P D = principal + (outer - full) by rw [he]; abel]
  exact (norm_add_le _ _).trans (add_le_add hM (by rwa [norm_sub_rev]))

end SexticFareyClipping
