import Mathlib
import Conjectures.Goldbach.FiniteMajorSignedErrorDivisorFold
import Conjectures.Goldbach.ArcCoefficientSum

open Conjectures.Goldbach.FiniteMajorSignedErrorDivisorFold_aux (phase units)

namespace SexticSignedDivisorFold

noncomputable def transform (q : ℕ) (F : ℕ → ℂ) (a : ℕ) : ℂ :=
  ∑ r ∈ units q, F r * phase ((r : ℝ) * (a : ℝ) / q)

def fiber (q d : ℕ) (F : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ r ∈ (units q).filter (fun r => r % d = y), F r

def reflected (d T y : ℕ) : ℕ := (T + d - y) % d

noncomputable def divisorWeight (q d : ℕ) : ℂ :=
  (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)

noncomputable def signed (q T : ℕ) (F G : ℕ → ℂ) : ℂ :=
  ∑ a ∈ units q, phase (-(T : ℝ) * (a : ℝ) / q) * transform q F a * transform q G a

noncomputable def folded (q T : ℕ) (F G : ℕ → ℂ) : ℂ :=
  ∑ d ∈ q.divisors, divisorWeight q d *
    ∑ y ∈ Finset.range d, fiber q d F y * fiber q d G (reflected d T y)

theorem quadratic (q T : ℕ) (F : ℕ → ℂ) (hq : 0 < q) :
    signed q T F F = folded q T F F := by
  calc
    _ = ∑ a ∈ units q, phase (-(T : ℝ) * (a : ℝ) / q) * transform q F a ^ 2 := by
      unfold signed
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      unfold transform folded divisorWeight fiber reflected
      exact Conjectures.Goldbach.FiniteMajorSignedErrorDivisorFold_aux.finite_major_signed_error_divisor_fold
        q T F hq

private theorem transform_add (q : ℕ) (F G : ℕ → ℂ) (a : ℕ) :
    transform q (F + G) a = transform q F a + transform q G a := by
  simp only [transform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem fiber_add (q d : ℕ) (F G : ℕ → ℂ) (y : ℕ) :
    fiber q d (F + G) y = fiber q d F y + fiber q d G y := by
  simp only [fiber, Pi.add_apply, Finset.sum_add_distrib]

private theorem signed_add_left (q T : ℕ) (F G H : ℕ → ℂ) :
    signed q T (F + G) H = signed q T F H + signed q T G H := by
  simp only [signed, transform_add, mul_add, add_mul, Finset.sum_add_distrib]

private theorem signed_add_right (q T : ℕ) (F G H : ℕ → ℂ) :
    signed q T F (G + H) = signed q T F G + signed q T F H := by
  simp only [signed, transform_add, mul_add, Finset.sum_add_distrib]

private theorem folded_add_left (q T : ℕ) (F G H : ℕ → ℂ) :
    folded q T (F + G) H = folded q T F H + folded q T G H := by
  simp only [folded, fiber_add, add_mul, Finset.sum_add_distrib, mul_add]

private theorem folded_add_right (q T : ℕ) (F G H : ℕ → ℂ) :
    folded q T F (G + H) = folded q T F G + folded q T F H := by
  simp only [folded, fiber_add, Finset.sum_add_distrib, mul_add]

private theorem signed_comm (q T : ℕ) (F G : ℕ → ℂ) :
    signed q T F G = signed q T G F := by
  unfold signed
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem reflected_eq (d T y : ℕ) (hy : y < d) :
    reflected d T y = (T % d + d - y) % d := by
  have key : T + d - y = (T % d + d - y) + d * (T / d) := by
    have h := Nat.mod_add_div T d
    omega
  rw [reflected, key, Nat.add_mul_mod_self_left]

private theorem reflected_involution (d T y : ℕ) (hy : y < d) :
    reflected d T (reflected d T y) = y := by
  have hd : 0 < d := by omega
  have hr : reflected d T y < d := Nat.mod_lt _ hd
  rw [reflected_eq d T _ hr, reflected_eq d T y hy]
  have hm := Nat.mod_lt T hd
  by_cases h : y ≤ T % d
  · have hh : (T % d + d - y) % d = T % d - y := by
      rw [show T % d + d - y = (T % d - y) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hh, show T % d + d - (T % d - y) = y + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy]
  · have hh : (T % d + d - y) % d = T % d + d - y :=
      Nat.mod_eq_of_lt (by omega)
    rw [hh, show T % d + d - (T % d + d - y) = y by omega, Nat.mod_eq_of_lt hy]

private theorem folded_comm (q T : ℕ) (F G : ℕ → ℂ) :
    folded q T F G = folded q T G F := by
  unfold folded
  refine Finset.sum_congr rfl fun d _ => congrArg (divisorWeight q d * ·) ?_
  refine Finset.sum_bij (fun y _ => reflected d T y) ?_ ?_ ?_ ?_
  · intro y hy
    apply Finset.mem_range.mpr
    exact Nat.mod_lt _ (by have := Finset.mem_range.mp hy; omega)
  · intro a ha b hb hab
    rw [← reflected_involution d T a (Finset.mem_range.mp ha),
      ← reflected_involution d T b (Finset.mem_range.mp hb), hab]
  · intro b hb
    have hd : 0 < d := by have := Finset.mem_range.mp hb; omega
    exact ⟨reflected d T b, Finset.mem_range.mpr (Nat.mod_lt _ hd),
      reflected_involution d T b (Finset.mem_range.mp hb)⟩
  · intro y hy
    rw [reflected_involution d T y (Finset.mem_range.mp hy), mul_comm]

/-- Polarization of the signed quadratic Ramanujan fold. The cross term
    becomes a bilinear sum of reflected residue-class aggregates. -/
theorem mixed (q T : ℕ) (F G : ℕ → ℂ) (hq : 0 < q) :
    signed q T F G = folded q T F G := by
  have h := quadratic q T (F + G) hq
  rw [signed_add_left, signed_add_right, signed_add_right, signed_comm q T G F,
    folded_add_left, folded_add_right, folded_add_right, folded_comm q T G F,
    quadratic q T F hq, quadratic q T G hq] at h
  linear_combination h / 2

noncomputable def linear (q T : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ a ∈ units q, phase (-(T : ℝ) * (a : ℝ) / q) * transform q F a

private def unitAtOne (r : ℕ) : ℂ := if r = 1 then 1 else 0

private theorem one_mem_units (q : ℕ) (hq : 2 ≤ q) : 1 ∈ units q := by
  simp [units, show 1 < q by omega]

private theorem transform_unitAtOne (q a : ℕ) (hq : 2 ≤ q) :
    transform q unitAtOne a = phase ((a : ℝ) / q) := by
  unfold transform
  rw [Finset.sum_eq_single_of_mem 1 (one_mem_units q hq)]
  · simp [unitAtOne]
  · intro r _ hr
    simp [unitAtOne, hr]

private theorem fiber_unitAtOne (q d y : ℕ) (hq : 2 ≤ q) :
    fiber q d unitAtOne y = if 1 % d = y then 1 else 0 := by
  unfold fiber unitAtOne
  rw [Finset.sum_ite_eq']
  simp [one_mem_units q hq]

private theorem reflection_at_one (d T : ℕ) (hd : 0 < d) :
    reflected d (T + 1) (1 % d) = T % d := by
  by_cases h : d = 1
  · simp [h, reflected]
  have hOne : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
  unfold reflected
  rw [hOne, show T + 1 + d - 1 = T + d by omega, Nat.add_mod_right]

/-- The mixed term with the principal model uses a single Fourier transform
    with a known scalar multiplying it. Its complete numerator sum samples
    only the target class modulo each divisor. -/
theorem linear_fold (q T : ℕ) (F : ℕ → ℂ) (hq : 2 ≤ q) :
    linear q T F = ∑ d ∈ q.divisors, divisorWeight q d * fiber q d F (T % d) := by
  have hA : signed q (T + 1) F unitAtOne = linear q T F := by
    unfold signed linear
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [transform_unitAtOne q a hq, mul_right_comm]
    change Conjectures.Goldbach.ArcCoefficientSum.E (-((T + 1 : ℕ) : ℝ) * (a : ℝ) / q) *
      Conjectures.Goldbach.ArcCoefficientSum.E ((a : ℝ) / q) * transform q F a =
      Conjectures.Goldbach.ArcCoefficientSum.E (-(T : ℝ) * (a : ℝ) / q) * transform q F a
    rw [← Conjectures.Goldbach.ArcCoefficientSum.phase_add]
    congr 2
    push_cast
    ring
  rw [← hA, mixed q (T + 1) F unitAtOne (by omega)]
  unfold folded
  refine Finset.sum_congr rfl fun d hd => congrArg (divisorWeight q d * ·) ?_
  have hdpos := Nat.pos_of_mem_divisors hd
  have htarget : T % d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt _ hdpos)
  rw [Finset.sum_eq_single_of_mem _ htarget]
  · rw [fiber_unitAtOne q d _ hq, ← reflection_at_one d T hdpos,
      reflected_involution d (T + 1) _ (Nat.mod_lt _ hdpos), ite_eq_left rfl, mul_one]
  · intro y hy hne
    rw [fiber_unitAtOne q d _ hq, ite_eq_right, mul_zero]
    intro he
    apply hne
    simpa only [reflected_involution d (T + 1) y (Finset.mem_range.mp hy),
      reflection_at_one d T hdpos] using
      (congrArg (reflected d (T + 1)) he).symm

/-- The contribution of divisors of bounded size can be budgeted independently
    of the larger divisors, including the term with divisor equal to the modulus. -/
theorem small_divisors_le (q T B : ℕ) (F : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hFiber : ∀ d ∈ q.divisors, d ≤ B → ‖fiber q d F (T % d)‖ ≤ K) :
    ‖∑ d ∈ q.divisors.filter (· ≤ B), divisorWeight q d * fiber q d F (T % d)‖ ≤
      (q.divisors.card : ℝ) * B * K := by
  have hcoef (d : ℕ) : ‖divisorWeight q d‖ ≤ d := by
    rw [divisorWeight, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    have hmu : (|(ArithmeticFunction.moebius (q / d) : ℤ)| : ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q / d))
    simpa using mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg (α := ℝ) d)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisors.filter (· ≤ B), (B : ℝ) * K := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdq, hdB⟩ := Finset.mem_filter.mp hd
      rw [norm_mul]
      have hbd : (d : ℝ) ≤ B := by exact_mod_cast hdB
      exact mul_le_mul ((hcoef d).trans hbd) (hFiber d hdq hdB) (norm_nonneg _) (by positivity)
    _ = ((q.divisors.filter (· ≤ B)).card : ℝ) * ((B : ℝ) * K) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_filter_le q.divisors (· ≤ B)

end SexticSignedDivisorFold
