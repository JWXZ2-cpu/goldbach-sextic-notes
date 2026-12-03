import Mathlib

open MeasureTheory

namespace SexticOuterArcCover

/-- Same reduced-rational arcs as in the square-root cutoff, with generic parameters. -/
def arcs (T Q H : ℕ) : Set ℝ :=
  {x | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |x - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * T)}

theorem measurable_arcs (T Q H : ℕ) : MeasurableSet (arcs T Q H) := by
  have h : arcs T Q H =
      ⋃ q : ℕ, ⋃ a : ℕ, ⋃ (_ : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q),
        {x : ℝ | |x - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * T)} := by
    ext x
    simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion]
    aesop
  rw [h]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a =>
    MeasurableSet.iUnion fun _ => measurableSet_le
      (show Continuous (fun x : ℝ => |x - (a : ℝ) / q|) by fun_prop).measurable
      measurable_const

theorem arcs_mono (T H : ℕ) : Monotone (fun Q => arcs T Q H) := by
  rintro Q P hQP x ⟨q, a, hq, hqQ, ha, hcop, hx⟩
  exact ⟨q, a, hq, hqQ.trans hQP, ha, hcop, hx⟩

theorem cover {T P H : ℕ} (hT : 0 < T) (hP : 0 < P) (hscale : T ≤ (P + 1) * H) :
    Set.Icc (0 : ℝ) 1 ⊆ arcs T P H := by
  intro x hx
  obtain ⟨r, hr, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le x hP
  have hq : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hP' : (1 : ℝ) < (P : ℝ) + 1 := by exact_mod_cast (show 1 < P + 1 by omega)
  have ht : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsc : (T : ℝ) ≤ ((P : ℝ) + 1) * (H : ℝ) := by exact_mod_cast hscale
  have hstrict : 1 / (((P : ℝ) + 1) * r.den) < 1 / (r.den : ℝ) := by
    apply one_div_lt_one_div_of_lt hq
    nlinarith [mul_pos (sub_pos.mpr hP') hq]
  have hr' : |x - (r.num : ℝ) / r.den| ≤ 1 / (((P : ℝ) + 1) * r.den) := by
    simpa only [Rat.cast_def] using hr
  have hclose : |x * r.den - (r.num : ℝ)| < 1 := by
    have hlt := (lt_div_iff₀ hq).1 (hr'.trans_lt hstrict)
    have hmul : |x - (r.num : ℝ) / r.den| * (r.den : ℝ) =
        |(x - (r.num : ℝ) / r.den) * (r.den : ℝ)| := by
      rw [abs_mul, abs_of_pos hq]
    rwa [hmul, sub_mul, div_mul_cancel₀ _ hq.ne'] at hlt
  have hf := abs_lt.mp hclose
  have hlo : 0 ≤ r.num := by
    by_contra! hh
    have hh' : (r.num : ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    linarith [mul_nonneg hx.1 hq.le]
  have hhi : r.num ≤ (r.den : ℤ) := by
    by_contra! hh
    have hh' : (r.den : ℝ) + 1 ≤ (r.num : ℝ) := by
      exact_mod_cast (show (r.den : ℤ) + 1 ≤ r.num by omega)
    linarith [mul_le_of_le_one_left hq.le hx.2]
  have hnum : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hlo
  have hden : r.num.toNat ≤ r.den := by omega
  have hcop : Nat.Coprime r.num.toNat r.den := by
    have habs : r.num.toNat = r.num.natAbs := by omega
    simpa only [habs] using r.reduced
  have hconvert : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast hnum
  refine ⟨r.den, r.num.toNat, r.den_pos, hrden, hden, hcop, ?_⟩
  rw [hconvert]
  refine hr'.trans ?_
  apply (div_le_div_iff₀ (mul_pos (by linarith) hq) (mul_pos hq ht)).2
  rw [one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hsc hq.le]

theorem cover_outer {T D P H : ℕ} (hT : 0 < T) (hP : 0 < P)
    (hscale : T ≤ (P + 1) * H) :
    Set.Icc (0 : ℝ) 1 \ arcs T D H ⊆
      {x | ∃ q a : ℕ, D < q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |x - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * T)} := by
  rintro x ⟨hx, hout⟩
  obtain ⟨q, a, hq, hqP, ha, hcop, hax⟩ := cover hT hP hscale hx
  refine ⟨q, a, ?_, hqP, ha, hcop, hax⟩
  exact lt_of_not_ge fun hqD => hout ⟨q, a, hq, hqD, ha, hcop, hax⟩

/-- Two different reduced denominators give centers at least one determinant unit apart. -/
theorem separation {q r a b : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r) :
    1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
  have hcross : a * r ≠ b * q := by
    intro he
    have h₁ : q ∣ r := ha.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
    have h₂ : r ∣ q := hb.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
    exact hne (Nat.dvd_antisymm h₁ h₂)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [show (a : ℝ) / q - (b : ℝ) / r = (a * r - b * q) / (q * r) by field_simp,
    abs_div, abs_of_pos (mul_pos hqr hrr)]
  apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).2
  rcases lt_or_gt_of_ne hcross with hab | hba
  · have hgap : (a : ℝ) * r + 1 ≤ b * q := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [neg_le_abs ((a : ℝ) * r - b * q)]
  · have hgap : (b : ℝ) * q + 1 ≤ a * r := by exact_mod_cast Nat.succ_le_of_lt hba
    linarith [le_abs_self ((a : ℝ) * r - b * q)]

/-- A Farey cell beyond the cutoff can touch the small-denominator arcs only near order `P`. -/
theorem denominator_of_overlap {T D P H q a : ℕ} {x : ℝ} (hT : 0 < T) (hP : 2 ≤ P)
    (hscale : H * (P - 1) ≤ T) (hq : D < q) (ha : Nat.Coprime a q)
    (hx : |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * P)) (hinside : x ∈ arcs T D H) :
    P ≤ q + D + 1 := by
  obtain ⟨r, b, hr, hrD, _, hb, hxb⟩ := hinside
  have hqn : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqn
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hPr : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hP₁ : 0 < (P : ℝ) - 1 := by linarith
  have hHWidth : (H : ℝ) / T ≤ 1 / ((P : ℝ) - 1) := by
    apply (div_le_div_iff₀ hTr hP₁).2
    rw [one_mul]
    have hh : (H : ℝ) * (((P - 1 : ℕ) : ℝ)) ≤ (T : ℝ) := by exact_mod_cast hscale
    rwa [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one] at hh
  have hsep := separation hqn (show 0 < r by omega) (by omega : q ≠ r) ha hb
  have hdist := abs_sub_le ((a : ℝ) / q) x ((b : ℝ) / r)
  rw [abs_sub_comm ((a : ℝ) / q) x] at hdist
  have hsum : 1 ≤ (r : ℝ) / P + (q : ℝ) * ((H : ℝ) / T) := by
    apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).1
    calc
      _ ≤ _ := hsep
      _ ≤ _ := hdist
      _ ≤ 1 / ((q : ℝ) * P) + (H : ℝ) / ((r : ℝ) * T) := add_le_add hx hxb
      _ = _ := by field_simp
  have hcoeff : 1 ≤ ((r : ℝ) + q) / ((P : ℝ) - 1) := by
    rw [add_div, div_eq_mul_one_div (q : ℝ)]
    apply hsum.trans
    exact add_le_add (div_le_div_of_nonneg_left hrr.le hP₁ (by linarith))
      (mul_le_mul_of_nonneg_left hHWidth hqr.le)
  have hfinal := (le_div_iff₀ hP₁).1 hcoeff
  have hcast : (P : ℝ) ≤ (q : ℝ) + D + 1 := by
    linarith [show (r : ℝ) ≤ D by exact_mod_cast hrD]
  exact_mod_cast hcast

/-- A finite partial-sum bound tolerates numerator-dependent complex arc weights
    with bounded variation. -/
theorem weighted_sum_bound (N : ℕ) (z w : ℕ → ℂ) (B : ℝ)
    (hB : ∀ k ≤ N, ‖∑ j ∈ Finset.range k, z j‖ ≤ B) :
    ‖∑ i ∈ Finset.range N, z i * w i‖ ≤
      B * (‖w (N - 1)‖ + ∑ i ∈ Finset.range (N - 1), ‖w (i + 1) - w i‖) := by
  have hparts := Finset.sum_range_by_parts' z w N
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, mul_add, Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_right (hB N le_rfl) (norm_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right (hB _ ?_) (norm_nonneg _)
  have hi' := Finset.mem_range.mp hi
  omega

/-!
To use the Farey geometry for the principal model, choose `P = T / H + 1`
with natural division. In the order-`P` Farey sequence take the mediants as
the boundaries of the cells. For a fixed denominator `q > D`, the left and
right neighbor denominators run over `P-q < r ≤ P` with `gcd(r,q)=1`.
The center numerator is the inverse of `r` modulo `q`, with the sign
depending on the side. The corresponding cell width is `1 / (q * (q+r))`.

Let `V(β) = ∑_{1≤k≤T} e(kβ)`. The integral of `V(β)^2 * e(-Tβ)`
from zero to the cell boundary has endpoint norm plus total variation
at most `2*T` as a function of `r`, using Parseval and the monotonicity
of the width. Apply `weighted_sum_bound` with the incomplete reciprocal
sum estimate in `Conjectures.Goldbach.B13InnerLowNearAndEndpointSaving`.
The complete Kloosterman bound there gives a prefix norm of
`O(log(q) * τ(q) * sqrt(q * gcd(T,q)))`. For squarefree `q` the
gcd is at most `2*n` at `T = 2*n^6`; all other moduli have zero model
coefficient. Dividing by `φ(q)^2` and summing `q > D` gives
`O(T * sqrt(n) * D^(-1/2+o(1)))` using `le_log_mul_totient`.

Each small-denominator cell lies in its symmetric arc. For denominator
`r ≤ D`, a cell half-width is at least `1/(r*(P+r))`. Its arc radius
is at most `1/(r*(P-1))`, so the excess interval on either side has
length `O(1/P^2)`. The excess has total measure `O(D^2/P^2)`.
By `denominator_of_overlap` it meets outer cells only when
`q ≥ P-D-1`. For `D = o(P)`, the squared principal model on that set
is `O(T^2 * log(P)^2 / P^2)`. Thus the clipped area costs
`O(T^2 * D^2 * log(P)^2 / P^4)`, which is `o(T)` at the
square-root cutoff and its stated arc width.

These estimates outline the Farey principal model, with the Farey cell
identities and analytic estimates above still to be assembled in Lean.
Replacing the model by the true prime sum requires an additional signed
estimate on the mixed and quadratic prime-error terms.
-/

end SexticOuterArcCover
