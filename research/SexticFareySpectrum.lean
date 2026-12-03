import SexticFareyClipping
import SexticFareyTransfer

open Filter MeasureTheory Set
open Conjectures.Goldbach.ArcCoefficientSum (E phase_add)

namespace SexticFareySpectrum

open SexticFareyClipping

noncomputable def width (q : ℕ) (r : ℝ) : ℝ := 1 / ((q : ℝ) * ((q : ℝ) + r))

noncomputable def halfWeight (m : ℤ) (q : ℕ) (r s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..width q r, E ((m : ℝ) * (s * t))

noncomputable def edgeWeight (m : ℤ) (P q : ℕ) [NeZero q] (sign : ℤ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range q, reciprocalRow q (P - q + 1) (m * sign) k *
    (halfWeight m q ((P : ℝ) - q + 1 + k) s - halfWeight m q P s)

noncomputable def circleWeight (m : ℤ) (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), E ((m : ℝ) * ((a : ℝ) / q))

noncomputable def row (P q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ∫ x in fareyCell P (q, a), E ((m : ℝ) * x)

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

private theorem sum_integer_frequency (m : ℤ) (q A : ℕ) [NeZero q] (sign : ℤ)
    (hSign : sign = 1 ∨ sign = -1) (w : ℕ → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      E ((m : ℝ) * ((a : ℝ) / q)) * w (neighborIndex q A (sign : ZMod q) a)) =
      ∑ k ∈ Finset.range q, reciprocalRow q A (m * sign) k * w k := by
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
  have hR : (∑ j ∈ Finset.range q, reciprocalRow q A (m * sign) j * w j) =
      ∑ j ∈ (Finset.range q).filter (fun j => IsUnit (u j)),
        ZMod.stdAddChar (( (m * sign : ℤ) : ZMod q) * (u j)⁻¹) * w j := by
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
    have hInv : (b : ZMod q) = s * (u (k b))⁻¹ := by
      have hU : IsUnit (u (k b)) := (Finset.mem_filter.mp (hmemK b hb)).2
      rw [← hm, mul_assoc, ZMod.mul_inv_of_unit _ hU, mul_one]
    have hChar : E ((m : ℝ) * ((b : ℝ) / q)) =
        ZMod.stdAddChar ((m * (b : ℤ) : ℤ) : ZMod q) := by
      rw [ZMod.stdAddChar_coe]
      unfold E
      push_cast
      congr 1
      ring
    rw [hChar]
    simp only [Int.cast_mul, Int.cast_natCast]
    change ZMod.stdAddChar ((m : ZMod q) * (b : ZMod q)) * w (k b) =
      ZMod.stdAddChar (((m : ZMod q) * s) * (u (k b))⁻¹) * w (k b)
    rw [mul_assoc, ← hInv]

private theorem translated_mode (m : ℤ) {P : ℕ} {l i r : ℕ × ℕ} (hl : l ∈ centers P)
    (hi : i ∈ centers P) (hr : r ∈ centers P)
    (hld : (i.2 : ℤ) * l.1 - (l.2 : ℤ) * i.1 = 1)
    (hrd : (r.2 : ℤ) * i.1 - (i.2 : ℤ) * r.1 = 1)
    (hlo : P < l.1 + i.1) (hro : P < i.1 + r.1) :
    (∫ x in fareyCell P i, E ((m : ℝ) * x)) =
      E ((m : ℝ) * center i) *
        (halfWeight m i.1 l.1 (-1) + halfWeight m i.1 r.1 1) := by
  let c := center i
  let f : ℝ → ℂ := fun t => E ((m : ℝ) * t)
  let L := width i.1 l.1
  let R := width i.1 r.1
  have hq : (0 : ℝ) < i.1 := by
    have hc := GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hi)
    exact_mod_cast hc.1
  have hL : 0 < L := by dsimp [L, width]; positivity
  have hR : 0 < R := by dsimp [R, width]; positivity
  have hab : c - L ≤ c + R := by linarith
  rw [fareyCell_eq_interval hl hi hr hld hrd hlo hro]
  change (∫ x in Ioc (c - L) (c + R), E ((m : ℝ) * x)) = _
  rw [← intervalIntegral.integral_of_le hab]
  have he (x : ℝ) : E ((m : ℝ) * x) = f c * f (x - c) := by
    dsimp only [f]
    rw [← phase_add]
    congr 1
    ring
  rw [show (fun x : ℝ => E ((m : ℝ) * x)) = (fun x => f c * f (x - c)) from funext he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  rw [show c - L - c = -L by ring, show c + R - c = R by ring]
  have hf : Continuous f := by unfold f E; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-L) 0) (hf.intervalIntegrable 0 R)]
  have hn : (∫ t in (-L)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..L, f (-t) := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := L)).symm
  rw [hn]
  simp only [halfWeight, f, L, R, c, neg_one_mul, one_mul]

/-- Each integer frequency on a fixed-denominator Farey row has a complete
Ramanujan term and two incomplete reciprocal corrections. -/
theorem row_eq (P q : ℕ) [NeZero q] (m : ℤ) (hq : 2 ≤ q) (hqP : q ≤ P) :
    row P q m = circleWeight m q * (halfWeight m q P (-1) + halfWeight m q P 1) +
      edgeWeight m P q 1 (-1) + edgeWeight m P q (-1) 1 := by
  let S := (Finset.range q).filter (fun a => a.Coprime q)
  let z (a : ℕ) := E ((m : ℝ) * ((a : ℝ) / q))
  let r (k : ℕ) : ℝ := (P : ℝ) - q + 1 + k
  let wl (k : ℕ) := halfWeight m q (r k) (-1) - halfWeight m q P (-1)
  let wr (k : ℕ) := halfWeight m q (r k) 1 - halfWeight m q P 1
  let kl := neighborIndex q (P - q + 1) ((1 : ℤ) : ZMod q)
  let kr := neighborIndex q (P - q + 1) ((-1 : ℤ) : ZMod q)
  let b := halfWeight m q P (-1) + halfWeight m q P 1
  have hterm (a : ℕ) (ha : a ∈ S) :
      (∫ x in fareyCell P (q, a), E ((m : ℝ) * x)) =
        z a * b + z a * wl (kl a) + z a * wr (kr a) := by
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
    have hlP := (GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hl)).2.1
    have huP := (GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hu)).2.1
    have hle := neighbor_denominator_eq P q a l.1 hqP hlP
      (by simpa [Nat.add_comm] using hlo) hac 1 hlm
    have hue := neighbor_denominator_eq P q a u.1 hqP huP huo hac (-1) hum
    have hL : (l.1 : ℝ) = r (kl a) := by
      simpa only [r, kl, Nat.cast_add, Nat.cast_sub hqP, Nat.cast_one] using
        congrArg (fun v : ℕ => (v : ℝ)) hle
    have hR : (u.1 : ℝ) = r (kr a) := by
      simpa only [r, kr, Nat.cast_add, Nat.cast_sub hqP, Nat.cast_one] using
        congrArg (fun v : ℕ => (v : ℝ)) hue
    have hLeftOrder : P < l.1 + (q, a).1 := by omega
    have hcell := translated_mode m hl hi hu hld hud hLeftOrder huo
    change _ = z a * (halfWeight m q (l.1 : ℝ) (-1) + halfWeight m q (u.1 : ℝ) 1) at hcell
    rw [hcell, hL, hR]
    dsimp only [b, wl, wr]
    ring
  have hL := sum_integer_frequency m q (P - q + 1) 1 (Or.inl rfl) wl
  have hR := sum_integer_frequency m q (P - q + 1) (-1) (Or.inr rfl) wr
  change (∑ a ∈ S, z a * wl (kl a)) = edgeWeight m P q 1 (-1) at hL
  change (∑ a ∈ S, z a * wr (kr a)) = edgeWeight m P q (-1) 1 at hR
  unfold row
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hL, hR]
  rfl


/-- Integrating two trigonometric polynomials against the target phase
on a Farey row gives a bilinear form whose kernel depends on the shifted
frequency `u + v - T`. -/
theorem product_row (P q T : ℕ) (U V : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∫ x in fareyCell P (q, a),
        (∑ u ∈ U, f u * E ((u : ℝ) * x)) *
        (∑ v ∈ V, g v * E ((v : ℝ) * x)) * E (-(T : ℝ) * x)) =
      ∑ u ∈ U, ∑ v ∈ V, (f u * g v) * row P q ((u : ℤ) + (v : ℤ) - (T : ℤ)) := by
  let S := (Finset.range q).filter (fun a => a.Coprime q)
  let mode (u v : ℕ) (x : ℝ) := E ((((u : ℤ) + (v : ℤ) - (T : ℤ) : ℤ) : ℝ) * x)
  let term (u v : ℕ) (x : ℝ) := (f u * g v) * mode u v x
  have hmul (u v : ℕ) (x : ℝ) :
      (f u * E ((u : ℝ) * x)) * (g v * E ((v : ℝ) * x)) * E (-(T : ℝ) * x) =
        term u v x := by
    dsimp only [term, mode]
    rw [show (f u * E ((u : ℝ) * x)) * (g v * E ((v : ℝ) * x)) * E (-(T : ℝ) * x) =
      (f u * g v) * (E ((u : ℝ) * x) * E ((v : ℝ) * x) * E (-(T : ℝ) * x)) by ring]
    rw [← phase_add, ← phase_add]
    congr 2
    push_cast
    ring
  have hpoint (x : ℝ) :
      (∑ u ∈ U, f u * E ((u : ℝ) * x)) *
        (∑ v ∈ V, g v * E ((v : ℝ) * x)) * E (-(T : ℝ) * x) =
      ∑ u ∈ U, ∑ v ∈ V, term u v x := by
    let a (u : ℕ) := f u * E ((u : ℝ) * x)
    let b (v : ℕ) := g v * E ((v : ℝ) * x)
    let c := E (-(T : ℝ) * x)
    change (∑ u ∈ U, a u) * (∑ v ∈ V, b v) * c = _
    calc
      _ = (∑ u ∈ U, a u * (∑ v ∈ V, b v)) * c :=
        congrArg (fun z : ℂ => z * c) (Finset.sum_mul U a _)
      _ = ∑ u ∈ U, (a u * (∑ v ∈ V, b v)) * c := Finset.sum_mul U _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => hmul u v x
  have hcon (u v : ℕ) : Continuous (term u v) := by
    unfold term mode E
    fun_prop
  have hcell (a : ℕ) : fareyCell P (q, a) ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hx.1.1.le, hx.1.2⟩
  simp_rw [hpoint]
  have hIntegral (a : ℕ) :
      (∫ x in fareyCell P (q, a), ∑ u ∈ U, ∑ v ∈ V, term u v x) =
        ∑ u ∈ U, ∑ v ∈ V, (f u * g v) * ∫ x in fareyCell P (q, a), mode u v x := by
    rw [integral_finsetSum U (fun u _ => ((continuous_finsetSum V
      (fun v _ => hcon u v)).integrableOn_Icc.mono_set (hcell a)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum V (fun v _ => (hcon u v).integrableOn_Icc.mono_set (hcell a))]
    simp only [term, integral_const_mul]
  change (∑ a ∈ S, ∫ x in fareyCell P (q, a), ∑ u ∈ U, ∑ v ∈ V, term u v x) = _
  simp_rw [hIntegral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  rfl

/-- Specialization to the genuine prime logarithm weights used in the residual. -/
theorem prime_row (P q T : ℕ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∫ x in fareyCell P (q, a), GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x)) =
    ∑ u ∈ Finset.range (T + 1), ∑ v ∈ Finset.range (T + 1),
      ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
        row P q ((u : ℤ) + (v : ℤ) - (T : ℤ)) := by
  simpa only [pow_two, GoldbachFourthMoment.primeSum, GoldbachFourthMoment.phase, E] using
    product_row P q T (Finset.range (T + 1)) (Finset.range (T + 1))
    (fun k => (GoldbachFourthMoment.primeWeight k : ℂ))
    (fun k => (GoldbachFourthMoment.primeWeight k : ℂ))


private theorem halfWeight_step (m : ℤ) (P q : ℕ) (hP : 0 < P) (hq : 0 < q)
    (r : ℝ) (hr : (P : ℝ) - q ≤ r) (s : ℝ) :
    ‖halfWeight m q (r + 1) s - halfWeight m q r s‖ ≤
      1 / ((q : ℝ) * (P : ℝ) ^ 2) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hlow : (P : ℝ) ≤ (q : ℝ) + r := by linarith
  have hA : 0 < (q : ℝ) + r := hPr.trans_le hlow
  have hB : 0 < (q : ℝ) + (r + 1) := by linarith
  have hcont : Continuous (fun t : ℝ => E ((m : ℝ) * (s * t))) := by
    unfold E
    fun_prop
  have horder : width q (r + 1) ≤ width q r := by
    unfold width
    exact one_div_le_one_div_of_le (mul_pos hqr hA)
      (mul_le_mul_of_nonneg_left (by linarith) hqr.le)
  unfold halfWeight
  rw [norm_sub_rev, intervalIntegral.integral_interval_sub_left
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (fun t _ => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr horder)]
  have hdiff : width q r - width q (r + 1) =
      1 / ((q : ℝ) * (((q : ℝ) + r) * ((q : ℝ) + (r + 1)))) := by
    unfold width
    field_simp [hqr.ne', hA.ne', hB.ne']
    ring
  rw [hdiff]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ hqr.le
  rw [sq]
  exact mul_le_mul hlow (by linarith) hPr.le hA.le

/-- The per-frequency endpoint bound uses the total variation of the
moving integration limit and the incomplete reciprocal sum bound. -/
theorem norm_edgeWeight_le (m : ℤ) (P q : ℕ) [NeZero q] (sign : ℤ) (s : ℝ)
    (hqP : q ≤ P) :
    ‖edgeWeight m P q sign s‖ ≤ reciprocalBudget q (m * sign) / (P : ℝ) ^ 2 := by
  let A := P - q + 1
  let z := reciprocalRow q A (m * sign)
  let r (k : ℕ) : ℝ := (P : ℝ) - q + 1 + k
  let w (k : ℕ) : ℂ := halfWeight m q (r k) s - halfWeight m q P s
  let B := reciprocalBudget q (m * sign)
  have hq : 0 < q := NeZero.pos q
  have hP : 0 < P := hq.trans_le hqP
  have hBn : 0 ≤ B := (norm_nonneg _).trans (reciprocal_prefix_le q A (m * sign) 0 (by omega))
  have hlast : w (q - 1) = 0 := by
    have he : r (q - 1) = (P : ℝ) := by
      dsimp [r]
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      ring
    simp [w, he]
  have hstep (k : ℕ) : r (k + 1) = r k + 1 := by dsimp [r]; push_cast; ring
  have hvar (k : ℕ) : ‖w (k + 1) - w k‖ ≤ 1 / ((q : ℝ) * (P : ℝ) ^ 2) := by
    dsimp only [w]
    rw [sub_sub_sub_cancel_right, hstep]
    exact halfWeight_step m P q hP hq (r k)
      (by dsimp [r]; linarith only [Nat.cast_nonneg (α := ℝ) k]) s
  change ‖∑ k ∈ Finset.range q, z k * w k‖ ≤ _
  have hparts := Finset.sum_range_by_parts' z w q
  simp only [smul_eq_mul] at hparts
  rw [hparts, hlast, mul_zero, zero_sub, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (q - 1), B * (1 / ((q : ℝ) * (P : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkq : k + 1 ≤ q := by have := Finset.mem_range.mp hk; omega
      rw [norm_mul]
      exact mul_le_mul (reciprocal_prefix_le q A (m * sign) _ hkq) (hvar k)
        (norm_nonneg _) hBn
    _ = ((q - 1 : ℕ) : ℝ) * (B * (1 / ((q : ℝ) * (P : ℝ) ^ 2))) := by
      simp [nsmul_eq_mul]
    _ ≤ (q : ℝ) * (B * (1 / ((q : ℝ) * (P : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le q 1) (by positivity)
    _ = B / (P : ℝ) ^ 2 := by
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have hPr : (0 : ℝ) < P := by exact_mod_cast hP
      field_simp [hqr.ne', hPr.ne']

private theorem high_sum_rows (P D : ℕ) (hD : 0 < D) (F : ℕ × ℕ → ℂ) :
    (∑ i ∈ (centers P).filter (fun i => D < i.1), F i) =
      ∑ q ∈ Finset.Ioc D P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), F (q, a) := by
  let S := (centers P).filter (fun i => D < i.1)
  have hmaps (i : ℕ × ℕ) (hi : i ∈ S) : i.1 ∈ Finset.Ioc D P := by
    obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Ioc.mpr ⟨hd, (GoldbachGRHArcs.mem_centers.mp (centers_eq_grh P ▸ hc)).2.1⟩
  change (∑ i ∈ S, F i) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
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
    exact (congrArg F he).symm


noncomputable def highKernel (P D : ℕ) (m : ℤ) : ℂ :=
  ∑ q ∈ Finset.Ioc D P, row P q m

noncomputable def primePairSpectrum (T P D : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (T + 1), ∑ v ∈ Finset.range (T + 1),
    ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
      highKernel P D ((u : ℤ) + (v : ℤ) - (T : ℤ))

/-- The signed residual plus the principal contribution is the shifted
prime-pair sum weighted by the Fourier coefficients of the actual cells. -/
theorem signedResidual_eq_sub (T P D : ℕ) (hD : 0 < D) :
    signedResidual T P D =
      primePairSpectrum T P D - ∑ q ∈ Finset.Ioc D P, fareyModelRow T P q := by
  have he := high_farey_prime_decomposition T P D
  rw [highFareyModel_eq_sum_rows T D P hD] at he
  have hsum := high_sum_rows P D hD
    (fun i => ∫ x in fareyCell P i, GoldbachFourthMoment.primeSum T x ^ 2 * E (-(T : ℝ) * x))
  rw [hsum] at he
  simp_rw [prime_row] at he
  have hSpectral :
      (∑ q ∈ Finset.Ioc D P, ∑ u ∈ Finset.range (T + 1), ∑ v ∈ Finset.range (T + 1),
        ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
          row P q ((u : ℤ) + (v : ℤ) - (T : ℤ))) = primePairSpectrum T P D := by
    rw [Finset.sum_comm]
    unfold primePairSpectrum highKernel
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
  rw [hSpectral] at he
  rw [he]
  abel

private theorem row_zero_re_nonneg (P q : ℕ) : 0 ≤ (row P q 0).re := by
  unfold row
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  simp [E, integral_const, Algebra.smul_def]

theorem highKernel_zero_re_nonneg (P D : ℕ) : 0 ≤ (highKernel P D 0).re := by
  unfold highKernel
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun q _ => row_zero_re_nonneg P q

noncomputable def offTargetSpectrum (T P D : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (T + 1), ∑ v ∈ (Finset.range (T + 1)).filter (fun v => u + v ≠ T),
    ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
      highKernel P D ((u : ℤ) + (v : ℤ) - (T : ℤ))

/-- Matching frequencies contribute a nonnegative real amount. -/
theorem offTargetSpectrum_re_le (T P D : ℕ) :
    (offTargetSpectrum T P D).re ≤ (primePairSpectrum T P D).re := by
  unfold offTargetSpectrum primePairSpectrum
  simp only [Complex.re_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1)) (fun v => u + v ≠ T)]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun v hv => ?_
  have hv' : u + v = T := by simpa using (Finset.mem_filter.mp hv).2
  have hz : (u : ℤ) + (v : ℤ) - (T : ℤ) = 0 := by
    have hc : (u : ℤ) + (v : ℤ) = (T : ℤ) := by exact_mod_cast hv'
    exact sub_eq_zero.mpr hc
  have hw (k : ℕ) : 0 ≤ GoldbachFourthMoment.primeWeight k := by
    unfold GoldbachFourthMoment.primeWeight
    split_ifs
    · exact Real.log_natCast_nonneg k
    · exact le_rfl
  rw [hz, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg (mul_nonneg (hw u) (hw v)) (highKernel_zero_re_nonneg P D)

/-- Subtracting the estimated principal contribution costs at most its norm
in the lower bound for the real part of the remaining sum. -/
theorem offTarget_sub_model_le_residual (T P D : ℕ) (hD : 0 < D) :
    (offTargetSpectrum T P D).re - ‖∑ q ∈ Finset.Ioc D P, fareyModelRow T P q‖ ≤
      (signedResidual T P D).re := by
  rw [signedResidual_eq_sub T P D hD, Complex.sub_re]
  exact sub_le_sub (offTargetSpectrum_re_le T P D) (Complex.re_le_norm _)

open SexticPrimePairReduction (sexticTarget sqrtShellIntegral primePowerPairs)
open SexticFareyTransfer (order HasCellEstimate sexticTarget_tendsto clipping_geometry)

/-- A pointwise floor for the off-target shifted prime-pair spectrum
implies the original count, with half the margin spent on the principal model. -/
theorem sufficient_for_frozen_statement_of_offTargetSpectrum
    (hGRH : ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate)
    (hOff : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      (-((1 / 4 - δ) * (T : ℝ)) ≤ (offTargetSpectrum T (order T) (cutoff T)).re)) :
    ∃ bound : ℕ, ∀ index ≥ bound, (10 : ℕ) ^ 12 < index →
      2 * (sexticTarget index).sqrt * Nat.log 2 (sexticTarget index) <
        (primePowerPairs (sexticTarget index)).card := by
  apply SexticFareyTransfer.sufficient_for_frozen_statement_of_signedResidual hGRH hShell hCell
  obtain ⟨δ, hδ, hOff⟩ := hOff
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hOff, eventually_highFareyModel_le (δ / 2) (half_pos hδ),
    sexticTarget_tendsto.eventually clipping_geometry] with n hOff hModel hGeo
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  have hD : 0 < D := hGeo.1
  change -((1 / 4 - δ) * (T : ℝ)) ≤ (offTargetSpectrum T P D).re at hOff
  change ‖∑ i ∈ (centers P).filter (fun i => D < i.1),
    ∫ x in fareyCell P i, GoldbachGRHModel.model T i x ^ 2 * E (-(T : ℝ) * x)‖ ≤
      (δ / 2) * (T : ℝ) at hModel
  rw [highFareyModel_eq_sum_rows T D P hD] at hModel
  exact (show -((1 / 4 - δ / 2) * (T : ℝ)) ≤
    (offTargetSpectrum T P D).re - ‖∑ q ∈ Finset.Ioc D P, fareyModelRow T P q‖ from
    by linarith only [hOff, hModel]).trans (offTarget_sub_model_le_residual T P D hD)

end SexticFareySpectrum

#print axioms SexticFareySpectrum.row_eq
#print axioms SexticFareySpectrum.norm_edgeWeight_le
#print axioms SexticFareySpectrum.offTarget_sub_model_le_residual
#print axioms SexticFareySpectrum.sufficient_for_frozen_statement_of_offTargetSpectrum
