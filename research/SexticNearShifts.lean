import SexticFareySpectrum

open Filter MeasureTheory
open Conjectures.Goldbach.ArcCoefficientSum (E)

namespace SexticNearShifts

open SexticFareyClipping (reciprocalBudget)
open SexticFareySpectrum

theorem circleWeight_le (q : ℕ) (m : ℤ) (hq : 2 ≤ q) :
    ‖circleWeight m q‖ ≤ (q.gcd m.natAbs : ℝ) := by
  let k := m.natAbs
  let S := (Finset.range q).filter (fun a => a.Coprime q)
  let c := Conjectures.Goldbach.RamanujanSumBasics_aux.cR q k
  have hS : S = (Finset.Icc 0 q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
    constructor
    · rintro ⟨hlt, hc⟩
      exact ⟨hlt.le, hc⟩
    · rintro ⟨hle, hc⟩
      refine ⟨lt_of_le_of_ne hle fun he => ?_, hc⟩
      rw [he, Nat.coprime_self] at hc
      omega
  have hC := (Conjectures.Goldbach.RamanujanSumBounds q k hq).2.1
  have hpos (a : ℕ) :
      E ((k : ℝ) * ((a : ℝ) / q)) =
        Conjectures.Goldbach.RamanujanSumBasics_aux.E ((a : ℝ) * (k : ℝ) / q) := by
    unfold E Conjectures.Goldbach.RamanujanSumBasics_aux.E
    congr 1
    push_cast
    ring
  by_cases hm : 0 ≤ m
  · have hk : (k : ℤ) = m := Int.natAbs_of_nonneg hm
    have hk' : (k : ℝ) = (m : ℝ) := by exact_mod_cast hk
    have he : circleWeight m q = c := by
      unfold circleWeight c Conjectures.Goldbach.RamanujanSumBasics_aux.cR
      rw [← hS, ← hk']
      exact Finset.sum_congr rfl (fun a _ => hpos a)
    exact he ▸ hC
  · have hk : -(k : ℤ) = m := by dsimp [k]; omega
    have hk' : -(k : ℝ) = (m : ℝ) := by exact_mod_cast hk
    open scoped ComplexConjugate in
    have he : circleWeight m q = conj c := by
      unfold circleWeight c Conjectures.Goldbach.RamanujanSumBasics_aux.cR
      rw [← hS, map_sum, ← hk']
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← hpos]
      unfold E
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [he, Complex.norm_conj]
    exact hC

theorem halfWeight_at_order_le (m : ℤ) (P q : ℕ) (s : ℝ) (hq : 0 < q)
    (hP : 0 < P) :
    ‖halfWeight m q (P : ℝ) s‖ ≤ 1 / ((q : ℝ) * (P : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hw : 0 ≤ width q (P : ℝ) := by unfold width; positivity
  unfold halfWeight
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (fun t _ => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
  rw [one_mul, sub_zero, abs_of_nonneg hw]
  unfold width
  exact one_div_le_one_div_of_le (mul_pos hqr hPr) (by gcongr; linarith)

noncomputable def orderLogFactor (P : ℕ) : ℝ :=
  (3 + 2 * Real.log (P : ℝ)) * (1 + Real.log (P : ℝ))

theorem divisor_sum_Ioc_le (P D : ℕ) :
    (∑ q ∈ Finset.Ioc D P, (q.divisors.card : ℝ)) ≤ (P : ℝ) * (1 + Real.log P) := by
  let f := fun q : ℕ => (q.divisors.card : ℝ)
  have hi : (Finset.range P).image (fun q : ℕ => q + 1) = Finset.Icc 1 P := by
    ext q
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      omega
    · rintro ⟨h₁, h₂⟩
      exact ⟨q - 1, by omega, by omega⟩
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 P, f q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have := Finset.mem_Ioc.mp hq
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · intro q _ _
        exact Nat.cast_nonneg _
    _ = ∑ q ∈ Finset.range P, f (q + 1) := by
      rw [← hi, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
    _ ≤ _ := SexticFareyClipping.sum_divisor_count_le P

private theorem card_Ioc_le (P D : ℕ) : (Finset.Ioc D P).card ≤ P := by simp

/-- For a nonzero shifted frequency, the summed symmetric and endpoint
bounds remain small when its absolute value is small. -/
theorem highKernel_near_le (P D M : ℕ) (m : ℤ) (hD : 0 < D) (hDP : D ≤ P)
    (hm : m ≠ 0) (hmM : m.natAbs ≤ M) :
    ‖highKernel P D m‖ ≤ 2 * (M : ℝ) / D +
      2 * orderLogFactor P * (M : ℝ) / Real.sqrt P := by
  have hP : 0 < P := hD.trans_le hDP
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hM : 1 ≤ M := (Int.natAbs_pos.mpr hm).trans_le hmM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogP : 0 ≤ Real.log (P : ℝ) := Real.log_natCast_nonneg P
  let A := 2 * (M : ℝ) / ((D : ℝ) * P)
  let B := 2 * (3 + 2 * Real.log (P : ℝ)) * (M : ℝ) * Real.sqrt P / (P : ℝ) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (q : ℕ) [NeZero q] (hq : q ≤ P) (sign : ℤ) (hs : sign.natAbs = 1) (s : ℝ) :
      ‖edgeWeight m P q sign s‖ ≤ (B / 2) * (q.divisors.card : ℝ) := by
    have hG : (q.gcd m.natAbs : ℝ) ≤ M := by
      exact_mod_cast (Nat.gcd_le_right q (Int.natAbs_pos.mpr hm)).trans hmM
    have hG' : Real.sqrt (q.gcd m.natAbs : ℝ) ≤ (M : ℝ) := by
      have hMul := mul_nonneg (sub_nonneg.mpr hMr) (Nat.cast_nonneg (α := ℝ) M)
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, hG.trans (by nlinarith only [hMul])⟩
    have hqR : (q : ℝ) ≤ P := by exact_mod_cast hq
    have hqP' : Real.sqrt (q : ℝ) ≤ Real.sqrt P := Real.sqrt_le_sqrt hqR
    have hlog : Real.log (q : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by exact_mod_cast NeZero.pos q) hqR
    apply (norm_edgeWeight_le m P q sign s hq).trans
    unfold reciprocalBudget
    rw [Int.natAbs_mul, hs, mul_one]
    have hcoef : (3 + 2 * Real.log (q : ℝ)) *
        ((q.divisors.card : ℝ) * Real.sqrt (q.gcd m.natAbs : ℝ) * Real.sqrt (q : ℝ)) ≤
        (3 + 2 * Real.log (P : ℝ)) * ((q.divisors.card : ℝ) * M * Real.sqrt P) := by
      have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
      gcongr
    exact (div_le_div_of_nonneg_right hcoef (by positivity)).trans_eq (by dsimp [B]; ring)
  have hrow (q : ℕ) (hq : q ∈ Finset.Ioc D P) : ‖row P q m‖ ≤ A + B * (q.divisors.card : ℝ) := by
    obtain ⟨hDq, hqP⟩ := Finset.mem_Ioc.mp hq
    have : NeZero q := ⟨by omega⟩
    have hqb : 2 ≤ q := by omega
    have hq0 : 0 < q := by omega
    have hqR : (D : ℝ) ≤ q := by exact_mod_cast hDq.le
    have hsingle (s : ℝ) : ‖halfWeight m q (P : ℝ) s‖ ≤ 1 / ((D : ℝ) * P) :=
      (halfWeight_at_order_le m P q s hq0 hP).trans
        (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have hW : ‖halfWeight m q (P : ℝ) (-1) + halfWeight m q (P : ℝ) 1‖ ≤
        2 / ((D : ℝ) * P) := by
      refine (norm_add_le _ _).trans ?_
      exact (add_le_add (hsingle (-1)) (hsingle 1)).trans_eq (by ring)
    have hC : ‖circleWeight m q‖ ≤ M := (circleWeight_le q m hqb).trans
      (by exact_mod_cast (Nat.gcd_le_right q (Int.natAbs_pos.mpr hm)).trans hmM)
    have hmain : ‖circleWeight m q *
        (halfWeight m q (P : ℝ) (-1) + halfWeight m q (P : ℝ) 1)‖ ≤ A := by
      rw [norm_mul]
      exact (mul_le_mul hC hW (norm_nonneg _) (by positivity)).trans_eq (by dsimp [A]; ring)
    rw [row_eq P q m hqb hqP]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    linarith only [hmain, hb q hqP 1 (by decide) (-1), hb q hqP (-1) (by decide) 1]
  have HP : (P : ℝ) = (Real.sqrt P) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg P)).symm
  calc
    _ ≤ ∑ q ∈ Finset.Ioc D P, ‖row P q m‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Ioc D P, (A + B * (q.divisors.card : ℝ)) := Finset.sum_le_sum hrow
    _ = ((Finset.Ioc D P).card : ℝ) * A + B * (∑ q ∈ Finset.Ioc D P, (q.divisors.card : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ (P : ℝ) * A + B * ((P : ℝ) * (1 + Real.log P)) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast card_Ioc_le P D) hA)
        (mul_le_mul_of_nonneg_left (divisor_sum_Ioc_le P D) hB)
    _ = _ := by
      dsimp [A, B, orderLogFactor]
      generalize Real.log (P : ℝ) = L
      have hS : Real.sqrt (P : ℝ) ≠ 0 := (Real.sqrt_pos.2 hPr).ne'
      generalize Real.sqrt (P : ℝ) = R at HP hS ⊢
      rw [HP]
      field_simp [hDr.ne', hS]


/-- The nonzero frequencies in the specified band. -/
noncomputable def nearSpectrum (T P D M : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (T + 1),
    ∑ v ∈ (Finset.range (T + 1)).filter (fun v => u + v ≠ T ∧
      ((u : ℤ) + (v : ℤ) - (T : ℤ)).natAbs ≤ M),
      ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
        highKernel P D ((u : ℤ) + (v : ℤ) - (T : ℤ))

theorem norm_primeWeight_le {u T : ℕ} (huT : u ≤ T) :
    ‖(GoldbachFourthMoment.primeWeight u : ℂ)‖ ≤ Real.log T := by
  unfold GoldbachFourthMoment.primeWeight
  split_ifs with hu
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg u)]
    exact Real.log_le_log (by exact_mod_cast hu.pos) (by exact_mod_cast huT)
  · simpa using Real.log_natCast_nonneg T

theorem norm_nearSpectrum_le (T P D M : ℕ) (hD : 0 < D) (hDP : D ≤ P) (hM : 1 ≤ M) :
    ‖nearSpectrum T P D M‖ ≤
      ((T : ℝ) + 1) * (Real.log T) ^ 2 *
        (6 * (M : ℝ) ^ 2 / D + 6 * orderLogFactor P * (M : ℝ) ^ 2 / Real.sqrt P) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hD.trans_le hDP
  let B := 2 * (M : ℝ) / D + 2 * orderLogFactor P * (M : ℝ) / Real.sqrt P
  let U := Finset.range (T + 1)
  let m (u v : ℕ) : ℤ := (u : ℤ) + (v : ℤ) - (T : ℤ)
  let V (u : ℕ) := U.filter (fun v => u + v ≠ T ∧ (m u v).natAbs ≤ M)
  let X (u v : ℕ) :=
    ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
      highKernel P D (m u v)
  have hcard (u : ℕ) : (V u).card ≤ 3 * M := by
    let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have h := Finset.card_le_card_of_injOn (s := V u) (t := I) (m u) (by
      intro v hv
      have ha := (Finset.mem_filter.mp hv).2.2
      apply Finset.mem_Icc.mpr
      constructor <;> omega) (by
      intro v _ v' _ hv
      dsimp [m] at hv
      omega)
    have hI : I.card = 2 * M + 1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    omega
  have hB : 0 ≤ B := by
    dsimp [B, orderLogFactor]
    have := Real.log_natCast_nonneg P
    positivity
  have hlog := Real.log_natCast_nonneg T
  have hterm (u v : ℕ) (hu : u ∈ U) (hv : v ∈ V u) : ‖X u v‖ ≤ (Real.log T) ^ 2 * B := by
    have hV := Finset.mem_filter.mp hv
    have hzero : m u v ≠ 0 := by
      dsimp [m]
      have hn := hV.2.1
      omega
    have hu' : u ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hv' : v ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hV.1)
    dsimp only [X]
    rw [norm_mul, norm_mul, sq]
    exact mul_le_mul (mul_le_mul (norm_primeWeight_le hu') (norm_primeWeight_le hv')
      (norm_nonneg _) hlog) (highKernel_near_le P D M (m u v) hD hDP hzero hV.2.2)
      (norm_nonneg _) (mul_nonneg hlog hlog)
  change ‖∑ u ∈ U, ∑ v ∈ V u, X u v‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ U, (3 * (M : ℝ)) * ((Real.log T) ^ 2 * B) := by
      refine Finset.sum_le_sum fun u hu => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ v ∈ V u, (Real.log T) ^ 2 * B := Finset.sum_le_sum fun v hv => hterm u v hu hv
        _ = ((V u).card : ℝ) * ((Real.log T) ^ 2 * B) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard u) (by positivity)
    _ = _ := by simp [U, B]; ring

theorem sextic_binary_log_le (n : ℕ) (hn : 2 ≤ n) :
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


open SexticPrimePairReduction (sexticTarget)
open SexticFareyTransfer (order clipping_geometry sexticTarget_tendsto)
open SexticFareyClipping (cutoff)

/-- Near shifts up to the fourth root of the sextic index have sublinear
total contribution even when summed in absolute value. -/
theorem eventually_nearSpectrum_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      ‖nearSpectrum T (order T) (cutoff T) n.sqrt.sqrt‖ ≤ ε * (T : ℝ) := by
  have hSmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (show 0 < ε / 2000000 by positivity)
  filter_upwards [SexticRamanujanTail.eventually_mul_sq_le_cutoff 1 (by decide),
    sexticTarget_tendsto.eventually clipping_geometry, eventually_ge_atTop (2 : ℕ),
    tendsto_natCast_atTop_atTop.eventually hSmall] with n hd hg hn hsmall
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  let M := n.sqrt.sqrt
  let L := Real.log (n : ℝ)
  let R := Real.sqrt (n : ℝ)
  have hD : 0 < D := hg.1
  have hD2 : n ^ 2 ≤ D := by
    change 1 * n ^ 2 ≤ D at hd
    rwa [one_mul] at hd
  have hNarrow : 0 < GoldbachGRHBudget.narrow T := by
    unfold GoldbachGRHBudget.narrow
    exact pow_pos (Nat.log_pos (by decide) (by omega)) 2
  have hDP : D ≤ P := (SexticFareyClipping.order_scales hD hNarrow hg.2).2.1
  have hM : 1 ≤ M := Nat.sqrt_pos.2 (Nat.sqrt_pos.2 (by omega))
  have hT : (1 : ℝ) ≤ T := by
    exact_mod_cast (show 0 < T by dsimp [T, sexticTarget]; positivity)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 / 2 ≤ L := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
    linarith [Real.log_two_gt_d9]
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRsq : R ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hMn : (M : ℝ) ^ 2 ≤ R := by
    have hn' : (n.sqrt : ℝ) ≤ R :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
    exact (show (M : ℝ) ^ 2 ≤ (n.sqrt : ℝ) by exact_mod_cast Nat.sqrt_le' n.sqrt).trans hn'
  have hnD : (n : ℝ) ≤ D := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans hD2
  have hnP : (n : ℝ) ≤ Real.sqrt P :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hD2.trans hDP)
  have hrD : (M : ℝ) ^ 2 / (D : ℝ) ≤ 1 / R := by
    have hdR : (0 : ℝ) < D := by exact_mod_cast hD
    calc
      _ ≤ R / (D : ℝ) := div_le_div_of_nonneg_right hMn hdR.le
      _ ≤ R / (n : ℝ) := div_le_div_of_nonneg_left hR.le (by positivity) hnD
      _ = _ := by rw [← hRsq]; field_simp
  have hrP : (M : ℝ) ^ 2 / Real.sqrt P ≤ 1 / R := by
    calc
      _ ≤ R / Real.sqrt P := div_le_div_of_nonneg_right hMn (Real.sqrt_nonneg _)
      _ ≤ R / (n : ℝ) := div_le_div_of_nonneg_left hR.le (by positivity) hnP
      _ = _ := by rw [← hRsq]; field_simp
  have hlogP : Real.log (P : ℝ) ≤ 32 * L := by
    have ha : Real.log (P : ℝ) ≤ 2 * (Nat.log 2 (T + 2) : ℝ) :=
      SexticFareyClipping.sextic_order_log_le n
    have hb : (Nat.log 2 (T + 2) : ℝ) ≤ 16 * L := sextic_binary_log_le n hn
    linarith only [ha, hb]
  have hlogT : Real.log (T : ℝ) ≤ 8 * L := by
    have hpow : T ≤ n ^ 8 := by
      have hs : 2 ≤ n ^ 2 := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
      unfold T sexticTarget
      calc
        2 * n ^ 6 ≤ n ^ 2 * n ^ 6 := Nat.mul_le_mul_right _ hs
        _ = n ^ 8 := by rw [← pow_add]
    have hpowR : (T : ℝ) ≤ (n : ℝ) ^ 8 := by exact_mod_cast hpow
    have hlog := Real.log_le_log (show (0 : ℝ) < T by linarith) hpowR
    rw [Real.log_pow] at hlog
    simpa [L] using hlog
  have hFactor0 : 0 ≤ orderLogFactor P := by
    unfold orderLogFactor
    have := Real.log_natCast_nonneg P
    positivity
  have hFactor : orderLogFactor P ≤ 2380 * L ^ 2 := by
    unfold orderLogFactor
    have hq := Real.log_natCast_nonneg P
    calc
      _ ≤ (70 * L) * (34 * L) := mul_le_mul (by linarith only [hL, hlogP])
        (by linarith only [hL, hlogP]) (by positivity) (by linarith only [hL])
      _ = _ := by ring
  have h1 : 1 ≤ 4 * L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1 / 2)]
  have hPart : 6 * (M : ℝ) ^ 2 / D + 6 * orderLogFactor P * (M : ℝ) ^ 2 / Real.sqrt P ≤
      (14304 * L ^ 2) / R := by
    calc
      _ = 6 * ((M : ℝ) ^ 2 / D) +
          (6 * orderLogFactor P) * ((M : ℝ) ^ 2 / Real.sqrt P) := by ring
      _ ≤ 6 * (1 / R) + (6 * (2380 * L ^ 2)) * (1 / R) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hrD (by norm_num))
          (mul_le_mul (by gcongr) hrP (by positivity) (by positivity))
      _ = (6 * (1 + 2380 * L ^ 2)) / R := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h1]) hR.le
  have hSq := pow_le_pow_left₀ (Real.log_natCast_nonneg T) hlogT 2
  have hProd : ((T : ℝ) + 1) * (Real.log T) ^ 2 ≤ 2 * (T : ℝ) * (8 * L) ^ 2 :=
    mul_le_mul (by linarith only [hT]) hSq (by positivity) (by positivity)
  have hdense : L ^ 4 ≤ (ε / 2000000) * R := by
    have hs := hsmall
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
    exact hs
  have hbudget : 2000000 * (L ^ 4 / R) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hR]
    linarith only [hdense]
  calc
    _ ≤ ((T : ℝ) + 1) * (Real.log T) ^ 2 *
        (6 * (M : ℝ) ^ 2 / D + 6 * orderLogFactor P * (M : ℝ) ^ 2 / Real.sqrt P) :=
      norm_nearSpectrum_le T P D M hD hDP hM
    _ ≤ (2 * (T : ℝ) * (8 * L) ^ 2) * ((14304 * L ^ 2) / R) :=
      mul_le_mul hProd hPart (by positivity) (by positivity)
    _ = (1830912 * (L ^ 4 / R)) * (T : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by norm_num : (1830912 : ℝ) ≤ 2000000)
        (by positivity : 0 ≤ L ^ 4 / R)).trans hbudget) (by positivity)


noncomputable def farSpectrum (T P D M : ℕ) : ℂ :=
  ∑ u ∈ Finset.range (T + 1),
    ∑ v ∈ (Finset.range (T + 1)).filter (fun v : ℕ =>
      M < ((u : ℤ) + (v : ℤ) - (T : ℤ)).natAbs),
      ((GoldbachFourthMoment.primeWeight u : ℂ) * (GoldbachFourthMoment.primeWeight v : ℂ)) *
        highKernel P D ((u : ℤ) + (v : ℤ) - (T : ℤ))

theorem offTargetSpectrum_eq_near_add_far (T P D M : ℕ) :
    offTargetSpectrum T P D = nearSpectrum T P D M + farSpectrum T P D M := by
  unfold offTargetSpectrum nearSpectrum farSpectrum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  let m (v : ℕ) : ℤ := (u : ℤ) + (v : ℤ) - (T : ℤ)
  let U := Finset.range (T + 1)
  let V := U.filter (fun v => u + v ≠ T)
  let f (v : ℕ) := ((GoldbachFourthMoment.primeWeight u : ℂ) *
    (GoldbachFourthMoment.primeWeight v : ℂ)) * highKernel P D (m v)
  have hv₁ : V.filter (fun v => (m v).natAbs ≤ M) =
      U.filter (fun v => u + v ≠ T ∧ (m v).natAbs ≤ M) := by
    ext v
    simp [V, and_assoc]
  have hv₂ : V.filter (fun v => ¬ (m v).natAbs ≤ M) =
      U.filter (fun v => M < (m v).natAbs) := by
    ext v
    simp only [V, Finset.mem_filter, not_le, and_assoc]
    constructor
    · rintro ⟨hv, _, hm⟩
      exact ⟨hv, hm⟩
    · rintro ⟨hv, hm⟩
      refine ⟨hv, ?_, hm⟩
      intro he
      have hz : m v = 0 := by dsimp [m]; omega
      simp [hz] at hm
  change (∑ v ∈ V, f v) =
    (∑ v ∈ U.filter (fun v => u + v ≠ T ∧ (m v).natAbs ≤ M), f v) +
    ∑ v ∈ U.filter (fun v => M < (m v).natAbs), f v
  rw [← hv₁, ← hv₂, Finset.sum_filter_add_sum_filter_not]

open SexticPrimePairReduction (sqrtShellIntegral primePowerPairs)
open SexticFareyTransfer (HasCellEstimate)

/-- Only the shifts beyond the near band are needed for the original count. -/
theorem sufficient_for_frozen_statement_of_farSpectrum
    (hGRH : ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate)
    (hFar : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      (-((1 / 4 - δ) * (T : ℝ)) ≤
        (farSpectrum T (order T) (cutoff T) n.sqrt.sqrt).re)) :
    ∃ bound : ℕ, ∀ index ≥ bound, (10 : ℕ) ^ 12 < index →
      2 * (sexticTarget index).sqrt * Nat.log 2 (sexticTarget index) <
        (primePowerPairs (sexticTarget index)).card := by
  apply sufficient_for_frozen_statement_of_offTargetSpectrum hGRH hShell hCell
  obtain ⟨δ, hδ, hFar⟩ := hFar
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hFar, eventually_nearSpectrum_le (δ / 2) (half_pos hδ)]
    with n hFar hNear
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  let M := n.sqrt.sqrt
  change -((1 / 4 - δ / 2) * (T : ℝ)) ≤ (offTargetSpectrum T P D).re
  change -((1 / 4 - δ) * (T : ℝ)) ≤ (farSpectrum T P D M).re at hFar
  change ‖nearSpectrum T P D M‖ ≤ (δ / 2) * (T : ℝ) at hNear
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans hNear)
  rw [offTargetSpectrum_eq_near_add_far T P D M, Complex.add_re]
  linarith only [hFar, h.1]

end SexticNearShifts

#print axioms SexticNearShifts.eventually_nearSpectrum_le
#print axioms SexticNearShifts.sufficient_for_frozen_statement_of_farSpectrum
