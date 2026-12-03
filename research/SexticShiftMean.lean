import SexticNearShifts

/-!
The divisor second moment below is reused from the divisor-square mean section
in Conjectures.Goldbach.BeaumontAlternateNormalShift, credited there to
OAI.NumberTheory.EgyptianFractions.DivisorSquareMean.
-/

open scoped BigOperators ArithmeticFunction.zeta
open Finset ArithmeticFunction

namespace SexticShiftMean

lemma square_le_sigma_convolution_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1) ^ 2 ≤ (sigma 0 * sigma 0) (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => sigma 0 a * sigma 0 b),
    Nat.sum_divisors_prime_pow hp]
  calc
    (k + 1) ^ 2 = ∑ i ∈ range (k + 1), (k + 1) := by simp [pow_two]
    _ ≤ ∑ i ∈ range (k + 1), sigma 0 (p ^ i) * sigma 0 (p ^ k / p ^ i) := by
      apply sum_le_sum
      intro i hi
      have hik : i ≤ k := by simpa using hi
      rw [Nat.pow_div hik hp.pos,
        sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
      have hsub : i + (k - i) = k := Nat.add_sub_of_le hik
      nlinarith

theorem card_divisors_sq_le_convolution (n : ℕ) :
    n.divisors.card ^ 2 ≤ (sigma 0 * sigma 0) n := by
  by_cases hn : n = 0
  · simp [hn]
  have hf : IsMultiplicative (sigma 0 * sigma 0) :=
    isMultiplicative_sigma.mul isMultiplicative_sigma
  rw [Nat.card_divisors hn, ← prod_pow,
    hf.multiplicative_factorization (sigma 0 * sigma 0) hn]
  change (∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 2) ≤
    ∏ p ∈ n.factorization.support, (sigma 0 * sigma 0) (p ^ n.factorization p)
  rw [Nat.support_factorization]
  exact prod_le_prod fun p hp =>
    square_le_sigma_convolution_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem card_divisors_sq_le_zeta_four (n : ℕ) :
    n.divisors.card ^ 2 ≤ (ζ ^ 4) n := by
  have hs : sigma 0 = ζ * ζ := by
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
  convert card_divisors_sq_le_convolution n using 1
  rw [hs]
  congr 1
  ring

lemma real_harmonic_eq_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Ioc 0 N, (n : ℝ)⁻¹ := by
  have hset : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp [hset, harmonic_eq_sum_Icc]

lemma real_harmonic_nonneg (N : ℕ) : 0 ≤ (harmonic N : ℝ) := by
  rw [real_harmonic_eq_sum]
  positivity

lemma real_harmonic_mono {M N : ℕ} (h : M ≤ N) :
    (harmonic M : ℝ) ≤ (harmonic N : ℝ) := by
  rw [real_harmonic_eq_sum, real_harmonic_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

/-- The summatory `(k+1)`-fold divisor function costs at most `k` harmonic factors. -/
theorem sum_zeta_pow_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (ζ ^ (k + 1)) n : ℕ) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ k := by
  induction k generalizing N with
  | zero =>
    rw [Nat.zero_add, pow_one, sum_Ioc_zeta, pow_zero, mul_one]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ',
      sum_Ioc_mul_eq_sum_sum]
    simp only [Nat.cast_sum, Nat.cast_mul]
    calc
      ∑ n ∈ Ioc 0 N, (ζ n : ℝ) *
          (∑ m ∈ Ioc 0 (N / n), ((ζ ^ (k + 1)) m : ℝ))
        ≤ ∑ n ∈ Ioc 0 N, ((N : ℝ) / n) * (harmonic N : ℝ) ^ k := by
          apply sum_le_sum
          intro n hn
          have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
          rw [zeta_apply_ne hn0, Nat.cast_one, one_mul]
          have hi := ih (N / n)
          simp only [Nat.cast_sum] at hi
          exact hi.trans (mul_le_mul Nat.cast_div_le
            (pow_le_pow_left₀ (real_harmonic_nonneg _) (real_harmonic_mono (Nat.div_le_self N n)) k)
            (pow_nonneg (real_harmonic_nonneg _) _) (by positivity))
      _ = (N : ℝ) * (harmonic N : ℝ) ^ (k + 1) := by
        simp_rw [div_eq_mul_inv, mul_assoc]
        rw [← mul_sum, ← sum_mul, ← real_harmonic_eq_sum, pow_succ]
        ring

/-- Sharp elementary harmonic form of the divisor mean-square bound. -/
theorem sum_card_divisors_sq_le_harmonic (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ) ^ 2) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ 3 := by
  calc
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ) ^ 2)
      ≤ (∑ n ∈ Ioc 0 N, (ζ ^ 4) n : ℕ) := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro n hn
        have h : ((n.divisors.card ^ 2 : ℕ) : ℝ) ≤ (((ζ ^ 4) n : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_divisors_sq_le_zeta_four n)
        simpa only [Nat.cast_pow] using h
    _ ≤ (N : ℝ) * (harmonic N : ℝ) ^ 3 := by
      have h := sum_zeta_pow_le_harmonic 3 N
      simp only [show (3 : ℕ) + 1 = 4 from rfl] at h
      exact h

/-- The classical elementary `N (1 + log N)^3` divisor mean square, including `N = 0`. -/
theorem sum_card_divisors_sq_le_log (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ) ^ 2) ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 := by
  exact (sum_card_divisors_sq_le_harmonic N).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (real_harmonic_nonneg N) (harmonic_le_one_add_log N) 3)
      (Nat.cast_nonneg N))


open SexticFareySpectrum
open SexticNearShifts (halfWeight_at_order_le circleWeight_le)
open SexticFareyClipping (reciprocalBudget)

/-- Summation over shifts costs one divisor factor, since the term
indexed by a divisor d is supported on the multiples of d. -/
theorem sum_shift_gcd_le (q M : ℕ) (hq : 0 < q) :
    (∑ k ∈ Ioc 0 M, (q.gcd k : ℝ)) ≤ (M : ℝ) * (q.divisors.card : ℝ) := by
  have hterm (k : ℕ) : (q.gcd k : ℝ) ≤ ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 := by
    have hm : q.gcd k ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, hq.ne'⟩
    have h := Finset.single_le_sum (f := fun d : ℕ => if d ∣ k then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hm
    simpa only [ite_eq_left (Nat.gcd_dvd_right q k)] using h
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 :=
      sum_le_sum fun k _ => hterm k
    _ = ∑ d ∈ q.divisors, ∑ k ∈ Ioc 0 M, if d ∣ k then (d : ℝ) else 0 := sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (M : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      have he : (Ioc 0 M).filter (fun k => d ∣ k) =
          (range (M + 1)).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
        ext k
        simp only [mem_filter, mem_Ioc, mem_range]
        omega
      rw [← sum_filter, sum_const, he, Nat.card_multiples', nsmul_eq_mul]
      exact_mod_cast Nat.div_mul_le_self M d
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- The numerator bound holds for both signs of the same shift. -/
theorem norm_row_le_shift_gcd (P D q : ℕ) (m : ℤ) (hD : 0 < D)
    (hq : q ∈ Ioc D P) :
    ‖row P q m‖ ≤
      (2 / ((D : ℝ) * P) +
        (2 * (3 + 2 * Real.log (P : ℝ)) * Real.sqrt P / (P : ℝ) ^ 2) *
          (q.divisors.card : ℝ)) * (q.gcd m.natAbs : ℝ) := by
  obtain ⟨hqD, hqP⟩ := mem_Ioc.mp hq
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hP0 : 0 < P := hq0.trans_le hqP
  have : NeZero q := ⟨hq0.ne'⟩
  let G : ℝ := q.gcd m.natAbs
  let A := 2 / ((D : ℝ) * P)
  let B := 2 * (3 + 2 * Real.log (P : ℝ)) * Real.sqrt P / (P : ℝ) ^ 2
  have hs (s : ℝ) : ‖halfWeight m q P s‖ ≤ 1 / ((D : ℝ) * P) :=
    (halfWeight_at_order_le m P q s hq0 hP0).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hsum : ‖halfWeight m q P (-1) + halfWeight m q P 1‖ ≤ A :=
    (norm_add_le _ _).trans ((add_le_add (hs (-1)) (hs 1)).trans_eq (by dsimp [A]; ring))
  have hmain : ‖circleWeight m q * (halfWeight m q P (-1) + halfWeight m q P 1)‖ ≤ A * G := by
    rw [norm_mul, mul_comm A G]
    exact mul_le_mul (circleWeight_le q m hq2) hsum (norm_nonneg _) (by positivity)
  have hEdge (sign : ℤ) (hSign : sign.natAbs = 1) (s : ℝ) :
      ‖edgeWeight m P q sign s‖ ≤ (B / 2) * (q.divisors.card : ℝ) * G := by
    have hG : 1 ≤ G := by
      change ((1 : ℕ) : ℝ) ≤ (q.gcd m.natAbs : ℝ)
      exact Nat.cast_le.mpr (Nat.gcd_pos_of_pos_left m.natAbs hq0)
    have hG' : Real.sqrt G ≤ G := by
      have hh := mul_nonneg (sub_nonneg.mpr hG) (show 0 ≤ G by linarith)
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hh]⟩
    have hqR : (q : ℝ) ≤ P := by exact_mod_cast hqP
    have hlog : Real.log (q : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by positivity) hqR
    have hroot := Real.sqrt_le_sqrt hqR
    have hlog0 := Real.log_natCast_nonneg q
    have hlogP := Real.log_natCast_nonneg P
    refine (norm_edgeWeight_le m P q sign s hqP).trans ?_
    unfold reciprocalBudget
    rw [Int.natAbs_mul, hSign, mul_one]
    change (3 + 2 * Real.log (q : ℝ)) *
      ((q.divisors.card : ℝ) * Real.sqrt G * Real.sqrt q) / (P : ℝ) ^ 2 ≤ _
    calc
      _ ≤ (3 + 2 * Real.log (P : ℝ)) *
          ((q.divisors.card : ℝ) * G * Real.sqrt P) / (P : ℝ) ^ 2 := by gcongr
      _ = _ := by dsimp [B]; ring
  rw [row_eq P q m hq2 hqP]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hLeft := hEdge 1 (by decide) (-1)
  have hRight := hEdge (-1) (by decide) 1
  change _ ≤ (A + B * (q.divisors.card : ℝ)) * G
  linarith only [hmain, hLeft, hRight]

noncomputable def gcdBudget (P D k : ℕ) : ℝ :=
  ∑ q ∈ Ioc D P,
    (2 / ((D : ℝ) * P) +
      (2 * (3 + 2 * Real.log (P : ℝ)) * Real.sqrt P / (P : ℝ) ^ 2) *
        (q.divisors.card : ℝ)) * (q.gcd k : ℝ)

theorem gcdBudget_nonneg (P D k : ℕ) : 0 ≤ gcdBudget P D k := by
  unfold gcdBudget
  have := Real.log_natCast_nonneg P
  positivity

theorem norm_highKernel_le_gcdBudget (P D : ℕ) (m : ℤ) (hD : 0 < D) :
    ‖highKernel P D m‖ ≤ gcdBudget P D m.natAbs :=
  (norm_sum_le _ _).trans (sum_le_sum fun q hq => norm_row_le_shift_gcd P D q m hD hq)

/-- Unlike the termwise bound in the near-shift argument, this bound
depends linearly on the width of the band. -/
theorem sum_gcdBudget_le (P D M : ℕ) (hD : 0 < D) (hDP : D ≤ P) :
    (∑ k ∈ Ioc 0 M, gcdBudget P D k) ≤
      (M : ℝ) * (2 * (1 + Real.log P) / D +
        2 * (3 + 2 * Real.log P) * (1 + Real.log P) ^ 3 / Real.sqrt P) := by
  have hP : 0 < P := hD.trans_le hDP
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hlog := Real.log_natCast_nonneg P
  let A := 2 / ((D : ℝ) * P)
  let B := 2 * (3 + 2 * Real.log (P : ℝ)) * Real.sqrt P / (P : ℝ) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsquare :
      (∑ q ∈ Ioc D P, (q.divisors.card : ℝ) ^ 2) ≤ (P : ℝ) * (1 + Real.log P) ^ 3 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := Ioc 0 P) ?_ (fun _ _ _ => sq_nonneg _)).trans
      (sum_card_divisors_sq_le_log P)
    intro q hq
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hq
    exact mem_Ioc.mpr ⟨by omega, h₂⟩
  change (∑ k ∈ Ioc 0 M, ∑ q ∈ Ioc D P, (A + B * (q.divisors.card : ℝ)) * (q.gcd k : ℝ)) ≤ _
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ q ∈ Ioc D P, (A + B * (q.divisors.card : ℝ)) * ((M : ℝ) * (q.divisors.card : ℝ)) := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (sum_shift_gcd_le q M ?_) (by positivity)
      exact hD.trans (mem_Ioc.mp hq).1
    _ = (M : ℝ) * (A * (∑ q ∈ Ioc D P, (q.divisors.card : ℝ)) +
        B * (∑ q ∈ Ioc D P, (q.divisors.card : ℝ) ^ 2)) := by
      rw [mul_add, ← mul_assoc (M : ℝ) A, ← mul_assoc (M : ℝ) B,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ (M : ℝ) * (A * ((P : ℝ) * (1 + Real.log P)) +
        B * ((P : ℝ) * (1 + Real.log P) ^ 3)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (SexticNearShifts.divisor_sum_Ioc_le P D) hA)
        (mul_le_mul_of_nonneg_left hsquare hB)) (by positivity)
    _ = _ := by
      have hSq := (Real.sq_sqrt hPr.le).symm
      have hRoot : Real.sqrt (P : ℝ) ≠ 0 := (Real.sqrt_pos.2 hPr).ne'
      dsimp [A, B]
      generalize Real.log (P : ℝ) = L
      generalize Real.sqrt (P : ℝ) = R at hSq hRoot ⊢
      rw [hSq]
      field_simp [hDr.ne', hRoot]


open SexticNearShifts (nearSpectrum norm_primeWeight_le)

/-- On each side of the target, a fixed first summand and absolute shift
determine the second summand. -/
private theorem sum_absShift_le (T M u : ℕ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) :
    (∑ v ∈ (range (T + 1)).filter (fun v => u + v ≠ T ∧
      ((u : ℤ) + (v : ℤ) - (T : ℤ)).natAbs ≤ M),
        F ((u : ℤ) + (v : ℤ) - (T : ℤ)).natAbs) ≤
      2 * ∑ k ∈ Ioc 0 M, F k := by
  let m (v : ℕ) : ℤ := (u : ℤ) + (v : ℤ) - (T : ℤ)
  let V := (range (T + 1)).filter (fun v => u + v ≠ T ∧ (m v).natAbs ≤ M)
  have hmem (v : ℕ) (hv : v ∈ V) : (m v).natAbs ∈ Ioc 0 M := by
    obtain ⟨_, hne, hle⟩ := mem_filter.mp hv
    have hm : m v ≠ 0 := by dsimp [m]; omega
    exact mem_Ioc.mpr ⟨Int.natAbs_pos.mpr hm, hle⟩
  have hs (S : Finset ℕ) (hS : S ⊆ V)
      (hinj : Set.InjOn (fun v => (m v).natAbs) S) :
      (∑ v ∈ S, F (m v).natAbs) ≤ ∑ k ∈ Ioc 0 M, F k := by
    rw [← sum_image hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hF k)
    intro k hk
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
    exact hmem v (hS hv)
  have hp := hs (V.filter (fun v => 0 < m v)) (filter_subset _ _) (by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp [m] at *
    omega)
  have hn := hs (V.filter (fun v => ¬ 0 < m v)) (filter_subset _ _) (by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp [m] at *
    omega)
  change (∑ v ∈ V, F (m v).natAbs) ≤ _
  rw [← sum_filter_add_sum_filter_not V (fun v => 0 < m v)]
  linarith only [hp, hn]

theorem norm_nearSpectrum_le_mean (T P D M : ℕ) (hD : 0 < D) (hDP : D ≤ P) :
    ‖nearSpectrum T P D M‖ ≤
      (2 * ((T : ℝ) + 1) * (Real.log T) ^ 2) *
        ((M : ℝ) * (2 * (1 + Real.log P) / D +
          2 * (3 + 2 * Real.log P) * (1 + Real.log P) ^ 3 / Real.sqrt P)) := by
  let U := range (T + 1)
  let m (u v : ℕ) : ℤ := (u : ℤ) + (v : ℤ) - (T : ℤ)
  let V (u : ℕ) := U.filter (fun v => u + v ≠ T ∧ (m u v).natAbs ≤ M)
  let F := gcdBudget P D
  let X (u v : ℕ) := ((GoldbachFourthMoment.primeWeight u : ℂ) *
    (GoldbachFourthMoment.primeWeight v : ℂ)) * highKernel P D (m u v)
  have hlog := Real.log_natCast_nonneg T
  have hterm (u v : ℕ) (hu : u ∈ U) (hv : v ∈ V u) :
      ‖X u v‖ ≤ (Real.log T) ^ 2 * F (m u v).natAbs := by
    have hu' : u ≤ T := Nat.le_of_lt_succ (mem_range.mp hu)
    have hv' : v ≤ T := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hv).1)
    dsimp only [X]
    rw [norm_mul, norm_mul, sq]
    exact mul_le_mul (mul_le_mul (norm_primeWeight_le hu') (norm_primeWeight_le hv')
      (norm_nonneg _) hlog) (norm_highKernel_le_gcdBudget P D (m u v) hD)
      (norm_nonneg _) (mul_nonneg hlog hlog)
  change ‖∑ u ∈ U, ∑ v ∈ V u, X u v‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ U, (Real.log T) ^ 2 * (2 * ∑ k ∈ Ioc 0 M, F k) := by
      refine sum_le_sum fun u hu => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ v ∈ V u, (Real.log T) ^ 2 * F (m u v).natAbs :=
          sum_le_sum fun v hv => hterm u v hu hv
        _ = _ * (∑ v ∈ V u, F (m u v).natAbs) := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_absShift_le T M u F (gcdBudget_nonneg P D))
          (sq_nonneg _)
    _ = (2 * ((T : ℝ) + 1) * (Real.log T) ^ 2) * ∑ k ∈ Ioc 0 M, F k := by
      simp [U]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_gcdBudget_le P D M hD hDP) (by positivity)


open Filter
open SexticPrimePairReduction (sexticTarget)
open SexticFareyTransfer (order clipping_geometry sexticTarget_tendsto)
open SexticFareyClipping (cutoff)

private theorem sqrt_order_lower (n : ℕ) (hn : 0 < n) (hD : 0 < cutoff (sexticTarget n)) :
    (n : ℝ) * Real.sqrt n ≤ 16 * Real.sqrt (order (sexticTarget n)) := by
  let T := sexticTarget n
  let P := order T
  let H := SexticFareyTransfer.radius T
  let L : ℕ := Nat.log 2 (T + 2)
  let D := cutoff T
  have hL : 0 < L := Nat.log_pos (by decide) (by omega)
  have hH : 0 < H := by
    change 0 < 256 * D * L ^ 2
    positivity
  have hcover : T < P * H := (Nat.div_lt_iff_lt_mul hH).1 (Nat.lt_succ_self _)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hCut : (D : ℝ) * (L : ℝ) ^ 4 ≤ Real.sqrt T :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have hPow : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hLr (by decide)
  have hRoot : Real.sqrt T ≤ 2 * (n : ℝ) ^ 3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    push_cast [T, sexticTarget]
    nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6]
  have hHr : (H : ℝ) ≤ 512 * (n : ℝ) ^ 3 := by
    change ((256 * D * L ^ 2 : ℕ) : ℝ) ≤ _
    push_cast
    have h := (mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg (α := ℝ) D)).trans (hCut.trans hRoot)
    nlinarith only [h]
  have hT : (T : ℝ) = 2 * (n : ℝ) ^ 6 := by push_cast [T, sexticTarget]; rfl
  have hcover' : (T : ℝ) ≤ (P : ℝ) * (H : ℝ) := by exact_mod_cast hcover.le
  have h := hcover'.trans (mul_le_mul_of_nonneg_left hHr (Nat.cast_nonneg (α := ℝ) P))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : (n : ℝ) ^ 3 ≤ 256 * (P : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) ^ 3 by positivity)
    rw [hT] at h
    nlinarith only [h]
  have hS : 0 ≤ (n : ℝ) * Real.sqrt n := by positivity
  have hR : 0 ≤ (16 : ℝ) * Real.sqrt P := by positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hR
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [hP]

/-- At the sextic scale the entire nonzero shift band of radius n has
sublinear mass, by summing the divisor bound before taking a supremum. -/
theorem eventually_nearSpectrum_index_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      ‖nearSpectrum T (order T) (cutoff T) n‖ ≤ ε * (T : ℝ) := by
  let C : ℝ := 100000000000
  have hC : 0 < C := by dsimp [C]; positivity
  have hSmall := (isLittleO_log_rpow_rpow_atTop (6 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (div_pos hε hC)
  filter_upwards [SexticRamanujanTail.eventually_mul_sq_le_cutoff 1 (by decide),
    sexticTarget_tendsto.eventually clipping_geometry, eventually_ge_atTop (2 : ℕ),
    tendsto_natCast_atTop_atTop.eventually hSmall] with n hd hg hn hsmall
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  let L := Real.log (n : ℝ)
  let R := Real.sqrt (n : ℝ)
  have hn0 : 0 < n := by omega
  have hD : 0 < D := hg.1
  have hD2 : n ^ 2 ≤ D := by
    change 1 * n ^ 2 ≤ D at hd
    rwa [one_mul] at hd
  have hNarrow : 0 < GoldbachGRHBudget.narrow T := by
    unfold GoldbachGRHBudget.narrow
    exact pow_pos (Nat.log_pos (by decide) (by omega)) 2
  have hDP : D ≤ P := (SexticFareyClipping.order_scales hD hNarrow hg.2).2.1
  have hP0 : 0 < P := hD.trans_le hDP
  have hdR : (0 : ℝ) < D := by exact_mod_cast hD
  have hT : (1 : ℝ) ≤ T := by
    exact_mod_cast (show 0 < T by dsimp [T, sexticTarget]; positivity)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 / 2 ≤ L := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
    linarith [Real.log_two_gt_d9]
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRsq : R ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hRle : R ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith only [hnR, sq_nonneg ((n : ℝ) - 1)]⟩
  have hDcast : (n : ℝ) ^ 2 ≤ D := by exact_mod_cast hD2
  have hSmallD : (n : ℝ) / D ≤ 1 / R := by
    rw [div_le_div_iff₀ hdR hR, one_mul]
    exact (mul_le_mul_of_nonneg_left hRle (Nat.cast_nonneg _)).trans (by simpa [pow_two] using hDcast)
  have hSmallP : (n : ℝ) / Real.sqrt P ≤ 16 / R := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hP0)) hR]
    exact sqrt_order_lower n hn0 hD
  have hlogP : Real.log (P : ℝ) ≤ 32 * L := by
    have ha : Real.log (P : ℝ) ≤ 2 * (Nat.log 2 (T + 2) : ℝ) :=
      SexticFareyClipping.sextic_order_log_le n
    have hb : (Nat.log 2 (T + 2) : ℝ) ≤ 16 * L := SexticNearShifts.sextic_binary_log_le n hn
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
  have hLogP0 := Real.log_natCast_nonneg P
  have hLog₁ : 1 + Real.log (P : ℝ) ≤ 34 * L := by linarith only [hL, hlogP]
  have hLog₂ : 3 + 2 * Real.log (P : ℝ) ≤ 70 * L := by linarith only [hL, hlogP]
  have hLcube : (1 : ℝ) ≤ 8 * L ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 3
    norm_num at hh
    linarith only [hh]
  have hL4 : L ≤ 8 * L ^ 4 := by
    have hh := mul_le_mul_of_nonneg_right hLcube (show 0 ≤ L by linarith)
    nlinarith only [hh]
  have hPart : (n : ℝ) * (2 * (1 + Real.log P) / D +
      2 * (3 + 2 * Real.log P) * (1 + Real.log P) ^ 3 / Real.sqrt P) ≤
        88041504 * (L ^ 4 / R) := by
    calc
      _ = 2 * (1 + Real.log P) * ((n : ℝ) / D) +
        (2 * (3 + 2 * Real.log P) * (1 + Real.log P) ^ 3) * ((n : ℝ) / Real.sqrt P) := by ring
      _ ≤ (2 * (34 * L)) * (1 / R) + (2 * (70 * L) * (34 * L) ^ 3) * (16 / R) := by
        gcongr
      _ = 68 * (L / R) + 88040960 * (L ^ 4 / R) := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL4 hR.le)
          (by norm_num : (0 : ℝ) ≤ 68)
        have he : 68 * ((8 * L ^ 4) / R) = 544 * (L ^ 4 / R) := by ring
        rw [he] at hh
        linarith only [hh]
  have hSq := pow_le_pow_left₀ (Real.log_natCast_nonneg T) hlogT 2
  have hProd : 2 * ((T : ℝ) + 1) * (Real.log T) ^ 2 ≤ 4 * (T : ℝ) * (8 * L) ^ 2 :=
    mul_le_mul (by linarith only [hT]) hSq (by positivity) (by positivity)
  have hdense : L ^ 6 ≤ (ε / C) * R := by
    have hs := hsmall
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
    exact hs
  have hbudget : C * (L ^ 6 / R) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hR]
    have hh := mul_le_mul_of_nonneg_left hdense hC.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hC.ne'] at hh
  calc
    _ ≤ _ := norm_nearSpectrum_le_mean T P D n hD hDP
    _ ≤ (4 * (T : ℝ) * (8 * L) ^ 2) * (88041504 * (L ^ 4 / R)) :=
      mul_le_mul hProd hPart (by positivity) (by positivity)
    _ = (22538625024 * (L ^ 6 / R)) * (T : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by dsimp [C]; norm_num : (22538625024 : ℝ) ≤ C)
        (by positivity : 0 ≤ L ^ 6 / R)).trans hbudget) (by positivity)

open SexticPrimePairReduction (sqrtShellIntegral primePowerPairs)
open SexticFareyTransfer (HasCellEstimate)
open SexticNearShifts (farSpectrum offTargetSpectrum_eq_near_add_far)

/-- The signed far-shift bound need only start beyond the index itself. -/
theorem sufficient_for_frozen_statement_of_farSpectrum_index
    (hGRH : ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hShell : ∀ ε : ℝ, 0 < ε → ∃ bound : ℕ, ∀ T ≥ bound, Even T →
      -(ε * (T : ℝ)) ≤ (sqrtShellIntegral T).re)
    (hCell : HasCellEstimate)
    (hFar : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      let T := sexticTarget n
      (-((1 / 4 - δ) * (T : ℝ)) ≤ (farSpectrum T (order T) (cutoff T) n).re)) :
    ∃ bound : ℕ, ∀ index ≥ bound, (10 : ℕ) ^ 12 < index →
      2 * (sexticTarget index).sqrt * Nat.log 2 (sexticTarget index) <
        (primePowerPairs (sexticTarget index)).card := by
  apply sufficient_for_frozen_statement_of_offTargetSpectrum hGRH hShell hCell
  obtain ⟨δ, hδ, hFar⟩ := hFar
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hFar, eventually_nearSpectrum_index_le (δ / 2) (half_pos hδ)]
    with n hFar hNear
  let T := sexticTarget n
  let P := order T
  let D := cutoff T
  change -((1 / 4 - δ / 2) * (T : ℝ)) ≤ (offTargetSpectrum T P D).re
  change -((1 / 4 - δ) * (T : ℝ)) ≤ (farSpectrum T P D n).re at hFar
  change ‖nearSpectrum T P D n‖ ≤ (δ / 2) * (T : ℝ) at hNear
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hNear)).1
  rw [offTargetSpectrum_eq_near_add_far T P D n, Complex.add_re]
  linarith only [hFar, h]

end SexticShiftMean

#print axioms SexticShiftMean.norm_nearSpectrum_le_mean
#print axioms SexticShiftMean.eventually_nearSpectrum_index_le
#print axioms SexticShiftMean.sufficient_for_frozen_statement_of_farSpectrum_index
