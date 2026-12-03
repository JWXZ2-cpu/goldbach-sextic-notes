import SexticPrimePairReduction

open Filter Finset SexticPrimePairReduction

namespace SexticShortWindows

/-- The dyadic few-representations input, in the notation of Droll, Theorem 1.3.
Source: https://hexagonmath.org/pdf/2611.01394v1 . -/
def FewPairsEstimate (c θ : ℝ) : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    (((Icc X (2*X)).filter (fun t => Even t ∧ hasFewPrimePairs c t)).card : ℝ)
      ≤ C * (X : ℝ)^θ

private theorem eventually_power_comparison (A a b : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ)^a < (n : ℝ)^b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop A), eventually_ge_atTop (1 : ℕ)]
    with n h hn
  change A < (n : ℝ)^(b-a) at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ < (n : ℝ)^(b-a) * (n : ℝ)^a := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hn' _)
    _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring

noncomputable def window (n : ℕ) (γ : ℝ) : Finset ℕ := Icc n (n + ⌊(n : ℝ)^γ⌋₊)

def good (k : ℕ) : Prop :=
  2 * (sexticTarget k).sqrt * Nat.log 2 (sexticTarget k) <
    (primePowerPairs (sexticTarget k)).card

/-- In every sufficiently late window, fewer than an arbitrary positive
fraction of the indices miss the frozen numerical threshold. The analytic
exceptional-set bound is an explicit hypothesis. -/
theorem eventually_window_few_failures {c θ γ : ℝ} (hc : 0 < c)
    (estimate : FewPairsEstimate c θ) (hθγ : 6*θ < γ) (hγ : γ < 1)
    {δ : ℝ} (hδ : 0 < δ) : by
    classical
    exact ∀ᶠ n : ℕ in atTop,
      (((window n γ).filter (fun k => ¬good k)).card : ℝ) < δ * (window n γ).card := by
  classical
  obtain ⟨C, _, hC⟩ := estimate
  obtain ⟨B, hB⟩ := frozen_failures_bounded_by_few_prime_pairs hc
  filter_upwards [eventually_power_comparison 10 γ 1 hγ,
    eventually_power_comparison (C*(2:ℝ)^θ / δ) (6*θ) γ hθγ,
    eventually_ge_atTop (max 3 B)] with n hWidth hBound hn
  let H := ⌊(n : ℝ)^γ⌋₊
  let X := sexticTarget n
  have hn₁ : 1 ≤ n := by omega
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hNX : n ≤ X := by
    have hp := Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 6 by decide)
    dsimp [X, sexticTarget]
    rw [pow_one] at hp
    omega
  have hH : 10 * H ≤ n := by
    have hF : (H : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (Real.rpow_nonneg hnR _)
    rw [Real.rpow_one] at hWidth
    exact_mod_cast (show (10:ℝ) * H ≤ n by linarith)
  have hWithin : (n+H)^6 ≤ 2*n^6 := by
    have hp := Nat.pow_le_pow_left (show 10*(n+H) ≤ 11*n by omega) 6
    simp only [mul_pow] at hp
    norm_num at hp
    omega
  let L := (window n γ).filter (fun k => ¬good k)
  have hSub : L ⊆ (range (n+H+1)).filter (fun k =>
      X ≤ 2*k^6 ∧ 2*k^6 ≤ 2*X ∧ missesFrozenBound (2*k^6)) := by
    intro k hk
    obtain ⟨hw, hbad⟩ := mem_filter.mp hk
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hw
    change k ≤ n+H at hhi
    have h₁ := Nat.pow_le_pow_left hlo 6
    have h₂ := (Nat.pow_le_pow_left hhi 6).trans hWithin
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by dsimp [X,sexticTarget]; omega,
      by dsimp [X,sexticTarget]; omega, Nat.le_of_not_gt hbad⟩
  have hCard := (card_le_card hSub).trans (hB X (n+H) (by omega))
  have hCardR : (L.card : ℝ) ≤ C*(X : ℝ)^θ :=
    (Nat.cast_le.mpr hCard).trans (hC X (by omega))
  have hXpow : (X : ℝ)^θ = (2:ℝ)^θ * (n : ℝ)^(6*θ) := by
    dsimp [X,sexticTarget]
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hnR]
    norm_num
  rw [hXpow] at hCardR
  have hSmall : (L.card : ℝ) < δ*(n : ℝ)^γ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at hBound
    linarith only [hCardR, hBound]
  have hLength : (window n γ).card = H+1 := by
    simp only [window, Nat.card_Icc]
    dsimp [H]
    omega
  change (L.card : ℝ) < _
  rw [hLength, Nat.cast_add, Nat.cast_one]
  exact hSmall.trans (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hδ)

/-- For example, exponent 13/100 is admissible in Theorem 1.3, and
a window of exponent 4/5 therefore contains a successful index. -/
theorem eventually_nearby_index
    (estimate : FewPairsEstimate (1/768000) (13/100)) :
    ∀ᶠ n : ℕ in atTop, ∃ k ∈ window n (4/5), good k := by
  classical
  filter_upwards [eventually_window_few_failures (by norm_num : 0 < (1/768000 : ℝ))
    estimate (by norm_num : 6*(13/100:ℝ) < 4/5) (by norm_num)
    (by norm_num : (0 : ℝ) < 1)] with n h
  by_contra! hnone
  rw [filter_eq_self.mpr hnone, one_mul] at h
  exact (lt_irrefl _ h)

/-- Explicit unbounded model for the logical obstruction: the values indexed
by powers of two have at most one member in *every* dyadic target interval.
No assertion of an actual Goldbach exception is made. -/
theorem lacunary_indices_unique {X i j : ℕ}
    (hi : 2*(2^i)^6 ∈ Icc X (2*X)) (hj : 2*(2^j)^6 ∈ Icc X (2*X)) : i = j := by
  have split {a b : ℕ} (hab : a < b) : 2*(2*(2^a)^6) < 2*(2^b)^6 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hab)
    have h₂ := Nat.pow_le_pow_left h 6
    rw [pow_succ 2 a, mul_pow] at h₂
    have hpos : 0 < (2^a)^6 := by positivity
    norm_num at h₂
    omega
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  rcases lt_trichotomy i j with h | h | h
  · have := split h
    omega
  · exact h
  · have := split h
    omega

end SexticShortWindows

#print axioms SexticShortWindows.eventually_window_few_failures
#print axioms SexticShortWindows.eventually_nearby_index
#print axioms SexticShortWindows.lacunary_indices_unique
