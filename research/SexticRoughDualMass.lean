import SexticRoughDual
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.RoughFifthSquareError
import SexticPrimePairReduction

open Filter Finset SexticRoughDual

namespace SexticRoughDualMass

/-- This is the exact interface of Conjectures.Goldbach.RoughFifthMass. -/
def MassInput : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
  c*(N:ℝ) ≤ ((candidates N).card:ℝ)*(Real.log N)^2

theorem squarefree_mass (mass : MassInput) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      let T : ℕ := 2*n^6
      a*(T:ℝ) ≤ ((squarefreePool T).card:ℝ)*(Real.log T)^2 ∧
      2*T.sqrt*Nat.log 2 T < (squarefreePool T).card := by
  obtain ⟨c,hc,N₀,hC⟩ := mass
  obtain ⟨B,hB⟩ := eventually_atTop.mp (SexticPrimePairReduction.threshold_lt_logarithmic_lower_bound
    (show 0 < c/2 by positivity))
  have logsmall := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0 < (1:ℝ) by norm_num)).def
    (show 0 < c/98 by positivity)
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually logsmall,
    eventually_ge_atTop (max 2 (max B N₀))] with n hlog hn
  let T := 2*n^6
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hpos : 0 < (n:ℝ) := by linarith
  have h6 : n ≤ n^6 := by simpa using Nat.pow_le_pow_right hn0 (show 1 ≤ 6 by decide)
  have hNT : n ≤ T := by dsimp [T]; omega
  have hm := hC T (by omega) ⟨n^6,by dsimp [T]; omega⟩
  have h5 : n^5 ≤ T := by
    have := Nat.pow_le_pow_right hn0 (show 5 ≤ 6 by decide)
    dsimp [T]; omega
  let bad := (candidates T).filter (fun p => ¬ Squarefree (T-p))
  have hbad : n * bad.card ≤ T := Conjectures.Goldbach.RoughFifthSquareError T n (by omega) h5
  have split : (squarefreePool T).card + bad.card = (candidates T).card :=
    card_filter_add_card_filter_not ..
  have hl0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have htlog : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have htlog_le : Real.log (T:ℝ) ≤ 7*Real.log (n:ℝ) := by
    have htwo := Real.log_le_log (by norm_num : (0:ℝ)<2) hnr
    dsimp [T]; push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num at *
    linarith
  have hsmall : Real.log (n:ℝ)^2 ≤ c/98 * n := by
    simpa only [Real.rpow_one, Real.norm_of_nonneg hpos.le, Real.rpow_ofNat,
      Real.norm_of_nonneg (sq_nonneg (Real.log (n:ℝ)))] using hlog
  have hls : (Real.log (T:ℝ))^2 ≤ (c/2)*n := by
    have := pow_le_pow_left₀ htlog.le htlog_le 2
    nlinarith only [this,hsmall]
  have hr : (bad.card:ℝ) * Real.log T^2 ≤ (c/2)*(T:ℝ) := calc
    _ ≤ (bad.card:ℝ)*((c/2)*n) := mul_le_mul_of_nonneg_left hls (by positivity)
    _ = (c/2)*((n:ℝ)*bad.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) (by positivity)
  have splitR : ((candidates T).card : ℝ) = (squarefreePool T).card + (bad.card:ℝ) :=
    by exact_mod_cast split.symm
  rw [splitR,add_mul] at hm
  have hmass : c/2*(T:ℝ) ≤ ((squarefreePool T).card:ℝ)*(Real.log T)^2 := by linarith only [hr,hm]
  refine ⟨hmass,?_⟩
  exact_mod_cast (hB T (by omega)).trans_le ((div_le_iff₀ (sq_pos_of_pos htlog)).mpr hmass)

end SexticRoughDualMass

/-- There are enough candidates with an exact short-divisor formula at
each large target. The sum of the signed scores is the prime count. -/
theorem SexticRoughDualMass.pointwise_pool :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      let T : ℕ := 2*n^6
      a*(T:ℝ) ≤ ((squarefreePool T).card:ℝ)*(Real.log T)^2 ∧
      2*T.sqrt*Nat.log 2 T < (squarefreePool T).card ∧
      (∑ p ∈ squarefreePool T, shortScore (T-p) (n^5/2)) =
        (((squarefreePool T).filter (fun p => (T-p).Prime)).card : ℤ) := by
  obtain ⟨a,ha,h⟩ := SexticRoughDualMass.squarefree_mass Conjectures.Goldbach.RoughFifthMass
  refine ⟨a,ha,?_⟩
  filter_upwards [h,eventually_ge_atTop 512] with n hn h512
  exact ⟨hn.1,hn.2,short_sum_counts_primes h512⟩

#print axioms SexticRoughDualMass.squarefree_mass
#print axioms SexticRoughDualMass.pointwise_pool
