import SexticRoughDualMass
import Conjectures.Goldbach.RoughFifthBridge

open Finset ArithmeticFunction SexticRoughDual Filter

namespace SexticFactorMinorant

/-- Only prime divisors up to the square root of the actual complement. -/
def smallFactors (b : ℕ) : Finset ℕ :=
  b.primeFactors.filter fun r => r^2 ≤ b

/-- Each surviving pair is counted once. Its product is the modulus for the
corresponding two simultaneous divisibility conditions. -/
def smallPairs (b D : ℕ) : Finset (Finset ℕ) :=
  ((smallFactors b).powersetCard 2).filter fun s => s.prod id ≤ D

theorem no_small_factors_iff {b : ℕ} (hb : 1 < b) :
    (smallFactors b).card = 0 ↔ b.Prime := by
  constructor
  · intro h
    by_contra hn
    have hm : b.minFac ∈ smallFactors b := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩,
        Nat.minFac_sq_le_self (by omega) hn⟩
    exact (card_pos.mpr ⟨_,hm⟩).ne' h
  · intro hp
    have hs : ¬ b^2 ≤ b := by nlinarith [Nat.mul_self_lt_mul_self (show 1 < b by omega)]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hd,hsmall⟩ := mem_filter.mp hr
    obtain ⟨hr',hrd,_⟩ := Nat.mem_primeFactors.mp hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr' hp).mp hrd
    exact hs hsmall

private theorem small_count_le_four {T p : ℕ} (hp : p ∈ squarefreePool T) :
    (smallFactors (T-p)).card ≤ 4 := by
  obtain ⟨hC,hs⟩ := mem_filter.mp hp
  obtain ⟨hr,hp',_,_,hb,hcut⟩ := mem_filter.mp hC
  have hcard := (cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega : T-p ≠ 0)).mpr hs
  rw [cardDistinctFactors_eq_card_primeFactors] at hcard
  refine (card_le_card (filter_subset _ _)).trans (hcard.le.trans ?_)
  exact Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four _ T hb
    (by have := hp'.two_le; omega) hcut

def singles (T : ℕ) : ℕ :=
  ∑ p ∈ squarefreePool T, (smallFactors (T-p)).card

def doubles (T D : ℕ) : ℕ :=
  ∑ p ∈ squarefreePool T, (smallPairs (T-p) D).card

def primePairs (T : ℕ) : Finset ℕ :=
  (squarefreePool T).filter fun p => (T-p).Prime

/-- For two divisors of a rough complement, a square-root total modulus
leaves strictly less than the tenth-root scale for any extra sieve factor. -/
theorem remaining_level {T p r s m : ℕ} (hp : p ∈ squarefreePool T)
    (hr : r ∈ smallFactors (T-p)) (hs : s ∈ smallFactors (T-p))
    (hmod : r*s*m ≤ T.sqrt) : m^10 < T := by
  obtain ⟨hC,_⟩ := mem_filter.mp hp
  obtain ⟨hpT,_,_,_,hb,hcut⟩ := mem_filter.mp hC
  have hT : 0 < T := Nat.zero_lt_of_lt (mem_range.mp hpT)
  have big {u : ℕ} (hu : u ∈ smallFactors (T-p)) : T < u^5 := by
    obtain ⟨hpf,_⟩ := mem_filter.mp hu
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hpf
    exact hcut.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hprime.two_le hdvd) 5)
  have hprod : T^2 < (r*s)^5 := by
    rw [pow_two,mul_pow]
    exact (Nat.mul_lt_mul_of_pos_right (big hr) hT).trans_le (Nat.mul_le_mul_left _ (big hs).le)
  have hprod' : T^4 < (r*s)^10 := by
    simpa only [← pow_mul] using Nat.pow_lt_pow_left hprod (by decide : 2 ≠ 0)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hT
  have hmul := Nat.mul_lt_mul_of_pos_right hprod' (pow_pos hm 10)
  have hu := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hmod 2).trans (Nat.sqrt_le' T)) 5
  have cap : (r*s)^10 * m^10 ≤ T^5 := by
    simpa only [← pow_mul, mul_pow] using hu
  exact Nat.lt_of_mul_lt_mul_left (show T^4 * m^10 < T^4*T from hmul.trans_le cap)

/-- A lower bound for genuine prime pairs. The positive contribution from
two divisors may be truncated at any modulus D. -/
theorem incidence_lower (T D : ℕ) :
    2*((squarefreePool T).card : ℤ) - 2*(singles T : ℤ) + (doubles T D : ℤ)
      ≤ 2*((primePairs T).card : ℤ) := by
  let S := squarefreePool T
  have term (p : ℕ) (hp : p ∈ S) :
      (2 : ℤ) - 2*((smallFactors (T-p)).card : ℤ) + ((smallPairs (T-p) D).card : ℤ)
        ≤ 2*(if (T-p).Prime then (1:ℤ) else 0) := by
    have hb := (mem_filter.mp (mem_filter.mp hp).1).2.2.2.2.1
    have h := small_count_le_four hp
    have hd : (smallPairs (T-p) D).card ≤ ((smallFactors (T-p)).card).choose 2 := by
      exact (card_le_card (filter_subset _ _)).trans (card_powersetCard ..).le
    generalize he : (smallFactors (T-p)).card = j at h hd ⊢
    have hz : j = 0 ↔ (T-p).Prime := he ▸ no_small_factors_iff hb
    simp only [← hz]
    interval_cases j <;> norm_num [Nat.choose] at hd ⊢ <;> omega
  have hh := sum_le_sum (s := S) term
  have hprime : ((primePairs T).card : ℤ) = ∑ p ∈ S, if (T-p).Prime then 1 else 0 := by
    simp [primePairs,S]
  simpa only [hprime, singles,doubles, Nat.cast_sum, ← mul_sum, sum_add_distrib,
    sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2, S] using hh

/-- Only use intersecting divisibility conditions through modulus sqrt T. -/
theorem frozen_of_incidence_saving {δ : ℝ} (hδ : 0 < δ)
    (estimate : ∀ᶠ n : ℕ in atTop, let T : ℕ := 2*n^6
      (singles T : ℝ) ≤ (1-δ)*((squarefreePool T).card : ℝ) + (doubles T T.sqrt : ℝ)/2) :
    ∃ N : ℕ, ∀ n ≥ N, (10 : ℕ)^12 < n →
      let T := 2*n^6
      2*T.sqrt*Nat.log 2 T <
        ((range (T+1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T-p))).card := by
  obtain ⟨a,ha,hpool⟩ := SexticRoughDualMass.pointwise_pool
  obtain ⟨N₀,hcut⟩ := eventually_atTop.mp
    (SexticPrimePairReduction.threshold_lt_logarithmic_lower_bound (mul_pos hδ ha))
  apply eventually_atTop.mp
  filter_upwards [hpool,estimate,eventually_ge_atTop (max 2 N₀)] with n hmass hest hn hlarge
  let T := 2*n^6
  have hnT : n ≤ T := by
    have h := Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 6 by decide)
    rw [pow_one] at h; dsimp [T]; omega
  have hlog : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have h := incidence_lower T T.sqrt
  have hR : 2*((squarefreePool T).card : ℝ) - 2*(singles T : ℝ) + (doubles T T.sqrt : ℝ)
      ≤ 2*((primePairs T).card : ℝ) := by exact_mod_cast h
  change (singles T : ℝ) ≤ _ at hest
  have retain : δ*((squarefreePool T).card:ℝ) ≤ (primePairs T).card := by
    dsimp only [T] at hR ⊢; linarith only [hR,hest]
  have mass : a*(T:ℝ) / Real.log T^2 ≤ ((squarefreePool T).card : ℝ) :=
    (div_le_iff₀ (sq_pos_of_pos hlog)).mpr hmass.1
  have raw := (mul_le_mul_of_nonneg_left mass hδ.le).trans retain
  rw [← mul_div_assoc, ← mul_assoc] at raw
  have hstrict : 2*T.sqrt*Nat.log 2 T < (primePairs T).card := by
    exact_mod_cast (hcut T (by omega)).trans_le raw
  refine hstrict.trans_le (card_le_card ?_)
  intro p hp
  obtain ⟨hpoolp,hq⟩ := mem_filter.mp hp
  obtain ⟨hr,hp',_⟩ := mem_filter.mp (mem_filter.mp hpoolp).1
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),
    hp'.isPrimePow,hq.isPrimePow⟩

end SexticFactorMinorant

#print axioms SexticFactorMinorant.incidence_lower
#print axioms SexticFactorMinorant.frozen_of_incidence_saving
#print axioms SexticFactorMinorant.remaining_level
