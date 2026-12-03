import SexticFactorMinorant

open Finset ArithmeticFunction SexticRoughDual SexticFactorMinorant Filter

namespace SexticComplementIncidence

/-- The k-element sets of prime factors whose product is at most sqrt b. -/
def low (b k : ℕ) : Finset (Finset ℕ) :=
  (b.primeFactors.powersetCard k).filter fun s => (s.prod id)^2 ≤ b

private theorem complement_switch {b : ℕ} (hb : 1 < b) (hfree : Squarefree b)
    {s : Finset ℕ} (hs : s ⊆ b.primeFactors) :
    ((b.primeFactors \ s).prod id)^2 ≤ b ↔ ¬ (s.prod id)^2 ≤ b := by
  let x := (b.primeFactors \ s).prod id
  let y := s.prod id
  have hxy : x*y = b := (prod_sdiff hs).trans (Nat.prod_primeFactors_of_squarefree hfree)
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hxy; omega)
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hxy; omega)
  have hne : x ≠ y := by
    intro he
    rw [he] at hxy
    have hu : IsUnit y := hfree y (dvd_of_eq hxy)
    have := Nat.isUnit_iff.mp hu
    simp_all
  change x^2 ≤ b ↔ ¬ y^2 ≤ b
  rw [← hxy, pow_two, pow_two]
  have h1 : x*x ≤ x*y ↔ x ≤ y := by simp [hx]
  have h2 : y*y ≤ x*y ↔ y ≤ x := by simp [hy]
  omega

/-- Pair each large product of k primes with its complementary small product. -/
theorem slice_duality {b k : ℕ} (hb : 1 < b) (hfree : Squarefree b)
    (hk : k ≤ b.primeFactors.card) :
    (low b k).card + (low b (b.primeFactors.card-k)).card = b.primeFactors.card.choose k := by
  let F := b.primeFactors
  let high := (F.powersetCard k).filter fun s => ¬ (s.prod id)^2 ≤ b
  have bij : high.card = (low b (F.card-k)).card := by
    apply card_nbij' (fun s => F \ s) (fun s => F \ s)
    · intro s hs
      obtain ⟨hs,hh⟩ := mem_filter.mp hs
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub,hcard]⟩,
        (complement_switch hb hfree hsub).mpr hh⟩
    · intro s hs
      obtain ⟨hs,hh⟩ := mem_filter.mp hs
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset hsub,hcard]; dsimp [F] at *; omega
      · exact fun h => (complement_switch hb hfree hsub).mp h hh
    · intro s hs
      exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hs).1).1
    · intro s hs
      exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hs).1).1
  change (low b k).card + (low b (F.card-k)).card = _
  rw [← bij, ← card_powersetCard]
  exact card_filter_add_card_filter_not ..

theorem low_one (b : ℕ) : (low b 1).card = (smallFactors b).card := by
  symm
  apply card_bij (fun r _ => {r})
  · intro r hr
    simpa [low,mem_powersetCard,smallFactors] using hr
  · simp
  · intro s hs
    obtain ⟨h,hh⟩ := mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp h
    obtain ⟨r,rfl⟩ := card_eq_one.mp hcard
    exact ⟨r,mem_filter.mpr ⟨singleton_subset_iff.mp hsub,by simpa using hh⟩,rfl⟩

theorem low_two (b : ℕ) : low b 2 = smallPairs b b.sqrt := by
  ext s
  simp only [low,smallPairs,mem_filter,mem_powersetCard,Nat.le_sqrt']
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hsq⟩
    refine ⟨⟨?_,hcard⟩,hsq⟩
    intro r hr
    have hle : r ≤ s.prod id := single_le_prod (f := id)
      (fun t ht => (Nat.prime_of_mem_primeFactors (hsub ht)).one_le) hr
    exact mem_filter.mpr ⟨hsub hr,(Nat.pow_le_pow_left hle 2).trans hsq⟩
  · rintro ⟨⟨hsub,hcard⟩,hsq⟩
    exact ⟨⟨hsub.trans (filter_subset _ _),hcard⟩,hsq⟩

private theorem low_three_empty {b : ℕ} (hb : 1 < b) (hrough : b < b.minFac^5) :
    low b 3 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs,hsq⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  have hmin : 0 < b.minFac := (Nat.minFac_prime (by omega)).pos
  have hp := pow_card_le_prod s id b.minFac (fun r hr =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors (hsub hr)).two_le
      (Nat.dvd_of_mem_primeFactors (hsub hr)))
  rw [hcard] at hp
  have h6 := (Nat.pow_le_pow_left hp 2).trans hsq
  rw [← pow_mul] at h6
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hmin (show 5 ≤ 3*2 by decide)).trans h6)) hrough

/-- A three-factor complement with all three primes below its square root. -/
def balanced (b : ℕ) : Prop := b.primeFactors.card = 3 ∧ (smallFactors b).card = 3

instance (b : ℕ) : Decidable (balanced b) := inferInstanceAs (Decidable (_ ∧ _))

theorem local_identity {b : ℕ} (hb : 1 < b) (hfree : Squarefree b)
    (hrough : b < b.minFac^5) :
    (if b.Prime then 1 else 0) + (smallFactors b).card =
      1 + (smallPairs b b.sqrt).card + 2 * (if balanced b then 1 else 0) := by
  have hf := (cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega : b ≠ 0)).mpr hfree
  rw [cardDistinctFactors_eq_card_primeFactors] at hf
  have hpos : 0 < b.primeFactors.card := hf ▸ cardFactors_pos_iff_one_lt.mpr hb
  have hcap : b.primeFactors.card ≤ 4 := by
    rw [hf]
    have hi := Conjectures.Goldbach.RoughFifthBridge_aux.minFac_pow_cardFactors_le b hb
    have hm := (Nat.pow_lt_pow_iff_right (Nat.minFac_prime (by omega : b ≠ 1)).one_lt).mp
      (hi.trans_lt hrough)
    omega
  have hprime : b.Prime ↔ b.primeFactors.card = 1 := by rw [hf,cardFactors_eq_one_iff_prime]
  have hsle := card_le_card (show smallFactors b ⊆ b.primeFactors from filter_subset ..)
  have pairs_le : (smallPairs b b.sqrt).card ≤ (smallFactors b).card.choose 2 :=
    (card_le_card (filter_subset _ _)).trans (card_powersetCard ..).le
  simp only [hprime,balanced]
  rcases (show b.primeFactors.card = 1 ∨ b.primeFactors.card = 2 ∨
      b.primeFactors.card = 3 ∨ b.primeFactors.card = 4 by omega) with hw|hw|hw|hw
  · have hs := (no_small_factors_iff hb).mpr (hprime.mpr hw)
    simp [hs] at pairs_le
    simp [hw,hs,pairs_le]
  · have h := slice_duality hb hfree (k := 1) (by omega)
    rw [hw] at h
    norm_num [low_one,Nat.choose] at h
    have hs : (smallFactors b).card = 1 := by omega
    simp [hs] at pairs_le
    simp [hw,hs,pairs_le]
  · have h := slice_duality hb hfree (k := 1) (by omega)
    rw [hw] at h
    change (low b 1).card + (low b 2).card = 3 at h
    rw [low_one,low_two] at h
    have hj : (smallFactors b).card = 0 ∨ (smallFactors b).card = 1 ∨
      (smallFactors b).card = 2 ∨ (smallFactors b).card = 3 := by omega
    rcases hj with hj|hj|hj|hj <;> rw [hj] at h <;>
      norm_num [hw,hj,Nat.choose] at pairs_le ⊢ <;> try omega
    · simp [pairs_le] at h
    · exact card_eq_zero.mp (by omega)
  · have h1 := slice_duality hb hfree (k := 1) (by omega)
    have h2 := slice_duality hb hfree (k := 2) (by omega)
    rw [hw] at h1 h2
    change (low b 1).card + (low b 3).card = 4 at h1
    change (low b 2).card + (low b 2).card = 6 at h2
    rw [low_one,low_three_empty hb hrough] at h1
    rw [low_two] at h2
    simp only [card_empty,add_zero] at h1
    simp [hw,h1]
    omega

def localDoubles (T : ℕ) : ℕ :=
  ∑ p ∈ squarefreePool T, (smallPairs (T-p) (T-p).sqrt).card

def balancedCount (T : ℕ) : ℕ :=
  ((squarefreePool T).filter fun p => balanced (T-p)).card

/-- Exact identity in naturals, with the negative terms moved to the left. -/
theorem count_identity (T : ℕ) :
    (primePairs T).card + singles T =
      (squarefreePool T).card + localDoubles T + 2*balancedCount T := by
  have h := sum_congr (s₁ := squarefreePool T) rfl (fun p hp => by
    obtain ⟨hc,hfree⟩ := mem_filter.mp hp
    obtain ⟨_,_,_,_,hb,hrough⟩ := mem_filter.mp hc
    exact local_identity hb hfree ((Nat.sub_le T p).trans_lt hrough))
  simpa only [sum_add_distrib,sum_const, nsmul_eq_mul,mul_one,← mul_sum,
    sum_boole, Nat.cast_id, primePairs,singles,localDoubles,balancedCount] using h

/-- The signed incidence budget corresponding to the actual frozen threshold.
It allows a saving that shrinks as a proportion of the candidate pool. -/
theorem frozen_of_budget
    (h : ∀ᶠ n : ℕ in atTop, let T := 2*n^6
      2*T.sqrt*Nat.log 2 T + singles T <
        (squarefreePool T).card + localDoubles T + 2*balancedCount T) :
    ∃ N : ℕ, ∀ n ≥ N, (10 : ℕ)^12 < n →
      let T := 2*n^6
      2*T.sqrt*Nat.log 2 T <
        ((range (T+1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T-p))).card := by
  apply eventually_atTop.mp
  filter_upwards [h] with n hn _
  let T := 2*n^6
  change 2*T.sqrt*Nat.log 2 T + singles T < _ at hn
  rw [← count_identity] at hn
  apply (Nat.lt_of_add_lt_add_right hn).trans_le
  apply card_le_card
  intro p hp
  obtain ⟨hc,hq⟩ := mem_filter.mp hp
  obtain ⟨hr,hp',_⟩ := mem_filter.mp (mem_filter.mp hc).1
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; dsimp [T] at *; omega),
    hp'.isPrimePow,hq.isPrimePow⟩

end SexticComplementIncidence

#print axioms SexticComplementIncidence.slice_duality
#print axioms SexticComplementIncidence.local_identity
#print axioms SexticComplementIncidence.count_identity
#print axioms SexticComplementIncidence.frozen_of_budget
