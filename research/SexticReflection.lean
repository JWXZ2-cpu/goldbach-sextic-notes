import Mathlib

open Finset

namespace SexticReflection

/-- Removing powers of two from unequal binary summands of a doubled sixth
power would give an odd sixth power of the form 1 + 2^d. -/
private theorem not_one_add_two_pow_sixth {d m : ℕ} (hm : Odd m) :
    1 + 2 ^ d ≠ m ^ 6 := by
  intro he
  have hmpos : 0 < m := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hm
  let u := m ^ 2
  have hu : 1 ≤ u := pow_pos hmpos _
  have huOdd : Odd u := hm.pow
  let f := u ^ 2 + u + 1
  have hfOdd : Odd f := ((show Odd (u ^ 2) from huOdd.pow).add_odd huOdd).add_one
  have hf : 1 < f := by dsimp [f]; nlinarith
  have hprod : (u - 1) * f = 2 ^ d := by
    have hs : u - 1 + 1 = u := Nat.sub_add_cancel hu
    have he' : 1 + 2 ^ d = u ^ 3 := by simpa [u, ← pow_mul] using he
    dsimp [f]
    nlinarith only [congrArg (fun t : ℕ => t * (u ^ 2 + u + 1)) hs, he']
  have hdvd : f ∣ 2 ^ d := ⟨u - 1, by rw [← hprod, mul_comm]⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases j with
  | zero => simp [hj] at hf
  | succ j =>
    have hEven : 2 ∣ f := by rw [hj, pow_succ]; exact dvd_mul_left _ _
    exact (Nat.not_even_iff_odd.mpr hfOdd) (even_iff_two_dvd.mpr hEven)

private theorem no_ordered_binary_powers {a b n : ℕ} (hab : a < b) :
    2 ^ a + 2 ^ b ≠ 2 * n ^ 6 := by
  intro he
  have hn : n ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hb : b = a + d := by dsimp [d]; omega
  have hnorm : 2 ^ a * (1 + 2 ^ d) = 2 ^ (k * 6 + 1) * m ^ 6 := by
    simpa only [hb, pow_add, pow_one, mul_add, mul_one, mul_pow,
      ← pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
  have hdvd : 2 ∣ (2 : ℕ) ^ d := dvd_pow_self 2 hd.ne'
  have hleft : ¬ 2 ∣ 1 + 2 ^ d := by omega
  have hright : ¬ 2 ∣ m ^ 6 := fun h =>
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h))
  have hodd := congrArg (fun t : ℕ => ordCompl[2] t) hnorm
  change ordCompl[2] (2 ^ a * (1 + 2 ^ d)) = ordCompl[2] (2 ^ (k * 6 + 1) * m ^ 6) at hodd
  rw [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hleft,
    Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hright] at hodd
  exact not_one_add_two_pow_sixth hm hodd

theorem binary_powers_eq_midpoint {a b n : ℕ} (he : 2 ^ a + 2 ^ b = 2 * n ^ 6) :
    2 ^ a = n ^ 6 ∧ 2 ^ b = n ^ 6 := by
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (no_ordered_binary_powers h he).elim
    · exact h
    · exact (no_ordered_binary_powers h ((Nat.add_comm _ _).trans he)).elim
  subst b
  omega

private theorem even_prime_power {k : ℕ} (hk : IsPrimePow k) (he : Even k) :
    ∃ a : ℕ, k = 2 ^ a := by
  obtain ⟨p, a, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hk
  have hp₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp he))
  exact ⟨a, by rw [hp₂]⟩

theorem even_representation_eq_midpoint {u v n : ℕ}
    (hu : IsPrimePow u) (hv : IsPrimePow v) (hSum : u + v = 2 * n ^ 6)
    (hEven : Even u) : u = n ^ 6 ∧ v = n ^ 6 := by
  have hvEven : Even v := by
    rw [even_iff_two_dvd] at hEven ⊢
    omega
  obtain ⟨a, rfl⟩ := even_prime_power hu hEven
  obtain ⟨b, rfl⟩ := even_prime_power hv hvEven
  exact binary_powers_eq_midpoint hSum

def allPairs (n : ℕ) : Finset ℕ :=
  (range (2 * n ^ 6 + 1)).filter (fun x => IsPrimePow x ∧ IsPrimePow (2 * n ^ 6 - x))

def oddLeft (n : ℕ) : Finset ℕ :=
  (range (n ^ 6)).filter (fun x => Odd x ∧ IsPrimePow x ∧ IsPrimePow (2 * n ^ 6 - x))

private theorem left_mem {n x : ℕ} (hm : x ∈ allPairs n) (hx : x < n ^ 6) :
    x ∈ oddLeft n := by
  obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hm
  apply mem_filter.mpr
  refine ⟨mem_range.mpr hx, Nat.not_even_iff_odd.mp ?_, h₁, h₂⟩
  intro he
  have hsum : x + (2 * n ^ 6 - x) = 2 * n ^ 6 := by omega
  exact hx.ne (even_representation_eq_midpoint h₁ h₂ hsum he).1

private theorem mem_reflection {n x : ℕ} (hx : x ∈ allPairs n) :
    2 * n ^ 6 - x ∈ allPairs n := by
  obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hx
  have hb := mem_range.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), h₂, by
    rwa [show 2 * n ^ 6 - (2 * n ^ 6 - x) = x by omega]⟩

theorem count_eq_twice_oddLeft_add_midpoint (n : ℕ) :
    (allPairs n).card = 2 * (oddLeft n).card + (if IsPrimePow n then 1 else 0) := by
  classical
  let L := oddLeft n
  let R := L.image (fun x => 2 * n ^ 6 - x)
  let M : Finset ℕ := if IsPrimePow n then {n ^ 6} else ∅
  have hL {x : ℕ} (hx : x ∈ L) : x < n ^ 6 := mem_range.mp (mem_filter.mp hx).1
  have hR {x : ℕ} (hx : x ∈ R) : n ^ 6 < x := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have := hL hu
    omega
  have hM {x : ℕ} (hx : x ∈ M) : x = n ^ 6 ∧ IsPrimePow n := by
    dsimp [M] at hx
    split_ifs at hx with h
    · exact ⟨mem_singleton.mp hx, h⟩
    · simp at hx
  have hLsub : L ⊆ allPairs n := by
    intro x hx
    obtain ⟨_, _, h₁, h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hL hx; omega), h₁, h₂⟩
  have hset : allPairs n = (L ∪ R) ∪ M := by
    ext x
    constructor
    · intro hx
      obtain ⟨hrange, h₁, _⟩ := mem_filter.mp hx
      have hb := mem_range.mp hrange
      rcases lt_trichotomy x (n ^ 6) with ht | ht | ht
      · exact mem_union_left _ (mem_union_left _ (left_mem hx ht))
      · subst x
        have hn : IsPrimePow n := (isPrimePow_pow_iff (by decide : (6 : ℕ) ≠ 0)).mp h₁
        apply mem_union_right
        simp [M, hn]
      · apply mem_union_left
        apply mem_union_right
        exact mem_image.mpr ⟨2 * n ^ 6 - x, left_mem (mem_reflection hx) (by omega), by omega⟩
    · intro hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h
        · exact hLsub h
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
          exact mem_reflection (hLsub hu)
      · obtain ⟨rfl, hn⟩ := hM h
        have hpow := (isPrimePow_pow_iff (by decide : (6 : ℕ) ≠ 0)).mpr hn
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpow, by
          rwa [show 2 * n ^ 6 - n ^ 6 = n ^ 6 by omega]⟩
  have hLR : Disjoint L R := disjoint_left.mpr fun _ hl hr => (hL hl).asymm (hR hr)
  have hLM : Disjoint (L ∪ R) M := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨rfl, _⟩ := hM hm
    rcases mem_union.mp hx with h | h
    · exact (hL h).false
    · exact (hR h).false
  have hRc : R.card = L.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have h₁ := hL hx
    have h₂ := hL hy
    change 2 * n ^ 6 - x = 2 * n ^ 6 - y at he
    omega
  have hMc : M.card = (if IsPrimePow n then 1 else 0) := by by_cases h : IsPrimePow n <;> simp [M,h]
  rw [hset, card_union_of_disjoint hLM, card_union_of_disjoint hLR, hRc, hMc]
  change (oddLeft n).card + (oddLeft n).card + _ = _
  omega

theorem threshold_iff (n : ℕ) :
    let T := 2 * n ^ 6
    let K := T.sqrt * Nat.log 2 T
    2 * T.sqrt * Nat.log 2 T < (allPairs n).card ↔
      (if IsPrimePow n then K ≤ (oddLeft n).card else K < (oddLeft n).card) := by
  dsimp only
  rw [count_eq_twice_oddLeft_add_midpoint, Nat.mul_assoc]
  split_ifs <;> omega

/-- For unequal powers of the same prime, the smaller summand is the entire
p-primary part of their sum. -/
private theorem ordProj_sum_unequal {p a b : ℕ} (hp : p.Prime) (hab : a < b) :
    ordProj[p] (p ^ a + p ^ b) = p ^ a := by
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hdiv : p ∣ p ^ d := dvd_pow_self p hd.ne'
  have hnd : ¬p ∣ 1 + p ^ d := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_left hdiv).2 h)
  have hfac : p ^ a + p ^ b = p ^ a * (1 + p ^ d) := by
    rw [show b = a + d by dsimp [d]; omega, pow_add, mul_add, mul_one]
  rw [hfac, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by positivity),
    Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

def primitiveLeft (n : ℕ) : Finset ℕ :=
  (oddLeft n).filter (fun x => x.Coprime n)

/-- Each left-hand representation with a common prime factor comes from
a single explicitly determined candidate per prime divisor of the index. -/
theorem nonprimitive_left_subset (n : ℕ) :
    oddLeft n \ primitiveLeft n ⊆
      n.primeFactors.image (fun p => ordProj[p] (2 * n ^ 6)) := by
  intro x hx
  obtain ⟨hL, hnot⟩ := mem_sdiff.mp hx
  have hncp : ¬x.Coprime n := fun hc => hnot (mem_filter.mpr ⟨hL,hc⟩)
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
  obtain ⟨hlo, _, hxpow, hypow⟩ := mem_filter.mp hL
  have hxlt := mem_range.mp hlo
  have hn0 : n ≠ 0 := by rintro rfl; simp at hxlt
  have hpT : p ∣ 2 * n ^ 6 := dvd_mul_of_dvd_right (dvd_pow hpn (by decide : (6 : ℕ) ≠ 0)) _
  have hpy : p ∣ 2 * n ^ 6 - x := Nat.dvd_sub hpT hpx
  obtain ⟨q, a, hq, _, ha⟩ := (isPrimePow_nat_iff _).mp hxpow
  obtain ⟨r, b, hr, _, hb⟩ := (isPrimePow_nat_iff _).mp hypow
  rw [← ha] at hpx
  rw [← hb] at hpy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpx)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpy)
  have hab : a < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega)
  have hsum : p ^ a + p ^ b = 2 * n ^ 6 := by omega
  exact mem_image.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩,
    by rw [← hsum, ordProj_sum_unequal hp hab, ha]⟩

theorem nonprimitive_left_budget (n : ℕ) :
    (oddLeft n).card ≤ (primitiveLeft n).card + n.primeFactors.card := by
  have hB := (card_le_card (nonprimitive_left_subset n)).trans card_image_le
  have hsplit := card_sdiff_add_card_eq_card (show primitiveLeft n ⊆ oddLeft n from filter_subset _ _)
  omega

theorem frozen_iff_oddLeft :
    (∃ N : ℕ, ∀ n ≥ N, (10 : ℕ)^12 < n →
      let T := 2 * n ^ 6
      2 * T.sqrt * Nat.log 2 T <
        {x ∈ range (T+1) | IsPrimePow x ∧ IsPrimePow (T-x)}.card) ↔
    (∃ N : ℕ, ∀ n ≥ N, (10 : ℕ)^12 < n →
      let T := 2 * n ^ 6
      let K := T.sqrt * Nat.log 2 T
      (if IsPrimePow n then K ≤ (oddLeft n).card else K < (oddLeft n).card)) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun n hn hcut => (threshold_iff n).mp (h n hn hcut)⟩
  · rintro ⟨N,h⟩
    exact ⟨N,fun n hn hcut => (threshold_iff n).mpr (h n hn hcut)⟩

end SexticReflection

#print axioms SexticReflection.binary_powers_eq_midpoint
#print axioms SexticReflection.threshold_iff
#print axioms SexticReflection.nonprimitive_left_budget
#print axioms SexticReflection.frozen_iff_oddLeft
