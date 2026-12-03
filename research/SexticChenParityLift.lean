import Mathlib

open ArithmeticFunction Finset Filter

namespace SexticChenParityLift

/-- Chen candidates with their prime summand in the first coordinate. -/
def chen (T : ℕ) : Finset ℕ :=
  (range (T + 1)).filter fun p =>
    p.Prime ∧ 2 ≤ T - p ∧ (T - p).primeFactorsList.length ≤ 2

def primePairs (T : ℕ) : Finset ℕ :=
  (range (T + 1)).filter fun p => p.Prime ∧ (T-p).Prime

theorem negative_part_of_chen (T : ℕ) :
    (chen T).filter (fun p => liouville (T-p) = -1) = primePairs T := by
  ext p
  simp only [chen, primePairs, mem_filter]
  constructor
  · rintro ⟨⟨hr, hp, hq, hl⟩, hs⟩
    refine ⟨hr, hp, cardFactors_eq_one_iff_prime.mp ?_⟩
    change cardFactors (T-p) ≤ 2 at hl
    have hpos : 0 < cardFactors (T-p) := cardFactors_pos_iff_one_lt.mpr hq
    by_contra! hn
    have ht : cardFactors (T-p) = 2 := by omega
    norm_num [liouville_apply (show T-p ≠ 0 by omega), ht] at hs
  · rintro ⟨hr, hp, hq⟩
    exact ⟨⟨hr, hp, hq.two_le, by simp [Nat.primeFactorsList_prime hq]⟩,
      by simp [liouville_apply hq.ne_zero, hq]⟩

/-- The classical signs survive the dilation from a prime divisor of the index.
For an odd prime divisor the scale contributes two distinct prime divisors to
every endpoint. -/
theorem odd_prime_dilation {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hn : 0 < n)
    (hdiv : p ∣ n) :
    let Q := (2 * n ^ 6) / p
    Q * p = 2 * n ^ 6 ∧ ∀ a : ℕ, liouville (Q*a) = liouville a ∧ ¬ IsPrimePow (Q*a) := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  let Q := 2 * p ^ 5 * m ^ 6
  have hprod : Q * p = 2 * (p*m)^6 := by dsimp [Q]; ring
  have hquot : (2*(p*m)^6)/p = Q := by
    rw [← hprod, Nat.mul_div_cancel _ hp.pos]
  dsimp only
  rw [hquot]
  refine ⟨hprod, fun a => ?_⟩
  have hQsign : liouville Q = 1 := by
    simp only [Q, liouville_apply_mul]
    rw [liouville_apply (by decide : (2:ℕ) ≠ 0), cardFactors_apply_prime Nat.prime_two,
      liouville_apply (pow_ne_zero 5 hp.ne_zero), cardFactors_apply_prime_pow hp,
      liouville_apply (pow_ne_zero 6 hm), cardFactors_pow, pow_mul]
    norm_num
  refine ⟨by rw [liouville_apply_mul,hQsign,one_mul], ?_⟩
  have htwo : 2 ∣ Q*a := by
    exact ⟨p^5*m^6*a, by dsimp [Q]; ring⟩
  have hpd : p ∣ Q*a := by
    exact ⟨2*p^4*m^6*a, by dsimp [Q]; ring⟩
  intro h
  obtain ⟨q,_,hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  exact (Nat.ne_of_lt hodd) ((hu 2 ⟨Nat.prime_two,htwo⟩).trans (hu p ⟨hp,hpd⟩).symm)

/-- Even on the subsequence n=2m, every m>1 has an explicit pair with two
negative signs, inherited from 19+109=128, outside prime-power support. -/
theorem negative_sign_witness_outside_support {m : ℕ} (hm : 1 < m) :
    let a := 19*m^6
    let b := 109*m^6
    a+b = 2*(2*m)^6 ∧ liouville a = -1 ∧ liouville b = -1 ∧
      ¬(IsPrimePow a ∧ IsPrimePow b) := by
  dsimp only
  have hm0 : m ≠ 0 := by omega
  have hm6 : liouville (m^6) = 1 := by
    rw [liouville_apply (pow_ne_zero 6 hm0), cardFactors_pow, pow_mul]
    norm_num
  have hp : (19:ℕ).Prime := by decide
  have hq : (109:ℕ).Prime := by decide
  refine ⟨by ring, by simp [liouville_apply_mul,hm6,liouville_apply hp.ne_zero,hp],
    by simp [liouville_apply_mul,hm6,liouville_apply hq.ne_zero,hq], ?_⟩
  rintro ⟨ha,hb⟩
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hd6 : r ∣ m^6 := dvd_pow hd (by decide)
  obtain ⟨p,_,hap⟩ := isPrimePow_iff_unique_prime_dvd.mp ha
  obtain ⟨q,_,hbq⟩ := isPrimePow_iff_unique_prime_dvd.mp hb
  have hrp := (hap r ⟨hr,dvd_mul_of_dvd_right hd6 19⟩).trans
    (hap 19 ⟨hp,dvd_mul_right _ _⟩).symm
  have hrq := (hbq r ⟨hr,dvd_mul_of_dvd_right hd6 109⟩).trans
    (hbq 109 ⟨hq,dvd_mul_right _ _⟩).symm
  omega

end SexticChenParityLift

#print axioms SexticChenParityLift.negative_part_of_chen
#print axioms SexticChenParityLift.odd_prime_dilation
#print axioms SexticChenParityLift.negative_sign_witness_outside_support
