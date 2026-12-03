import SexticMobiusSplit

open Finset ArithmeticFunction SexticMobiusSplit

namespace SexticRoughDual

/-- The central prime candidates used by the community theorem RoughFifthMass. -/
def candidates (T : ℕ) : Finset ℕ :=
  (range T).filter fun p => p.Prime ∧ T < 3*p ∧ 3*p < 2*T ∧
    1 < T-p ∧ T < (T-p).minFac^5

def squarefreePool (T : ℕ) : Finset ℕ :=
  (candidates T).filter fun p => Squarefree (T-p)

def shortScore (b Y : ℕ) : ℤ :=
  ∑ d ∈ b.divisors.filter (fun d => d ≤ Y), moebius d * (cardFactors (b/d) : ℤ)

/-- Interchange the roles of the two divisor factors in the inversion.
On a fifth-root-rough complement every discarded factor has cofactor 1. -/
theorem score_exact {n b : ℕ} (hn : 512 ≤ n) (hb : 1 < b)
    (hbt : b ≤ 2*n^6) (hrough : 2*n^6 < b.minFac^5) :
    shortScore b (n^5/2) = indicator b := by
  have hsize : (4*n)^5 ≤ 2*n^6 := by
    calc (4*n)^5 = 1024*n^5 := by ring
         _ ≤ (2*n)*n^5 := Nat.mul_le_mul_right _ (by omega)
         _ = 2*n^6 := by ring
  have hmin : 4*n < b.minFac := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 5).trans hsize)) hrough
  have full := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := indicator) (g := fun k => (cardFactors k : ℤ))).mp
    (fun k _ => sum_indicator k) b (by omega)
  simp only [Int.cast_id] at full
  rw [Nat.sum_divisorsAntidiagonal (fun d k => moebius d * (cardFactors k : ℤ))] at full
  rw [← full]
  apply sum_subset (filter_subset _ _)
  intro d hd hlarge
  have hdvd := Nat.dvd_of_mem_divisors hd
  have cross := Nat.div_mul_cancel hdvd
  have hbig : n^5 < 2*d := by
    by_contra! hle
    exact hlarge (mem_filter.mpr ⟨hd,by omega⟩)
  have hco : b/d = 1 := by
    have hnonzero : b/d ≠ 0 := by intro h; rw [h,zero_mul] at cross; omega
    by_contra! hne
    have coTwo : 2 ≤ b/d := (Nat.two_le_iff _).mpr ⟨hnonzero,hne⟩
    have hminco := Nat.minFac_le_of_dvd coTwo
      (show b/d ∣ b from ⟨d,cross.symm⟩)
    have h₁ := Nat.mul_lt_mul_of_pos_left hbig (show 0 < 4*n by omega)
    have h₂ := Nat.mul_le_mul_right (2*d) (show 4*n ≤ b/d by omega)
    have he : b/d*(2*d) = 2*b := calc
      _ = 2*(b/d*d) := by ring
      _ = _ := by rw [cross]
    have : 4*n*n^5 < 2*b := h₁.trans_le (h₂.trans he.le)
    nlinarith only [this,hbt]
  simp [hco]

/-- On this common pool the short score counts actual prime-pair
representations. The equality is pointwise in the sextic index. -/
theorem short_sum_counts_primes {n : ℕ} (hn : 512 ≤ n) :
    let T := 2*n^6
    (∑ p ∈ squarefreePool T, shortScore (T-p) (n^5/2)) =
      (((squarefreePool T).filter (fun p => (T-p).Prime)).card : ℤ) := by
  let T := 2*n^6
  change (∑ p ∈ squarefreePool T, shortScore (T-p) (n^5/2)) = _
  calc
    _ = ∑ p ∈ squarefreePool T, (if (T-p).Prime then (1:ℤ) else 0) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hC, hsf⟩ := mem_filter.mp hp
      obtain ⟨_,_,_,_,hb,hr⟩ := mem_filter.mp hC
      rw [score_exact hn hb (Nat.sub_le T p) hr]
      have heq : IsPrimePow (T-p) ↔ (T-p).Prime := by
        constructor
        · intro h
          obtain ⟨q,k,hq,hk,hpow⟩ := (isPrimePow_nat_iff _).mp h
          have hk1 : k = 1 := by
            by_contra! hh
            have hd : q*q ∣ T-p := by
              rw [← hpow, ← pow_two]
              exact pow_dvd_pow q (by omega)
            exact hq.not_isUnit (hsf q hd)
          simpa [hk1] using hpow ▸ (show (q^k).Prime by simpa [hk1] using hq)
        · exact fun h => h.isPrimePow
      simp only [indicator,heq]
    _ = _ := by simp [T]

end SexticRoughDual

#print axioms SexticRoughDual.score_exact
#print axioms SexticRoughDual.short_sum_counts_primes
