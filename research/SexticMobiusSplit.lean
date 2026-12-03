import Mathlib

open Nat Finset ArithmeticFunction

namespace SexticMobiusSplit

def indicator (b : ℕ) : ℤ := if IsPrimePow b then 1 else 0

/-- Each prime factor with multiplicity contributes one prime-power divisor. -/
theorem sum_indicator (b : ℕ) : ∑ d ∈ b.divisors, indicator d = (cardFactors b : ℤ) := by
  induction b using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', cardFactors_apply_prime_pow hp]
    simp [indicator, isPrimePow_pow_iff, hp.isPrimePow, not_isPrimePow_one]
  | coprime a b ha hb hab ia ib =>
    have unite := Nat.mul_divisors_filter_prime_pow hab
    have sumform (m : ℕ) : (∑ d ∈ m.divisors, indicator d) =
        ((m.divisors.filter IsPrimePow).card : ℤ) := by
      simp [indicator]
    rw [sumform] at ia ib ⊢
    rw [unite, filter_union, card_union_of_disjoint (Nat.disjoint_divisors_filter_isPrimePow hab),
      Nat.cast_add, ia, ib, cardFactors_mul (by omega) (by omega), Nat.cast_add]

/-- The Dirichlet inverse gives the exact, unweighted characteristic function. -/
theorem divisor_indicator {b : ℕ} (hb : 1 < b) :
    (∑ d ∈ b.divisors, -(moebius d) * (cardFactors d : ℤ)) = indicator b := by
  have hi := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := indicator) (g := fun k => (cardFactors k : ℤ))).mp (fun k _ => sum_indicator k)
    b (by omega)
  simp only [Int.cast_id] at hi
  rw [Nat.sum_divisorsAntidiagonal (fun d e => moebius d * (cardFactors e : ℤ))] at hi
  have hz : ∑ d ∈ b.divisors, moebius d = 0 := by
    have hz := congrArg (fun f : ArithmeticFunction ℤ => f b) moebius_mul_coe_zeta
    simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply, ite_eq_right (show b ≠ 1 by omega)] using hz
  have hz' : ∑ d ∈ b.divisors, moebius d * (cardFactors b : ℤ) = 0 := by
    rw [← Finset.sum_mul, hz, zero_mul]
  rw [← hi, ← zero_add (∑ d ∈ b.divisors, -(moebius d) * (cardFactors d : ℤ)), ← hz',
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  have he := Nat.div_mul_cancel hdiv
  have hdpos := Nat.pos_of_mem_divisors hd
  have hepos : b/d ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
  have hfac : cardFactors b = cardFactors (b/d) + cardFactors d := by
    conv_lhs => rw [← he]
    exact cardFactors_mul hepos hdpos.ne'
  rw [hfac, Nat.cast_add]
  ring

def weight (d : ℕ) : ℤ := -(moebius d) * (cardFactors d : ℤ)

private def coprimeIndicator (b : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun e => if e ≠ 0 ∧ e.Coprime b then 1 else 0, by simp⟩

private theorem coprimeIndicator_mult (b : ℕ) : (coprimeIndicator b).IsMultiplicative := by
  constructor
  · simp [coprimeIndicator]
  · intro u v _
    change (if u*v ≠ 0 ∧ (u*v).Coprime b then (1:ℤ) else 0) =
      (if u ≠ 0 ∧ u.Coprime b then 1 else 0) * (if v ≠ 0 ∧ v.Coprime b then 1 else 0)
    have joint : (u*v ≠ 0 ∧ (u*v).Coprime b) ↔ ((u ≠ 0 ∧ u.Coprime b) ∧ (v ≠ 0 ∧ v.Coprime b)) := by
      rw [Nat.coprime_mul_iff_left, mul_ne_zero_iff]; tauto
    by_cases hu : u ≠ 0 ∧ u.Coprime b
    · by_cases hv : v ≠ 0 ∧ v.Coprime b
      · rw [ite_eq_left (joint.mpr ⟨hu,hv⟩), ite_eq_left hu, ite_eq_left hv, one_mul]
      · rw [ite_eq_right (fun h => hv (joint.mp h).2), ite_eq_right hv, mul_zero]
    · rw [ite_eq_right (fun h => hu (joint.mp h).1), ite_eq_right hu, zero_mul]

/-- Recover a joint divisibility test from coprimality tests on the same
complement. Each tested modulus is a divisor of the squarefree d. -/
theorem joint_test {d b : ℕ} (hd : Squarefree d) (hb : b ≠ 0) :
    (∑ e ∈ d.divisors, if e.Coprime b then moebius e else 0) =
      (if d ∣ b then (1:ℤ) else 0) := by
  have h := (coprimeIndicator_mult b).prodPrimeFactors_one_sub (coprimeIndicator b) hd.ne_zero
  have he : (∑ e ∈ d.divisors, if e.Coprime b then moebius e else 0) =
      ∏ p ∈ d.primeFactors, (1 - coprimeIndicator b p) := by
    rw [h]
    apply sum_congr rfl
    intro e he
    by_cases hc : e.Coprime b <;>
      simp [coprimeIndicator, (Nat.pos_of_mem_divisors he).ne', hc]
  rw [he]
  by_cases hdb : d ∣ b
  · rw [ite_eq_left hdb]
    apply Finset.prod_eq_one
    intro p hp
    have hpb := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdb
    have hnc := fun hc : p.Coprime b => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hc hpb
    change 1 - (if p ≠ 0 ∧ p.Coprime b then (1:ℤ) else 0) = 1
    rw [ite_eq_right (fun h => hnc h.2), sub_zero]
  · rw [ite_eq_right hdb]
    have hnsub : ¬ d.primeFactors ⊆ b.primeFactors := by
      intro hsub
      exact hdb (by simpa only [Nat.prod_primeFactors_of_squarefree hd] using
        (Nat.prod_primeFactors_dvd_iff hb).mpr hsub)
    obtain ⟨p,hp,hno⟩ := Finset.not_subset.mp hnsub
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hc := hp'.coprime_iff_not_dvd.mpr (fun h => hno (Nat.mem_primeFactors.mpr ⟨hp',h,hb⟩))
    apply Finset.prod_eq_zero hp
    change 1 - (if p ≠ 0 ∧ p.Coprime b then (1:ℤ) else 0) = 0
    rw [ite_eq_left ⟨hp'.ne_zero,hc⟩, sub_self]

/-- In aggregate this inversion uses the cardinalities of the coprime
subsets of one fixed pool, uniformly for all d with a nonzero weight. -/
theorem joint_count (S : Finset ℕ) {d : ℕ} (hd : Squarefree d) (hs : ∀ b ∈ S, b ≠ 0) :
    ((S.filter (fun b => d ∣ b)).card : ℤ) =
      ∑ e ∈ d.divisors, moebius e * ((S.filter (fun b => e.Coprime b)).card : ℤ) := by
  calc
    _ = ∑ b ∈ S, (if d ∣ b then (1:ℤ) else 0) := by simp
    _ = ∑ b ∈ S, ∑ e ∈ d.divisors, if e.Coprime b then moebius e else 0 :=
      sum_congr rfl fun b hb => (joint_test hd (hs b hb)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp [← Finset.sum_filter, mul_comm]

def smallPart (b Y : ℕ) : ℤ :=
  ∑ d ∈ b.divisors.filter (fun d => d ≤ Y), weight d

/-- In the large-divisor sum use the complementary variable k=b/d. -/
def tail (b Y K : ℕ) : ℤ :=
  ∑ k ∈ b.divisors.filter (fun k => k < K ∧ Y < b/k), weight (b/k)

theorem split_at_sextic {n b : ℕ} (hn : 0 < n) (hb : 1 < b) (hT : b ≤ 2*n^6) :
    indicator b = smallPart b (n^5/2) + tail b (n^5/2) (4*n) := by
  let Y := n^5/2
  have hshort {k : ℕ} (hk : k ∈ b.divisors) (hlarge : Y < b/k) : k < 4*n := by
    have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hk)
    have hd : n^5 < 2*(b/k) := by dsimp [Y] at hlarge; omega
    have hn4 : 0 < 4*n := by omega
    by_contra! hkbig
    have h₁ := Nat.mul_lt_mul_of_pos_right hd hn4
    have h₂ := Nat.mul_le_mul_left (2*(b/k)) hkbig
    apply (lt_irrefl (n^5*(4*n)))
    calc
      n^5*(4*n) < (2*(b/k))*(4*n) := h₁
      _ ≤ (2*(b/k))*k := h₂
      _ = 2*b := by rw [mul_assoc, he]
      _ ≤ n^5*(4*n) := by nlinarith only [hT]
  have hTail : tail b Y (4*n) = ∑ d ∈ b.divisors.filter (fun d => Y < d), weight d := by
    unfold tail
    rw [Finset.sum_filter, Finset.sum_filter, ← Nat.sum_div_divisors b
      (fun d => if Y < d then weight d else 0)]
    apply sum_congr rfl
    intro k hk
    by_cases h : Y < b/k
    · simp [h, hshort hk h]
    · simp [h]
  change indicator b = smallPart b Y + tail b Y (4*n)
  rw [hTail, smallPart, ← divisor_indicator hb]
  simpa only [weight, not_le] using
    (Finset.sum_filter_add_sum_filter_not b.divisors (fun d => d ≤ Y) weight).symm

/-- A large prime complement contributes its entire unit to the remainder
of this particular truncation. -/
theorem large_prime_contribution {n b : ℕ} (hn : 0<n) (hp : b.Prime)
    (hy : n^5/2 < b) (ht : b ≤ 2*n^6) :
    smallPart b (n^5/2) = 0 ∧ tail b (n^5/2) (4*n) = 1 := by
  have hs : smallPart b (n^5/2) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have dd := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    rcases (Nat.dvd_prime hp).mp dd with h | h
    · simp [h,weight]
    · have := (mem_filter.mp hd).2; omega
  have hx := split_at_sextic hn hp.one_lt ht
  simpa [hs,indicator,hp.isPrimePow,eq_comm] using And.intro hs hx

def leftCandidates (T : ℕ) : Finset ℕ :=
  (range (T+1)).filter (fun p => IsPrimePow p ∧ 1 < T-p)

/-- The left endpoint includes all prime powers, so this is the exact
ordered count from the claim receipt. -/
theorem frozen_count_split (n : ℕ) (hn : 0 < n) :
    let T := 2*n^6
    (((range (T+1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T-p))).card : ℤ) =
      (∑ p ∈ leftCandidates T, smallPart (T-p) (n^5/2)) +
      ∑ p ∈ leftCandidates T, tail (T-p) (n^5/2) (4*n) := by
  let T := 2*n^6
  have hset : (leftCandidates T).filter (fun p => IsPrimePow (T-p)) =
      (range (T+1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T-p)) := by
    ext p
    simp only [leftCandidates, mem_filter]
    constructor
    · rintro ⟨⟨hr,hp,_⟩,hq⟩; exact ⟨hr,hp,hq⟩
    · rintro ⟨hr,hp,hq⟩; exact ⟨⟨hr,hp,hq.one_lt⟩,hq⟩
  change (((range (T+1)).filter _).card : ℤ) = _
  rw [← hset, ← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ leftCandidates T, indicator (T-p) := by simp [indicator]
    _ = _ := sum_congr rfl fun p hp =>
      split_at_sextic hn (mem_filter.mp hp).2.2 (Nat.sub_le _ _)

end SexticMobiusSplit

#print axioms SexticMobiusSplit.divisor_indicator
#print axioms SexticMobiusSplit.joint_count
#print axioms SexticMobiusSplit.split_at_sextic
#print axioms SexticMobiusSplit.frozen_count_split
#print axioms SexticMobiusSplit.large_prime_contribution
