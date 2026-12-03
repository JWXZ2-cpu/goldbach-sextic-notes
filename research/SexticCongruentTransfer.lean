import SexticShortWindows

open Filter Finset SexticPrimePairReduction SexticShortWindows

namespace SexticCongruentTransfer

/-- Prime left summands at the specified target with a nontrivial right
summand avoiding every prime divisor of the chosen modulus. -/
def sifted (T W : ℕ) : Finset ℕ :=
  (range (T+1)).filter fun p => p.Prime ∧ 2 ≤ T-p ∧ (T-p).Coprime W

/-- A representation of M has at least one prime greater than W. Keep the
other summand, shifting the larger one by a multiple of W. Reversing the
ordering costs at most a factor of two. -/
theorem transfer_pairs {M W d : ℕ} (hW : 0 < W) (hM : 2*W < M) :
    (primePairs M).card ≤ 2 * (sifted (M+W*d) W).card := by
  let S := sifted (M+W*d) W
  have keep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : p+q=M) (h : W<q) : p ∈ S := by
    have hcp := hq.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hW hd).not_gt h)
    have hsub : M+W*d-p = q+W*d := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by rw [hsub]; exact hq.two_le.trans (Nat.le_add_right _ _),
      by rw [hsub]; exact (Nat.coprime_add_mul_left_left q W d).mpr hcp⟩
  have sub : primePairs M ⊆ S ∪ S.image (fun p => M-p) := by
    intro p hp
    obtain ⟨hr,hp,hq⟩ := mem_filter.mp hp
    have hle := mem_range.mp hr
    have hs : p+(M-p)=M := by omega
    by_cases h : W < M-p
    · exact mem_union_left _ (keep hp hq hs h)
    · exact mem_union_right _ (mem_image.mpr ⟨M-p, keep hq hp (by omega) (by omega), by omega⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ S.card + (S.image (fun p => M-p)).card := card_union_le _ _
    _ ≤ 2*S.card := by have h := card_image_le (s := S) (f := fun p => M-p); omega

/-- There are n+1 distinct even targets of this form in the dyadic interval
[n^6,2n^6]. A failure of abundance at all of them would exceed the dyadic
exception allowance once that allowance is smaller than n+1. -/
theorem rich_anchor {n W : ℕ} {c : ℝ} (hW : 0 < W) (hWN : 2*W ≤ n^5)
    (hCount : by
      classical
      exact ((Icc (n^6) (2*n^6)).filter (fun t => Even t ∧ hasFewPrimePairs c t)).card < n+1) :
    ∃ j ≤ n, ∃ M : ℕ, n^6 ≤ M ∧ 2*n^6 = M+W*(2*j) ∧ ¬hasFewPrimePairs c M := by
  classical
  let f := fun j : ℕ => 2*n^6-W*(2*j)
  have hbudget {j : ℕ} (hj : j ≤ n) : W*(2*j) ≤ n^6 := by
    calc
      _ = (2*W)*j := by ring
      _ ≤ n^5*n := Nat.mul_le_mul hWN hj
      _ = _ := by ring
  have hinj : Set.InjOn f (↑(range (n+1)) : Set ℕ) := by
    intro a ha b hb hab
    have h₁ := hbudget (show a ≤ n by simpa using ha)
    have h₂ := hbudget (show b ≤ n by simpa using hb)
    change 2*n^6-W*(2*a) = 2*n^6-W*(2*b) at hab
    have e : W*(2*a) = W*(2*b) := by omega
    have := Nat.eq_of_mul_eq_mul_left hW e
    omega
  by_contra! hall
  have sub : (range (n+1)).image f ⊆
      (Icc (n^6) (2*n^6)).filter (fun t => Even t ∧ hasFewPrimePairs c t) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hj' : j ≤ n := by simpa using hj
    have h := hbudget hj'
    have hsum : 2*n^6 = f j + W*(2*j) := by dsimp [f]; omega
    have hlo : n^6 ≤ f j := by omega
    have he : Even (f j) := by
      have heq : W*(2*j) = 2*(W*j) := by ring
      exact ⟨n^6-W*j,by omega⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩, he, hall j hj' (f j) hlo hsum⟩
  have hc := card_le_card sub
  rw [card_image_of_injOn hinj, card_range] at hc
  omega

private theorem eventually_exception_count {c : ℝ} (est : FewPairsEstimate c (13/100)) : by
    classical
    exact ∀ᶠ n : ℕ in atTop, ((Icc (n^6) (2*n^6)).filter
      (fun t => Even t ∧ hasFewPrimePairs c t)).card < n+1 := by
  classical
  obtain ⟨C,_,bound⟩ := est
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-6*(13/100:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop C), eventually_ge_atTop (3:ℕ)] with n h hn
  change C < (n : ℝ)^(1-6*(13/100:ℝ)) at h
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h6 := Nat.pow_le_pow_left hn 6
  have hh := bound (n^6) (by omega)
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hpos.le] at hh
  have hlt := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hpos (6*(13/100:ℝ)))
  rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one] at hlt
  have hcard : ((Icc (n^6) (2*n^6)).filter (fun t => Even t ∧ hasFewPrimePairs c t)).card < n :=
    by exact_mod_cast hh.trans_lt hlt
  omega

/-- Droll's dyadic few-pairs estimate (Theorem 1.3,
https://hexagonmath.org/pdf/2611.01394v1) is an explicit hypothesis.
At the specified sextic target one can impose any single modulus in this
range, with enough prime/sifted representations to exceed the frozen cutoff. -/
theorem eventually_sifted_exceeds_cutoff {c : ℝ} (hc : 0 < c) (est : FewPairsEstimate c (13/100)) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, 0 < W → 2*W ≤ n^5 →
      let T := 2*n^6
      2*T.sqrt*Nat.log 2 T < (sifted T W).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (threshold_lt_logarithmic_lower_bound (show 0<c/4 by positivity))
  filter_upwards [eventually_exception_count est, eventually_ge_atTop (max 3 N)]
    with n hcount hn W hw hwN
  obtain ⟨j,_,M,hlo,hs,hrich⟩ := rich_anchor hw hwN hcount
  let T := 2*n^6
  have hn3 : 3 ≤ n := by omega
  have h5pos : 0 < n^5 := pow_pos (by omega) _
  have h5lt : n^5 < n^6 := by
    calc n^5 = n^5*1 := by simp
         _ < n^5*n := Nat.mul_lt_mul_of_pos_left (by omega) h5pos
         _ = _ := by ring
  have htr := transfer_pairs (d := 2*j) hw (by omega : 2*W < M)
  rw [← hs] at htr
  have hNT : N ≤ T := by
    have hn6 : n ≤ n^6 := by simpa using
      (Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 6 by decide))
    dsimp [T]; omega
  have hMT : M ≤ T := by dsimp [T]; omega
  have hm2 : 1 < M := by have := Nat.pow_le_pow_left hn3 6; omega
  have hmr : 1 < (M:ℝ) := by exact_mod_cast hm2
  have hle : (M:ℝ) ≤ T := by exact_mod_cast hMT
  have ht2 : (T:ℝ) ≤ 2*(M:ℝ) := by
    exact_mod_cast (show T ≤ 2*M by dsimp [T]; omega)
  have hmlog := Real.log_pos hmr
  have htlog := Real.log_pos (hmr.trans_le hle)
  have hlogs := pow_le_pow_left₀ hmlog.le (Real.log_le_log (by linarith) hle) 2
  have hprime : c*(M:ℝ) ≤ ((primePairs M).card:ℝ) * Real.log M ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hmlog)).mp
    exact le_of_not_gt hrich
  have hsize : ((primePairs M).card:ℝ) ≤ 2*((sifted T W).card:ℝ) := by exact_mod_cast htr
  have hmass : c*(M:ℝ) ≤ 2*((sifted T W).card:ℝ)*Real.log T^2 := hprime.trans
    (mul_le_mul hsize hlogs (sq_nonneg _) (by positivity))
  have hcut := (lt_div_iff₀ (sq_pos_of_pos htlog)).mp (hN T hNT)
  have hlt : ((2*T.sqrt*Nat.log 2 T:ℕ):ℝ)*Real.log T^2 <
      ((sifted T W).card:ℝ)*Real.log T^2 := by
    nlinarith only [hcut, hmass, mul_le_mul_of_nonneg_left ht2 hc.le]
  exact_mod_cast (lt_of_mul_lt_mul_right hlt (sq_nonneg _))

end SexticCongruentTransfer

#print axioms SexticCongruentTransfer.transfer_pairs
#print axioms SexticCongruentTransfer.rich_anchor
#print axioms SexticCongruentTransfer.eventually_sifted_exceeds_cutoff
