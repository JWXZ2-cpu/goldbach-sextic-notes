import SexticRoughDualMass

open Filter Finset SexticRoughDual

namespace SexticCloseSemiprimes

/-- The smaller and larger prime factors are within a fixed relative distance. -/
def Close (e : ℝ) (b : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (q : ℝ) ≤ (1+e)*r ∧ r*q=b

noncomputable def closeSet (e : ℝ) (T : ℕ) : Finset ℕ := by
  classical exact (squarefreePool T).filter fun p => Close e (T-p)

private theorem pnt_bounds {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, (1-e)*(x/Real.log x) ≤ Nat.primeCounting ⌊x⌋₊ ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1+e)*(x/Real.log x) := by
  filter_upwards [Nat.isEquivalent_primeCounting.isLittleO.def he,
    eventually_gt_atTop (1:ℝ)] with x h hx
  have hlog := Real.log_pos hx
  change |(Nat.primeCounting ⌊x⌋₊ : ℝ)-x/Real.log x| ≤ e*|x/Real.log x| at h
  rw [abs_of_pos (div_pos (show 0 < x by linarith) hlog)] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith

private noncomputable def partners (e : ℝ) (r : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊(1+e)*r⌋₊) \ (Nat.primesLE r)

private theorem partner_bound {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    ∀ᶠ r : ℕ in atTop, ((partners e r).card : ℝ) ≤ 4*e*(r/Real.log r) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (pnt_bounds he)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X),
    eventually_ge_atTop (2:ℕ)] with r hr hr2
  have hlog := Real.log_pos (show 1 < (r:ℝ) by exact_mod_cast (by omega : 1 < r))
  have hx : (r:ℝ) ≤ (1+e)*r := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hsub : Nat.primesLE r ⊆ Nat.primesLE ⌊(1+e)*r⌋₊ := by
    intro q hq
    obtain ⟨hqr,hqp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨hqr.trans (Nat.le_floor hx),hqp⟩
  have hrel := card_sdiff_of_subset hsub
  have hsum : (partners e r).card + (Nat.primesLE r).card = (Nat.primesLE ⌊(1+e)*r⌋₊).card := by
    have := card_le_card hsub
    dsimp [partners]; omega
  simp only [Nat.primesLE_card_eq_primeCounting] at hsum
  have hsumR := congrArg (fun k : ℕ => (k:ℝ)) hsum
  push_cast at hsumR
  have hlo := (hX r hr).1
  rw [Nat.floor_natCast] at hlo
  have hhi := (hX _ (hr.trans hx)).2
  have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1+e)*(r:ℝ)) hlog
    (Real.log_le_log (by positivity : 0 < (r:ℝ)) hx)
  have hupper := hhi.trans (mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ 1+e))
  rw [mul_div_assoc] at hupper
  have he2 := mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr he1))
    (div_nonneg (Nat.cast_nonneg r) hlog.le)
  nlinarith only [hsumR,hlo,hupper,he2]

private def indices (n : ℕ) : Finset ℕ :=
  (Nat.primesLE (2*n^3)).filter fun r => n ≤ r

private theorem close_card_le {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : e ≤ 1) :
    (closeSet e (2*n^6)).card ≤ ∑ r ∈ indices n, (partners e r).card := by
  classical
  let T := 2*n^6
  let B (r : ℕ) := (partners e r).image fun q => T-r*q
  have sub : closeSet e T ⊆ (indices n).biUnion B := by
    intro p hp
    obtain ⟨hc,r,q,hr,hq,hrq,heq,hprod⟩ := mem_filter.mp hp
    obtain ⟨hpT,_,_,hcentral,_,_⟩ := mem_filter.mp (mem_filter.mp hc).1
    have hp' := mem_range.mp hpT
    have hq2 : q ≤ 2*r := by
      have := mul_le_mul_of_nonneg_right (show 1+e ≤ (2:ℝ) by linarith) (Nat.cast_nonneg r)
      exact_mod_cast heq.trans this
    have hsq : r^2 ≤ 2*n^6 := calc
      _ ≤ r*q := by simpa [pow_two] using Nat.mul_le_mul_left r hrq.le
      _ ≤ _ := hprod ▸ Nat.sub_le T p
    have hrupper : r ≤ 2*n^3 := by
      by_contra! h
      have h' := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      nlinarith only [h',hsq]
    have hrlower : n ≤ r := by
      by_contra! h
      have hbig : 4 ≤ n^4 := by
        have := Nat.pow_le_pow_left hn 4
        omega
      have h6 : 4*n^2 ≤ n^6 := by
        calc
          _ ≤ n^4*n^2 := Nat.mul_le_mul_right _ hbig
          _ = _ := by ring
      have hnear : r*q ≤ 2*r^2 := by nlinarith only [Nat.mul_le_mul_left r hq2]
      have hsmall := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      dsimp only [T] at hp' hcentral hprod
      omega
    refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrupper,hr⟩,hrlower⟩,?_⟩
    refine mem_image.mpr ⟨q,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor heq,hq⟩,
      fun h => hrq.not_ge (Nat.mem_primesLE.mp h).1⟩,?_⟩
    omega
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun r _ => card_image_le)))

theorem close_upper {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let T := 2*n^6
      ((closeSet e T).card : ℝ)*Real.log T^2 ≤ 784*e*T := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (partner_bound he he1)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (pnt_bounds (e := 1) (by norm_num))
  filter_upwards [eventually_ge_atTop (max 2 R),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)] with n hn hnX
  have hn2 : 2 ≤ n := by omega
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hlog := Real.log_pos (by linarith : 1 < (n:ℝ))
  let L := 2*n^3
  have hnL : n ≤ L := by
    have h : n^1 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    simp only [pow_one] at h; dsimp [L]; omega
  have hnL' : (n:ℝ) ≤ L := by exact_mod_cast hnL
  have hLX := (hX L (hnX.trans hnL')).2
  rw [Nat.floor_natCast] at hLX
  have hdiv : (L:ℝ)/Real.log L ≤ (L:ℝ)/Real.log n :=
    div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log (by linarith) hnL')
  have hi : ((indices n).card : ℝ) ≤ 2*(L/Real.log n) := by
    have h := card_le_card (show indices n ⊆ Nat.primesLE L from filter_subset ..)
    rw [Nat.primesLE_card_eq_primeCounting] at h
    calc
      _ ≤ (Nat.primeCounting L : ℝ) := by exact_mod_cast h
      _ ≤ _ := by linarith
  have hp (r : ℕ) (hr : r ∈ indices n) :
      ((partners e r).card:ℝ) ≤ 4*e*(L/Real.log n) := by
    obtain ⟨hrL,hnr⟩ := mem_filter.mp hr
    have hrL' : (r:ℝ) ≤ L := by exact_mod_cast (Nat.mem_primesLE.mp hrL).1
    have hnr' : (n:ℝ) ≤ r := by exact_mod_cast hnr
    have h' : (r:ℝ)/Real.log r ≤ (r:ℝ)/Real.log n :=
      div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log (by linarith) hnr')
    exact (hR r (by omega)).trans (mul_le_mul_of_nonneg_left
      (h'.trans (div_le_div_of_nonneg_right hrL' hlog.le)) (by positivity))
  have hcard : ((closeSet e (2*n^6)).card:ℝ) ≤ (2*(L/Real.log n))*(4*e*(L/Real.log n)) := calc
    _ ≤ ∑ r ∈ indices n, ((partners e r).card:ℝ) := by exact_mod_cast close_card_le hn2 he1
    _ ≤ ∑ _r ∈ indices n, (4*e*(L/Real.log n)) := sum_le_sum hp
    _ = _ := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
  have hraw : ((closeSet e (2*n^6)).card:ℝ)*Real.log n^2 ≤ 32*e*(n:ℝ)^6 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mp
    apply hcard.trans_eq
    dsimp [L]; push_cast; ring
  have hTlog : Real.log ((2:ℝ)*n^6) ≤ 7*Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h₂ : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnR
    norm_num
    linarith
  have ht : 0 ≤ Real.log ((2:ℝ)*n^6) := Real.log_nonneg (by have : 1 ≤ (n:ℝ)^6 := one_le_pow₀ (by linarith); linarith)
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hTlog 2)
    (Nat.cast_nonneg (closeSet e (2*n^6)).card)
  dsimp only
  push_cast
  nlinarith only [hw,hraw]

/-- A uniform positive mass survives deletion of an entire relative band of
semiprimes, for every sufficiently large sextic index. -/
theorem retained_mass :
    ∃ e a : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      let T := 2*n^6
      a*T ≤ (((squarefreePool T \ closeSet e T).card : ℕ) : ℝ)*Real.log T^2 := by
  classical
  obtain ⟨c,hc,hmass⟩ := SexticRoughDualMass.pointwise_pool
  let e := min 1 (c/1568)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left .. 
  have hec : 784*e ≤ c/2 := by
    have : e ≤ c/1568 := min_le_right .. 
    linarith
  refine ⟨e,c/2,he,he1,by positivity,?_⟩
  filter_upwards [hmass,close_upper he he1] with n hm hu
  let T := 2*n^6
  have sub : closeSet e T ⊆ squarefreePool T := filter_subset .. 
  have hs : (squarefreePool T \ closeSet e T).card + (closeSet e T).card = (squarefreePool T).card := by
    rw [card_sdiff_of_subset sub, Nat.sub_add_cancel (card_le_card sub)]
  have hh := congrArg (fun k : ℕ => (k:ℝ)) hs
  push_cast at hh
  have hm' : c*(T:ℝ) ≤ ((squarefreePool T).card:ℝ)*Real.log T^2 := hm.1
  change ((closeSet e T).card:ℝ)*Real.log T^2 ≤ 784*e*T at hu
  rw [← hh,add_mul] at hm'
  change c/2*(T:ℝ) ≤ _
  linarith only [hm',hu,mul_le_mul_of_nonneg_right hec (Nat.cast_nonneg T)]

end SexticCloseSemiprimes

#print axioms SexticCloseSemiprimes.close_upper
#print axioms SexticCloseSemiprimes.retained_mass
