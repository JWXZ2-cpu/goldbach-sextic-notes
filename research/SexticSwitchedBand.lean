import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import SexticRoughDualMass

/-! Fixed-target upper sieve for the two primes q and T-rq.
The finite Selberg denominator and discrepancy for periodic predicates are
from Conjectures.TwinPrimes.CofactorTwoLinearSieve (its source credits
OpenAI's openai/math, Apache-2.0). The sign, target, interval, and density
comparison below are for the Goldbach complement T-rq. -/

open Finset Filter Nat
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

namespace SexticSwitchedBand
noncomputable section

private def interval (Y : ℕ) := Ico 1 (1+Y)

def partners (T r Y : ℕ) : Finset ℕ :=
  (interval Y).filter fun q => r < q ∧ q.Prime ∧ r < T-r*q ∧ (T-r*q).Prime

private theorem discrepancy {T r Y d : ℕ} [NeZero d] (hYr : r*Y ≤ T)
    (hcop : r.Coprime d) :
    |((((interval Y).filter fun q => d ∣ q*(T-r*q)).card : ℕ) : ℝ) -
      goldbachSieveDensity T d * Y| ≤ goldbachSieveRootCount T d := by
  let f := fun x : ZMod d => x*((r:ZMod d)*x-(T:ZMod d)) = 0
  have hh : ((interval Y).filter fun q => d ∣ q*(T-r*q)) =
      ((interval Y).filter fun q : ℕ => f (q : ZMod d)) := by
    apply filter_congr
    intro q hq
    have hqY : q ≤ Y := by have := (mem_Ico.mp hq).2; omega
    have hle := (Nat.mul_le_mul_left r hqY).trans hYr
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]
    change _ ↔ _ * (_ - _) = 0
    rw [← neg_sub (r*(q:ZMod d)) T, mul_neg, neg_eq_zero]
  have h := zmod_predicate_Ico_discrepancy d f 1 Y
  have hc : (univ.filter f).card = goldbachSieveRootCount T d :=
    (cofRootCount_eq_filter_card T r d).symm.trans (cofRootCount_eq_goldbach T r d hcop)
  rw [hc] at h
  rw [hh,goldbachSieveDensity_apply]
  simpa only [interval,div_mul_eq_mul_div,mul_comm (goldbachSieveRootCount T d : ℝ) Y] using h

private def sieve (T r Y P : ℕ) (he : 2 ∣ T) (hP : Squarefree P) :=
  PrimePairSieve.imageSieve (interval Y) (fun q => q*(T-r*q)) P hP
    (goldbachSieveDensity T) (goldbachSieveDensity_isMultiplicative T)
    (fun p hp _ => goldbachSieveDensity_prime_pos T p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one T p hp (fun _ => he))

private theorem finite_upper {T r Y P z : ℕ} (he : 2 ∣ T) (hP : Squarefree P)
    (hc : r.Coprime P) (hYr : r*Y ≤ T) (hz : 1 ≤ z) :
    ((((interval Y).filter fun q => P.Coprime (q*(T-r*q))).card : ℕ) : ℝ) ≤
      Y/GoldbachSelberg.denominator T P z + (z:ℝ)^2*(1+Real.log z)^4 := by
  let s := sieve T r Y P he hP
  have hcard : (interval Y).card = Y := by simp [interval]
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator T P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d hd
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hsum := SelbergOptimal.siftedSum_le_log_error s hz (fun a ha b hb => by
    change a ∈ P.divisors at ha
    change b ∈ P.divisors at hb
    have hab := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero
      (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb).ne'⟩
    have hrem := discrepancy (d := Nat.lcm a b) hYr (hc.of_dvd_right hab)
    have h1 := goldbachSieveRootCount_lcm_le T a b
    have h2 := Nat.mul_le_mul
      (goldbachSieveRootCount_le_two_pow T a (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)))
      (goldbachSieveRootCount_le_two_pow T b (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)))
    dsimp only [s,sieve]
    rw [BoundingSieve.rem,PrimePairSieve.imageSieve_multSum]
    change |_- goldbachSieveDensity T _ * ((interval Y).card:ℝ)| ≤ _
    rw [hcard]
    exact hrem.trans (by exact_mod_cast h1.trans h2))
  rw [hnorm] at hsum
  dsimp only [s,sieve] at hsum
  rw [PrimePairSieve.imageSieve_siftedSum] at hsum
  simpa only [PrimePairSieve.imageSieve,hcard] using hsum

private theorem prime_away {p y : ℕ} (hp : p.Prime) (hy : y < p) :
    p.Coprime (primorial y) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,primorial_ne_zero y⟩
  rw [primeFactors_primorial] at hmem
  exact hy.not_ge (Nat.mem_primesLE.mp hmem).1

private theorem sifted_upper :
    ∀ᶠ Y : ℕ in atTop, ∃ y : ℕ, 2 ≤ y ∧ (y^8)^2 ≤ 18*Y ∧
      ∀ T r : ℕ, 2 ∣ T → 0 < T → r.Coprime (primorial y) → r*Y ≤ T →
      ((((interval Y).filter fun q => (primorial y).Coprime (q*(T-r*q))).card : ℕ) : ℝ) *
        (Real.log Y)^2 ≤ 4114*CentralSelberg.singular T*Y := by
  filter_upwards [CentralSelberg.scales2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with Y hscale hlogY
  change 1 ≤ Real.log (Y:ℝ) at hlogY
  obtain ⟨y,hy,_,hlog,herr⟩ := hscale
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hylog : 0 ≤ Real.log ((y^8:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast hz)
  have hport : ((y^8:ℕ):ℝ)^2 ≤ 18*Y := calc
    _ ≤ ((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*y := by
      have h1 : 1 ≤ (1+Real.log (y^8:ℕ))^4 := one_le_pow₀ (by linarith)
      nlinarith [mul_nonneg (sq_nonneg ((y^8:ℕ):ℝ)) (sub_nonneg.mpr h1),
        (Nat.cast_nonneg y : (0:ℝ) ≤ y)]
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlogY)).trans herr
  refine ⟨y,hy,by exact_mod_cast hport,?_⟩
  intro T r he hT hc hYr
  let D := GoldbachSelberg.denominator T (primorial y) (y^8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos _ _ he (squarefree_primorial _) hz
  have hsing := CentralSelberg.singular_one_le T
  have hEu := CentralSelberg.euler_mass T y he hT
  change _ ≤ 2*CentralSelberg.singular T*CentralSelberg.mass T y at hEu
  have hret := CentralSelberg.retained T y he hy
  have hden : (Real.log (Y:ℝ))^2 ≤ 4096*CentralSelberg.singular T*D := by
    have hbase := hEu.trans (mul_le_mul_of_nonneg_left hret
      (by linarith only [hsing] : 0 ≤ 2*CentralSelberg.singular T))
    have hs := pow_le_pow_left₀ (by linarith only [hlogY] : 0 ≤ Real.log (Y:ℝ)) hlog 2
    dsimp [D]; linarith only [hs,hbase]
  have htotal := finite_upper he (squarefree_primorial y) hc hYr hz
  have hm : ((Y:ℝ)/D)*Real.log Y^2 ≤ 4096*CentralSelberg.singular T*Y := calc
    _ ≤ (Y/D)*(4096*CentralSelberg.singular T*D) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by field_simp
  have hscaled := mul_le_mul_of_nonneg_right htotal (sq_nonneg (Real.log (Y:ℝ)))
  change _ ≤ ((Y:ℝ)/D + _)*_ at hscaled
  nlinarith only [hscaled,hm,herr,mul_nonneg (by positivity : 0 ≤ 2*(y:ℝ))
    (sq_nonneg (Real.log (Y:ℝ))), mul_le_mul_of_nonneg_right hsing (Nat.cast_nonneg Y)]

/-- Both primality conditions cost a logarithm in a fixed-r fibre. The
threshold for Y is independent of r and T. -/
theorem fixed_factor_upper :
    ∀ᶠ Y : ℕ in atTop, ∀ T r : ℕ, 2 ∣ T → 0 < T → r.Prime → 3 ≤ r →
      r*Y ≤ T → Y ≤ r^5 →
      ((partners T r Y).card:ℝ)*(Real.log Y)^2 ≤
        4114*CentralSelberg.singular T*Y := by
  filter_upwards [sifted_upper] with Y h T r he hT hr hr3 hYr hY5
  obtain ⟨y,hy,hb,hS⟩ := h
  have hyr : y < r := by
    by_contra! h
    have hrpow : 18 < r^11 := (by decide : 18 < 3^11).trans_le (Nat.pow_le_pow_left hr3 11)
    have hlow : 18*r^5 < r^16 := by
      calc _ < r^11*r^5 := Nat.mul_lt_mul_of_pos_right hrpow (by positivity)
           _ = _ := by ring
    have hup : r^16 ≤ (y^8)^2 := by simpa only [← pow_mul] using Nat.pow_le_pow_left h 16
    omega
  have hsub : partners T r Y ⊆ (interval Y).filter (fun q => (primorial y).Coprime (q*(T-r*q))) := by
    intro q hq
    obtain ⟨hi,hrq,hqp,hrp,hpp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hi,(prime_away hqp (hyr.trans hrq)).symm.mul_right
      (prime_away hpp (hyr.trans hrp)).symm⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (sq_nonneg _)).trans
    (hS T r he hT (prime_away hr hyr) hYr)

open SexticRoughDual in
/-- A ceiling on the entire candidate pool in exactly the same normalization
as the fixed-factor sieve. -/
theorem pool_upper :
    ∀ᶠ T : ℕ in atTop, 2 ∣ T →
      ((squarefreePool T).card:ℝ)*(Real.log T)^2 ≤ 4114*CentralSelberg.singular T*T := by
  filter_upwards [sifted_upper,eventually_ge_atTop 33] with T h hT he
  obtain ⟨y,hy,hb,hS⟩ := h
  have hy5 : y^5 < T := by
    have hpow : 18 < y^11 := (by decide : 18 < 2^11).trans_le (Nat.pow_le_pow_left hy 11)
    have hh := Nat.mul_lt_mul_of_pos_right hpow (show 0 < y^5 by positivity)
    have hr : y^11*y^5 = (y^8)^2 := by ring
    omega
  have h3y : 3*y ≤ y^5 := by
    have h4 : 3 ≤ y^4 := (by decide : 3 ≤ 2^4).trans (Nat.pow_le_pow_left hy 4)
    simpa only [pow_succ] using Nat.mul_le_mul_right y h4
  have sub : squarefreePool T ⊆ (interval T).filter (fun p => (primorial y).Coprime (p*(T-1*p))) := by
    intro p hp
    obtain ⟨hm,hp',hlo,_,hgt,hcut⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hymin : y < (T-p).minFac := by
      by_contra! hle
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 5).trans hy5.le)) hcut
    have hco : (primorial y).Coprime (T-p) := by
      apply Nat.coprime_of_dvd
      intro q hq hd hq'
      have hf := Nat.mem_primeFactors.mpr ⟨hq,hd,primorial_ne_zero y⟩
      rw [primeFactors_primorial] at hf
      have := Nat.minFac_le_of_dvd hq.two_le hq'
      have := (Nat.mem_primesLE.mp hf).1
      omega
    simp only [one_mul]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp'.one_le,by have := mem_range.mp hm; omega⟩,
      (prime_away hp' (by omega : y < p)).symm.mul_right hco⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (sq_nonneg _)).trans
    (hS T 1 he (by omega) (by simp) (by simp))

/-- Strict exponent band T^(1/5) < r < T^(1/3). -/
def factors (T : ℕ) : Finset ℕ :=
  (T.primesLE).filter fun r => T < r^5 ∧ r^3 < T

noncomputable def bandSet (T : ℕ) : Finset ℕ := by
  classical exact (SexticRoughDual.squarefreePool T).filter fun p =>
    ∃ r ∈ factors T, ∃ q : ℕ, q.Prime ∧ r < q ∧ p+r*q = T

private theorem band_card (T : ℕ) :
    (bandSet T).card ≤ ∑ r ∈ factors T, (partners T r (T/r)).card := by
  classical
  let B := fun r => (partners T r (T/r)).image fun q => T-r*q
  have hsub : bandSet T ⊆ (factors T).biUnion B := by
    intro p hp
    obtain ⟨hC,r,hr,q,hq,hrq,heq⟩ := mem_filter.mp hp
    obtain ⟨_,hp',hlo,_⟩ := mem_filter.mp (mem_filter.mp hC).1
    obtain ⟨hrp,_,hr3⟩ := mem_filter.mp hr
    have hrpr := (Nat.mem_primesLE.mp hrp).2
    have hle : q ≤ T/r := (Nat.le_div_iff_mul_le hrpr.pos).mpr (by rw [Nat.mul_comm]; omega)
    have hback : T-r*q = p := by omega
    have htr : 3*r ≤ r^3 := by
      have h4 : 4 ≤ r^2 := Nat.pow_le_pow_left hrpr.two_le 2
      nlinarith only [Nat.mul_le_mul_right r h4,Nat.zero_le r]
    have hps : q ∈ partners T r (T/r) := mem_filter.mpr ⟨mem_Ico.mpr ⟨hq.one_le,by omega⟩,
      hrq,hq,by omega,hback ▸ hp'⟩
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨q,hps,hback⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

/-- Full-band bound on each even target, with its prime harmonic weight explicit. -/
theorem band_upper :
    ∀ᶠ T : ℕ in atTop, 2 ∣ T →
      ((bandSet T).card:ℝ)*(Real.log T)^2 ≤
        16456*CentralSelberg.singular T*T*(∑ r ∈ factors T, (1:ℝ)/r) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp fixed_factor_upper
  filter_upwards [eventually_ge_atTop (max 33 (A^2+1))] with T hT he
  have hpos : 0 < T := by omega
  have hs := CentralSelberg.singular_one_le T
  have one (r : ℕ) (hr : r ∈ factors T) :
      ((partners T r (T/r)).card:ℝ)*Real.log T^2 ≤
        (16456*CentralSelberg.singular T*T)*(1/(r:ℝ)) := by
    obtain ⟨hrp,h5,h3⟩ := mem_filter.mp hr
    have hrpr := (Nat.mem_primesLE.mp hrp).2
    have hr3 : 3 ≤ r := by
      by_contra! hh
      have h2 := Nat.pow_le_pow_left (show r ≤ 2 by omega) 5
      omega
    let Y := T/r
    have hY : r^2 ≤ Y := (Nat.le_div_iff_mul_le hrpr.pos).mpr (by nlinarith only [h3])
    have hY3 : r+1 ≤ Y := by nlinarith only [hY,hr3,Nat.mul_le_mul_left r hr3]
    have hmul : r*Y ≤ T := Nat.mul_div_le T r
    have hceil : T < (Y+1)*r := by simpa only [Y,Nat.mul_comm r] using Nat.lt_mul_div_succ T hrpr.pos
    have hTY : T ≤ Y^2 := by
      have h1 : (Y+1)*r ≤ Y^2 := by
        have h' := Nat.mul_le_mul_left Y hY3
        nlinarith only [h',hY3]
      omega
    have hAY : A ≤ Y := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh.le 2
      omega
    have huc := hA Y hAY T r he hpos hrpr hr3 hmul
      ((Nat.div_le_self T r).trans h5.le)
    have hLg : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hlog : Real.log (T:ℝ) ≤ 2*Real.log (Y:ℝ) := by
      have h := Real.log_le_log (by positivity : 0 < (T:ℝ)) (show (T:ℝ) ≤ (Y:ℝ)^2 by exact_mod_cast hTY)
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLg hlog 2)
      (Nat.cast_nonneg (partners T r Y).card)
    have hYr : (Y:ℝ) ≤ T/(r:ℝ) := (le_div_iff₀ (by exact_mod_cast hrpr.pos)).mpr
      (by rw [mul_comm]; exact_mod_cast hmul)
    have hh := mul_le_mul_of_nonneg_left hYr (show 0 ≤ 16456*CentralSelberg.singular T by linarith)
    change ((partners T r Y).card:ℝ)*_ ≤ _
    simp only [div_eq_mul_inv,one_mul] at hh ⊢
    linarith only [huc,hsq,hh]
  calc
    _ ≤ (∑ r ∈ factors T, ((partners T r (T/r)).card:ℝ))*Real.log T^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast band_card T) (sq_nonneg _)
    _ = _ := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum one
    _ = _ := (mul_sum ..).symm


open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

private theorem cutoff_mem (T k r : ℕ) (hk : 0 < k) :
    r ∈ primesUpTo ⌊(T:ℝ)^((k:ℝ)⁻¹)⌋₊ ↔ r.Prime ∧ r^k ≤ T := by
  rw [mem_primesUpTo]
  apply and_congr_right
  intro _
  rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hk),
    Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- Mertens gives the actual harmonic cost of covering the whole interval. -/
theorem harmonic_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 33 ≤ T → 2 ∣ T →
      |(∑ r ∈ factors T, (1:ℝ)/r) - Real.log (5/3:ℝ)| ≤ C / Real.log T := by
  obtain ⟨K,hK,hM⟩ := mertensSecond
  refine ⟨8*K,by positivity,?_⟩
  intro T hT he
  let x := (T:ℝ)^(3:ℝ)⁻¹
  let y := (T:ℝ)^(5:ℝ)⁻¹
  have mem3 := fun r => cutoff_mem T 3 r (by decide)
  have mem5 := fun r => cutoff_mem T 5 r (by decide)
  have inc : primesUpTo ⌊y⌋₊ ⊆ primesUpTo ⌊x⌋₊ := by
    intro r hr
    obtain ⟨hpr,h5⟩ := (mem5 r).mp hr
    exact (mem3 r).mpr ⟨hpr,(Nat.pow_le_pow_right hpr.pos (by decide : 3 ≤ 5)).trans h5⟩
  have eqset : factors T = primesUpTo ⌊x⌋₊ \ primesUpTo ⌊y⌋₊ := by
    apply Finset.ext
    intro r
    rw [Finset.mem_sdiff,show r ∈ primesUpTo ⌊x⌋₊ ↔ r.Prime ∧ r^3 ≤ T from mem3 r,
      show r ∈ primesUpTo ⌊y⌋₊ ↔ r.Prime ∧ r^5 ≤ T from mem5 r]
    simp only [factors,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hp⟩,h5,h3⟩
      exact ⟨⟨hp,h3.le⟩,fun h => h5.not_ge h.2⟩
    · rintro ⟨⟨hp,h3⟩,h5⟩
      have hrT : r ≤ T := by
        have := Nat.pow_le_pow_right hp.pos (show 1 ≤ 3 by decide)
        simpa only [pow_one] using this.trans h3
      have hne : r^3 ≠ T := by
        intro hh
        rw [← hh] at he
        have hr2 := Nat.prime_two.dvd_of_dvd_pow he
        have hr := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hr2
        rw [← hr] at hh
        omega
      exact ⟨⟨hrT,hp⟩,by by_contra! h; exact h5 ⟨hp,h⟩,lt_of_le_of_ne h3 hne⟩
  have hsum : (∑ r ∈ factors T, (1:ℝ)/r) = primeReciprocalSum ⌊x⌋₊ - primeReciprocalSum ⌊y⌋₊ := by
    rw [eqset,eq_sub_iff_add_eq]
    exact sum_sdiff inc
  have h2x : (2:ℝ) ≤ x := (Real.le_rpow_inv_iff_of_pos (by norm_num) (Nat.cast_nonneg T)
    (by norm_num : 0 < (3:ℝ))).mpr (by norm_num; exact_mod_cast (show 8 ≤ T by omega))
  have h2y : (2:ℝ) ≤ y := (Real.le_rpow_inv_iff_of_pos (by norm_num) (Nat.cast_nonneg T)
    (by norm_num : 0 < (5:ℝ))).mpr (by norm_num; exact_mod_cast (show 32 ≤ T by omega))
  have hpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hlog := Real.log_pos (show 1 < (T:ℝ) by exact_mod_cast (show 1 < T by omega))
  have hlx : Real.log x = (3:ℝ)⁻¹*Real.log T := Real.log_rpow hpos _
  have hly : Real.log y = (5:ℝ)⁻¹*Real.log T := Real.log_rpow hpos _
  have hk : Real.log (Real.log x) - Real.log (Real.log y) = Real.log (5/3:ℝ) := by
    rw [← Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by linarith)).ne',hlx,hly]
    congr 1
    field_simp
  rw [hlx,hly] at hk
  have hx := abs_le.mp (hM x h2x)
  have hy := abs_le.mp (hM y h2y)
  rw [hlx] at hx
  rw [hly] at hy
  have ex : K/((3:ℝ)⁻¹*Real.log T) = 3*(K/Real.log T) := by ring
  have ey : K/((5:ℝ)⁻¹*Real.log T) = 5*(K/Real.log T) := by ring
  rw [ex] at hx
  rw [ey] at hy
  rw [hsum,← hk,mul_div_assoc,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]


/-- In pool units, subtracting this full-band upper bound can never yield a
positive lower bound by itself. -/
theorem budget_comparison :
    ∀ᶠ T : ℕ in atTop, 2 ∣ T →
      ((SexticRoughDual.squarefreePool T).card:ℝ)*Real.log T^2 <
      16456*CentralSelberg.singular T*T*(∑ r ∈ factors T, (1:ℝ)/r) := by
  obtain ⟨C,hC,hH⟩ := harmonic_cost
  filter_upwards [pool_upper,eventually_ge_atTop 33,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (10*C)]
    with T hp hT hlog he
  change 10*C ≤ Real.log (T:ℝ) at hlog
  have hpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hL : 0 < Real.log (T:ℝ) := by linarith
  have herr : C/Real.log T ≤ 1/10 := (div_le_iff₀ hL).mpr (by linarith)
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (5/3:ℝ))
  norm_num at hl
  have hw := (abs_le.mp (hH T hT he)).1
  have hcost : 1/4 < ∑ r ∈ factors T, (1:ℝ)/r := by linarith
  have hsing := CentralSelberg.singular_one_le T
  have hmul := mul_lt_mul_of_pos_left hcost (show 0 < 16456*CentralSelberg.singular T*T by positivity)
  apply (hp he).trans_lt
  linarith only [hmul]

end
end SexticSwitchedBand

#print axioms SexticSwitchedBand.fixed_factor_upper
#print axioms SexticSwitchedBand.pool_upper
#print axioms SexticSwitchedBand.band_upper
#print axioms SexticSwitchedBand.harmonic_cost
#print axioms SexticSwitchedBand.budget_comparison
