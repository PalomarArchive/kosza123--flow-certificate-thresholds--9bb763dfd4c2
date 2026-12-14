module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryNormalization
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryCoefficientArithmetic
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryExtraction

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryLocalDigits

open scoped BigOperators
open CyclotomicRingsQ IsLocalRing PrimeComponentsM PrimeCharacterEvaluationsQ
open QuinaryRamification QuinaryFirstDigit QuinaryPairedValues QuinaryNormalization
open AlternatingLocalization
open SapioMorpheus.Quinary

noncomputable section

variable {m : ℕ} [NeZero m] {hm : 0 < m} {M : MaximalSpectrum (B m)}
variable {S : Finset (PrimeIndex m)} {f : ZMod 5 × ZMod m → ZMod 5} {b : Bool}

def reducedCharacter (M : MaximalSpectrum (B m)) (hm : 0 < m)
    (S : Finset (PrimeIndex m)) (b : Bool) : Multiplicative (ZMod m) →* k M :=
  (((residue (R M)).comp (algebraMap (B m) (R M))).toMonoidHom).comp
    ((subsetCharacter m hm S).comp
      (if b then (AddEquiv.neg (ZMod m)).toMultiplicative.toMonoidHom else MonoidHom.id _))

open PrimeCharacterEvaluationsQ in
theorem reducedCharacter_apply (M : MaximalSpectrum (B m)) (hm : 0 < m)
    (S : Finset (PrimeIndex m)) (b : Bool) (x : ZMod m) :
    reducedCharacter M hm S b (Multiplicative.ofAdd x) =
      residue (R M) (algebraMap (B m) (R M) (weights hm S b x)) := by
  cases b <;> rfl

def globalCoeff (hm : 0 < m) (S : Finset (PrimeIndex m)) (b : Bool)
    (f : ZMod 5 × ZMod m → ZMod 5) (j : ZMod 5) (i : ℕ) : B m :=
  ∑ p : ZMod 5 × ZMod m, weights hm S b p.2 * (((f p).val + p.1.val*j.val).choose i : B m)

def localCoeff (M : MaximalSpectrum (B m)) (hm : 0 < m) (S : Finset (PrimeIndex m)) (b : Bool)
    (f : ZMod 5 × ZMod m → ZMod 5) (j : ZMod 5) (i : ℕ) : R M :=
  algebraMap (B m) (R M) (globalCoeff hm S b f j i)

variable (h5 : (5 : B m) ∈ M.asIdeal)

local notation "φ" => algebraMap (B m) (R M)
local notation "r" => residue (R M)
local notation "t" => tLocal m M
local notation "C" => localCoeff M hm S b f
local notation "G" => rowSum hm S b f
local notation "χ" => reducedCharacter M hm S b

theorem globalCoeff_mem (j : ZMod 5) (i : ℕ) :
    (globalCoeff hm S b f j i : ℂ) ∈ QuinaryUnramified.Base m := by
  change (B m).val (globalCoeff hm S b f j i) ∈ QuinaryUnramified.Base m
  rw [globalCoeff, map_sum]
  apply (QuinaryUnramified.Base m).sum_mem
  intro p _
  rw [map_mul, map_natCast]
  exact (QuinaryUnramified.Base m).mul_mem (weights_mem_base hm S b p.2)
    ((QuinaryUnramified.Base m).natCast_mem _)

theorem localCoeff_residue [CharP (k M) 5] (j : ZMod 5) (i : ℕ) :
    r (C j i) = digitCoeff χ f j i := by
  change r (φ (globalCoeff hm S b f j i)) = _
  simp only [globalCoeff, map_sum, map_mul, map_natCast]
  unfold digitCoeff
  apply Finset.sum_congr rfl
  intro p _
  rw [reducedCharacter_apply]
  congr 1
  exact (map_natCast (digitCast (K := k M)) _).symm

theorem localCoeff_zero (hm5 : ¬ 5 ∣ m) (j : ZMod 5) :
    t^4 ∣ C j 0 := by
  apply (tLocal_associated_five m hm5 M).dvd.trans
  change (5 : R M) ∣ φ (globalCoeff hm S b f j 0)
  rw [globalCoeff]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  rw [map_mul, map_natCast]
  exact dvd_mul_right _ _

include h5 in
theorem localCoeff_sub_dvd (hm5 : ¬ 5 ∣ m) (j : ZMod 5) (i : ℕ)
    (hr : r (C j i - C 0 i) = 0) : t^4 ∣ C j i-C 0 i := by
  change t^4 ∣ φ (globalCoeff hm S b f j i) - φ (globalCoeff hm S b f 0 i)
  rw [← map_sub]
  apply QuinaryUnramified.fourth_power_dvd_of_residue_zero m hm5 M h5
  · rw [show ((globalCoeff hm S b f j i - globalCoeff hm S b f 0 i : B m) : ℂ) =
      (globalCoeff hm S b f j i : ℂ) - (globalCoeff hm S b f 0 i : ℂ) from rfl]
    exact (QuinaryUnramified.Base m).sub_mem (globalCoeff_mem j i) (globalCoeff_mem 0 i)
  · rw [map_sub]
    exact hr

include h5 in
theorem localCoeff_dvd (hm5 : ¬ 5 ∣ m) (j : ZMod 5) (i : ℕ) (hr : r (C j i) = 0) :
    t^4 ∣ C j i :=
  QuinaryUnramified.fourth_power_dvd_of_residue_zero m hm5 M h5 _ (globalCoeff_mem j i) hr

theorem rowSum_expand (j : ZMod 5) :
    ∃ e : R M, φ (G j.val) =
      C j 0 + t*C j 1 + t^2*C j 2 + t^3*C j 3 + t^4*e := by
  have H := sumBinomialThroughThree Finset.univ
    (fun p : ZMod 5 × ZMod m => φ (weights hm S b p.2))
    (fun p => (f p).val + p.1.val*j.val) t
  have hz : φ (zetaInB m) = 1+t := by
    change φ (zetaInB m) = 1+φ (zetaInB m-1)
    rw [map_sub, map_one]
    ring
  obtain ⟨e,he⟩ := H
  refine ⟨e, ?_⟩
  simp only [rowSum, localCoeff, globalCoeff, map_sum, map_mul, map_pow, map_natCast, hz,
    Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_one_right]
  exact he

theorem rowSum_diff_expand (j : ZMod 5) :
    ∃ e : R M, φ (G j.val)-φ (G 0) =
      t*(C j 1-C 0 1) + t^2*(C j 2-C 0 2) + t^3*(C j 3-C 0 3) + t^4*e := by
  obtain ⟨ej,hj⟩ := rowSum_expand (M := M) (hm := hm) (S := S) (b := b) (f := f) j
  obtain ⟨e0,h0⟩ := rowSum_expand (M := M) (hm := hm) (S := S) (b := b) (f := f) 0
  have H : C j 0 = C 0 0 := by simp [localCoeff, globalCoeff]
  change φ (G 0) = _ at h0
  rw [H] at hj
  exact ⟨ej-e0, by linear_combination hj - h0⟩

include h5 in
private theorem t_residue (hm5 : ¬ 5 ∣ m) : r t = 0 := by
  apply (residue_eq_zero_iff _).mpr
  rw [maximalIdeal_eq_t m hm5 M h5]
  exact Ideal.subset_span (by simp)

variable [CharP (k M) 5]

include h5 in
private theorem diff_one_dvd (hm5 : ¬ 5 ∣ m) (j : ZMod 5) : t^4 ∣ C j 1-C 0 1 := by
  apply localCoeff_sub_dvd h5 hm5 j 1
  rw [map_sub, localCoeff_residue, localCoeff_residue, digitCoeff_one_diff]

set_option maxHeartbeats 800000 in
theorem val_one_secondDifference (hm5 : ¬ 5 ∣ m)
    (D : Normalized M G) (hα : D.α = 1) : secondDifference (D.firstOrder hm5 h5) = 0 := by
  have hres (j : ZMod 5) :
      D.firstOrder hm5 h5 j = (digitCoeff χ f j 2 - digitCoeff χ f 0 2) / D.lead := by
    obtain ⟨e,he⟩ := rowSum_diff_expand (M := M) (hm := hm) (S := S) (b := b) (f := f) j
    have H := D.difference hm5 h5 j
    rw [hα] at H
    change φ (G j.val) - φ (G 0) = t^2 * _ at H
    rw [H] at he
    have Q := quotient_at_two r t (tLocal_ne_zero m M) (t_residue h5 hm5)
      (C j 1-C 0 1) (C j 2-C 0 2) (C j 3-C 0 3) e (D.unit 0 : R M)
      (D.coeff hm5 h5 j) (diff_one_dvd h5 hm5 j) D.lead_ne_zero he
    simpa only [Normalized.firstOrder, Normalized.lead, map_sub, localCoeff_residue] using Q
  have H := digitCoeff_two_centered χ f
  unfold secondDifference at H ⊢
  simp_rw [hres, div_eq_mul_inv]
  linear_combination (D.lead)⁻¹ * H

set_option maxHeartbeats 1000000 in
theorem val_two_digits (hm5 : ¬ 5 ∣ m) (D : Normalized M G) (hα : D.α = 2) :
    digitMoment (characterRow χ f) 0 = 0 ∧
    digitMoment (characterRow χ f) 1 = 0 ∧
    D.lead = digitCoeff χ f 0 2 ∧
    secondDifference (D.firstOrder hm5 h5) = 2*digitMoment (characterRow χ f) 2 / D.lead := by
  obtain ⟨e,he⟩ := rowSum_expand (M := M) (hm := hm) (S := S) (b := b) (f := f) 0
  change φ (G (0 : Fin 5).val) = _ at he
  rw [D.value 0, hα] at he
  have hr := first_coeff_zero r t (tLocal_ne_zero m M) (t_residue h5 hm5)
    (C 0 0) (C 0 1) (C 0 2) (C 0 3) e _ (localCoeff_zero hm5 0) he
  have hA0 : digitMoment (characterRow χ f) 0 = 0 := by
    rwa [localCoeff_residue, digitCoeff_one_zero] at hr
  have hlead : D.lead = digitCoeff χ f 0 2 := by
    have Q := second_coeff_eq r t (tLocal_ne_zero m M) (t_residue h5 hm5)
      (C 0 0) (C 0 1) (C 0 2) (C 0 3) e _ (localCoeff_zero hm5 0)
      (localCoeff_dvd h5 hm5 0 1 hr) he
    simpa only [Normalized.lead, localCoeff_residue] using Q
  have diff (j : ZMod 5) :
      ∃ e : R M, t^3*((D.unit 0 : R M)*D.coeff hm5 h5 j) =
        t*(C j 1-C 0 1)+t^2*(C j 2-C 0 2)+t^3*(C j 3-C 0 3)+t^4*e := by
    obtain ⟨e,he⟩ := rowSum_diff_expand (M := M) (hm := hm) (S := S) (b := b) (f := f) j
    have H := D.difference hm5 h5 j
    rw [hα] at H
    change φ (G j.val)-φ (G 0) = t^3 * _ at H
    exact ⟨e, H.symm.trans he⟩
  obtain ⟨e,he⟩ := diff 1
  have hA1 := second_coeff_zero r t (tLocal_ne_zero m M) (t_residue h5 hm5)
    (C 1 1-C 0 1) (C 1 2-C 0 2) (C 1 3-C 0 3) e _ (diff_one_dvd h5 hm5 1) he
  rw [map_sub, localCoeff_residue, localCoeff_residue, digitCoeff_two_diff, map_one, one_mul] at hA1
  refine ⟨hA0,hA1,hlead,?_⟩
  have hres (j : ZMod 5) :
      D.firstOrder hm5 h5 j = (digitCoeff χ f j 3 - digitCoeff χ f 0 3) / D.lead := by
    obtain ⟨e,he⟩ := diff j
    have H : t^4 ∣ C j 2-C 0 2 := by
      apply localCoeff_sub_dvd h5 hm5 j 2
      rw [map_sub, localCoeff_residue, localCoeff_residue, digitCoeff_two_diff, hA1, mul_zero]
    have Q := quotient_at_three r t (tLocal_ne_zero m M) (t_residue h5 hm5)
      (C j 1-C 0 1) (C j 2-C 0 2) (C j 3-C 0 3) e (D.unit 0 : R M)
      (D.coeff hm5 h5 j) (diff_one_dvd h5 hm5 j) H D.lead_ne_zero he
    simpa only [Normalized.firstOrder, Normalized.lead, map_sub, localCoeff_residue] using Q
  have H := digitCoeff_three_centered χ f hA1
  unfold secondDifference at H ⊢
  simp_rw [hres, div_eq_mul_inv]
  linear_combination (D.lead)⁻¹ * H

end
end OAI.CirculantHadamard.QuinaryLocalDigits
