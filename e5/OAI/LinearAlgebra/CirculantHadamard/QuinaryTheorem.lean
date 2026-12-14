module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryLocalDigits
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryRowDigits
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryResidueTable
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators

open OAI.CirculantHadamard
open CyclotomicRingsQ QuinaryBlocks IsLocalRing PrimeComponentsM PrimeCharacterEvaluationsQ
open QuinaryRamification QuinaryFirstDigit QuinaryPairedValues QuinaryNormalization QuinaryLocalDigits
open AlternatingLocalization QuinaryAlternating

noncomputable section

variable {m : ℕ} [NeZero m] {hm : 0 < m} {M : MaximalSpectrum (B m)}

private theorem char_trivial (b : Bool) : reducedCharacter M hm ∅ b = 1 := by
  apply MonoidHom.ext
  intro x
  have H := reducedCharacter_apply M hm ∅ b x.toAdd
  change reducedCharacter M hm ∅ b x = _ at H
  rw [H, weights, subsetCharacter_empty, MonoidHom.one_apply, map_one, map_one]
  rfl

private theorem char_inverse (S : Finset (PrimeIndex m)) :
    inverseChar (reducedCharacter M hm S false) = reducedCharacter M hm S true := by
  ext x
  rfl

private theorem char_nontrivial (h5 : (5 : B m) ∈ M.asIdeal)
    (hm5 : ¬ 5 ∣ m) (S : Finset (PrimeIndex m)) (hS : S.Nonempty) :
    ∃ x : ZMod m, reducedCharacter M hm S false (Multiplicative.ofAdd x) ≠ 1 := by
  let : CharP (k M) 5 := residue_charP M 5 Nat.prime_five h5
  obtain ⟨p,hp⟩ := hS
  refine ⟨primaryGenerator m hm p, ?_⟩
  rw [reducedCharacter_apply]
  change ((residue (R M)).comp (algebraMap (B m) (R M)))
    (subsetCharacter m hm S (Multiplicative.ofAdd (primaryGenerator m hm p))) ≠ 1
  rw [subsetCharacter_generator, if_pos hp]
  intro H
  exact rhoB_ne_one m p (eq_one_of_residue_one_of_not_dvd
    ((residue (R M)).comp (algebraMap (B m) (R M))) (rhoB m p) H (rhoB_pow m p)
    (fun h => ne_five_of_mem_primeFactors hm5 p.property
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (prime_of_mem p.property)).mp h).symm))

private theorem order_eq_of_value_eq {F F' : ℕ → B m}
    (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal) (D : Normalized M F)
    (D' : Normalized M F') (hF : F 0 = F' 0) : D.α = D'.α := by
  have H := D.value 0
  have H' := D'.value 0
  change algebraMap (B m) (R M) (F 0) = _ at H
  change algebraMap (B m) (R M) (F' 0) = _ at H'
  rw [hF] at H
  have hnot (x : (R M)ˣ) : ¬ tLocal m M ∣ (x : R M) := by
    rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_t m hm5 M h5, mem_maximalIdeal, mem_nonunits_iff]
    exact not_not_intro x.isUnit
  exact RamifiedComparison.pow_eq_of_mul_eq (tLocal_ne_zero m M) (hnot _) (hnot _) (H.symm.trans H')

private theorem quotient_toFraction (h : ProductElem QuinticRing m)
    (hh : h * CyclicRing.groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m))
    (f : ZMod 5 × ZMod m → ZMod 5) (hf : ∀ a, h.coeff a = quinticZeta5 ^ (f a).val)
    (S : Finset (PrimeIndex m)) (D : Normalized M (rowSum hm S false f)) (j : Fin 5) :
    toFraction (frac m) M (D.quotient j : R M) = ratio m hm h j S := by
  have H := D.quotient_value j
  rw [rowSum_eq_g hm S h f hf j.val, rowSum_eq_g hm S h f hf 0] at H
  have H' := congrArg (toFraction (frac m) M) H
  simp only [map_mul, AlgHom.commutes] at H'
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective (B m) (frac m))).mpr
    (QuinaryEvaluations.g_ne_zero m hm h hh 0 S)
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact H'.symm

set_option maxHeartbeats 1500000 in
/-- The nonexistence conclusion in the actual group ring of the sequence. -/
theorem no_quinary_product (m : ℕ) [NeZero m] (hm1 : 1 < m) (hm5 : ¬ 5 ∣ m)
    (h : ProductElem QuinticRing m) (hroots : ∀ a, h.coeff a ^ 5 = 1)
    (hh : h * CyclicRing.groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m)) : False := by
  classical
  have hm : 0 < m := by omega
  obtain ⟨M0,hM0,_,h5⟩ :=
    exists_maximal_ideal_over_nat_prime_of_charZero (B m) Nat.prime_five
  let M : MaximalSpectrum (B m) := ⟨M0,hM0⟩
  let : CharP (k M) 5 := residue_charP M 5 Nat.prime_five h5
  obtain ⟨f,hf⟩ := QuinaryRowDigits.exists_digits h hroots
  have hperf := QuinaryRowDigits.perfect_differences h hh f hf
  let χ (S : Finset (PrimeIndex m)) (b : Bool) := reducedCharacter M hm S b
  let D (S : Finset (PrimeIndex m)) (b : Bool) : Normalized M (rowSum hm S b f) :=
    Normalized.ofExists (rowSum_normalized hm hm5 S h hh f hf b M h5)
  let L (S : Finset (PrimeIndex m)) (b : Bool) := (D S b).firstOrder hm5 h5
  let moment (S : Finset (PrimeIndex m)) (b : Bool) := digitMoment (characterRow (χ S b) f) 2
  have horders (S : Finset (PrimeIndex m)) : (D S false).α + (D S true).α = 4 :=
    paired_order (h5 := h5) (hm5 := hm5) h hh hf false (D S false) (D S true)
  have heven (S : Finset (PrimeIndex m)) : L S false = L S true := by
    funext j
    exact paired_firstOrder h hh hf false (D S false) (D S true) j
  have hval2 (S : Finset (PrimeIndex m)) (b : Bool) (hα : (D S b).α = 2) :=
    val_two_digits h5 hm5 (D S b) hα
  have hmoment (S : Finset (PrimeIndex m)) (hα : (D S false).α = 2) :
      moment S false * moment S true =
        (∑ x : ZMod 5 × ZMod m, (digitCast (K := k M) (f x))^2) *
          (∑ x, χ S false (Multiplicative.ofAdd x)) := by
    have hα' : (D S true).α = 2 := by have H := horders S; omega
    have Q := hval2 S false hα
    have Q' := hval2 S true hα'
    have hc : inverseChar (χ S false) = χ S true := char_inverse S
    change digitMoment (characterRow (χ S false) f) 2 *
      digitMoment (characterRow (χ S true) f) 2 = _
    rw [← hc]
    exact character_moment_two (χ S false) f hperf Q.1 Q.2.1 (by rw [hc]; exact Q'.1) (by rw [hc]; exact Q'.2.1)
  have hzero (S : Finset (PrimeIndex m)) (hS : S ≠ ∅) (hα : (D S false).α = 2) :
      moment S false * moment S true = 0 := by
    have H := hmoment S hα
    have hsum : (∑ x, χ S false (Multiplicative.ofAdd x)) = 0 :=
      character_sum_eq_zero _ (char_nontrivial h5 hm5 S (Finset.nonempty_iff_ne_empty.mpr hS))
    rwa [hsum, mul_zero] at H
  have hlinear (S : Finset (PrimeIndex m)) (b : Bool) (hα : (D S b).α ≠ 2) :
      secondDifference (L S b) = 0 := by
    have H := horders S
    have hp : 0 < (D S false).α := positive_order (h5 := h5) false (D S false)
    have hq : 0 < (D S true).α := positive_order (h5 := h5) true (D S true)
    by_cases h : (D S b).α = 1
    · exact val_one_secondDifference h5 hm5 (D S b) h
    · cases b
      · rw [heven]
        exact val_one_secondDifference h5 hm5 (D S true) (by omega)
      · rw [← heven]
        exact val_one_secondDifference h5 hm5 (D S false) (by omega)
  have hsum (j : ZMod 5) :
      (∑ S ∈ (cube m).powerset, (subsetSign S : k M) * L S false j) = 0 :=
    actual_signed_sum (hm := hm) hh M hm1 hm5 h5 j
      (fun S => (D S false).quotient j) (fun S => (D S false).coeff hm5 h5 j)
      (fun S => quotient_toFraction h hh f hf S (D S false) j)
      (fun S => (D S false).coeff_spec hm5 h5 j)
  have hsame : (D ∅ false).α = (D ∅ true).α :=
    order_eq_of_value_eq hm5 h5 (D ∅ false) (D ∅ true)
      (by simp [rowSum, weights])
  have hα : (D ∅ false).α = 2 := by have H := horders ∅; omega
  have htwo : (2 : k M) ≠ 0 :=
    (CharP.cast_eq_zero_iff (k M) 5 2).not.mpr (by decide)
  have hmne : (m : k M) ≠ 0 := (CharP.cast_eq_zero_iff (k M) 5 m).not.mpr hm5
  have hχ (b : Bool) : χ ∅ b = 1 := char_trivial b
  have hme : moment ∅ true = moment ∅ false := by
    change digitMoment (characterRow (χ ∅ true) f) 2 = digitMoment (characterRow (χ ∅ false) f) 2
    rw [hχ true, hχ false]
  have hmul := hmoment ∅ hα
  rw [hme, hχ false] at hmul
  simp only [MonoidHom.one_apply, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hmul
  have hle : (∑ x : ZMod 5 × ZMod m, (digitCast (K := k M) (f x))^2) = 2*(D ∅ false).lead := by
    have Q := hval2 ∅ false hα
    have hm0 : digitMoment (characterRow (χ ∅ false) f) 0 = 0 := Q.1
    rw [hχ false] at hm0
    have H : (D ∅ false).lead = digitCoeff (χ ∅ false) f 0 2 := Q.2.2.1
    rw [H, hχ false]
    exact (digitCoeff_two_trivial f hm0).symm
  have hnon := trivial_moment_nonzero _ _ _ _ hmul hle htwo (D ∅ false).lead_ne_zero hmne
  exact no_paired_subset_table (cube m) (fun S b => (D S b).α) moment
    (fun S b => (D S b).lead) L hsame horders heven hlinear
    (fun S b hα => (hval2 S b hα).2.2.2) (fun S b => (D S b).lead_ne_zero)
    hzero hnon htwo hsum

/-- No perfect quinary sequence of length 5m with m > 1 and 5 ∤ m. -/
theorem no_perfect_quinary_sequence (m : ℕ) [NeZero m] (hm : 1 < m) (hm5 : ¬ 5 ∣ m)
    (f : ZMod (5*m) → ℂ) (hf : ∀ x, f x ^ 5 = 1)
    (hperf : ∀ s : ZMod (5*m), s ≠ 0 → ∑ x, f (x+s)*star (f x) = 0) : False := by
  obtain ⟨h,hroots,hnorm⟩ := QuinaryBridge.exists_product_element m hm5 f hf hperf
  exact no_quinary_product m hm hm5 h hroots hnorm

/-- Matrix formulation for a circulant first row and Hadamard orthogonality. -/
theorem no_circulant_butson_hadamard (m : ℕ) [NeZero m] (hm : 1 < m) (hm5 : ¬ 5 ∣ m)
    (f : ZMod (5*m) → ℂ) (hf : ∀ x, f x ^ 5 = 1)
    (H : Matrix (ZMod (5*m)) (ZMod (5*m)) ℂ) (hH : ∀ i j, H i j = f (j-i))
    (hHad : H * H.conjTranspose = ((5*m : ℕ) : ℂ) • (1 : Matrix _ _ ℂ)) : False := by
  apply no_perfect_quinary_sequence m hm hm5 f hf
  intro s hs
  have hentry := congrFun (congrFun hHad 0) s
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hs), smul_zero] at hentry
  simp only [Matrix.conjTranspose_apply, hH, sub_zero] at hentry
  calc
    (∑ x, f (x+s)*star (f x)) = ∑ x, f x*star (f (x-s)) := by
      rw [← Equiv.sum_comp (Equiv.addRight s) (fun x => f x * star (f (x-s)))]
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    _ = 0 := hentry

/-- For lengths 5m with 5 ∤ m, m = 1 is the exact existence case. -/
theorem exists_perfect_quinary_sequence_iff (m : ℕ) [NeZero m] (hm5 : ¬ 5 ∣ m) :
    (∃ f : ZMod (5*m) → ℂ, (∀ x, f x ^ 5 = 1) ∧
      ∀ s : ZMod (5*m), s ≠ 0 → ∑ x, f (x+s)*star (f x) = 0) ↔ m = 1 := by
  constructor
  · rintro ⟨f,hf,hperf⟩
    by_contra hm
    have h0 : m ≠ 0 := NeZero.ne m
    exact no_perfect_quinary_sequence m (by omega) hm5 f hf hperf
  · rintro rfl
    exact QuinaryWitness.perfect_quinary_sequence_length_five


end
end SapioMorpheus.Quinary
