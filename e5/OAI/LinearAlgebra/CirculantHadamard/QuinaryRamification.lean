module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryCyclotomic
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingLocalizationQ
public import OAI.LinearAlgebra.CirculantHadamard.RamifiedComparison.Localized

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryRamification

open CyclotomicRingsQ QuinaryCyclotomic AlternatingLocalization
open NumberField IsLocalRing

noncomputable section

def zetaInB (m : ℕ) : B m := quinticToB m quinticZeta5

def tGlobal (m : ℕ) : B m := zetaInB m - 1

theorem zetaInB_coe (m : ℕ) : (zetaInB m : ℂ) = zeta5 := rfl

theorem zetaInB_primitive (m : ℕ) : IsPrimitiveRoot (zetaInB m) 5 :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp zeta5_isPrimitiveRoot

theorem tGlobal_ne_zero (m : ℕ) : tGlobal m ≠ 0 :=
  sub_ne_zero.mpr ((zetaInB_primitive m).ne_one (by decide))

private theorem liesOverFive {A : Type*} [CommRing A] (P : Ideal A) [P.IsMaximal]
    (h5 : (5 : A) ∈ P) : P.LiesOver (Ideal.span {(5 : ℤ)}) := by
  constructor
  apply (PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Nat.prime_five).irreducible).eq_of_le
  · exact Ideal.comap_ne_top (algebraMap ℤ A) (Ideal.IsMaximal.ne_top inferInstance)
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change algebraMap ℤ A (5 : ℤ) ∈ P
    rwa [map_ofNat]

theorem tGlobal_associated_five (m : ℕ) (hm : ¬ 5 ∣ m) :
    Associated (tGlobal m ^ 4) (5 : B m) := by
  let e := integersEquiv m hm
  let ζ : Field m := algebraMap (𝓞 (Field m)) (Field m) (e (zetaInB m))
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp : IsPrimitiveRoot ζ 5 :=
    ((zetaInB_primitive m).map_of_injective e.injective).map_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 (Field m)) (Field m))
  have hζ : hp.toInteger = e (zetaInB m) := by
    apply Subtype.ext
    rfl
  have ha := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 5 hp
  rw [hζ] at ha
  have h := ha.map e.symm.toMonoidHom
  simpa [tGlobal, map_ofNat] using h

/-- The uniformizer in the actual localization of the coefficient ring. -/
def tLocal (m : ℕ) (P : MaximalSpectrum (B m)) : AtMaximal (B m) P :=
  algebraMap _ _ (tGlobal m)

theorem tLocal_ne_zero (m : ℕ) (P : MaximalSpectrum (B m)) : tLocal m P ≠ 0 :=
  (map_ne_zero_iff _ (IsLocalization.injective _ P.asIdeal.primeCompl_le_nonZeroDivisors)).2
    (tGlobal_ne_zero m)

theorem tLocal_associated_five (m : ℕ) (hm : ¬ 5 ∣ m) (P : MaximalSpectrum (B m)) :
    Associated (tLocal m P ^ 4) (5 : AtMaximal (B m) P) := by
  simpa [tLocal, map_ofNat] using
    (tGlobal_associated_five m hm).map (algebraMap (B m) (AtMaximal (B m) P)).toMonoidHom

theorem maximalIdeal_eq_t (m : ℕ) (hm : ¬ 5 ∣ m) (M : MaximalSpectrum (B m))
    (h5 : (5 : B m) ∈ M.asIdeal) :
    maximalIdeal (AtMaximal (B m) M) = Ideal.span {tLocal m M} := by
  let e := (integersEquiv m hm).toRingEquiv
  let P : Ideal (𝓞 (Field m)) := M.asIdeal.comap e.symm.toRingHom
  letI : P.IsMaximal :=
    (Ideal.isMaximal_comap_iff_of_bijective e.symm.toRingHom e.symm.bijective).mpr inferInstance
  letI : P.IsPrime := inferInstance
  have h5P : (5 : 𝓞 (Field m)) ∈ P := by
    change e.symm 5 ∈ M.asIdeal
    rwa [map_ofNat]
  letI : P.LiesOver (Ideal.span {(5 : ℤ)}) := liesOverFive P h5P
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  letI : IsCyclotomicExtension {QuinaryCyclotomic.conductor m} ℚ (Field m) := cyclotomic m hm
  letI : NumberField (Field m) := IsCyclotomicExtension.numberField {QuinaryCyclotomic.conductor m} ℚ _
  have cop : ¬ 5 ∣ ∏ q ∈ m.primeFactors, q :=
    (Nat.prime_five.coprime_iff_not_dvd).mp (Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes Nat.prime_five (Nat.prime_of_mem_primeFactors hq)).mpr
        (ne_five_of_mem_primeFactors hm hq).symm))
  have he : P.ramificationIdx ℤ = 5 - 1 := by
    simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq (QuinaryCyclotomic.conductor m) (Field m) P
      (k := 0) (by simp [QuinaryCyclotomic.conductor, orderOfSet]) cop
  have hAssoc : Associated (e (tGlobal m) ^ (5 - 1)) (5 : 𝓞 (Field m)) := by
    simpa [map_ofNat] using (tGlobal_associated_five m hm).map e.toMonoidHom
  have hspan := RamifiedComparison.maximalIdeal_eq_span_of_ramificationIdx
    5 P he (e (tGlobal m)) hAssoc
  have hmap : M.asIdeal.primeCompl.map e.toMonoidHom = P.primeCompl := by
    ext x
    rw [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [P] using ha
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  let loc := IsLocalization.ringEquivOfRingEquiv (AtMaximal (B m) M)
    (Localization.AtPrime P) e hmap
  have hloc : loc (tLocal m M) = algebraMap (𝓞 (Field m)) (Localization.AtPrime P)
      (e (tGlobal m)) := IsLocalization.ringEquivOfRingEquiv_eq hmap _
  ext x
  rw [Ideal.mem_span_singleton, ← map_dvd_iff loc, hloc, ← Ideal.mem_span_singleton, ← hspan]
  rw [mem_maximalIdeal, mem_maximalIdeal]
  change ¬ IsUnit x ↔ ¬ IsUnit (loc x)
  exact not_congr ⟨fun h => h.map loc.toMonoidHom,
    fun h => by simpa using h.map loc.symm.toMonoidHom⟩

end
end OAI.CirculantHadamard.QuinaryRamification
