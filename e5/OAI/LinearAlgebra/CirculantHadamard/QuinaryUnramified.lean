module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryInvolution
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicLocalBase

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryUnramified

open scoped BigOperators
open CyclotomicRingsQ QuinaryInvolution AlternatingLocalization
open QuinaryRamification IsLocalRing PrimeCharacterEvaluationsQ

noncomputable section

def baseRoot (m : ℕ) : ℂ := ∏ q ∈ m.primeFactors, rho q

abbrev Base (m : ℕ) := CyclotomicLocalBase.Order (baseRoot m)

theorem baseRoot_primitive (m : ℕ) : IsPrimitiveRoot (baseRoot m) (radical m) :=
  prime_roots_prod_primitive _ (fun _ h => Nat.prime_of_mem_primeFactors h)

theorem base_le_B (m : ℕ) : Base m ≤ B m := by
  apply Algebra.adjoin_le
  intro z hz
  obtain rfl := Set.mem_singleton_iff.mp hz
  exact (B m).prod_mem (fun q hq => rho_mem_B m q hq)

def includeBase (m : ℕ) : Base m →+* B m :=
  (Subalgebra.inclusion (base_le_B m)).toRingHom

theorem rho_mem_base (m q : ℕ) (hq : q ∈ m.primeFactors) : rho q ∈ Base m := by
  let : NeZero (radical m) :=
    ⟨(Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)).ne'⟩
  have hdiv : q ∣ radical m := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
  have hroot := rho_isPrimitiveRoot q (Nat.prime_of_mem_primeFactors hq).ne_zero
  obtain ⟨j, _, hj⟩ := (baseRoot_primitive m).eq_pow_of_pow_eq_one
    ((hroot.pow_eq_one_iff_dvd _).mpr hdiv)
  rw [← hj]
  exact (Base m).pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _

theorem character_mem_base (m : ℕ) (hm : 0 < m)
    (S : Finset (PrimeComponentsM.PrimeIndex m)) (x : Multiplicative (ZMod m)) :
    ((subsetCharacter m hm S x : B m) : ℂ) ∈ Base m := by
  classical
  change ((rootsCharacter m hm (rhoB m) (rhoB_pow m) S
    (Multiplicative.ofAdd x.toAdd) : B m) : ℂ) ∈ Base m
  change (B m).val (rootsCharacter m hm (rhoB m) (rhoB_pow m) S
    (Multiplicative.ofAdd x.toAdd)) ∈ Base m
  rw [rootsCharacter, MonoidHom.finsetProd_apply, map_prod]
  apply (Base m).prod_mem
  intro q _
  rw [componentCharacter_apply, map_pow]
  exact (Base m).pow_mem (rho_mem_base m q.val q.property) _

theorem includeBase_isIntegral (m : ℕ) : (includeBase m).IsIntegral := by
  apply RingHom.IsIntegral.tower_top (algebraMap ℤ (Base m)) (includeBase m)
  rw [show (includeBase m).comp (algebraMap ℤ (Base m)) =
    algebraMap ℤ (B m) from Subsingleton.elim _ _]
  exact Algebra.IsIntegral.isIntegral

/-- A coefficient from the prime-to-five ring with zero residue is
divisible by five in the actual ramified localization. -/
theorem five_dvd_of_residue_zero (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) (b : Base m)
    (hb : residue (AtMaximal (B m) M) (algebraMap (B m) _ (includeBase m b)) = 0) :
    (5 : AtMaximal (B m) M) ∣ algebraMap (B m) _ (includeBase m b) := by
  let A := Base m
  let R := AtMaximal (B m) M
  let P := M.asIdeal.comap (includeBase m)
  have h5P : (5 : A) ∈ P := by
    change includeBase m 5 ∈ M.asIdeal
    rwa [map_ofNat]
  let : P.IsMaximal := maximal_comap_of_integral (includeBase m) (includeBase_isIntegral m) M.asIdeal
  have h5d : ¬ 5 ∣ radical m :=
    Nat.prime_five.coprime_iff_not_dvd.mp (radical_coprime_five m hm).symm
  have hg : maximalIdeal (Localization.AtPrime P) = Ideal.span {(5 : Localization.AtPrime P)} := by
    exact CyclotomicLocalBase.maximalIdeal_eq_span (baseRoot_primitive m)
      Nat.prime_five h5d P h5P
  have hbP : b ∈ P := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R M.asIdeal _).mp
    exact (residue_eq_zero_iff _).mp hb
  have hlocal : (5 : Localization.AtPrime P) ∣ algebraMap A (Localization.AtPrime P) b := by
    rw [← Ideal.mem_span_singleton, ← hg]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).mpr hbP
  obtain ⟨c, hc⟩ := hlocal
  let ψ := baseToLocal (includeBase m) M
  refine ⟨ψ c, ?_⟩
  have H := congrArg ψ hc
  change ψ (algebraMap (Base m) (AtComap (includeBase m) M) b) = ψ (5*c) at H
  rw [show ψ (algebraMap (Base m) (AtComap (includeBase m) M) b) =
    algebraMap (B m) R (includeBase m b) from baseToLocal_algebraMap _ _ _, map_mul, map_ofNat] at H
  exact H

theorem fourth_power_dvd_of_residue_zero (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) (b : B m)
    (hbase : (b : ℂ) ∈ Base m)
    (hb : residue (AtMaximal (B m) M) (algebraMap (B m) _ b) = 0) :
    tLocal m M ^ 4 ∣ algebraMap (B m) _ b := by
  let a : Base m := ⟨b,hbase⟩
  have ha : includeBase m a = b := Subtype.ext rfl
  exact (tLocal_associated_five m hm M).dvd.trans
    (by simpa only [ha] using five_dvd_of_residue_zero m hm M h5 a (by rwa [ha]))

end
end OAI.CirculantHadamard.QuinaryUnramified
