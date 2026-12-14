module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryAlternating
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryDigits

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryFirstDigit

open scoped BigOperators
open SapioMorpheus.Quinary AlternatingLocalization
open IsLocalRing QuinaryRamification QuinaryAlternating QuinaryEvaluations
open CyclotomicRingsQ QuinaryBlocks PrimeComponentsM

noncomputable section

section Linearization

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {J : Type*} [DecidableEq J]

/-- Passing to the first digit turns an alternating product into a signed sum. -/
theorem signed_sum_of_alternatingProduct_eq_one (res : R →+* k) (t : R)
    (ht : t ≠ 0) (htres : res t = 0) (cube : Finset J)
    (u : Finset J → Rˣ) (c : Finset J → R)
    (hc : ∀ S, (u S : R) = 1+t*c S) (hu : alternatingProduct cube u = 1) :
    (∑ S ∈ cube.powerset, (subsetSign S : k) * res (c S)) = 0 := by
  let d : Finset J → R := fun S =>
    if Even S.card then c S else -(↑((u S)⁻¹) : R)*c S
  have H (S : Finset J) :
      ((u S ^ subsetSign S : Rˣ) : R) = 1 + t*d S ∧
        res (d S) = (subsetSign S : k) * res (c S) := by
    have huRes : res (u S : R) = 1 := by rw [hc, map_add, map_one, map_mul, htres, zero_mul, add_zero]
    have hiRes : res (↑((u S)⁻¹) : R) = 1 := by
      have h := congrArg res (Units.mul_inv (u S))
      simp only [map_mul, map_one, huRes, one_mul] at h
      exact h
    by_cases h : Even S.card
    · simp [d, h, subsetSign, h.neg_one_pow, hc]
    · have h' := Nat.not_even_iff_odd.mp h
      have he : (↑((u S)⁻¹) : R) = 1 + t * (-(↑((u S)⁻¹) : R) * c S) := by
        have hprod : (↑((u S)⁻¹) : R) * (1+t*c S) = 1 := by
          rw [← hc]
          exact Units.inv_mul (u S)
        calc
          _ = (↑((u S)⁻¹) : R) * (1+t*c S) + t * (-(↑((u S)⁻¹) : R) * c S) := by ring
          _ = _ := by rw [hprod]
      simp only [d, h, ite_false, subsetSign, h'.neg_one_pow, zpow_neg, zpow_one,
        map_mul, map_neg, hiRes, neg_mul, one_mul, Int.cast_neg, Int.cast_one]
      exact ⟨by simpa only [neg_mul] using he, trivial⟩
  have hprod : (∏ S ∈ cube.powerset, (1+t*d S)) = 1 := by
    have h := congrArg (Units.coeHom R) hu
    change (Units.coeHom R) (∏ S ∈ cube.powerset, u S ^ subsetSign S) =
      (Units.coeHom R) 1 at h
    simp only [map_prod, Units.coeHom_apply, Units.val_one] at h
    simpa only [fun S => (H S).1] using h
  have hzero := residue_sum_of_product_eq_one res cube.powerset t d ht htres hprod
  simpa only [fun S => (H S).2] using hzero

end Linearization

variable {m : ℕ} [NeZero m] {hm : 0 < m} {h : ProductElem QuinticRing m}
variable (hh : h * CyclicRing.groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m))
variable (M : MaximalSpectrum (B m))

abbrev R (M : MaximalSpectrum (B m)) := AtMaximal (B m) M
abbrev k (M : MaximalSpectrum (B m)) := ResidueField (R M)

include hh in
theorem actual_signed_sum (hm1 : 1 < m) (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal)
    (j : Fin 5) (v : Finset (PrimeIndex m) → (R M)ˣ) (c : Finset (PrimeIndex m) → R M)
    (hv : ∀ S, toFraction (frac m) M (v S : R M) = ratio m hm h j S)
    (hc : ∀ S, (v S : R M) = 1+tLocal m M*c S) :
    (∑ S ∈ (cube m).powerset, (subsetSign S : k M) * residue (R M) (c S)) = 0 := by
  have htres : residue (R M) (tLocal m M) = 0 := by
    apply (residue_eq_zero_iff _).mpr
    rw [maximalIdeal_eq_t m hm5 M h5]
    exact Ideal.subset_span (by simp)
  have he : alternatingProduct (cube m) v = 1 := by
    apply Units.ext
    apply toFraction_injective (frac m) M
    let ψ := (toFraction (frac m) M).toRingHom.toMonoidHom.comp (Units.coeHom (R M))
    change ψ (alternatingProduct (cube m) v) = ψ 1
    rw [map_alternatingProduct, map_one]
    rw [← U_eq_one (hm := hm) hh hm1 hm5 j]
    exact alternatingProduct_congr _ _ _ (fun S _ => hv S)
  exact signed_sum_of_alternatingProduct_eq_one (residue (R M)) _ (tLocal_ne_zero m M)
    htres _ v c hc he

end
end OAI.CirculantHadamard.QuinaryFirstDigit
