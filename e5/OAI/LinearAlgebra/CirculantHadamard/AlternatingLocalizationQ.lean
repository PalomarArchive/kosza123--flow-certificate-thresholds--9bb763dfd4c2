module

/-
Adapted from E3 v1.5 (AlternatingLocalizationE.lean), DOI 10.5281/zenodo.25027793.
Upstream OpenAI math, commit 231fff3d. Apache-2.0. See NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingProducts
public import OAI.LinearAlgebra.CirculantHadamard.LocalizationIntersection
public import OAI.LinearAlgebra.CirculantHadamard.LocalizationMaps
public import OAI.LinearAlgebra.CirculantHadamard.ResidueOneAssociation
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicAwayLocalQ
public import OAI.LinearAlgebra.CirculantHadamard.PrimeCharacterEvaluationsQ
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingLocalization
public import OAI.LinearAlgebra.CirculantHadamard.LocalComparison
public import OAI.LinearAlgebra.CirculantHadamard.CoefficientEvaluation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI

universe uR uK uAZero uS uL uI uk

/-!
# Local representatives of the fixed alternating product

All local rings are actual localizations at maximal ideals. Their maps
into the common fraction field are canonical. The adjoined-root comparison
map is constructed from the actual base-ring inclusion and cyclotomic relation.
Membership in every maximal localization implies membership in the base ring.
-/

noncomputable section

namespace CirculantHadamard.AlternatingLocalizationQ

open scoped BigOperators

section ActualAlternatingProduct

open CyclotomicRingsQ PrimeComponentsM PrimeCharacterEvaluationsQ CyclicRing AlternatingLocalization

/-- Name the canonical algebra structures directly to avoid searching through
iterated-localization algebra instances for the concrete coefficient ring. -/
instance BQ_local_algebra (u : ℕ) (m : MaximalSpectrum (B u)) :
    Algebra (B u) (AtMaximal (B u) m) :=
  OreLocalization.instAlgebra (R := B u) (R₀ := B u) (S := m.asIdeal.primeCompl)

instance BE_fraction_algebra (u : ℕ) : Algebra (B u) (FractionRing (B u)) :=
  OreLocalization.instAlgebra (R := B u) (R₀ := B u) (S := nonZeroDivisors (B u))


/-- The selected element of B satisfies the actual cyclotomic relation. -/
theorem rhoB_cyclotomic_root (u : ℕ) (p : PrimeIndex u) :
    (Polynomial.cyclotomic p.val (B u)).eval (rhoB u p) = 0 := by
  have hp := prime_of_mem p.property
  apply Subtype.val_injective
  change (B u).val ((Polynomial.cyclotomic p.val (B u)).eval (rhoB u p)) =
    (B u).val (0 : B u)
  rw [map_zero]
  change (B u).val.toRingHom
    ((Polynomial.cyclotomic p.val (B u)).eval (rhoB u p)) = 0
  rw [← Polynomial.cyclotomic.eval_apply]
  exact (rho_isPrimitiveRoot p.val hp.ne_zero).isRoot_cyclotomic hp.pos

theorem subset_evaluations_local_associated (u : ℕ) [NeZero (u)]
    (hu : 0 < u) (hu5 : ¬ 5 ∣ u)
    (x : Elem QuinticRing (u))
    (hx : x * ringStar x = scalar u ((5 * u : ℕ) : QuinticRing))
    (p : PrimeIndex u) (m : MaximalSpectrum (B u))
    (hpm : (p.val : B u) ∈ m.asIdeal)
    (S : Finset (PrimeIndex u)) (hpS : p ∉ S) :
    LocalComparison.ResidueOneAssociated (IsLocalRing.residue (AtMaximal (B u) m))
      (algebraMap (B u) (AtMaximal (B u) m) (subsetEvaluation u hu (insert p S) x))
      (algebraMap (B u) (AtMaximal (B u) m) (subsetEvaluation u hu S x)) := by
  let f := (awayInclusion u p.val).toRingHom
  let A := AtComap f m
  let : NeZero p.val := ⟨(prime_of_mem p.property).ne_zero⟩
  let : CharZero A := CyclotomicAwayLocalQ.awayLocal_charZero u p.val m.asIdeal
  let : IsDiscreteValuationRing A :=
    CyclotomicAwayLocalQ.awayLocal_isDiscreteValuationRing u p.val hu5 p.property m.asIdeal hpm
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {(p.val : A)} :=
    CyclotomicAwayLocalQ.awayLocal_maximalIdeal_eq_span u p.val hu5 p.property m.asIdeal hpm
  let e := exponent u p.val - 1
  have he : exponent u p.val = e + 1 := by
    dsimp [e]
    have hpos := exponent_pos hu p.property
    omega
  have hn : order u p.val = p.val ^ (e + 1) := by rw [order, he]
  have hp := prime_of_mem p.property
  have hp5 : p.val ≠ 5 := ne_five_of_mem_primeFactors hu5 p.property
  have hpm' := CyclotomicAwayLocalQ.prime_mem_awayPrime u p.val m.asIdeal hpm
  have hc₁ := coprime_natCast_isUnit (m.asIdeal.comap f) p.val (cofactor u p.val)
    (cofactor_coprime hu p.property) hpm'
  have hc₂ := coprime_natCast_isUnit (m.asIdeal.comap f) p.val 5
    ((Nat.coprime_primes hp Nat.prime_five).mpr hp5) hpm'
  have hc : IsUnit ((5 * cofactor u p.val : ℕ) : A) := by
    rw [Nat.cast_mul]
    exact hc₂.mul hc₁
  let F := partialEvaluation u hu p S x
  let K := partialEvaluation u hu p S (ringStar x)
  have hnum : 5 * u = p.val ^ (e + 1) * (5 * cofactor u p.val) := by
    calc
      5 * u = 5 * (order u p.val * cofactor u p.val) :=
        congrArg (fun n : ℕ => 5 * n) (order_mul_cofactor u p.val).symm
      _ = p.val ^ (e + 1) * (5 * cofactor u p.val) := by rw [← hn]; ring
  have hFK : F * K = scalar (order u p.val)
      ((p.val : awayRing u p.val) ^ (e + 1) * ((5 * cofactor u p.val : ℕ) : awayRing u p.val)) := by
    dsimp [F, K]
    rw [partialEvaluation_product u hu p S x (ringStar x) hx]
    apply congrArg (scalar (order u p.val))
    exact_mod_cast hnum
  have h := actual_local_character_association f m p.val (prime_of_mem p.property)
    hpm hmax (rhoB u p) (rhoB_pow u p) (rhoB_cyclotomic_root u p)
    (order u p.val) e (5 * cofactor u p.val) hn
    (root_order_pow u hu p (rhoB u p) (rhoB_pow u p)) hc F K hFK
  change LocalComparison.ResidueOneAssociated _
    (algebraMap (B u) (AtMaximal (B u) m) (partialAtRoot u hu p F))
    (algebraMap (B u) (AtMaximal (B u) m) (partialAtOne u p F)) at h
  simpa only [F, partialEvaluation_at_root_apply,
    partialEvaluation_at_one_apply u hu p S hpS x] using h

/-- The denominator is nonzero because it is an actual evaluated norm factor. -/
theorem exists_local_edge_unit (u : ℕ) [NeZero (u)]
    (hu : 0 < u) (hu5 : ¬ 5 ∣ u)
    (x : Elem QuinticRing (u))
    (hx : x * ringStar x = scalar u ((5 * u : ℕ) : QuinticRing))
    (p : PrimeIndex u) (m : MaximalSpectrum (B u))
    (hpm : (p.val : B u) ∈ m.asIdeal)
    (S : Finset (PrimeIndex u)) (hpS : p ∉ S) :
    ∃ v : (AtMaximal (B u) m)ˣ,
      toFraction (FractionRing (B u)) m (v : AtMaximal (B u) m) =
        algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu (insert p S) x) /
          algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu S x) ∧
      IsLocalRing.residue (AtMaximal (B u) m) (v : AtMaximal (B u) m) = 1 := by
  apply local_edge_of_associated m _ _
  · intro hz
    apply subsetEvaluation_ne_zero u hu S x (Nat.mul_ne_zero (by decide) hu.ne') hx
    apply IsFractionRing.injective (B u) (FractionRing (B u))
    simpa only [map_zero] using hz
  · exact subset_evaluations_local_associated u hu hu5 x hx p m hpm S hpS

/-- At every maximal ideal over p, the one fixed global alternating product
is the image of a unit with residue one. No edge comparison is an input. -/
theorem exists_local_unit_alternatingProduct (u : ℕ) [NeZero (u)]
    (hu : 0 < u) (hu5 : ¬ 5 ∣ u)
    (x : Elem QuinticRing (u))
    (hx : x * ringStar x = scalar u ((5 * u : ℕ) : QuinticRing))
    (p : PrimeIndex u) (m : MaximalSpectrum (B u))
    (hpm : (p.val : B u) ∈ m.asIdeal) :
    ∃ v : (AtMaximal (B u) m)ˣ,
      toFraction (FractionRing (B u)) m (v : AtMaximal (B u) m) =
        alternatingProduct (Finset.univ : Finset (PrimeIndex u))
          (fun S => algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu S x)) ∧
      IsLocalRing.residue (AtMaximal (B u) m) (v : AtMaximal (B u) m) = 1 := by
  classical
  apply exists_unit_of_edges (toFraction (FractionRing (B u)) m).toRingHom
    (IsLocalRing.residue (AtMaximal (B u) m)) Finset.univ p (Finset.mem_univ p)
  intro S hS
  have hpS : p ∉ S := fun hp =>
    (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hp)).1 rfl
  exact exists_local_edge_unit u hu hu5 x hx p m hpm S hpS


end ActualAlternatingProduct

end CirculantHadamard.AlternatingLocalizationQ

end

end OAI
