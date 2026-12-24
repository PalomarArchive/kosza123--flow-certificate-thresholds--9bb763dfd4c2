module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  Derived from OpenAI file PrimeCharacterEvaluations.lean by systematic modification,
  via an intermediate copy with small hand-written proof adjustments.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.CyclicEvaluation
public import OAI.LinearAlgebra.CirculantHadamard.CyclicPolynomial
public import OAI.LinearAlgebra.CirculantHadamard.PrimeComponentsM
public import OAI.LinearAlgebra.CirculantHadamard.PrimeCharacterEvaluations
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicRingsE
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.Linarith

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

universe uR uS uT uA

/-!
# Actual prime-component character evaluations

The partial-evaluation homomorphism retains one cyclic coordinate and evaluates
the others. Its multiplication and subsequent evaluation laws follow from its
construction, rather than assumptions attached to the factors of a norm equation.
-/

noncomputable section

namespace CirculantHadamard.PrimeCharacterEvaluationsE

open scoped BigOperators
open CyclicRing

open PrimeComponentsM CyclotomicRingsE PrimeCharacterEvaluations

/-- The actual CRT coordinate, without a chosen-decomposition hypothesis. -/
def coordinate (u : ℕ) (hu : 0 < u) (p : PrimeIndex u) :
    ZMod (u) →+ Component u p where
  toFun a := crt u hu a p
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem coordinate_generator (u : ℕ) (hu : 0 < u) (p : PrimeIndex u) :
    coordinate u hu p (primaryGenerator u hu p) = 1 :=
  crt_primaryGenerator_same u hu p

@[simp] theorem coordinate_generator_ne (u : ℕ) (hu : 0 < u)
    (p q : PrimeIndex u) (h : q ≠ p) :
    coordinate u hu q (primaryGenerator u hu p) = 0 :=
  crt_primaryGenerator_ne u hu p q h

section RootCharacters
variable {A : Type uA} [CommMonoid A]

theorem root_order_pow (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (r : A) (hr : r ^ p.val = 1) : r ^ order u p.val = 1 := by
  obtain ⟨t, ht⟩ := prime_dvd_order hu p.property
  rw [ht, pow_mul, hr, one_pow]

def componentCharacter (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (r : A) (hr : r ^ p.val = 1) : Multiplicative (ZMod (u)) →* A :=
  (CyclicPolynomial.powerCharacter (order u p.val) r (root_order_pow u hu p r hr)).comp
    (coordinate u hu p).toMultiplicative

@[simp] theorem componentCharacter_apply (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (r : A) (hr : r ^ p.val = 1) (a : ZMod (u)) :
    componentCharacter u hu p r hr (Multiplicative.ofAdd a) =
      r ^ (coordinate u hu p a).val := rfl

@[simp] theorem componentCharacter_generator (u : ℕ) (hu : 0 < u)
    (p : PrimeIndex u) (r : A) (hr : r ^ p.val = 1) :
    componentCharacter u hu p r hr (Multiplicative.ofAdd (primaryGenerator u hu p)) = r := by
  change CyclicPolynomial.powerCharacter (order u p.val) r (root_order_pow u hu p r hr) (Multiplicative.ofAdd
    (coordinate u hu p (primaryGenerator u hu p))) = r
  rw [coordinate_generator, CyclicPolynomial.powerCharacter_generator]

@[simp] theorem componentCharacter_generator_ne (u : ℕ) (hu : 0 < u)
    (p q : PrimeIndex u) (h : q ≠ p) (r : A) (hr : r ^ q.val = 1) :
    componentCharacter u hu q r hr (Multiplicative.ofAdd (primaryGenerator u hu p)) = 1 := by
  rw [componentCharacter_apply, coordinate_generator_ne u hu p q h]
  simp

/-- A finite product of the actual primary-coordinate characters. -/
def rootsCharacter (u : ℕ) (hu : 0 < u) (r : PrimeIndex u → A)
    (hr : ∀ p, r p ^ p.val = 1) (S : Finset (PrimeIndex u)) :
    Multiplicative (ZMod (u)) →* A :=
  ∏ p ∈ S, componentCharacter u hu p (r p) (hr p)

@[simp] theorem rootsCharacter_apply (u : ℕ) (hu : 0 < u) (r : PrimeIndex u → A)
    (hr : ∀ p, r p ^ p.val = 1) (S : Finset (PrimeIndex u)) (a : ZMod (u)) :
    rootsCharacter u hu r hr S (Multiplicative.ofAdd a) =
      ∏ p ∈ S, r p ^ (coordinate u hu p a).val := by
  simp [rootsCharacter]

@[simp] theorem rootsCharacter_empty (u : ℕ) (hu : 0 < u) (r : PrimeIndex u → A)
    (hr : ∀ p, r p ^ p.val = 1) : rootsCharacter u hu r hr ∅ = 1 := by
  simp [rootsCharacter]

theorem rootsCharacter_generator (u : ℕ) (hu : 0 < u) (r : PrimeIndex u → A)
    (hr : ∀ p, r p ^ p.val = 1) (S : Finset (PrimeIndex u)) (p : PrimeIndex u) :
    rootsCharacter u hu r hr S (Multiplicative.ofAdd (primaryGenerator u hu p)) =
      if p ∈ S then r p else 1 := by
  classical
  simp only [rootsCharacter, MonoidHom.finsetProd_apply]
  have heq : ∀ q ∈ S, componentCharacter u hu q (r q) (hr q)
      (Multiplicative.ofAdd (primaryGenerator u hu p)) = if q = p then r p else 1 := by
    intro q _
    by_cases h : q = p
    · subst q
      simp only [componentCharacter_generator, ite_true]
    · simp [h, componentCharacter_generator_ne u hu p q h]
  rw [Finset.prod_congr rfl heq]
  simp

end RootCharacters

/-- The chosen primitive prime root in the literal global coefficient ring. -/
def rhoB (u : ℕ) (p : PrimeIndex u) : B u :=
  ⟨rho p.val, rho_mem_B u p.val p.property⟩

@[simp] theorem coe_rhoB (u : ℕ) (p : PrimeIndex u) :
    (rhoB u p : ℂ) = rho p.val := rfl

theorem rhoB_pow (u : ℕ) (p : PrimeIndex u) : rhoB u p ^ p.val = 1 :=
  Subtype.ext (rho_pow p.val (prime_of_mem p.property).ne_zero)

theorem rhoB_ne_one (u : ℕ) (p : PrimeIndex u) : rhoB u p ≠ 1 := by
  intro h
  exact (rho_isPrimitiveRoot p.val (prime_of_mem p.property).ne_zero).ne_one
    (prime_of_mem p.property).one_lt (congrArg Subtype.val h)

def subsetCharacter (u : ℕ) (hu : 0 < u) (S : Finset (PrimeIndex u)) :
    Multiplicative (ZMod (u)) →* B u :=
  rootsCharacter u hu (rhoB u) (rhoB_pow u) S

@[simp] theorem subsetCharacter_empty (u : ℕ) (hu : 0 < u) :
    subsetCharacter u hu ∅ = 1 := rootsCharacter_empty _ _ _ _

theorem subsetCharacter_generator (u : ℕ) (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (p : PrimeIndex u) :
    subsetCharacter u hu S (Multiplicative.ofAdd (primaryGenerator u hu p)) =
      if p ∈ S then rhoB u p else 1 := rootsCharacter_generator _ _ _ _ _ _

theorem subsetCharacter_nonempty (u : ℕ) (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (hS : S.Nonempty) :
    ∃ a : ZMod (u), subsetCharacter u hu S (Multiplicative.ofAdd a) ≠ 1 := by
  obtain ⟨p, hp⟩ := hS
  refine ⟨primaryGenerator u hu p, ?_⟩
  rw [subsetCharacter_generator, ite_eq_left hp]
  exact rhoB_ne_one u p

def subsetEvaluation (u : ℕ) (hu : 0 < u) (S : Finset (PrimeIndex u)) :
    Elem EisensteinRing (u) →+* B u :=
  evaluate (eisensteinToB u).toRingHom (subsetCharacter u hu S)

/-- The omitted root is replaced by one; all remaining roots lie in the actual away ring. -/
def rhoAway (u : ℕ) (p q : PrimeIndex u) : awayRing u p.val := by
  classical
  exact if h : q = p then 1 else
    ⟨rho q.val, rho_mem_awayRing u p.val q.val q.property
      (fun he => h (Subtype.ext he))⟩

theorem rhoAway_pow (u : ℕ) (p q : PrimeIndex u) : rhoAway u p q ^ q.val = 1 := by
  classical
  by_cases h : q = p
  · simp [rhoAway, h]
  · apply Subtype.ext
    simpa [rhoAway, h] using rho_pow q.val (prime_of_mem q.property).ne_zero

def awayCharacter (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) : Multiplicative (ZMod (u)) →* awayRing u p.val :=
  rootsCharacter u hu (rhoAway u p) (rhoAway_pow u p) (S.erase p)

/-- Leave precisely the full p-primary cyclic coordinate unevaluated. -/
def partialEvaluation (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) :
    Elem EisensteinRing (u) →+* Elem (awayRing u p.val) (order u p.val) :=
  weightedProjection (eisensteinToAway u p.val).toRingHom (coordinate u hu p)
    (awayCharacter u hu p S)

theorem partialEvaluation_product (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) (x y : Elem EisensteinRing (u))
    (hxy : x * y = scalar (u) ((u : ℕ) : EisensteinRing)) :
    partialEvaluation u hu p S x * partialEvaluation u hu p S y =
      scalar (order u p.val) ((u : ℕ) : awayRing u p.val) := by
  unfold partialEvaluation
  simpa only [map_natCast] using weightedProjection_product
    (eisensteinToAway u p.val).toRingHom (coordinate u hu p) (awayCharacter u hu p S)
    x y ((u : ℕ) : EisensteinRing) hxy

theorem awayCharacter_map (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) :
    (awayInclusion u p.val).toMonoidHom.comp (awayCharacter u hu p S) =
      subsetCharacter u hu (S.erase p) := by
  classical
  apply MonoidHom.ext
  intro a
  change awayInclusion u p.val
    (rootsCharacter u hu (rhoAway u p) (rhoAway_pow u p) (S.erase p)
      (Multiplicative.ofAdd a.toAdd)) =
    rootsCharacter u hu (rhoB u) (rhoB_pow u) (S.erase p)
      (Multiplicative.ofAdd a.toAdd)
  simp only [rootsCharacter_apply, map_prod, map_pow]
  apply Finset.prod_congr rfl
  intro q hq
  have hqp := (Finset.mem_erase.mp hq).1
  congr 1
  apply Subtype.ext
  simp [rhoAway, hqp, rhoB]

theorem subsetCharacter_insert (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) :
    subsetCharacter u hu (insert p S) =
      subsetCharacter u hu (S.erase p) * componentCharacter u hu p (rhoB u p) (rhoB_pow u p) := by
  classical
  have hi : insert p (S.erase p) = insert p S := by
    ext q
    by_cases h : q = p <;> simp [h]
  calc
    subsetCharacter u hu (insert p S) = subsetCharacter u hu (insert p (S.erase p)) :=
      congrArg (subsetCharacter u hu) hi.symm
    _ = _ := by
      simp only [subsetCharacter, rootsCharacter, Finset.prod_insert (Finset.notMem_erase p S),
        mul_comm]

/-- Evaluate the remaining p-primary variable at one. -/
def partialAtOne (u : ℕ) (p : PrimeIndex u) :
    Elem (awayRing u p.val) (order u p.val) →+* B u :=
  evaluate (awayInclusion u p.val).toRingHom 1

/-- Evaluate the remaining full p-primary variable at the selected pth root. -/
def partialAtRoot (u : ℕ) (hu : 0 < u) (p : PrimeIndex u) :
    Elem (awayRing u p.val) (order u p.val) →+* B u :=
  evaluate (awayInclusion u p.val).toRingHom
    (CyclicPolynomial.powerCharacter (order u p.val) (rhoB u p)
      (root_order_pow u hu p (rhoB u p) (rhoB_pow u p)))

private theorem eisenstein_away_comp (u p : ℕ) :
    (awayInclusion u p).toRingHom.comp (eisensteinToAway u p).toRingHom =
      (eisensteinToB u).toRingHom := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  exact (coe_awayInclusion u p (eisensteinToAway u p r)).trans
    ((coe_eisensteinToAway u p r).trans (coe_eisensteinToB u r).symm)

theorem partialEvaluation_at_one (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) :
    (partialAtOne u p).comp (partialEvaluation u hu p S) =
      subsetEvaluation u hu (S.erase p) := by
  unfold partialAtOne partialEvaluation
  rw [evaluate_weightedProjection]
  rw [eisenstein_away_comp]
  have ht : (1 : Multiplicative (Component u p) →* B u).comp
      (coordinate u hu p).toMultiplicative = 1 := by ext; rfl
  rw [ht, mul_one]
  exact congrArg (evaluate (eisensteinToB u).toRingHom) (awayCharacter_map u hu p S)

theorem partialEvaluation_at_root (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) :
    (partialAtRoot u hu p).comp (partialEvaluation u hu p S) =
      subsetEvaluation u hu (insert p S) := by
  unfold partialAtRoot partialEvaluation
  rw [evaluate_weightedProjection]
  rw [eisenstein_away_comp]
  change evaluate (eisensteinToB u).toRingHom
    (((awayInclusion u p.val).toMonoidHom.comp (awayCharacter u hu p S)) *
      componentCharacter u hu p (rhoB u p) (rhoB_pow u p)) = _
  rw [awayCharacter_map, ← subsetCharacter_insert]
  rfl

@[simp] theorem partialEvaluation_at_one_apply (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) (hp : p ∉ S) (x : Elem EisensteinRing (u)) :
    partialAtOne u p (partialEvaluation u hu p S x) = subsetEvaluation u hu S x := by
  have h := congrArg (fun f : Elem EisensteinRing (u) →+* B u => f x)
    (partialEvaluation_at_one u hu p S)
  simpa only [RingHom.comp_apply, Finset.erase_eq_of_notMem hp] using h

@[simp] theorem partialEvaluation_at_root_apply (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) (x : Elem EisensteinRing (u)) :
    partialAtRoot u hu p (partialEvaluation u hu p S x) =
      subsetEvaluation u hu (insert p S) x :=
  congrArg (fun f : Elem EisensteinRing (u) →+* B u => f x)
    (partialEvaluation_at_root u hu p S)

theorem rhoB_mul_star (u : ℕ) (p : PrimeIndex u) : rhoB u p * star (rhoB u p) = 1 :=
  Subtype.ext (rho_mul_star p.val)

theorem subsetCharacter_mul_star (u : ℕ) (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (a : ZMod (u)) :
    subsetCharacter u hu S (Multiplicative.ofAdd a) *
      star (subsetCharacter u hu S (Multiplicative.ofAdd a)) = 1 := by
  unfold subsetCharacter
  rw [rootsCharacter_apply, star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p _
  rw [star_pow, ← mul_pow, rhoB_mul_star, one_pow]

theorem subsetCharacter_neg (u : ℕ) (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (a : ZMod (u)) :
    subsetCharacter u hu S (Multiplicative.ofAdd (-a)) =
      star (subsetCharacter u hu S (Multiplicative.ofAdd a)) := by
  let χ := subsetCharacter u hu S
  have hi : χ (Multiplicative.ofAdd (-a)) * χ (Multiplicative.ofAdd a) = 1 := by
    rw [← map_mul]
    change χ (Multiplicative.ofAdd (-a + a)) = 1
    simp
  have hs := subsetCharacter_mul_star u hu S a
  change χ (Multiplicative.ofAdd a) * star (χ (Multiplicative.ofAdd a)) = 1 at hs
  calc
    χ (Multiplicative.ofAdd (-a)) = χ (Multiplicative.ofAdd (-a)) * 1 := (mul_one _).symm
    _ = χ (Multiplicative.ofAdd (-a)) *
        (χ (Multiplicative.ofAdd a) * star (χ (Multiplicative.ofAdd a))) := by rw [hs]
    _ = star (χ (Multiplicative.ofAdd a)) := by rw [← mul_assoc, hi, one_mul]

theorem subsetEvaluation_star (u : ℕ) [NeZero (u)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem EisensteinRing (u)) :
    subsetEvaluation u hu S (ringStar x) = star (subsetEvaluation u hu S x) := by
  exact evaluate_ringStar (eisensteinToB u).toRingHom (subsetCharacter u hu S)
    (eisensteinToB_star u) (subsetCharacter_neg u hu S) x

theorem subsetEvaluation_norm (u : ℕ) [NeZero (u)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem EisensteinRing (u))
    (hx : x * ringStar x = scalar (u) ((u : ℕ) : EisensteinRing)) :
    subsetEvaluation u hu S x * star (subsetEvaluation u hu S x) = ((u : ℕ) : B u) := by
  simpa only [subsetEvaluation, map_natCast] using evaluate_norm_eq
    (eisensteinToB u).toRingHom (subsetCharacter u hu S)
    (eisensteinToB_star u) (subsetCharacter_neg u hu S) x ((u : ℕ) : EisensteinRing) hx

theorem subsetEvaluation_ne_zero (u : ℕ) [NeZero (u)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem EisensteinRing (u))
    (hx : x * ringStar x = scalar (u) ((u : ℕ) : EisensteinRing)) :
    subsetEvaluation u hu S x ≠ 0 := by
  intro h
  have hn := subsetEvaluation_norm u hu S x hx
  rw [h, zero_mul] at hn
  exact (Nat.cast_ne_zero.mpr hu.ne') hn.symm

/-- Every complex embedding has the required norm. Compatibility with conjugation
is derived from the actual adjoined roots in `map_star_B`. -/
theorem subsetEvaluation_map_norm (u : ℕ) [NeZero (u)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem EisensteinRing (u))
    (hx : x * ringStar x = scalar (u) ((u : ℕ) : EisensteinRing))
    (σ : B u →+* ℂ) : ‖σ (subsetEvaluation u hu S x)‖ = Real.sqrt (u : ℝ) := by
  have hn := congrArg (fun z : B u => ‖σ z‖) (subsetEvaluation_norm u hu S x hx)
  simp only [map_mul, map_star_B, norm_mul, norm_star, map_natCast] at hn
  rw [RCLike.norm_natCast] at hn
  rw [← hn, Real.sqrt_mul_self (norm_nonneg _)]

end CirculantHadamard.PrimeCharacterEvaluationsE

end

end OAI
