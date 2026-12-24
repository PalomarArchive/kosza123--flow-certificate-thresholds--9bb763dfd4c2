module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file; follows the pattern of OpenAI file BinaryBlocks.lean, from which some passages are adapted.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.Basic
public import OAI.LinearAlgebra.CirculantHadamard.CyclicRing
public import OAI.LinearAlgebra.CirculantHadamard.CyclicPolynomial
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

universe uR uS

/-!
# The three-block decomposition of `ZMod (3 * m)`, `3 ∤ m`

Ternary analogue of `QuaternaryBlocks`: the Chinese remainder equivalence
`ZMod (3 * m) ≃ ZMod 3 × ZMod m` transports the cyclic group ring, and partial
evaluation at a cube root of one in the first factor is a ring homomorphism
intertwining coefficient conjugation with reversal. `m` may be even.
-/

noncomputable section

namespace CirculantHadamard.TernaryBlocks

open CyclicRing
open scoped BigOperators

abbrev ProductElem (R : Type uR) [Semiring R] (m : ℕ) :=
  AddMonoidAlgebra R (ZMod 3 × ZMod m)

theorem three_coprime {m : ℕ} (hm : ¬ 3 ∣ m) : Nat.Coprime 3 m :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm

def crtIndex (m : ℕ) (hm : ¬ 3 ∣ m) : ZMod (3 * m) ≃+ ZMod 3 × ZMod m :=
  (ZMod.chineseRemainder (three_coprime hm)).toAddEquiv

def crt (R : Type uR) [CommRing R] (m : ℕ) (hm : ¬ 3 ∣ m) :
    Elem R (3 * m) ≃ₐ[R] ProductElem R m :=
  AddMonoidAlgebra.domCongr R R (crtIndex m hm)

@[simp] theorem crt_apply {R : Type uR} [CommRing R] {m : ℕ} (hm : ¬ 3 ∣ m)
    (f : Elem R (3 * m)) (a : ZMod 3 × ZMod m) :
    (crt R m hm f).coeff a = f.coeff ((crtIndex m hm).symm a) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) (A := R) (crtIndex m hm) f a

theorem crt_ringStar {R : Type uR} [CommRing R] [StarRing R]
    {m : ℕ} [NeZero m] (hm : ¬ 3 ∣ m) (f : Elem R (3 * m)) :
    crt R m hm (ringStar f) = groupStar (crt R m hm f) := by
  ext a
  simp only [crt_apply, ringStar_apply, groupStar_apply, map_neg]

theorem crt_norm {R : Type uR} [CommRing R] [StarRing R]
    {m : ℕ} [NeZero m] (hm : ¬ 3 ∣ m) (f : Elem R (3 * m)) (N : ℕ)
    (hnorm : f * ringStar f = (N : Elem R (3 * m))) :
    crt R m hm f * groupStar (crt R m hm f) = (N : ProductElem R m) := by
  rw [← crt_ringStar hm, ← map_mul, hnorm, map_natCast]

section Evaluation

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (m : ℕ)

/-- A cube-root-of-one character on the first factor, keeping the second. -/
def partialCharacter (z : S) (hz : z ^ 3 = 1) :
    Multiplicative (ZMod 3 × ZMod m) →* Elem S m where
  toFun a := AddMonoidAlgebra.single a.toAdd.2
    (CyclicPolynomial.powerCharacter 3 z hz (Multiplicative.ofAdd a.toAdd.1))
  map_one' := by
    change AddMonoidAlgebra.single 0
      (CyclicPolynomial.powerCharacter 3 z hz 1) = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    change AddMonoidAlgebra.single (a.toAdd.2 + b.toAdd.2)
      (CyclicPolynomial.powerCharacter 3 z hz
        (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1)) =
      AddMonoidAlgebra.single a.toAdd.2
        (CyclicPolynomial.powerCharacter 3 z hz (Multiplicative.ofAdd a.toAdd.1)) *
      AddMonoidAlgebra.single b.toAdd.2
        (CyclicPolynomial.powerCharacter 3 z hz (Multiplicative.ofAdd b.toAdd.1))
    rw [map_mul, AddMonoidAlgebra.single_mul_single]

def partialEval (φ : R →+* S) (z : S) (hz : z ^ 3 = 1) :
    ProductElem R m →+* Elem S m :=
  AddMonoidAlgebra.liftNCRingHom
    (AddMonoidAlgebra.singleZeroRingHom.comp φ) (partialCharacter m z hz)
    (fun _ _ => Commute.all _ _)

@[simp] theorem partialEval_single (φ : R →+* S) (z : S) (hz : z ^ 3 = 1)
    (a : ZMod 3 × ZMod m) (r : R) :
    partialEval m φ z hz (AddMonoidAlgebra.single a r) =
      AddMonoidAlgebra.single a.2 (φ r * z ^ a.1.val) := by
  simp [partialEval, AddMonoidAlgebra.liftNCRingHom,
    AddMonoidAlgebra.liftNC_single, partialCharacter,
    AddMonoidAlgebra.single_mul_single]

variable [NeZero m]

theorem partialEval_apply (φ : R →+* S) (z : S) (hz : z ^ 3 = 1)
    (f : ProductElem R m) (b : ZMod m) :
    (partialEval m φ z hz f).coeff b =
      ∑ j : ZMod 3, φ (f.coeff (j, b)) * z ^ j.val := by
  classical
  have hexp : f = ∑ a : ZMod 3 × ZMod m, AddMonoidAlgebra.single a (f.coeff a) := by
    simpa only [AddMonoidAlgebra.sum_coeff_single] using
      (Finsupp.sum_fintype f.coeff AddMonoidAlgebra.single
        (fun a => AddMonoidAlgebra.single_zero a))
  calc
    (partialEval m φ z hz f).coeff b =
        (partialEval m φ z hz (∑ a : ZMod 3 × ZMod m,
          AddMonoidAlgebra.single a (f.coeff a))).coeff b :=
            congrArg (fun g => (partialEval m φ z hz g).coeff b) hexp
    _ = ∑ a : ZMod 3 × ZMod m,
        (AddMonoidAlgebra.single a.2 (φ (f.coeff a) * z ^ a.1.val)).coeff b := by
      rw [map_sum]
      simp only [partialEval_single, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The three blocks of a product element, with the coefficient map applied. -/
def mappedBlock (φ : R →+* S) (f : ProductElem R m) (j : ZMod 3) : Elem S m :=
  ofCoeffs fun b => φ (f.coeff (j, b))

@[simp] theorem mappedBlock_apply (φ : R →+* S) (f : ProductElem R m)
    (j : ZMod 3) (b : ZMod m) : (mappedBlock m φ f j).coeff b = φ (f.coeff (j, b)) := rfl

theorem partialEval_coeff_three (φ : R →+* S) (z : S) (hz : z ^ 3 = 1)
    (f : ProductElem R m) (b : ZMod m) :
    (partialEval m φ z hz f).coeff b =
      φ (f.coeff (0, b)) + z * φ (f.coeff (1, b)) + z ^ 2 * φ (f.coeff (2, b)) := by
  rw [partialEval_apply]
  change (∑ j : Fin 3, φ (f.coeff (j, b)) * z ^ j.val) = _
  rw [Fin.sum_univ_three]
  change φ (f.coeff (0, b)) * z ^ 0 + φ (f.coeff (1, b)) * z ^ 1 +
    φ (f.coeff (2, b)) * z ^ 2 = _
  ring

end Evaluation

section Star

variable {R : Type uR} {S : Type uS} [CommRing R] [StarRing R] [CommRing S] [StarRing S]
variable (m : ℕ) [NeZero m]

theorem partialEval_groupStar (φ : R →+* S) (z : S) (hz : z ^ 3 = 1)
    (hφ : ∀ r, φ (star r) = star (φ r))
    (hchar : ∀ a : ZMod 3, z ^ (-a).val = star (z ^ a.val))
    (f : ProductElem R m) :
    partialEval m φ z hz (groupStar f) = ringStar (partialEval m φ z hz f) := by
  have hs (a : ZMod 3 × ZMod m) (r : R) :
      partialEval m φ z hz (groupStar (AddMonoidAlgebra.single a r)) =
        ringStar (partialEval m φ z hz (AddMonoidAlgebra.single a r)) := by
    rw [groupStar_single, partialEval_single, partialEval_single, ringStar_single]
    change AddMonoidAlgebra.single (-a.2) (φ (star r) * z ^ (-a.1).val) =
      AddMonoidAlgebra.single (-a.2) (star (φ r * z ^ a.1.val))
    rw [hφ, hchar, star_mul, mul_comm]
  have he : (partialEval m φ z hz).comp groupStarRingHom =
      (ringStarRingHom m).comp (partialEval m φ z hz) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r
      exact hs 0 r
    · intro a
      exact hs a 1
  exact RingHom.congr_fun he f

/-- A cube root of one whose conjugate is its square satisfies the
character-conjugation condition on `ZMod 3`. -/
theorem cube_character_star (z : S) (hz : z ^ 3 = 1) (hstar : star z = z ^ 2) :
    ∀ a : ZMod 3, z ^ (-a).val = star (z ^ a.val) := by
  intro a
  fin_cases a
  · change z ^ 0 = star (z ^ 0)
    simp
  · change z ^ 2 = star (z ^ 1)
    rw [pow_one, hstar]
  · change z ^ 1 = star (z ^ 2)
    rw [star_pow, hstar, ← pow_mul]
    calc z ^ 1 = z ^ 1 * 1 := (mul_one _).symm
      _ = z ^ 1 * z ^ 3 := by rw [hz]
      _ = z ^ (2 * 2) := by rw [← pow_add]

end Star

end CirculantHadamard.TernaryBlocks

end

end OAI
