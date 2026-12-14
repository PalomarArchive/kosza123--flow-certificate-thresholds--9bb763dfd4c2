module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryBalance

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators

variable {E k : Type*} [Fintype E] [AddCommGroup E] [Field k] [CharP k 5]

def characterRow (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5) (a : ZMod 5) : k :=
  ∑ x, χ (Multiplicative.ofAdd x) * digitCast (f (a,x))

def inverseChar (χ : Multiplicative E →* k) : Multiplicative E →* k :=
  χ.comp (AddEquiv.neg E).toMultiplicative.toMonoidHom

/-- Weighting Feng's constant correlation by a character on the second factor. -/
theorem characterRow_correlation (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5)
    (hperfect : ∀ s ≠ 0, (∑ x, OAI.CirculantHadamard.CyclotomicRingsQ.zeta5 ^
      ((f x - f (x - s)).val)) = 0) (s : ZMod 5) :
    (∑ a, characterRow χ f a * characterRow (inverseChar χ) f (a-s)) =
      (∑ x : ZMod 5 × E, (digitCast (K := k) (f x)) ^ 2) *
      (∑ z, χ (Multiplicative.ofAdd z)) := by
  classical
  let F : ZMod 5 × E → k := fun x => digitCast (f x)
  let total : k := ∑ x : ZMod 5 × E, (F x) ^ 2
  let C : E → k := fun x => χ (Multiplicative.ofAdd x)
  change (∑ a, (∑ x, C x * F (a,x)) * ∑ y, C (-y) * F (a-s,y)) = total * ∑ z, C z
  have H (a : ZMod 5) (x : E) :
      (∑ y, (C x * F (a,x)) * (C (-y) * F (a-s,y))) =
      ∑ z, C z * (F (a,x) * F (a-s,x-z)) := by
    let e : E ≃ E := ⟨fun z => x-z, fun z => x-z, fun z => sub_sub_cancel x z, fun z => sub_sub_cancel x z⟩
    rw [← Equiv.sum_comp e (fun y => (C x * F (a,x)) * (C (-y) * F (a-s,y)))]
    apply Finset.sum_congr rfl
    intro z _
    change (C x * F (a,x)) * (C (-(x-z)) * F (a-s,x-z)) = _
    have HC : C x * C (-(x-z)) = C z := by
      change χ (Multiplicative.ofAdd x) * χ (Multiplicative.ofAdd (-(x-z))) =
        χ (Multiplicative.ofAdd z)
      rw [← map_mul]
      congr 1
      change x + -(x-z) = z
      exact sub_sub_cancel x z |> fun h => by simpa [sub_eq_add_neg] using h
    rw [← HC]
    ring
  simp_rw [Finset.sum_mul, Finset.mul_sum, H]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hcorr (z : E) : (∑ a : ZMod 5, ∑ x : E, F (a,x) * F (a-s,x-z)) = total := by
    have H := feng_correlation (K := k) f hperfect (s,z)
    rw [Fintype.sum_prod_type] at H
    exact H
  simp_rw [hcorr, Finset.mul_sum, mul_comm]

theorem character_moment_two (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5)
    (hperfect : ∀ s ≠ 0, (∑ x, OAI.CirculantHadamard.CyclotomicRingsQ.zeta5 ^
      ((f x - f (x - s)).val)) = 0)
    (h0 : digitMoment (characterRow χ f) 0 = 0)
    (h1 : digitMoment (characterRow χ f) 1 = 0)
    (hi0 : digitMoment (characterRow (inverseChar χ) f) 0 = 0)
    (hi1 : digitMoment (characterRow (inverseChar χ) f) 1 = 0) :
    digitMoment (characterRow χ f) 2 * digitMoment (characterRow (inverseChar χ) f) 2 =
      (∑ x : ZMod 5 × E, (digitCast (K := k) (f x)) ^ 2) *
      (∑ z, χ (Multiplicative.ofAdd z)) :=
  moment_two_of_constant_correlation _ _ _ (characterRow_correlation χ f hperfect) h0 h1 hi0 hi1

/-- Orthogonality in the residue field for a nontrivial multiplicative character. -/
theorem character_sum_eq_zero (χ : Multiplicative E →* k)
    (hχ : ∃ a : E, χ (Multiplicative.ofAdd a) ≠ 1) :
    (∑ x, χ (Multiplicative.ofAdd x)) = 0 := by
  obtain ⟨a,ha⟩ := hχ
  let S := ∑ x : E, χ (Multiplicative.ofAdd x)
  have he : χ (Multiplicative.ofAdd a) * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft a) (fun x => χ (Multiplicative.ofAdd x))]
    exact Finset.sum_congr rfl fun x _ => (map_mul χ _ _).symm
  have H : (χ (Multiplicative.ofAdd a) - 1) * S = 0 := by rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr ha)

end SapioMorpheus.Quinary
