module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryBalance
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryWitness

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryRowDigits

open scoped BigOperators
open CyclotomicRingsQ QuinaryBlocks CyclicRing QuinaryWitness
open SapioMorpheus.Quinary

noncomputable section

variable {m : ℕ} [NeZero m]

theorem exists_digits (h : ProductElem QuinticRing m) (hh : ∀ a, h.coeff a ^ 5 = 1) :
    ∃ f : ZMod 5 × ZMod m → ZMod 5, ∀ a,
      h.coeff a = quinticZeta5 ^ (f a).val := by
  have H (a : ZMod 5 × ZMod m) : ∃ f : ZMod 5, h.coeff a = quinticZeta5 ^ f.val := by
    have Hc : ((h.coeff a : QuinticRing) : ℂ) ^ 5 = 1 := by exact_mod_cast hh a
    obtain ⟨i, hi, he⟩ := zeta5_isPrimitiveRoot.eq_pow_of_pow_eq_one Hc
    refine ⟨(i : ZMod 5), Subtype.ext ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    exact he.symm
  exact Classical.skolem.mp H

theorem perfect_differences (h : ProductElem QuinticRing m)
    (hh : h * groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m))
    (f : ZMod 5 × ZMod m → ZMod 5)
    (hd : ∀ a, h.coeff a = quinticZeta5 ^ (f a).val) :
    ∀ s ≠ 0, (∑ x, zeta5 ^ (f x - f (x-s)).val) = 0 := by
  intro s hs
  have H := congrArg (fun h : ProductElem QuinticRing m => h.coeff s) hh
  change (h * groupStar h).coeff s = ((5*m : ℕ) : ProductElem QuinticRing m).coeff s at H
  rw [group_mul_apply] at H
  simp only [groupStar_apply, neg_sub, hd] at H
  have H0 : (((5*m : ℕ) : ProductElem QuinticRing m).coeff s) = 0 := by
    change (AddMonoidAlgebra.single 0 ((5*m : ℕ) : QuinticRing)).coeff s = 0
    simp [hs]
  rw [H0] at H
  have Hc := congrArg QuinticRing.val H
  simp only [map_sum, map_mul, Subalgebra.val_apply, coe_star_QuinticRing, Subalgebra.coe_pow,
    coe_quinticZeta5, map_zero] at Hc
  refine Eq.trans ?_ Hc
  change (∑ x, phase (f x - f (x-s))) = ∑ x, phase (f x) * star (phase (f (x-s)))
  simp only [sub_eq_add_neg, phase_add, star_phase]

end
end OAI.CirculantHadamard.QuinaryRowDigits
