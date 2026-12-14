module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryUnramified
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryFirstDigit

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryPairedValues

open scoped BigOperators
open CyclotomicRingsQ QuinaryBlocks IsLocalRing PrimeComponentsM
open QuinaryEvaluations QuinaryInvolution QuinaryRamification QuinaryFirstDigit
open AlternatingLocalization PrimeCharacterEvaluationsQ

noncomputable section

variable {m : ℕ} [NeZero m]

def weights (hm : 0 < m) (S : Finset (PrimeIndex m)) (b : Bool) (x : ZMod m) : B m :=
  subsetCharacter m hm S (Multiplicative.ofAdd (if b then -x else x))

theorem star_weights (hm : 0 < m) (S : Finset (PrimeIndex m)) (b : Bool) (x : ZMod m) :
    star (weights hm S b x) = weights hm S (!b) x := by
  cases b
  · exact (subsetCharacter_neg m hm S x).symm
  · change star (subsetCharacter m hm S (Multiplicative.ofAdd (-x))) = _
    rw [subsetCharacter_neg, star_star]
    rfl

theorem action_weights (hm : 0 < m) (hm5 : ¬ 5 ∣ m) (S : Finset (PrimeIndex m))
    (b : Bool) (x : ZMod m) :
    action m hm5 (weights hm S b x) = weights hm S b x :=
  action_character m hm5 hm S _

theorem weights_mem_base (hm : 0 < m) (S : Finset (PrimeIndex m)) (b : Bool) (x : ZMod m) :
    ((weights hm S b x : B m) : ℂ) ∈ QuinaryUnramified.Base m :=
  QuinaryUnramified.character_mem_base m hm S _

def rowSum (hm : 0 < m) (S : Finset (PrimeIndex m)) (b : Bool)
    (f : ZMod 5 × ZMod m → ZMod 5) (j : ℕ) : B m :=
  ∑ a : ZMod 5 × ZMod m, weights hm S b a.2 * zetaInB m ^ ((f a).val + a.1.val*j)

theorem rowSum_eq_g (hm : 0 < m) (S : Finset (PrimeIndex m))
    (h : ProductElem QuinticRing m) (f : ZMod 5 × ZMod m → ZMod 5)
    (hf : ∀ a, h.coeff a = quinticZeta5 ^ (f a).val) (j : ℕ) :
    rowSum hm S false f j = g m hm h j S := by
  rw [rowSum, g_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [weights, Bool.false_eq_true, ite_false, hf, map_pow, ← pow_mul, pow_add]
  change _ = (zetaInB m ^ (f a).val * _) * _
  ring

theorem action_rowSum (hm : 0 < m) (hm5 : ¬ 5 ∣ m) (S : Finset (PrimeIndex m)) (b : Bool)
    (f : ZMod 5 × ZMod m → ZMod 5) (j : ℕ) :
    action m hm5 (rowSum hm S b f j) = star (rowSum hm S (!b) f j) := by
  rw [rowSum, map_sum, rowSum, star_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, action_weights hm hm5, action_zeta, star_mul, star_pow,
    star_weights, Bool.not_not, mul_comm]

theorem rowSum_norm (hm : 0 < m) (hm5 : ¬ 5 ∣ m) (S : Finset (PrimeIndex m))
    (h : ProductElem QuinticRing m)
    (hh : h * CyclicRing.groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m))
    (f : ZMod 5 × ZMod m → ZMod 5)
    (hf : ∀ a, h.coeff a = quinticZeta5 ^ (f a).val) (b : Bool) (j : ℕ) :
    rowSum hm S b f j * star (rowSum hm S b f j) = ((5*m : ℕ) : B m) := by
  have H := g_norm m hm h hh j S
  rw [← rowSum_eq_g hm S h f hf j] at H
  cases b
  · exact H
  · apply (action m hm5).injective
    rw [map_mul, map_natCast, action_rowSum]
    change star (rowSum hm S false f j) * action m hm5 (star (rowSum hm S true f j)) = _
    have HS (x : B m) : action m hm5 (star x) = star (action m hm5 x) := by
      apply Subtype.ext
      exact map_star_B m ((B m).val.toRingHom.comp (action m hm5).toRingHom) x
    rw [HS, action_rowSum, star_star]
    exact (mul_comm _ _).trans H

theorem rowSum_normalized (hm : 0 < m) (hm5 : ¬ 5 ∣ m) (S : Finset (PrimeIndex m))
    (h : ProductElem QuinticRing m)
    (hh : h * CyclicRing.groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m))
    (f : ZMod 5 × ZMod m → ZMod 5)
    (hf : ∀ a, h.coeff a = quinticZeta5 ^ (f a).val) (b : Bool)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) :
    ∃ (α : ℕ) (u : Fin 5 → (R M)ˣ), ∀ j,
      algebraMap (B m) (R M) (rowSum hm S b f j.val) = tLocal m M ^ α * (u j : R M) ∧
        residue (R M) (u j : R M) = residue (R M) (u 0 : R M) := by
  refine QuinaryLocalFive.normalizedSum m hm5 M h5
    (fun a : ZMod 5 × ZMod m => weights hm S b a.2 * zetaInB m ^ (f a).val)
    (fun a => zetaInB m ^ a.1.val) (fun a => ?_) (rowSum hm S b f)
    (fun j => ?_) (rowSum_norm hm hm5 S h hh f hf b)
  · rw [← pow_mul, mul_comm, pow_mul, (zetaInB_primitive m).pow_eq_one, one_pow]
  · unfold rowSum
    apply Finset.sum_congr rfl
    intro a _
    rw [pow_add, pow_mul, mul_assoc]

end
end OAI.CirculantHadamard.QuinaryPairedValues
