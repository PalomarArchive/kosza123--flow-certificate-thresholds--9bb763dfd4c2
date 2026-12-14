module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryBridge
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingLocalizationQ
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryRamification

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryEvaluations

open scoped BigOperators
open CyclotomicRingsQ QuinaryBlocks CyclicRing
open PrimeComponentsM PrimeCharacterEvaluationsQ

noncomputable section

def zetaPower (j : ℕ) : QuinticRing := quinticZeta5 ^ j

theorem zetaPower_pow (j : ℕ) : zetaPower j ^ 5 = 1 := by
  unfold zetaPower
  rw [← pow_mul, mul_comm, pow_mul, quinticZeta5_pow_five, one_pow]

theorem character_star (z : QuinticRing) (hz : z ^ 5 = 1) (a : ZMod 5) :
    z ^ (-a).val = star (z ^ a.val) := by
  let ψ := CyclicPolynomial.powerCharacter 5 z hz
  have hψ : z ^ a.val * z ^ (-a).val = 1 := by
    have H := (map_mul ψ (Multiplicative.ofAdd a) (Multiplicative.ofAdd (-a))).symm
    change z ^ a.val * z ^ (-a).val = z ^ (a + -a).val at H
    simpa using H
  have h5 : (z ^ a.val) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have h5c : ((z : ℂ) ^ a.val) ^ 5 = 1 := by exact_mod_cast h5
  have hn := Complex.norm_eq_one_of_pow_eq_one h5c (by decide)
  have hc : z ^ a.val * star (z ^ a.val) = 1 := by
    apply Subtype.ext
    change (z : ℂ) ^ a.val * star ((z : ℂ) ^ a.val) = 1
    rw [Complex.star_def, Complex.mul_conj', hn]
    norm_num
  have hz0 : z ^ a.val ≠ 0 := by
    intro h
    simpa [h] using h5
  exact mul_left_cancel₀ hz0 (hψ.trans hc.symm)

/-- Evaluation of the first factor at ζ₅^j, leaving the cyclic factor of length m. -/
def evalPhase (m : ℕ) (h : ProductElem QuinticRing m) (j : ℕ) : Elem QuinticRing m :=
  partialEval m (RingHom.id _) (zetaPower j) (zetaPower_pow j) h

theorem evalPhase_norm (m : ℕ) [NeZero m] (h : ProductElem QuinticRing m)
    (hh : h * groupStar h = ((5 * m : ℕ) : ProductElem QuinticRing m)) (j : ℕ) :
    evalPhase m h j * ringStar (evalPhase m h j) = scalar m ((5 * m : ℕ) : QuinticRing) := by
  unfold evalPhase
  rw [← partialEval_groupStar m (RingHom.id _) _ _ (fun _ => rfl)
    (character_star (zetaPower j) (zetaPower_pow j)) h, ← map_mul, hh, map_natCast, ← scalar_natCast]

/-- The character values on the chosen subset cube, in the concrete coefficient ring. -/
def g (m : ℕ) (hm : 0 < m) (h : ProductElem QuinticRing m)
    (j : ℕ) (S : Finset (PrimeIndex m)) : B m :=
  subsetEvaluation m hm S (evalPhase m h j)

theorem g_norm (m : ℕ) [NeZero m] (hm : 0 < m) (h : ProductElem QuinticRing m)
    (hh : h * groupStar h = ((5 * m : ℕ) : ProductElem QuinticRing m))
    (j : ℕ) (S : Finset (PrimeIndex m)) : g m hm h j S * star (g m hm h j S) = (↑(5 * m : ℕ) : B m) :=
  subsetEvaluation_norm m hm S _ (evalPhase_norm m h hh j)

theorem g_ne_zero (m : ℕ) [NeZero m] (hm : 0 < m) (h : ProductElem QuinticRing m)
    (hh : h * groupStar h = ((5 * m : ℕ) : ProductElem QuinticRing m))
    (j : ℕ) (S : Finset (PrimeIndex m)) : g m hm h j S ≠ 0 :=
  subsetEvaluation_ne_zero m hm S _ (Nat.mul_ne_zero (by decide) hm.ne') (evalPhase_norm m h hh j)

open QuinaryRamification

/-- Literal expansion used by ramified comparison at five. -/
theorem g_sum (m : ℕ) [NeZero m] (hm : 0 < m) (h : ProductElem QuinticRing m)
    (j : ℕ) (S : Finset (PrimeIndex m)) :
    g m hm h j S = ∑ a : ZMod 5 × ZMod m,
      (quinticToB m (h.coeff a) * subsetCharacter m hm S (Multiplicative.ofAdd a.2)) *
        (zetaInB m ^ a.1.val) ^ j := by
  classical
  have hexp : h = ∑ a : ZMod 5 × ZMod m,
      AddMonoidAlgebra.single a (h.coeff a) := by
    simpa only [AddMonoidAlgebra.sum_coeff_single] using
      (Finsupp.sum_fintype h.coeff AddMonoidAlgebra.single
        (fun a => AddMonoidAlgebra.single_zero a))
  -- Expand only the occurrence under the evaluation on the left.
  conv_lhs => rw [g, evalPhase, hexp]
  rw [map_sum]
  change ((subsetEvaluation m hm S) _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [partialEval_single]
  unfold subsetEvaluation
  rw [evaluate_single]
  simp only [map_mul, map_pow, RingHom.id_apply, zetaPower, zetaInB, ← pow_mul]
  rw [Nat.mul_comm j a.1.val, mul_right_comm]
  rfl

end
end OAI.CirculantHadamard.QuinaryEvaluations
