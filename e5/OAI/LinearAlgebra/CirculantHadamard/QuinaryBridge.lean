module

/-
Adapted from E3 v1.5 (TernaryBridge.lean), DOI 10.5281/zenodo.25027793.
Upstream OpenAI math, commit 231fff3d. Apache-2.0. See NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryBlocks
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicRingsQ

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryBridge

noncomputable section

open scoped BigOperators
open CyclicRing CyclotomicRingsQ QuinaryBlocks

theorem exists_quintic_lift (ζ : ℂ) (hζ : ζ ^ 5 = 1) :
    ∃ a : QuinticRing, (a : ℂ) = ζ ∧ a ^ 5 = 1 := by
  obtain ⟨i, -, hi⟩ := zeta5_isPrimitiveRoot.eq_pow_of_pow_eq_one hζ
  refine ⟨quinticZeta5 ^ i, ?_, ?_⟩
  · simpa using hi
  · rw [← pow_mul, mul_comm, pow_mul, quinticZeta5_pow_five, one_pow]

/-- The group-ring data obtained from a quinary sequence by the CRT map. -/
theorem exists_product_element (m : ℕ) [NeZero m] (hm5 : ¬ 5 ∣ m)
    (f : ZMod (5 * m) → ℂ) (hf : ∀ x, f x ^ 5 = 1)
    (hperf : ∀ s : ZMod (5 * m), s ≠ 0 → ∑ x, f (x + s) * star (f x) = 0) :
    ∃ h : ProductElem QuinticRing m, (∀ a, h.coeff a ^ 5 = 1) ∧
      h * groupStar h = ((5 * m : ℕ) : ProductElem QuinticRing m) := by
  choose a ha ha5 using fun x => exists_quintic_lift (f x) (hf x)
  let h : Elem QuinticRing (5 * m) := ofCoeffs a
  have hunit (x : ZMod (5 * m)) : f x * star (f x) = 1 := by
    have hn : ‖f x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hf x) (by norm_num)
    rw [Complex.star_def, Complex.mul_conj', hn]
    norm_num
  have hnorm : h * ringStar h = ((5 * m : ℕ) : Elem QuinticRing (5 * m)) := by
    ext s
    rw [mul_ringStar_apply, ← scalar_natCast, scalar_apply]
    have hsum : ((∑ j, h.coeff j * star (h.coeff (j - s)) : QuinticRing) : ℂ) =
        ∑ j, f j * star (f (j - s)) := by
      push_cast
      simp only [h, ofCoeffs_apply, coe_star_QuinticRing, ha]
    rw [hsum]
    by_cases hs : s = 0
    · subst hs
      simp only [sub_zero, hunit, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, ↓reduceIte]
      push_cast
      rw [show ((5 : QuinticRing) : ℂ) = 5 from rfl]
    · simp only [hs, ↓reduceIte]
      have hre : ∑ j, f j * star (f (j - s)) = ∑ x, f (x + s) * star (f x) := by
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [hre, hperf s hs]
      rfl
  refine ⟨crt QuinticRing m hm5 h, ?_, ?_⟩
  · intro b
    rw [crt_apply]
    exact ha5 _
  · exact crt_norm hm5 h (5 * m) hnorm

end

end OAI.CirculantHadamard.QuinaryBridge
