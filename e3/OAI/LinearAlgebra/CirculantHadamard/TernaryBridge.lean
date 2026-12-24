module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.TernaryEndgame
public import OAI.LinearAlgebra.CirculantHadamard.TernaryBlocks

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

/-!
# Theorem E3: no perfect ternary sequence of length `3m`, `3 ∤ m`, `m > 1`

A function `f : ZMod (3m) → ℂ` with cube-root-of-unity values and vanishing
periodic autocorrelation at every nonzero shift gives `h ∈ ℤ[omega][ZMod (3m)]`
with `h h* = 3m`; the Chinese remainder split `ZMod (3m) ≃ ZMod 3 × ZMod m` and
partial evaluation at the three cube roots of unity produce exactly the data
excluded by `TernaryEndgame.no_ternary_partial_sums`.
-/

noncomputable section

namespace CirculantHadamard.TernaryBridge

open scoped BigOperators
open CyclicRing CyclotomicRingsE TernaryArith TernaryEndgame TernaryBlocks

theorem star_cube_root (z : EisensteinRing) (hz : z ^ 3 = 1) : star z = z ^ 2 := by
  apply Subtype.ext
  have hz' : (z : ℂ) ^ 3 = 1 := by simpa using congrArg Subtype.val hz
  simpa using star_eq_pow_pred_of_pow_eq_one (by norm_num : (3 : ℕ) ≠ 0) hz'

/-- **E3, group-ring form on `ZMod 3 × ZMod m`.** -/
theorem no_product_element (m : ℕ) [NeZero m] (hm : 1 < m) (hm3 : ¬ 3 ∣ m)
    (f : ProductElem EisensteinRing m) (hf : ∀ a, f.coeff a ^ 3 = 1)
    (hnorm : f * groupStar f = ((3 * m : ℕ) : ProductElem EisensteinRing m)) : False := by
  let H : ZMod 3 → Elem EisensteinRing m := fun j => mappedBlock m (RingHom.id _) f j
  apply no_ternary_partial_sums hm hm3 (H₀ := H 0) (H₁ := H 1) (H₂ := H 2)
  · intro g
    exact hf (0, g)
  · intro g
    exact hf (1, g)
  · intro g
    exact hf (2, g)
  · intro z hz
    have hP : partialEval m (RingHom.id _) z hz f = partialSum (H 0) (H 1) (H 2) z := by
      ext b
      rw [partialEval_coeff_three, partialSum_coeff]
      rfl
    rw [← hP, ← partialEval_groupStar m (RingHom.id _) z hz (fun r => rfl)
      (cube_character_star z hz (star_cube_root z hz)) f, ← map_mul, hnorm, map_natCast,
      ← scalar_natCast]

theorem exists_eisenstein_lift (ζ : ℂ) (hζ : ζ ^ 3 = 1) :
    ∃ a : EisensteinRing, (a : ℂ) = ζ ∧ a ^ 3 = 1 := by
  obtain ⟨i, -, hi⟩ := omega_isPrimitiveRoot.eq_pow_of_pow_eq_one hζ
  refine ⟨eisensteinOmega ^ i, ?_, ?_⟩
  · simpa using hi
  · rw [← pow_mul, mul_comm, pow_mul, eisensteinOmega_pow_three, one_pow]

/-- **Theorem E3.** Let `m > 1` with `3 ∤ m` (`m` may be even). There is no
`f : ZMod (3m) → ℂ` with values cube roots of unity whose periodic
autocorrelation vanishes at every nonzero shift. Equivalently, there is no
circulant Butson Hadamard matrix `BH(3m, 3)`. -/
theorem no_perfect_ternary_sequence (m : ℕ) [NeZero m] (hm : 1 < m) (hm3 : ¬ 3 ∣ m)
    (f : ZMod (3 * m) → ℂ) (hf : ∀ x, f x ^ 3 = 1)
    (hperf : ∀ s : ZMod (3 * m), s ≠ 0 → ∑ x, f (x + s) * star (f x) = 0) : False := by
  choose a ha ha3 using fun x => exists_eisenstein_lift (f x) (hf x)
  let h : Elem EisensteinRing (3 * m) := ofCoeffs a
  have hunit (x : ZMod (3 * m)) : f x * star (f x) = 1 := by
    have hn : ‖f x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hf x) (by norm_num)
    rw [Complex.star_def, Complex.mul_conj', hn]
    norm_num
  have hnorm : h * ringStar h = ((3 * m : ℕ) : Elem EisensteinRing (3 * m)) := by
    ext s
    rw [mul_ringStar_apply, ← scalar_natCast, scalar_apply]
    have hsum : ((∑ j, h.coeff j * star (h.coeff (j - s)) : EisensteinRing) : ℂ) =
        ∑ j, f j * star (f (j - s)) := by
      push_cast
      simp only [h, ofCoeffs_apply, coe_star_EisensteinRing, ha]
    rw [hsum]
    by_cases hs : s = 0
    · subst hs
      simp only [sub_zero, hunit, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, ↓reduceIte]
      push_cast
      rw [show ((3 : EisensteinRing) : ℂ) = 3 from rfl]
    · simp only [hs, ↓reduceIte]
      have hre : ∑ j, f j * star (f (j - s)) = ∑ x, f (x + s) * star (f x) := by
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [hre, hperf s hs]
      rfl
  apply no_product_element m hm hm3 (crt EisensteinRing m hm3 h)
  · intro b
    rw [crt_apply]
    exact ha3 _
  · exact crt_norm hm3 h (3 * m) hnorm

/-- **Theorem E3, matrix form.** No circulant Butson Hadamard matrix
`BH(3m, 3)` exists for `m > 1`, `3 ∤ m`: a circulant matrix `H i j = f (j - i)`
with cube-root-of-unity entries cannot satisfy `H Hᴴ = 3m I`. -/
theorem no_circulant_butson_hadamard (m : ℕ) [NeZero m] (hm : 1 < m) (hm3 : ¬ 3 ∣ m)
    (f : ZMod (3 * m) → ℂ) (hf : ∀ x, f x ^ 3 = 1)
    (H : Matrix (ZMod (3 * m)) (ZMod (3 * m)) ℂ) (hH : ∀ i j, H i j = f (j - i))
    (hHad : H * H.conjTranspose = ((3 * m : ℕ) : ℂ) • (1 : Matrix _ _ ℂ)) : False := by
  apply no_perfect_ternary_sequence m hm hm3 f hf
  intro s hs
  have hentry := congrFun (congrFun hHad 0) s
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hs), smul_zero]
    at hentry
  simp only [Matrix.conjTranspose_apply, hH, sub_zero] at hentry
  calc ∑ x, f (x + s) * star (f x) = ∑ x, f x * star (f (x - s)) := by
        rw [← Equiv.sum_comp (Equiv.addRight s) (fun x => f x * star (f (x - s)))]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    _ = 0 := hentry

/-- Non-vacuity check: at `m = 1` the hypotheses are satisfiable (the sequence
`(1, 1, omega)` of length 3 is perfect), so the bound `1 < m` is needed. -/
theorem perfect_ternary_sequence_length_three :
    ∃ f : ZMod (3 * 1) → ℂ, (∀ x, f x ^ 3 = 1) ∧
      ∀ s : ZMod (3 * 1), s ≠ 0 → ∑ x, f (x + s) * star (f x) = 0 := by
  have hw3 : omega ^ 3 = 1 := omega_pow_three
  have hsw : star omega = omega ^ 2 := star_omega
  have hsum : 1 + omega + omega ^ 2 = 0 := by
    have h : (omega - 1) * (1 + omega + omega ^ 2) = 0 := by linear_combination hw3
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) (omega_isPrimitiveRoot.ne_one (by norm_num))
    · exact h
  refine ⟨![1, 1, omega], ?_, ?_⟩
  · intro x
    fin_cases x <;> simp [hw3]
  · intro s hs
    have huniv : (Finset.univ : Finset (ZMod (3 * 1))) = {0, 1, 2} := by decide
    rw [huniv]
    fin_cases s
    · exact absurd rfl hs
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change (1 : ℂ) * star 1 + (omega * star 1 + 1 * star omega) = 0
      rw [hsw, star_one]
      linear_combination hsum
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change omega * star 1 + (1 * star 1 + 1 * star omega) = 0
      rw [hsw, star_one]
      linear_combination hsum

end CirculantHadamard.TernaryBridge

end

end OAI
