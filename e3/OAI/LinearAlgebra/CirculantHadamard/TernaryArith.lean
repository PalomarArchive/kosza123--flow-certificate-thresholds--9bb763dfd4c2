module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicRingsE
public import OAI.LinearAlgebra.CirculantHadamard.CyclicRing
public import Mathlib.Tactic.LinearCombination

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

universe uR

/-!
# Eisenstein arithmetic for the ternary endgame

`w = omega` in `ℤ[omega]`, `t = 1 - w`. Every cube root of unity is
`≡ 1 (mod t)`; a sum of three of them is divisible by `t`; a sum of two is
`≡ -1 (mod t)`. Coefficientwise divisibility in the cyclic group ring gives a
global quotient, and multiplication by a nonzero scalar is cancellable.
-/

noncomputable section

namespace CirculantHadamard.TernaryArith

open CyclotomicRingsE CyclicRing

/-- The Eisenstein generator. -/
abbrev w : EisensteinRing := eisensteinOmega

/-- The prime element `1 - omega` above 3. -/
def tE : EisensteinRing := 1 - w

theorem w_pow_three : w ^ 3 = 1 := eisensteinOmega_pow_three

theorem w_ne_one : w ≠ 1 := by
  intro h
  apply omega_isPrimitiveRoot.ne_one (by norm_num : 1 < 3)
  have := congrArg Subtype.val h
  simpa using this

theorem w_sum : 1 + w + w ^ 2 = 0 := by
  have h : (w - 1) * (1 + w + w ^ 2) = 0 := by
    linear_combination w_pow_three
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) w_ne_one
  · exact h

theorem tE_ne_zero : tE ≠ 0 := sub_ne_zero.mpr (Ne.symm w_ne_one)

theorem star_w : star w = w ^ 2 := by
  apply Subtype.ext
  simpa using star_omega

theorem star_tE : star tE = 1 - w ^ 2 := by
  simp [tE, star_sub, star_w]

theorem tE_mul_star : tE * star tE = 3 := by
  rw [star_tE, tE]
  linear_combination w_pow_three - w_sum

theorem tE_sq : tE ^ 2 = -3 * w := by
  rw [tE]
  linear_combination w_sum

theorem three_ne_zero_E : (3 : EisensteinRing) ≠ 0 := by
  rw [← tE_mul_star]
  exact mul_ne_zero tE_ne_zero (by
    intro h
    apply tE_ne_zero
    simpa using congrArg star h)

theorem cube_root_cases (a : EisensteinRing) (ha : a ^ 3 = 1) :
    a = 1 ∨ a = w ∨ a = w ^ 2 := by
  have h : (a - 1) * (a - w) * (a - w ^ 2) = 0 := by
    linear_combination ha + (-a ^ 2 + a) * w_sum + (a - 1) * w_pow_three
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

theorem cube_root_congr (a : EisensteinRing) (ha : a ^ 3 = 1) :
    ∃ q : EisensteinRing, a = 1 + tE * q := by
  rcases cube_root_cases a ha with rfl | rfl | rfl
  · exact ⟨0, by ring⟩
  · exact ⟨-1, by rw [tE]; ring⟩
  · exact ⟨-1 - w, by rw [tE]; ring⟩

theorem cube_root_mul {a b : EisensteinRing} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) :
    (a * b) ^ 3 = 1 := by
  rw [mul_pow, ha, hb, one_mul]

theorem w_pow_cube (j : ℕ) : (w ^ j) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, w_pow_three, one_pow]

theorem sum_three_cube_roots {a b c : EisensteinRing}
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hc : c ^ 3 = 1) :
    ∃ q : EisensteinRing, a + b + c = tE * q := by
  obtain ⟨qa, rfl⟩ := cube_root_congr a ha
  obtain ⟨qb, rfl⟩ := cube_root_congr b hb
  obtain ⟨qc, rfl⟩ := cube_root_congr c hc
  refine ⟨1 - w ^ 2 + qa + qb + qc, ?_⟩
  rw [tE]
  linear_combination w_sum - w_pow_three

theorem diff_cube_roots {a b : EisensteinRing} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) :
    ∃ q : EisensteinRing, b - a = tE * q := by
  obtain ⟨qa, rfl⟩ := cube_root_congr a ha
  obtain ⟨qb, rfl⟩ := cube_root_congr b hb
  exact ⟨qb - qa, by ring⟩

theorem sum_two_cube_roots {a b : EisensteinRing} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) :
    ∃ q : EisensteinRing, a + b = -1 + tE * q := by
  obtain ⟨qa, rfl⟩ := cube_root_congr a ha
  obtain ⟨qb, rfl⟩ := cube_root_congr b hb
  refine ⟨1 - w ^ 2 + qa + qb, ?_⟩
  rw [tE]
  linear_combination w_sum - w_pow_three

section GroupRing

variable {R : Type uR} [CommRing R] {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem coeff_scalar_mul (r : R) (x : Elem R n) (g : ZMod n) :
    (scalar n r * x).coeff g = r * x.coeff g := by
  simp [scalar]

omit [NeZero n] in
theorem scalar_mul_scalar (a b : R) : scalar n a * scalar n b = scalar n (a * b) := by
  simp [scalar, AddMonoidAlgebra.single_mul_single]

theorem exists_scalar_mul_of_coeff (t : R) (x : Elem R n)
    (h : ∀ g, ∃ q : R, x.coeff g = t * q) : ∃ y : Elem R n, x = scalar n t * y := by
  choose q hq using h
  refine ⟨ofCoeffs q, ?_⟩
  ext g
  rw [coeff_scalar_mul, ofCoeffs_apply, hq g]

omit [NeZero n] in
theorem scalar_mul_cancel [IsDomain R] {t : R} (ht : t ≠ 0) {x y : Elem R n}
    (h : scalar n t * x = scalar n t * y) : x = y := by
  ext g
  apply mul_left_cancel₀ ht
  rw [← coeff_scalar_mul, ← coeff_scalar_mul, h]

end GroupRing

end CirculantHadamard.TernaryArith

end

end OAI
