module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file; follows the pattern of OpenAI file BinaryResidue.lean, from which some passages are adapted.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.FirstOrderResidue
public import OAI.LinearAlgebra.CirculantHadamard.ResidueTorsion
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.BigOperators.Ring.Finset

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

universe uO uk uIota

/-!
# The characteristic-three residue contradiction

Abstract local form of the E3 endgame. Three unit families `c₀, c₁, c₂`
with `c_k = c₀ + t V_k` give principal-unit ratios. If both signed ratio
products have torsion prime to 3 and the residue field has characteristic 3,
both products are one, so both first-order residue sums vanish; their sum
contradicts a nonzero signed residue sum of `(V₁ + V₂) / c₀`.
-/

namespace CirculantHadamard.TernaryResidue

open scoped BigOperators

variable {O : Type uO} {k : Type uk} [CommRing O] [Field k]

/-- A signed product of units with residue one again has residue one. -/
theorem signed_product_residue_one {ι : Type uIota}
    (φ : O →+* k) (s : Finset ι) (u : ι → Oˣ) (ε : ι → ℤ)
    (hu : ∀ j ∈ s, φ (u j : O) = 1) :
    φ ((∏ j ∈ s, (u j) ^ (ε j) : Oˣ) : O) = 1 := by
  let f : Oˣ →* kˣ := Units.map φ.toMonoidHom
  have hf (j : ι) (hj : j ∈ s) : f (u j) = 1 := by
    apply Units.ext
    change φ (u j : O) = 1
    exact hu j hj
  have hp : f (∏ j ∈ s, (u j) ^ (ε j)) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro j hj
    rw [map_zpow, hf j hj, one_zpow]
  have hval := congrArg (fun z : kˣ => (z : k)) hp
  change φ ((∏ j ∈ s, (u j) ^ (ε j) : Oˣ) : O) = 1 at hval
  exact hval

variable [IsDomain O]

/-- A unit with residue one and torsion prime to the residue characteristic
three is one. -/
theorem units_eq_one_of_residue_one_of_not_three_dvd [CharP k 3]
    (φ : O →+* k) (X : Oˣ) (hX : φ (X : O) = 1)
    (hpow : ∃ n : ℕ, 0 < n ∧ ¬ 3 ∣ n ∧ X ^ n = 1) : X = 1 := by
  obtain ⟨n, _, hn3, hXn⟩ := hpow
  apply Units.ext
  have hz : (X : O) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hXn, Units.val_one]
  have hcop : n.Coprime 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3).symm
  simpa only [Units.val_one] using
    eq_one_of_residue_one_of_coprime φ (X : O) Nat.prime_three hX hz hcop

omit [IsDomain O] in
/-- The ratio `c / c₀` of `c = c₀ + t V` is the principal unit `1 + t (V / c₀)`. -/
theorem ratio_eq (t : O) (c₀ c : Oˣ) (V : O) (h : (c : O) = c₀ + t * V) :
    ((c * c₀⁻¹ : Oˣ) : O) = 1 + t * (V * (↑(c₀⁻¹) : O)) := by
  rw [Units.val_mul, h, add_mul, Units.mul_inv]
  ring

theorem ternary_residue_contradiction [CharP k 3] {ι : Type uIota}
    (φ : O →+* k) (t : O) (ht : t ≠ 0) (hφt : φ t = 0)
    (s : Finset ι) (ε : ι → ℤ) (c₀ c₁ c₂ : ι → Oˣ) (V₁ V₂ : ι → O)
    (h₁ : ∀ j ∈ s, (c₁ j : O) = c₀ j + t * V₁ j)
    (h₂ : ∀ j ∈ s, (c₂ j : O) = c₀ j + t * V₂ j)
    (htor₁ : ∃ n : ℕ, 0 < n ∧ ¬ 3 ∣ n ∧
      (∏ j ∈ s, (c₁ j * (c₀ j)⁻¹) ^ (ε j)) ^ n = 1)
    (htor₂ : ∃ n : ℕ, 0 < n ∧ ¬ 3 ∣ n ∧
      (∏ j ∈ s, (c₂ j * (c₀ j)⁻¹) ^ (ε j)) ^ n = 1)
    (hnonzero : (∑ j ∈ s, (ε j : k) * φ ((V₁ j + V₂ j) * (↑((c₀ j)⁻¹) : O))) ≠ 0) :
    False := by
  have hr₁ (j : ι) (hj : j ∈ s) := ratio_eq t (c₀ j) (c₁ j) (V₁ j) (h₁ j hj)
  have hr₂ (j : ι) (hj : j ∈ s) := ratio_eq t (c₀ j) (c₂ j) (V₂ j) (h₂ j hj)
  have hres₁ (j : ι) (hj : j ∈ s) : φ ((c₁ j * (c₀ j)⁻¹ : Oˣ) : O) = 1 := by
    rw [hr₁ j hj, map_add, map_one, map_mul, hφt, zero_mul, add_zero]
  have hres₂ (j : ι) (hj : j ∈ s) : φ ((c₂ j * (c₀ j)⁻¹ : Oˣ) : O) = 1 := by
    rw [hr₂ j hj, map_add, map_one, map_mul, hφt, zero_mul, add_zero]
  have hone₁ : (∏ j ∈ s, (c₁ j * (c₀ j)⁻¹) ^ (ε j)) = 1 :=
    units_eq_one_of_residue_one_of_not_three_dvd φ _
      (signed_product_residue_one φ s (fun j => c₁ j * (c₀ j)⁻¹) ε hres₁) htor₁
  have hone₂ : (∏ j ∈ s, (c₂ j * (c₀ j)⁻¹) ^ (ε j)) = 1 :=
    units_eq_one_of_residue_one_of_not_three_dvd φ _
      (signed_product_residue_one φ s (fun j => c₂ j * (c₀ j)⁻¹) ε hres₂) htor₂
  have hsum₁ := first_order_sum_eq_zero_of_prod_eq_one φ t ht hφt s
    (fun j => c₁ j * (c₀ j)⁻¹) (fun j => V₁ j * (↑((c₀ j)⁻¹) : O)) ε hr₁ hone₁
  have hsum₂ := first_order_sum_eq_zero_of_prod_eq_one φ t ht hφt s
    (fun j => c₂ j * (c₀ j)⁻¹) (fun j => V₂ j * (↑((c₀ j)⁻¹) : O)) ε hr₂ hone₂
  apply hnonzero
  calc
    (∑ j ∈ s, (ε j : k) * φ ((V₁ j + V₂ j) * (↑((c₀ j)⁻¹) : O))) =
        ∑ j ∈ s, ((ε j : k) * φ (V₁ j * (↑((c₀ j)⁻¹) : O)) +
          (ε j : k) * φ (V₂ j * (↑((c₀ j)⁻¹) : O))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [add_mul, map_add, mul_add]
    _ = (∑ j ∈ s, (ε j : k) * φ (V₁ j * (↑((c₀ j)⁻¹) : O))) +
        ∑ j ∈ s, (ε j : k) * φ (V₂ j * (↑((c₀ j)⁻¹) : O)) :=
      Finset.sum_add_distrib
    _ = 0 := by rw [hsum₁, hsum₂, add_zero]

end CirculantHadamard.TernaryResidue

end OAI
