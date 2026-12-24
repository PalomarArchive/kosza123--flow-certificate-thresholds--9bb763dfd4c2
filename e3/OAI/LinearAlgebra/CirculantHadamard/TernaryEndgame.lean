module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingTorsionE
public import OAI.LinearAlgebra.CirculantHadamard.TernaryCharacterSum
public import OAI.LinearAlgebra.CirculantHadamard.TernaryResidue
public import OAI.LinearAlgebra.CirculantHadamard.TernaryArith

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

/-!
# The E3 endgame over the Eisenstein ring

Let `m > 1` with `3 ∤ m` (`m` may be even). Let `H₀, H₁, H₂` be elements of
`ℤ[omega][ZMod m]` all of whose coefficients are cube roots of unity, and
suppose that for every cube root of unity `z` the partial sum
`P_z = H₀ + z H₁ + z² H₂` has `P_z P_z* = 3m`. This is impossible.

Proof: `P_z = (1 - omega) c_z` with `c_z c_z* = m`. Prop 3.4″
(`alternatingProduct_torsion_prime_to_three`) gives torsion prime to 3 for
every `Δ(c_z)`. At a maximal ideal over 3 the ratios `c_w / c_1`, `c_{w²} / c_1`
are principal units along `t = 1 - omega`; the characteristic-three residue
argument forces both signed products to be one and the sum of first-order
residues equals `-omega² m / c_{1,∅} ≠ 0`.
-/

noncomputable section

namespace CirculantHadamard.TernaryEndgame

open scoped BigOperators
open CyclicRing CyclotomicRingsE PrimeComponentsM PrimeCharacterEvaluationsE
open AlternatingLocalization AlternatingLocalizationE TernaryNorm TernaryArith

variable {m : ℕ} [NeZero m]

/-- The partial sum `H₀ + z H₁ + z² H₂`. -/
def partialSum (H₀ H₁ H₂ : Elem EisensteinRing m) (z : EisensteinRing) :
    Elem EisensteinRing m :=
  H₀ + scalar m z * H₁ + scalar m (z ^ 2) * H₂

omit [NeZero m] in
theorem partialSum_coeff (H₀ H₁ H₂ : Elem EisensteinRing m) (z : EisensteinRing)
    (g : ZMod m) :
    (partialSum H₀ H₁ H₂ z).coeff g =
      H₀.coeff g + z * H₁.coeff g + z ^ 2 * H₂.coeff g := by
  simp only [partialSum, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_scalar_mul]

/-- All coefficients are cube roots of unity. -/
def CubeCoeffs (H : Elem EisensteinRing m) : Prop := ∀ g, H.coeff g ^ 3 = 1

/-- The all-ones element. -/
abbrev Jm (m : ℕ) [NeZero m] : Elem EisensteinRing m :=
  (AddMonoidAlgebra.ofCoeff (BinaryCoefficients.JOver EisensteinRing) :
    CyclicRing.Elem EisensteinRing m)

theorem Jm_coeff (g : ZMod m) : (Jm m).coeff g = 1 := rfl

theorem exists_normalized {H₀ H₁ H₂ : Elem EisensteinRing m}
    (hH₀ : CubeCoeffs H₀) (hH₁ : CubeCoeffs H₁) (hH₂ : CubeCoeffs H₂)
    (z : EisensteinRing) (hz : z ^ 3 = 1) :
    ∃ c : Elem EisensteinRing m, partialSum H₀ H₁ H₂ z = scalar m tE * c := by
  apply exists_scalar_mul_of_coeff
  intro g
  rw [partialSum_coeff]
  have hz2 : (z ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  exact sum_three_cube_roots (hH₀ g) (cube_root_mul hz (hH₁ g)) (cube_root_mul hz2 (hH₂ g))

theorem normalized_norm (c P : Elem EisensteinRing m) (hPc : P = scalar m tE * c)
    (hP : P * ringStar P = scalar m (((3 * m : ℕ)) : EisensteinRing)) :
    c * ringStar c = scalar m ((m : ℕ) : EisensteinRing) := by
  apply scalar_mul_cancel three_ne_zero_E
  have hPP : P * ringStar P = scalar m 3 * (c * ringStar c) := by
    rw [hPc, ringStar_mul, ringStar_scalar]
    calc scalar m tE * c * (ringStar c * scalar m (star tE)) =
          (scalar m tE * scalar m (star tE)) * (c * ringStar c) := by ring
      _ = scalar m 3 * (c * ringStar c) := by rw [scalar_mul_scalar, tE_mul_star]
  rw [← hPP, hP, scalar_mul_scalar]
  congr 1
  push_cast
  ring

omit [NeZero m] in
theorem diff_one {H₀ H₁ H₂ c₀ c₁ : Elem EisensteinRing m}
    (h₀ : partialSum H₀ H₁ H₂ 1 = scalar m tE * c₀)
    (h₁ : partialSum H₀ H₁ H₂ w = scalar m tE * c₁) (g : ZMod m) :
    c₁.coeff g - c₀.coeff g = w ^ 2 * H₂.coeff g - H₁.coeff g := by
  apply mul_left_cancel₀ tE_ne_zero
  have e₀ := congrArg (fun x => x.coeff g) h₀
  have e₁ := congrArg (fun x => x.coeff g) h₁
  simp only [partialSum_coeff, coeff_scalar_mul] at e₀ e₁
  simp only [tE] at e₀ e₁ ⊢
  linear_combination e₀ - e₁ + H₂.coeff g * w_pow_three

omit [NeZero m] in
theorem diff_two {H₀ H₁ H₂ c₀ c₂ : Elem EisensteinRing m}
    (h₀ : partialSum H₀ H₁ H₂ 1 = scalar m tE * c₀)
    (h₂ : partialSum H₀ H₁ H₂ (w ^ 2) = scalar m tE * c₂) (g : ZMod m) :
    c₂.coeff g - c₀.coeff g = w ^ 2 * H₁.coeff g - H₂.coeff g := by
  apply mul_left_cancel₀ tE_ne_zero
  have e₀ := congrArg (fun x => x.coeff g) h₀
  have e₂ := congrArg (fun x => x.coeff g) h₂
  simp only [partialSum_coeff, coeff_scalar_mul] at e₀ e₂
  simp only [tE] at e₀ e₂ ⊢
  linear_combination e₀ - e₂ + (H₁.coeff g + w * H₂.coeff g) * w_pow_three

/-- Existence of all normalized data needed for the local argument. -/
theorem exists_endgame_data {H₀ H₁ H₂ : Elem EisensteinRing m}
    (hH₀ : CubeCoeffs H₀) (hH₁ : CubeCoeffs H₁) (hH₂ : CubeCoeffs H₂)
    (hP : ∀ z : EisensteinRing, z ^ 3 = 1 →
      partialSum H₀ H₁ H₂ z * ringStar (partialSum H₀ H₁ H₂ z) =
        scalar m (((3 * m : ℕ)) : EisensteinRing)) :
    ∃ c₀ c₁ c₂ V₁ V₂ W : Elem EisensteinRing m,
      c₀ * ringStar c₀ = scalar m ((m : ℕ) : EisensteinRing) ∧
      c₁ * ringStar c₁ = scalar m ((m : ℕ) : EisensteinRing) ∧
      c₂ * ringStar c₂ = scalar m ((m : ℕ) : EisensteinRing) ∧
      c₁ = c₀ + scalar m tE * V₁ ∧ c₂ = c₀ + scalar m tE * V₂ ∧
      V₁ + V₂ + scalar m (w ^ 2) * Jm m = scalar m tE * W := by
  have hw1 : w ^ 3 = 1 := w_pow_three
  have hw2 : (w ^ 2) ^ 3 = 1 := w_pow_cube 2
  obtain ⟨c₀, h₀⟩ := exists_normalized hH₀ hH₁ hH₂ 1 (one_pow 3)
  obtain ⟨c₁, h₁⟩ := exists_normalized hH₀ hH₁ hH₂ w hw1
  obtain ⟨c₂, h₂⟩ := exists_normalized hH₀ hH₁ hH₂ (w ^ 2) hw2
  have hd₁ := diff_one h₀ h₁
  have hd₂ := diff_two h₀ h₂
  obtain ⟨V₁, hV₁⟩ := exists_scalar_mul_of_coeff tE (c₁ - c₀) (fun g => by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hd₁ g]
    exact diff_cube_roots (hH₁ g) (cube_root_mul hw2 (hH₂ g)))
  obtain ⟨V₂, hV₂⟩ := exists_scalar_mul_of_coeff tE (c₂ - c₀) (fun g => by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hd₂ g]
    exact diff_cube_roots (hH₂ g) (cube_root_mul hw2 (hH₁ g)))
  obtain ⟨W, hW⟩ := exists_scalar_mul_of_coeff tE (V₁ + V₂ + scalar m (w ^ 2) * Jm m)
    (fun g => by
      obtain ⟨q, hq⟩ := sum_two_cube_roots (hH₁ g) (hH₂ g)
      refine ⟨w ^ 2 * q, ?_⟩
      have e₁ := congrArg (fun x => x.coeff g) hV₁
      have e₂ := congrArg (fun x => x.coeff g) hV₂
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        coeff_scalar_mul, hd₁ g, hd₂ g] at e₁ e₂
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        coeff_scalar_mul, BinaryCoefficients.JOver_apply]
      apply mul_left_cancel₀ tE_ne_zero
      simp only [tE] at e₁ e₂ hq ⊢
      linear_combination (-1 : EisensteinRing) * e₁ - e₂ + (1 - w) * w ^ 2 * hq
        + (H₁.coeff g + H₂.coeff g) * w_pow_three)
  refine ⟨c₀, c₁, c₂, V₁, V₂, W, normalized_norm c₀ _ h₀ (hP 1 (one_pow 3)),
    normalized_norm c₁ _ h₁ (hP w hw1), normalized_norm c₂ _ h₂ (hP (w ^ 2) hw2),
    ?_, ?_, hW⟩
  · rw [← hV₁]; ring
  · rw [← hV₂]; ring

omit [NeZero m] in
theorem subsetEvaluation_scalar (hu : 0 < m) (S : Finset (PrimeIndex m)) (r : EisensteinRing) :
    subsetEvaluation m hu S (scalar m r) = eisensteinToB m r :=
  evaluate_scalar (eisensteinToB m).toRingHom (subsetCharacter m hu S) r

omit [NeZero m] in
/-- An exact fraction-field power identity holds for the local alternating
product of the localized character values, with the same exponent. -/
theorem local_pow_eq_one (hu : 0 < m) (MS : MaximalSpectrum (B m))
    (c : Elem EisensteinRing m)
    (X : Finset (PrimeIndex m) → (AtMaximal (B m) MS)ˣ)
    (hX : ∀ S, (X S : AtMaximal (B m) MS) =
      algebraMap (B m) (AtMaximal (B m) MS) (subsetEvaluation m hu S c))
    (n : ℕ) (hpow : alternatingValue m hu c ^ n = 1) :
    (alternatingProduct (Finset.univ : Finset (PrimeIndex m)) X) ^ n = 1 := by
  let K := FractionRing (B m)
  let f : (AtMaximal (B m) MS)ˣ →* K :=
    (toFraction K MS).toRingHom.toMonoidHom.comp (Units.coeHom _)
  have hf : Function.Injective f := by
    intro a b h
    exact Units.ext (toFraction_injective K MS h)
  apply hf
  rw [map_pow, map_one, map_alternatingProduct]
  have hval : alternatingProduct (Finset.univ : Finset (PrimeIndex m)) (fun S => f (X S)) =
      alternatingValue m hu c := by
    unfold alternatingValue
    apply alternatingProduct_congr
    intro S _
    change toFraction K MS (X S : AtMaximal (B m) MS) = _
    rw [hX S]
    exact (toFraction K MS).commutes _
  rw [hval]
  exact hpow

/-- The local characteristic-three contradiction for normalized data. -/
theorem local_contradiction (hm : 1 < m) (hm3 : ¬ 3 ∣ m)
    (c₀ c₁ c₂ V₁ V₂ W : Elem EisensteinRing m)
    (hc₀ : c₀ * ringStar c₀ = scalar m ((m : ℕ) : EisensteinRing))
    (hc₁ : c₁ * ringStar c₁ = scalar m ((m : ℕ) : EisensteinRing))
    (hc₂ : c₂ * ringStar c₂ = scalar m ((m : ℕ) : EisensteinRing))
    (h₁ : c₁ = c₀ + scalar m tE * V₁) (h₂ : c₂ = c₀ + scalar m tE * V₂)
    (hW : V₁ + V₂ + scalar m (w ^ 2) * Jm m = scalar m tE * W) : False := by
  classical
  have hu0 : 0 < m := lt_trans Nat.zero_lt_one hm
  obtain ⟨n₀, hn₀, hn₀3, hp₀⟩ := alternatingProduct_torsion_prime_to_three m hm hm3 c₀ hc₀
  obtain ⟨n₁, hn₁, hn₁3, hp₁⟩ := alternatingProduct_torsion_prime_to_three m hm hm3 c₁ hc₁
  obtain ⟨n₂, hn₂, hn₂3, hp₂⟩ := alternatingProduct_torsion_prime_to_three m hm hm3 c₂ hc₂
  obtain ⟨M, hM, -, h3M⟩ :=
    exists_maximal_ideal_over_nat_prime_of_charZero (B m) Nat.prime_three
  let MS : MaximalSpectrum (B m) := ⟨M, hM⟩
  let O := AtMaximal (B m) MS
  let toO : B m →+* O := algebraMap (B m) O
  let : CharP (IsLocalRing.ResidueField O) 3 := residue_charP MS 3 Nat.prime_three h3M
  let φ : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3
  have hmunit : IsUnit ((m : ℕ) : O) := coprime_natCast_isUnit MS.asIdeal 3 m hcop h3M
  have hunit : ∀ c : Elem EisensteinRing m,
      c * ringStar c = scalar m ((m : ℕ) : EisensteinRing) →
      ∀ S, IsUnit (toO (subsetEvaluation m hu0 S c)) := by
    intro c hc S
    apply isUnit_of_mul_isUnit_left (y := toO (star (subsetEvaluation m hu0 S c)))
    rw [← map_mul, subsetEvaluation_norm m hu0 S c hc, map_natCast]
    exact hmunit
  let X₀ : Finset (PrimeIndex m) → Oˣ := fun S => (hunit c₀ hc₀ S).unit
  let X₁ : Finset (PrimeIndex m) → Oˣ := fun S => (hunit c₁ hc₁ S).unit
  let X₂ : Finset (PrimeIndex m) → Oˣ := fun S => (hunit c₂ hc₂ S).unit
  have hX₀ : ∀ S, (X₀ S : O) = toO (subsetEvaluation m hu0 S c₀) :=
    fun S => (hunit c₀ hc₀ S).unit_spec
  have hX₁ : ∀ S, (X₁ S : O) = toO (subsetEvaluation m hu0 S c₁) :=
    fun S => (hunit c₁ hc₁ S).unit_spec
  have hX₂ : ∀ S, (X₂ S : O) = toO (subsetEvaluation m hu0 S c₂) :=
    fun S => (hunit c₂ hc₂ S).unit_spec
  let t : O := toO (eisensteinToB m tE)
  have ht : t ≠ 0 := by
    intro h
    apply tE_ne_zero
    have h1 : eisensteinToB m tE = 0 := by
      apply IsLocalization.injective O MS.asIdeal.primeCompl_le_nonZeroDivisors
      rw [map_zero]
      exact h
    apply Subtype.ext
    simpa using congrArg Subtype.val h1
  have htM : eisensteinToB m tE ∈ MS.asIdeal := by
    have hsq : (eisensteinToB m tE) ^ 2 = -(3 * eisensteinToB m w) := by
      rw [← map_pow, tE_sq, neg_mul, map_neg, map_mul, map_ofNat]
    have h3M' : (3 : B m) ∈ M := by simpa using h3M
    have hsqM : (eisensteinToB m tE) ^ 2 ∈ M := by
      rw [hsq]
      exact M.neg_mem (M.mul_mem_right _ h3M')
    exact hM.isPrime.mem_of_pow_mem 2 hsqM
  have hφt : φ t = 0 := by
    change IsLocalRing.residue O (algebraMap (B m) O (eisensteinToB m tE)) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff O MS.asIdeal _).mpr htM
  have hrel : ∀ (c V : Elem EisensteinRing m) (Xc : Finset (PrimeIndex m) → Oˣ),
      (∀ S, (Xc S : O) = toO (subsetEvaluation m hu0 S c)) →
      c = c₀ + scalar m tE * V →
      ∀ S, (Xc S : O) = X₀ S + t * toO (subsetEvaluation m hu0 S V) := by
    intro c V Xc hXc hc S
    rw [hXc S, hX₀ S, hc, map_add, map_mul, subsetEvaluation_scalar, map_add, map_mul]
  have htor : ∀ (Xc : Finset (PrimeIndex m) → Oˣ) (c : Elem EisensteinRing m) (n : ℕ),
      (∀ S, (Xc S : O) = toO (subsetEvaluation m hu0 S c)) → 0 < n → ¬ 3 ∣ n →
      alternatingValue m hu0 c ^ n = 1 →
      ∃ r : ℕ, 0 < r ∧ ¬ 3 ∣ r ∧
        (∏ S ∈ (Finset.univ : Finset (PrimeIndex m)).powerset,
          (Xc S * (X₀ S)⁻¹) ^ (subsetSign S)) ^ r = 1 := by
    intro Xc c n hXc hn hn3 hpow
    refine ⟨n * n₀, Nat.mul_pos hn hn₀,
      fun h => ((Nat.Prime.dvd_mul Nat.prime_three).mp h).elim hn3 hn₀3, ?_⟩
    have e1 := local_pow_eq_one hu0 MS c Xc hXc n hpow
    have e0 := local_pow_eq_one hu0 MS c₀ X₀ hX₀ n₀ hp₀
    change (alternatingProduct Finset.univ (fun S => Xc S * (X₀ S)⁻¹)) ^ (n * n₀) = 1
    rw [alternatingProduct_mul, alternatingProduct_inv, mul_pow, inv_pow, pow_mul, e1,
      one_pow, one_mul, mul_comm n n₀, pow_mul, e0, one_pow, inv_one]
  have hsplit : ∀ S, toO (subsetEvaluation m hu0 S V₁) + toO (subsetEvaluation m hu0 S V₂) =
      t * toO (subsetEvaluation m hu0 S W) -
        toO (eisensteinToB m (w ^ 2)) * toO (subsetEvaluation m hu0 S (Jm m)) := by
    intro S
    have hV : V₁ + V₂ = scalar m tE * W - scalar m (w ^ 2) * Jm m := eq_sub_of_add_eq hW
    have h := congrArg (fun x => toO (subsetEvaluation m hu0 S x)) hV
    simp only [map_add, map_sub, map_mul, subsetEvaluation_scalar] at h
    exact h
  let ψ : B m →+* IsLocalRing.ResidueField O := φ.comp toO
  let d : Finset (PrimeIndex m) → IsLocalRing.ResidueField O :=
    fun S => φ (↑((X₀ S)⁻¹) : O)
  have hJsum := TernaryCharacterSum.actual_subset_J_sum m hu0 ψ d
  have hφw : φ (toO (eisensteinToB m (w ^ 2))) ≠ 0 := by
    have hwu : IsUnit (w ^ 2) := IsUnit.of_mul_eq_one w (by rw [← pow_succ, w_pow_three])
    exact (((hwu.map (eisensteinToB m)).map toO).map φ).ne_zero
  have hm0 : ((m : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h
    exact hm3 ((CharP.cast_eq_zero_iff _ 3 m).mp h)
  have hd0 : d ∅ ≠ 0 := ((X₀ ∅)⁻¹.isUnit.map φ).ne_zero
  have hnonzero : (∑ S ∈ (Finset.univ : Finset (PrimeIndex m)).powerset,
      ((subsetSign S : ℤ) : IsLocalRing.ResidueField O) *
        φ ((toO (subsetEvaluation m hu0 S V₁) + toO (subsetEvaluation m hu0 S V₂)) *
          (↑((X₀ S)⁻¹) : O))) ≠ 0 := by
    have hterm : ∀ S : Finset (PrimeIndex m),
        ((subsetSign S : ℤ) : IsLocalRing.ResidueField O) *
          φ ((toO (subsetEvaluation m hu0 S V₁) + toO (subsetEvaluation m hu0 S V₂)) *
            (↑((X₀ S)⁻¹) : O)) =
        -φ (toO (eisensteinToB m (w ^ 2))) *
          (((subsetSign S : ℤ) : IsLocalRing.ResidueField O) *
            ψ (subsetEvaluation m hu0 S (Jm m)) * d S) := by
      intro S
      rw [hsplit S, map_mul, map_sub, map_mul, map_mul, hφt]
      simp only [ψ, d, RingHom.comp_apply]
      ring
    rw [Finset.sum_congr rfl (fun S _ => hterm S), ← Finset.mul_sum, Finset.powerset_univ,
      hJsum]
    exact mul_ne_zero (neg_ne_zero.mpr hφw) (mul_ne_zero hm0 hd0)
  exact TernaryResidue.ternary_residue_contradiction φ t ht hφt
    (Finset.univ : Finset (PrimeIndex m)).powerset (fun S => subsetSign S) X₀ X₁ X₂
    (fun S => toO (subsetEvaluation m hu0 S V₁)) (fun S => toO (subsetEvaluation m hu0 S V₂))
    (fun S _ => hrel c₁ V₁ X₁ hX₁ h₁ S) (fun S _ => hrel c₂ V₂ X₂ hX₂ h₂ S)
    (htor X₁ c₁ n₁ hX₁ hn₁ hn₁3 hp₁) (htor X₂ c₂ n₂ hX₂ hn₂ hn₂3 hp₂) hnonzero

/-- **E3, group-ring form of the partial evaluations.** For `m > 1`, `3 ∤ m`,
there are no `H₀, H₁, H₂ ∈ ℤ[omega][ZMod m]` with cube-root-of-unity
coefficients such that `P_z P_z* = 3m` for every cube root of unity `z`. -/
theorem no_ternary_partial_sums (hm : 1 < m) (hm3 : ¬ 3 ∣ m)
    {H₀ H₁ H₂ : Elem EisensteinRing m}
    (hH₀ : CubeCoeffs H₀) (hH₁ : CubeCoeffs H₁) (hH₂ : CubeCoeffs H₂)
    (hP : ∀ z : EisensteinRing, z ^ 3 = 1 →
      partialSum H₀ H₁ H₂ z * ringStar (partialSum H₀ H₁ H₂ z) =
        scalar m (((3 * m : ℕ)) : EisensteinRing)) : False := by
  obtain ⟨c₀, c₁, c₂, V₁, V₂, W, hc₀, hc₁, hc₂, h₁, h₂, hW⟩ :=
    exists_endgame_data hH₀ hH₁ hH₂ hP
  exact local_contradiction hm hm3 c₀ c₁ c₂ V₁ V₂ W hc₀ hc₁ hc₂ h₁ h₂ hW

end CirculantHadamard.TernaryEndgame

end

end OAI
