module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file; follows the pattern of OpenAI file BinaryCharacterSum.lean.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.BinaryCharacterSum
public import OAI.LinearAlgebra.CirculantHadamard.PrimeCharacterEvaluationsE

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

universe uT uk

/-!
# The surviving empty subset over the Eisenstein coefficient ring

The actual-subset part of `BinaryCharacterSum`, restated for the cyclic group
`ZMod u` (any `u`) with the Eisenstein subset characters of
`PrimeCharacterEvaluationsE`.
-/

namespace CirculantHadamard.TernaryCharacterSum

open scoped BigOperators
open CyclotomicRingsE PrimeComponentsM PrimeCharacterEvaluationsE BinaryCharacterSum

theorem actual_subsetCharacter_nontrivial (u : ℕ) (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (hS : S.Nonempty) :
    ∃ g : Multiplicative (ZMod u), subsetCharacter u hu S g ≠ 1 := by
  obtain ⟨a, ha⟩ := subsetCharacter_nonempty u hu S hS
  exact ⟨Multiplicative.ofAdd a, ha⟩

variable (u : ℕ) [NeZero u] (hu : 0 < u)

theorem actual_subsetEvaluation_J_empty :
    subsetEvaluation u hu ∅
      (AddMonoidAlgebra.ofCoeff (BinaryCoefficients.JOver EisensteinRing) :
        CyclicRing.Elem EisensteinRing u) = (u : ℕ) := by
  simp only [subsetEvaluation, subsetCharacter_empty, evaluate_J_trivial]

theorem actual_subsetEvaluation_J_nonempty
    (S : Finset (PrimeIndex u)) (hS : S.Nonempty) :
    subsetEvaluation u hu S
      (AddMonoidAlgebra.ofCoeff (BinaryCoefficients.JOver EisensteinRing) :
        CyclicRing.Elem EisensteinRing u) = 0 := by
  exact evaluate_J_eq_zero (eisensteinToB u).toRingHom (subsetCharacter u hu S)
    (actual_subsetCharacter_nontrivial u hu S hS)

theorem actual_subset_J_sum
    {T : Type uT} [CommRing T] (ψ : B u →+* T)
    (d : Finset (PrimeIndex u) → T) :
    (∑ S : Finset (PrimeIndex u), (subsetSign S : T) *
      ψ (subsetEvaluation u hu S
        (AddMonoidAlgebra.ofCoeff (BinaryCoefficients.JOver EisensteinRing) :
          CyclicRing.Elem EisensteinRing u)) *
      d S) = ((u : ℕ) : T) * d ∅ := by
  exact subset_map_evaluate_J_mul (eisensteinToB u).toRingHom ψ
    (subsetCharacter u hu) (fun S => (subsetSign S : T)) d (by simp)
    (subsetCharacter_empty u hu) (actual_subsetCharacter_nontrivial u hu)

end CirculantHadamard.TernaryCharacterSum

end OAI
