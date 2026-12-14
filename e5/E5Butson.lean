module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryTheorem

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


/-!
# E5 for finite-index Butson matrices

An interoperability example prepared for Filip Majchrzak by OpenAI Codex (GPT-6).
It extends the E5 v1.1 development, https://doi.org/10.5281/zenodo.25085272,
to the matrix convention of the Formal Conjectures project. This port uses Lean 4.35.0.

The one definition below is reproduced verbatim in a separate namespace from
https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean
under the Apache License, Version 2.0. No external conjectures are imported.
The result concerns circulant structure. It does not exclude arbitrary BH(5m,5).
-/

namespace E5Example

def IsButsonHadamard {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < k ∧ (∀ i j, M i j ^ k = 1) ∧ M * M.conjTranspose = (n : ℂ) • 1

/-- The rows and columns may be enumerated independently. -/
theorem no_quinary_circulant (m : ℕ) [NeZero m] (hm : 1 < m) (hm5 : ¬ 5 ∣ m)
    (M : Matrix (Fin (5*m)) (Fin (5*m)) ℂ) (hM : IsButsonHadamard 5 M)
    (r c : ZMod (5*m) ≃ Fin (5*m)) (f : ZMod (5*m) → ℂ)
    (hcirc : ∀ i j, M (r i) (c j) = f (j - i)) : False := by
  have hf : ∀ x, f x ^ 5 = 1 := by
    intro x
    have h := hM.2.1 (r 0) (c x)
    rwa [hcirc, sub_zero] at h
  apply SapioMorpheus.Quinary.no_circulant_butson_hadamard m hm hm5 f hf
    (M.submatrix r c) hcirc
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hM.2.2]
  change ((5*m : ℕ) : ℂ) • ((1 : Matrix (Fin (5*m)) (Fin (5*m)) ℂ).submatrix r r) = _
  rw [Matrix.submatrix_one_equiv]

/-- A one-step simultaneous cyclic shift suffices. No generating sequence
has to be supplied by the user of this lemma. -/
theorem no_quinary_shift (m : ℕ) [NeZero m] (hm : 1 < m) (hm5 : ¬ 5 ∣ m)
    (M : Matrix (Fin (5*m)) (Fin (5*m)) ℂ) (hM : IsButsonHadamard 5 M)
    (r c : ZMod (5*m) ≃ Fin (5*m))
    (hs : ∀ i j, M (r (i+1)) (c (j+1)) = M (r i) (c j)) : False := by
  have iter (n : ℕ) (i j : ZMod (5*m)) :
      M (r (i+n)) (c (j+n)) = M (r i) (c j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, ← add_assoc, hs, ih]
  apply no_quinary_circulant m hm hm5 M hM r c (fun x => M (r 0) (c x))
  intro i j
  simpa only [ZMod.natCast_zmod_val, zero_add, sub_add_cancel] using iter i.val 0 (j-i)

end E5Example
