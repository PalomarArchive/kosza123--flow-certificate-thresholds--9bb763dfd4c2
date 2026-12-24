module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  New file; wrapper theorems.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.TernaryBridge

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

/-!
# Theorem E3: cosmetic wrappers

`TernaryBridge.no_perfect_ternary_sequence` carries an instance argument
`[NeZero m]`, needed only so that `∑ x : ZMod (3 * m)` can be stated. Here the
instance is derived from the numerical hypothesis on `m` inside the statement.

* `no_perfect_ternary_sequence'`: the same theorem without `[NeZero m]`.
* `perfect_ternary_sequence_iff`: for `m ≥ 1` with `3 ∤ m`, a perfect ternary
  sequence of length `3 * m` exists if and only if `m = 1`.

Both are proved from the existing theorems only: `no_perfect_ternary_sequence`
and the length-3 example `perfect_ternary_sequence_length_three`.
-/

namespace CirculantHadamard.TernaryBridge

open scoped BigOperators

/-- **Theorem E3**, without the `[NeZero m]` argument. Let `m > 1` with `3 ∤ m`.
There is no `f : ZMod (3m) → ℂ` with values cube roots of unity whose periodic
autocorrelation vanishes at every nonzero shift. -/
theorem no_perfect_ternary_sequence' (m : ℕ) (hm : 1 < m) (hm3 : ¬ 3 ∣ m) :
    haveI : NeZero m := ⟨by omega⟩
    ∀ f : ZMod (3 * m) → ℂ, (∀ x, f x ^ 3 = 1) →
      (∀ s : ZMod (3 * m), s ≠ 0 → ∑ x, f (x + s) * star (f x) = 0) → False := by
  have : NeZero m := ⟨by omega⟩
  exact no_perfect_ternary_sequence m hm hm3

/-- For `m ≥ 1` with `3 ∤ m`, a perfect ternary sequence of length `3m` exists
if and only if `m = 1`. -/
theorem perfect_ternary_sequence_iff (m : ℕ) (hm : 1 ≤ m) (hm3 : ¬ 3 ∣ m) :
    haveI : NeZero m := ⟨by omega⟩
    (∃ f : ZMod (3 * m) → ℂ, (∀ x, f x ^ 3 = 1) ∧
      ∀ s : ZMod (3 * m), s ≠ 0 → ∑ x, f (x + s) * star (f x) = 0) ↔ m = 1 := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨f, hf, hperf⟩
    by_contra h1
    exact no_perfect_ternary_sequence m (by omega) hm3 f hf hperf
  · rintro rfl
    exact perfect_ternary_sequence_length_three

end CirculantHadamard.TernaryBridge

end OAI
