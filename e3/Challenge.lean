module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Perfect ternary sequences with exactly one factor of three in their length

A perfect sequence has zero cyclic autocorrelation at each nonzero shift. The
symbols are complex cube roots of unity. The classification includes length
three. The companion exclusion assumes a circulant matrix with rows indexed
by the same cyclic group. Orders divisible by nine are outside both results.
See Majchrzak, Theorem E3, https://doi.org/10.5281/zenodo.25085487.
-/

public section
namespace PalomarE3

/-- A perfect sequence over the cube roots of unity of length 3m with
m positive and 3 not dividing m exists exactly when m equals one. -/
theorem ternary_iff (m : ℕ) [NeZero m] (hm3 : ¬ 3 ∣ m) :
    (∃ f : ZMod (3 * m) → ℂ, (∀ x, f x ^ 3 = 1) ∧
      ∀ s : ZMod (3 * m), s ≠ 0 → ∑ x, f (x + s) * star (f x) = 0) ↔ m = 1 :=
  by sorry

/-- A circulant Butson Hadamard matrix of this order over the cube roots
of unity cannot exist when m exceeds one. -/
theorem no_circulant (m : ℕ) [NeZero m] (hm : 1 < m) (hm3 : ¬ 3 ∣ m)
    (f : ZMod (3 * m) → ℂ) (hf : ∀ x, f x ^ 3 = 1)
    (H : Matrix (ZMod (3 * m)) (ZMod (3 * m)) ℂ) (hH : ∀ i j, H i j = f (j - i))
    (hHad : H * H.conjTranspose = ((3 * m : ℕ) : ℂ) • (1 : Matrix _ _ ℂ)) : False :=
  by sorry

end PalomarE3
