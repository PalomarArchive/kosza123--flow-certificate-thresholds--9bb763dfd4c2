module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Perfect quinary sequences of length 5m with 5 not dividing m

The alphabet consists of all complex fifth roots of unity. Periodic autocorrelation
uses every term in the cyclic group. The classification includes the witness case at
length five. The matrix consequence assumes simultaneous cyclic symmetry in the
specified row and column orderings. Without this symmetry it makes no assertion.

The source is Filip Majchrzak's E5, version 1.1, Theorem 1 (Zenodo 25085272).
See the project README for the dictionary between the two formulations.
-/

public section
namespace PalomarE5

/-- Among positive lengths 5m with 5 not dividing m, the perfect sequences
over the fifth roots of unity occur exactly at length five. -/
theorem quinary_iff (m : ℕ) [NeZero m] (hm5 : ¬ 5 ∣ m) :
    (∃ f : ZMod (5*m) → ℂ, (∀ x, f x ^ 5 = 1) ∧
      ∀ s : ZMod (5*m), s ≠ 0 → ∑ x, f (x+s)*star (f x) = 0) ↔ m = 1 :=
  by
    sorry

/-- When m is greater than one and not divisible by five, no Butson matrix
of order 5m over the fifth roots of unity is invariant under a simultaneous
cyclic shift in any independent enumerations of its rows and columns. -/
theorem no_shift_invariant_butson (m : ℕ) [NeZero m] (hm : 1 < m) (hm5 : ¬ 5 ∣ m)
    (M : Matrix (Fin (5*m)) (Fin (5*m)) ℂ)
    (hroot : ∀ i j, M i j ^ 5 = 1)
    (horth : M * M.conjTranspose = ((5*m : ℕ) : ℂ) • (1 : Matrix _ _ ℂ))
    (r c : ZMod (5*m) ≃ Fin (5*m))
    (hs : ∀ i j, M (r (i+1)) (c (j+1)) = M (r i) (c j)) : False :=
  by
    sorry

end PalomarE5
