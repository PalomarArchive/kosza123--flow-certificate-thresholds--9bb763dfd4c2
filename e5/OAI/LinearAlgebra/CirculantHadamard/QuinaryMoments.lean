module

public import QuinaryResidue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators

/-- The binomial coefficient of a digit, reduced modulo five. -/
def chooseFive (a : ZMod 5) (i : ℕ) : ZMod 5 := (a.val.choose i : ZMod 5)

theorem chooseFive_sub_four : ∀ a b : ZMod 5,
    chooseFive (a-b) 4 =
      chooseFive a 0 * chooseFive (-b) 4 +
      chooseFive a 1 * chooseFive (-b) 3 +
      chooseFive a 2 * chooseFive (-b) 2 +
      chooseFive a 3 * chooseFive (-b) 1 +
      chooseFive a 4 * chooseFive (-b) 0 := by decide

theorem chooseFive_neg_zero : ∀ a : ZMod 5, chooseFive (-a) 0 = chooseFive a 0 := by decide

theorem chooseFive_neg_one : ∀ a : ZMod 5, chooseFive (-a) 1 = -chooseFive a 1 := by decide

theorem chooseFive_neg_two : ∀ a : ZMod 5,
    chooseFive (-a) 2 = chooseFive a 2 + chooseFive a 1 := by decide

section

variable {K : Type*} [Field K] [CharP K 5]

def digitMoment (X : ZMod 5 → K) (i : ℕ) : K :=
  ∑ a : ZMod 5, digitCast (chooseFive a i) * X a

/-- Degree four of Feng's constant convolution, in finite sums.
The inverse coordinate is handled by the finite binomial identity. -/
theorem moment_two_of_constant_correlation (X Y : ZMod 5 → K) (c : K)
    (hconst : ∀ s : ZMod 5, ∑ a : ZMod 5, X a * Y (a - s) = c)
    (hX0 : digitMoment X 0 = 0) (hX1 : digitMoment X 1 = 0)
    (hY0 : digitMoment Y 0 = 0) (hY1 : digitMoment Y 1 = 0) :
    digitMoment X 2 * digitMoment Y 2 = c := by
  let D := digitCast (K := K)
  let A := digitMoment X
  let B : ℕ → K := fun i => ∑ b : ZMod 5, D (chooseFive (-b) i) * Y b
  have B0 : B 0 = 0 := by simpa [B, chooseFive_neg_zero, A, digitMoment, D] using hY0
  have B1 : B 1 = 0 := by
    change (∑ b : ZMod 5, D (chooseFive (-b) 1) * Y b) = 0
    simp_rw [chooseFive_neg_one, map_neg, neg_mul, Finset.sum_neg_distrib]
    change -(digitMoment Y 1) = 0
    rw [hY1, neg_zero]
  have B2 : B 2 = digitMoment Y 2 := by
    change (∑ b : ZMod 5, D (chooseFive (-b) 2) * Y b) = digitMoment Y 2
    simp_rw [chooseFive_neg_two, map_add, add_mul, Finset.sum_add_distrib]
    change digitMoment Y 2 + digitMoment Y 1 = _
    rw [hY1, add_zero]
  have hsum : ∑ s : ZMod 5, D (chooseFive s 4) = 1 := by
    rw [← map_sum, show (∑ s : ZMod 5, chooseFive s 4) = 1 by decide, map_one]
  have htotal :
      (∑ s : ZMod 5, D (chooseFive s 4) * ∑ a : ZMod 5, X a * Y (a-s)) = c := by
    simp_rw [hconst]
    rw [← Finset.sum_mul, hsum, one_mul]
  have hswap :
      (∑ s : ZMod 5, D (chooseFive s 4) * ∑ a : ZMod 5, X a * Y (a-s)) =
        ∑ a : ZMod 5, ∑ b : ZMod 5, D (chooseFive (a-b) 4) * (X a * Y b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let e : ZMod 5 ≃ ZMod 5 :=
      ⟨fun b => a-b, fun b => a-b, fun b => by ring, fun b => by ring⟩
    refine (Equiv.sum_comp e (fun s => D (chooseFive s 4) * (X a * Y (a-s)))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro b _
    change D (chooseFive (a-b) 4) * (X a * Y (a-(a-b))) = _
    rw [show a - (a - b) = b by ring]
  have expand (a b : ZMod 5) :
      D (chooseFive (a-b) 4) * (X a * Y b) =
        (D (chooseFive a 0) * X a) * (D (chooseFive (-b) 4) * Y b) +
        (D (chooseFive a 1) * X a) * (D (chooseFive (-b) 3) * Y b) +
        (D (chooseFive a 2) * X a) * (D (chooseFive (-b) 2) * Y b) +
        (D (chooseFive a 3) * X a) * (D (chooseFive (-b) 1) * Y b) +
        (D (chooseFive a 4) * X a) * (D (chooseFive (-b) 0) * Y b) := by
    simp only [chooseFive_sub_four, map_add, map_mul]
    ring
  rw [hswap] at htotal
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at htotal
  change A 0 * B 4 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 + A 4 * B 0 = c at htotal
  rw [show A 0 = 0 from hX0, show A 1 = 0 from hX1, B0, B1, B2] at htotal
  simpa only [zero_mul, mul_zero, zero_add, add_zero] using htotal

end
end SapioMorpheus.Quinary
