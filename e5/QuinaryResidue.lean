module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


open scoped BigOperators

namespace SapioMorpheus.Quinary

variable {K : Type*} [Field K]

section LocalArithmetic

variable {R : Type*} [CommRing R] [IsDomain R]

theorem residue_eq_of_inverse_first_order (res : R →+* K)
    (t a b extra : R) (ht : t ≠ 0) (hres : res t = 0)
    (hinv : (1 + t * a) * (1 - t * b + t ^ 2 * extra) = 1) :
    res a = res b := by
  let c := extra - a * b + t * a * extra
  have h : t * (a - b + t * c) = 0 := by
    calc
      t * (a - b + t * c) =
          (1 + t * a) * (1 - t * b + t ^ 2 * extra) - 1 := by
            dsimp [c]
            ring
      _ = 0 := by rw [hinv, sub_self]
  have hzero := (mul_eq_zero.mp h).resolve_left ht
  have hmod := congrArg res hzero
  simpa [hres, sub_eq_zero] using hmod

theorem residue_sum_of_product_eq_one {J : Type*}
    (res : R →+* K) (s : Finset J) (t : R) (c : J → R)
    (ht : t ≠ 0) (hres : res t = 0)
    (hprod : (∏ i ∈ s, (1 + t * c i)) = 1) :
    (∑ i ∈ s, res (c i)) = 0 := by
  classical
  have hextra : ∃ e : R, (∏ i ∈ s, (1 + t * c i)) =
      1 + t * (∑ i ∈ s, c i) + t ^ 2 * e := by
    clear hprod
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i ss hi ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨e + c i * (∑ j ∈ ss, c j) + t * c i * e, ?_⟩
      rw [Finset.prod_insert hi, Finset.sum_insert hi, he]
      ring
  obtain ⟨e, he⟩ := hextra
  have h : t * ((∑ i ∈ s, c i) + t * e) = 0 := by
    calc
      t * ((∑ i ∈ s, c i) + t * e) = (∏ i ∈ s, (1 + t * c i)) - 1 := by
        rw [he]
        ring
      _ = 0 := by rw [hprod, sub_self]
  have hzero := (mul_eq_zero.mp h).resolve_left ht
  have hmod := congrArg res hzero
  simpa [hres, map_sum] using hmod

end LocalArithmetic

/-- At the three points in the proof, the second difference is twice the
quadratic coefficient. This convention avoids dividing during summation. -/
def secondDifference (L : ZMod 5 → K) : K :=
  L 1 + L (-1) - 2 * L 0

/-- Twice the quadratic binomial coefficient, before division by 2. -/
def binomialTwoNumerator (z : K) : K := z * (z - 1)

/-- Six times the cubic binomial coefficient, before division by 6. -/
def binomialThreeNumerator (z : K) : K := z * (z - 1) * (z - 2)

theorem second_difference_binomial_two (x a : K) :
    binomialTwoNumerator (x + a) + binomialTwoNumerator (x - a) -
      2 * binomialTwoNumerator x = 2 * a ^ 2 := by
  unfold binomialTwoNumerator
  ring

theorem second_difference_binomial_three (x a : K) :
    binomialThreeNumerator (x + a) + binomialThreeNumerator (x - a) -
      2 * binomialThreeNumerator x = 6 * a ^ 2 * (x - 1) := by
  unfold binomialThreeNumerator
  ring

section CharacteristicFive

variable [CharP K 5]

def digitCast : ZMod 5 →+* K := ZMod.castHom (dvd_refl 5) K

theorem index_sum : (∑ a : ZMod 5, digitCast (K := K) a) = 0 := by
  have h : (∑ a : ZMod 5, a) = 0 := by decide
  rw [← map_sum, h, map_zero]

theorem square_index_sum : (∑ a : ZMod 5, (digitCast (K := K) a) ^ 2) = 0 := by
  have h : (∑ a : ZMod 5, a ^ 2) = 0 := by decide
  simp_rw [← map_pow]
  rw [← map_sum, h, map_zero]

end CharacteristicFive

variable {I : Type*}

theorem centered_cubic_moment (rows : Finset I) (weight index exponent : I → K)
    (hindex : ∑ i ∈ rows, weight i * index i ^ 2 = 0)
    (hfirst : ∑ i ∈ rows, weight i * (index i * exponent i) = 0) :
    (∑ i ∈ rows, weight i *
      (binomialThreeNumerator (exponent i + index i) +
        binomialThreeNumerator (exponent i - index i) -
        2 * binomialThreeNumerator (exponent i))) =
      6 * ∑ i ∈ rows, weight i * (binomialTwoNumerator (index i) * exponent i) := by
  have h (i : I) :
      weight i * (6 * index i ^ 2 * (exponent i - 1)) =
        6 * (weight i * (binomialTwoNumerator (index i) * exponent i)) +
        6 * (weight i * (index i * exponent i)) -
        6 * (weight i * index i ^ 2) := by
    unfold binomialTwoNumerator
    ring
  simp only [second_difference_binomial_three, h, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hindex, hfirst, mul_zero,
    add_zero, sub_zero]


/-- The degree-four convolution of two truncated factors when their
constant and linear coefficients vanish. Replacing the variable in
the second factor by its inverse-coordinate expansion does not change
its quadratic coefficient. -/
theorem degree_four_convolution (A B : Fin 5 → K)
    (hA0 : A 0 = 0) (hA1 : A 1 = 0) (hB0 : B 0 = 0) (hB1 : B 1 = 0) :
    A 0 * B 4 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 + A 4 * B 0 =
      A 2 * B 2 := by
  simp [hA0, hA1, hB0, hB1]

theorem trivial_moment_nonzero (moment lambda card lead : K)
    (hMoment : moment * moment = lambda * card)
    (hScalar : lambda = 2 * lead)
    (hTwo : (2 : K) ≠ 0) (hLead : lead ≠ 0) (hCard : card ≠ 0) :
    moment ≠ 0 := by
  intro h
  have hn : lambda * card ≠ 0 := by
    rw [hScalar]
    exact mul_ne_zero (mul_ne_zero hTwo hLead) hCard
  exact hn (by simpa [h] using hMoment.symm)

/-- The algebraic endgame after local comparison and the Feng moment
identity have been established. The index set includes every chosen
character and, if necessary, its inverse; `cube` selects the characters
actually used by the alternating product. -/
theorem no_residue_table
    (cube : Finset I) (trivial : I) (inv : I → I) (valuation : I → ℕ)
    (sign moment lead : I → K) (L : I → ZMod 5 → K)
    (htrivial : trivial ∈ cube) (hsign : sign trivial = 1)
    (hinv : inv trivial = trivial)
    (hvaluation : ∀ i, valuation i + valuation (inv i) = 4)
    (hsym : ∀ i j, L i j = L (inv i) j)
    (hlinear : ∀ i, valuation i ≠ 2 → secondDifference (L i) = 0)
    (hquadratic : ∀ i, valuation i = 2 →
      secondDifference (L i) = 2 * moment i / lead i)
    (hnonzero : ∀ i, lead i ≠ 0)
    (hzero : ∀ i, i ≠ trivial → valuation i = 2 → moment i * moment (inv i) = 0)
    (hfirst : moment trivial ≠ 0) (htwo : (2 : K) ≠ 0)
    (halt : ∀ j, ∑ i ∈ cube, sign i * L i j = 0) :
    False := by
  have hvanish (i : I) (hi : i ≠ trivial) : secondDifference (L i) = 0 := by
    by_cases hval : valuation i = 2
    · have hvalInv : valuation (inv i) = 2 := by
        have h := hvaluation i
        omega
      have hsame : secondDifference (L i) = secondDifference (L (inv i)) := by
        unfold secondDifference
        rw [hsym i 1, hsym i (-1), hsym i 0]
      rcases mul_eq_zero.mp (hzero i hi hval) with h | h
      · simpa [h] using hquadratic i hval
      · rw [hsame, hquadratic (inv i) hvalInv, h, mul_zero, zero_div]
    · exact hlinear i hval
  have hvalTrivial : valuation trivial = 2 := by
    have h := hvaluation trivial
    rw [hinv] at h
    omega
  have hkeep : secondDifference (L trivial) ≠ 0 := by
    rw [hquadratic trivial hvalTrivial]
    exact div_ne_zero (mul_ne_zero htwo hfirst) (hnonzero trivial)
  have hsum : (∑ i ∈ cube, sign i * secondDifference (L i)) = 0 := by
    have h (i : I) :
        sign i * secondDifference (L i) =
          sign i * L i 1 + sign i * L i (-1) - 2 * (sign i * L i 0) := by
      unfold secondDifference
      ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, halt, mul_zero, add_zero, sub_zero]
  have hsumTrivial :
      (∑ i ∈ cube, sign i * secondDifference (L i)) =
        sign trivial * secondDifference (L trivial) := by
    refine Finset.sum_eq_single trivial ?_ ?_
    · intro i _ hi
      rw [hvanish i hi, mul_zero]
    · exact fun h => (h htrivial).elim
  rw [hsumTrivial, hsign, one_mul] at hsum
  exact hkeep hsum

#print axioms residue_eq_of_inverse_first_order
#print axioms residue_sum_of_product_eq_one
#print axioms index_sum
#print axioms square_index_sum
#print axioms second_difference_binomial_two
#print axioms second_difference_binomial_three
#print axioms centered_cubic_moment
#print axioms degree_four_convolution
#print axioms trivial_moment_nonzero
#print axioms no_residue_table

end SapioMorpheus.Quinary
