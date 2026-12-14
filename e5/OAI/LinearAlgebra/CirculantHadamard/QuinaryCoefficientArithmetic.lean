module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryProjectedMoment
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryDigits

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators

def binom (b a j : ZMod 5) (i : ℕ) : ZMod 5 :=
  ((b.val + a.val * j.val).choose i : ZMod 5)

private theorem c1_diff : ∀ b a j : ZMod 5, binom b a j 1 - binom b a 0 1 = a * j := by
  decide

private theorem c1_zero : ∀ b a : ZMod 5, binom b a 0 1 = b := by decide

private theorem c2_diff : ∀ b a j : ZMod 5,
    binom b a j 2 - binom b a 0 2 = j*(a*b) + chooseFive (a*j) 2 := by decide

private theorem c2_centered : ∀ b a : ZMod 5,
    binom b a 1 2 + binom b a (-1) 2 - 2*binom b a 0 2 = a^2 := by decide

private theorem c3_centered : ∀ b a : ZMod 5,
    binom b a 1 3 + binom b a (-1) 3 - 2*binom b a 0 3 =
      2 * chooseFive a 2 * b + a*b - a^2 := by decide

private theorem c2_zero : ∀ b a : ZMod 5, 2 * binom b a 0 2 = b^2-b := by decide

private theorem choose_zero : ∀ a : ZMod 5, chooseFive a 0 = 1 := by decide
private theorem choose_one : ∀ a : ZMod 5, chooseFive a 1 = a := by decide
private theorem choose_sum_two : ∀ j : ZMod 5, (∑ a : ZMod 5, chooseFive (a*j) 2) = 0 := by decide

variable {E k : Type*} [Fintype E] [AddCommGroup E] [Field k] [CharP k 5]

def digitCoeff (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5)
    (j : ZMod 5) (i : ℕ) : k :=
  ∑ p : ZMod 5 × E, χ (Multiplicative.ofAdd p.2) * digitCast (binom (f p) p.1 j i)

private theorem weighted_index_sum (χ : Multiplicative E →* k) (A : ZMod 5 → k)
    (hA : ∑ a, A a = 0) : (∑ p : ZMod 5 × E, χ (Multiplicative.ofAdd p.2) * A p.1) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hA, mul_zero, Finset.sum_const_zero]

theorem digitCoeff_one_diff (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5) (j : ZMod 5) :
    digitCoeff χ f j 1 - digitCoeff χ f 0 1 = 0 := by
  unfold digitCoeff
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← map_sub, c1_diff, map_mul]
  exact weighted_index_sum χ (fun a => digitCast (K := k) a * digitCast j)
    (by rw [← Finset.sum_mul, index_sum, zero_mul])

theorem digitCoeff_one_zero (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5) :
    digitCoeff χ f 0 1 = digitMoment (characterRow χ f) 0 := by
  unfold digitCoeff digitMoment characterRow
  simp_rw [c1_zero, choose_zero, map_one, one_mul, Fintype.sum_prod_type]

theorem digitCoeff_two_diff (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5) (j : ZMod 5) :
    digitCoeff χ f j 2 - digitCoeff χ f 0 2 = digitCast j * digitMoment (characterRow χ f) 1 := by
  unfold digitCoeff digitMoment characterRow
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← map_sub, c2_diff, choose_one, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have z := weighted_index_sum χ (fun a => digitCast (K := k) (chooseFive (a*j) 2))
    (by rw [← map_sum, choose_sum_two, map_zero])
  rw [z, add_zero, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl fun x _ => by ring

theorem digitCoeff_two_centered (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5) :
    secondDifference (fun j => digitCoeff χ f j 2) = 0 := by
  unfold secondDifference digitCoeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [← mul_assoc, mul_comm (2 : k) (χ _), mul_assoc,
    ← mul_add, ← mul_sub, ← map_ofNat (digitCast (K := k)) (n := 2),
    ← map_mul, ← map_add, ← map_sub, c2_centered, map_pow]
  exact weighted_index_sum χ _ square_index_sum

theorem digitCoeff_three_centered (χ : Multiplicative E →* k) (f : ZMod 5 × E → ZMod 5)
    (hfirst : digitMoment (characterRow χ f) 1 = 0) :
    secondDifference (fun j => digitCoeff χ f j 3) =
      2 * digitMoment (characterRow χ f) 2 := by
  unfold secondDifference digitCoeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [← mul_assoc, mul_comm (2 : k) (χ _), mul_assoc,
    ← mul_add, ← mul_sub, ← map_ofNat (digitCast (K := k)) (n := 2),
    ← map_mul, ← map_add, ← map_sub, c3_centered, map_sub, map_add, map_mul, map_pow,
    map_ofNat, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [weighted_index_sum χ (fun a => (digitCast (K := k) a)^2) square_index_sum, sub_zero]
  have H (i : ℕ) : digitMoment (characterRow χ f) i =
      ∑ p : ZMod 5 × E, χ (Multiplicative.ofAdd p.2) *
        (digitCast (chooseFive p.1 i) * digitCast (f p)) := by
    unfold digitMoment characterRow
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
  rw [H 1] at hfirst
  simp_rw [choose_one] at hfirst
  rw [hfirst, add_zero, H 2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem digitCoeff_two_trivial (f : ZMod 5 × E → ZMod 5)
    (hfirst : digitMoment (characterRow (1 : Multiplicative E →* k) f) 0 = 0) :
    2 * digitCoeff (1 : Multiplicative E →* k) f 0 2 =
      ∑ p : ZMod 5 × E, (digitCast (K := k) (f p)) ^ 2 := by
  unfold digitCoeff
  simp only [MonoidHom.one_apply, one_mul]
  rw [Finset.mul_sum]
  simp_rw [← map_ofNat (digitCast (K := k)) (n := 2), ← map_mul, c2_zero, map_sub, map_pow]
  rw [Finset.sum_sub_distrib]
  have H := digitCoeff_one_zero (1 : Multiplicative E →* k) f
  rw [hfirst] at H
  simp only [digitCoeff, c1_zero, MonoidHom.one_apply, one_mul] at H
  rw [H, sub_zero]

end SapioMorpheus.Quinary
