module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryMoments
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryBridge
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators
open OAI.CirculantHadamard.CyclotomicRingsQ

variable {G : Type*} [Fintype G]

noncomputable def digitCount (f : G → ZMod 5) (d : ZMod 5) : ℕ :=
  (Finset.univ.filter (fun x => f x = d)).card

theorem digitCount_eq_of_root_sum (f : G → ZMod 5)
    (hf : ∑ x, zeta5 ^ (f x).val = 0) (a b : ZMod 5) :
    digitCount f a = digitCount f b := by
  classical
  let e : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have he (i : Fin 5) : (e i).val = i.val := by
    cases i
    rfl
  have hsum : ∑ i : Fin 5, (digitCount f (e i) : ℂ) * zeta5 ^ i.val = 0 := by
    simp_rw [← he]
    rw [Equiv.sum_comp e (fun j => (digitCount f j : ℂ) * zeta5 ^ j.val)]
    have H := Finset.sum_fiberwise Finset.univ f (fun x => zeta5 ^ (f x).val)
    rw [hf] at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (∑ x ∈ Finset.univ with f x = j, zeta5 ^ (f x).val) =
        ∑ x ∈ Finset.univ with f x = j, zeta5 ^ j.val by
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]]
    simp [digitCount, nsmul_eq_mul]
  have heq : ∀ i j : Fin 5, (digitCount f (e i) : ℤ) = (digitCount f (e j) : ℤ) :=
    (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int Nat.prime_five zeta5_isPrimitiveRoot
      (fun i => (digitCount f (e i) : ℤ))).mp (by simpa using hsum)
  have h := heq (e.symm a) (e.symm b)
  simp only [e.apply_symm_apply] at h
  exact_mod_cast h

variable {K : Type*} [Field K] [CharP K 5]

theorem square_sum_zero_of_root_sum (f : G → ZMod 5)
    (hf : ∑ x, zeta5 ^ (f x).val = 0) :
    ∑ x, (digitCast (K := K) (f x)) ^ 2 = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f]
  have H (j : ZMod 5) : (∑ x ∈ Finset.univ with f x = j, (digitCast (K := K) (f x)) ^ 2) =
      (digitCount f 0 : K) * (digitCast (K := K) j)^2 := by
    calc
      _ = ∑ x ∈ Finset.univ with f x = j, (digitCast (K := K) j) ^ 2 :=
        Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
      _ = _ := by
        rw [← digitCount_eq_of_root_sum f hf j 0]
        simp [digitCount, nsmul_eq_mul]
  simp_rw [H]
  rw [← Finset.mul_sum, square_index_sum, mul_zero]

variable [AddCommGroup G]

/-- Feng's constant correlation in characteristic five, derived from an actual
perfect row of fifth roots. The prime cyclotomic polynomial forces balanced
differences at every nonzero shift. -/
theorem feng_correlation (f : G → ZMod 5)
    (hperfect : ∀ s ≠ 0, (∑ x, zeta5 ^ ((f x - f (x - s)).val)) = 0) (s : G) :
    (∑ x, digitCast (K := K) (f x) * digitCast (K := K) (f (x - s))) =
      ∑ x, (digitCast (K := K) (f x)) ^ 2 := by
  by_cases hs : s = 0
  · subst s
    simp [pow_two]
  have hsq := square_sum_zero_of_root_sum (K := K) (fun x => f x - f (x - s)) (hperfect s hs)
  let F : G → K := fun x => digitCast (f x)
  change (∑ x, F x * F (x-s)) = ∑ x, F x ^ 2
  have hshift : (∑ x, F (x-s) ^ 2) = ∑ x, F x ^ 2 :=
    Equiv.sum_comp (Equiv.subRight s) (fun x => F x ^ 2)
  have h2 : (2 : K) ≠ 0 := by
    exact (CharP.cast_eq_zero_iff K 5 2).not.mpr (by decide)
  apply mul_left_cancel₀ h2
  calc
    _ = ∑ x, (F x ^ 2 + F (x-s) ^ 2 - (F x - F (x-s)) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift]
      simp only [map_sub] at hsq
      change (∑ x, (F x - F (x-s)) ^ 2) = 0 at hsq
      rw [hsq, sub_zero, two_mul]

end SapioMorpheus.Quinary
