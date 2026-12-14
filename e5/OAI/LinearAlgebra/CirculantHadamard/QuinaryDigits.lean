module

public import QuinaryResidue
public import Mathlib.Data.Nat.Choose.Basic

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators

section Digits

variable {R : Type*} [CommRing R]

/-- The first four binomial digits, with an explicit ideal-membership
certificate for the omitted terms. -/
theorem binomialThroughThree (t : R) (n : ℕ) :
    ∃ e : R, (1+t)^n =
      1 + t * (n : R) + t^2 * (n.choose 2 : R) + t^3 * (n.choose 3 : R) + t^4 * e := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(n.choose 3 : R) + (1+t)*e, ?_⟩
    rw [pow_succ, he, Nat.choose_succ_succ, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, Nat.cast_add]
    ring

/-- Summing the digit expansion does not require the coefficient ring to
be a domain or the local parameter to be a non-zero divisor. -/
theorem sumBinomialThroughThree {ι : Type*} (s : Finset ι) (w : ι → R)
    (n : ι → ℕ) (t : R) :
    ∃ e : R, (∑ i ∈ s, w i * (1+t)^(n i)) =
      (∑ i ∈ s, w i) +
      t * (∑ i ∈ s, w i * (n i : R)) +
      t^2 * (∑ i ∈ s, w i * ((n i).choose 2 : R)) +
      t^3 * (∑ i ∈ s, w i * ((n i).choose 3 : R)) +
      t^4*e := by
  classical
  choose e he using fun i => binomialThroughThree t (n i)
  refine ⟨∑ i ∈ s, w i * e i, ?_⟩
  calc
    _ = ∑ i ∈ s,
        (w i + t * (w i * (n i : R)) +
         t^2 * (w i * ((n i).choose 2 : R)) +
         t^3 * (w i * ((n i).choose 3 : R)) + t^4 * (w i * e i)) := by
      exact Finset.sum_congr rfl fun i _ => by rw [he i]; ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

end Digits

section Cancellation

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

/-- A residue of a divided difference may be read from its leading
digit when the lower digits have been absorbed into the remainder. -/
theorem residue_divided_difference (res : R →+* k) (t u digit remainder value : R)
    (n : ℕ) (ht : t ≠ 0) (htres : res t = 0) (hu : res u ≠ 0)
    (h : t^n * (u * value) = t^n * (digit + t*remainder)) :
    res value = res digit / res u := by
  have H := congrArg res (mul_left_cancel₀ (pow_ne_zero n ht) h)
  simp only [map_mul, map_add, htres, zero_mul, add_zero] at H
  exact (eq_div_iff hu).mpr (by simpa only [mul_comm] using H)

end Cancellation
end SapioMorpheus.Quinary
