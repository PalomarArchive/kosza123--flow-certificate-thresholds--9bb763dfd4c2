module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryBridge
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryWitness

open scoped BigOperators
open CyclotomicRingsQ

noncomputable section

/-- The order-five character of the additive group of ZMod 5. -/
def phase (a : ZMod 5) : ℂ :=
  CyclicPolynomial.powerCharacter 5 zeta5 zeta5_pow_five (Multiplicative.ofAdd a)

theorem phase_add (a b : ZMod 5) : phase (a + b) = phase a * phase b :=
  map_mul (CyclicPolynomial.powerCharacter 5 zeta5 zeta5_pow_five)
    (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

theorem phase_zero : phase 0 = 1 :=
  map_one (CyclicPolynomial.powerCharacter 5 zeta5 zeta5_pow_five)

theorem phase_pow (a : ZMod 5) : phase a ^ 5 = 1 := by
  change (zeta5 ^ a.val) ^ 5 = 1
  rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]

theorem star_phase (a : ZMod 5) : star (phase a) = phase (-a) := by
  have hn := Complex.norm_eq_one_of_pow_eq_one (phase_pow a) (by decide)
  have hc : phase a * star (phase a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hn]
    norm_num
  have ha : phase a ≠ 0 := by
    intro h
    simpa [h] using phase_pow a
  apply mul_left_cancel₀ ha
  rw [hc, ← phase_add, add_neg_cancel, phase_zero]

theorem sum_phase : ∑ a : ZMod 5, phase a = 0 := by
  change ∑ a : Fin 5, zeta5 ^ a.val = 0
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul zeta5 5
  rw [zeta5_pow_five, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right
    (sub_ne_zero.mpr (zeta5_isPrimitiveRoot.ne_one (by decide)))

/-- The quadratic-phase row a ↦ ζ^(a²) in the order-five case. -/
def quadraticRow (a : ZMod 5) : ℂ := phase (a ^ 2)

theorem quadraticRow_pow (a : ZMod 5) : quadraticRow a ^ 5 = 1 := phase_pow _

theorem quadraticRow_correlation (s : ZMod 5) (hs : s ≠ 0) :
    ∑ a : ZMod 5, quadraticRow (a + s) * star (quadraticRow a) = 0 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have htwo : (2 : ZMod 5) ≠ 0 := by decide
  have hmul := mul_ne_zero htwo hs
  have hlinear : ∑ a : ZMod 5, phase ((2 * s) * a) = 0 := by
    simpa only [Equiv.mulLeft₀_apply] using
      (Equiv.sum_comp (Equiv.mulLeft₀ (2 * s) hmul) phase).trans sum_phase
  calc
    (∑ a : ZMod 5, quadraticRow (a + s) * star (quadraticRow a)) =
        ∑ a : ZMod 5, phase (s ^ 2) * phase ((2 * s) * a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [quadraticRow, star_phase, ← phase_add]
      congr 1
      ring
    _ = 0 := by rw [← Finset.mul_sum, hlinear, mul_zero]

theorem perfect_quinary_sequence_length_five :
    ∃ f : ZMod (5 * 1) → ℂ, (∀ a, f a ^ 5 = 1) ∧
      ∀ s : ZMod (5 * 1), s ≠ 0 → ∑ a, f (a + s) * star (f a) = 0 :=
  ⟨quadraticRow, quadraticRow_pow, quadraticRow_correlation⟩

end
end OAI.CirculantHadamard.QuinaryWitness
