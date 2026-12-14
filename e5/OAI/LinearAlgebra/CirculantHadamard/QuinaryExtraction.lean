module

public import Mathlib.Tactic.LinearCombination
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryDigits

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

section

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable (res : R →+* k) (t : R) (ht : t ≠ 0) (ht0 : res t = 0)

include ht ht0 in
/-- If the constant term has order at least four, a value of order two has
zero linear coefficient in the residue field. -/
theorem first_coeff_zero (c0 c1 c2 c3 e u : R)
    (hc0 : t^4 ∣ c0)
    (hg : t^2*u = c0 + t*c1 + t^2*c2 + t^3*c3 + t^4*e) :
    res c1 = 0 := by
  obtain ⟨v,hv⟩ := hc0
  have H : t*(t*u) = t*(c1 + t*(c2+t*c3+t^2*(v+e))) := by
    rw [hv] at hg
    linear_combination hg
  have H' := congrArg res (mul_left_cancel₀ ht H)
  simp only [map_mul, map_add, ht0, zero_mul, add_zero, map_pow, zero_pow (by decide : 2 ≠ 0)] at H'
  exact H'.symm

include ht ht0 in
/-- After lower coefficients have order at least four, the coefficient of
degree two reads off the leading digit. -/
theorem second_coeff_eq (c0 c1 c2 c3 e u : R)
    (hc0 : t^4 ∣ c0) (hc1 : t^4 ∣ c1)
    (hg : t^2*u = c0 + t*c1 + t^2*c2 + t^3*c3 + t^4*e) :
    res u = res c2 := by
  obtain ⟨v,hv⟩ := hc0
  obtain ⟨w,hw⟩ := hc1
  have H : t^2*u = t^2*(c2+t*(c3+t*(v+t*w+e))) := by
    rw [hv,hw] at hg
    linear_combination hg
  have H' := congrArg res (mul_left_cancel₀ (pow_ne_zero _ ht) H)
  simpa only [map_add, map_mul, ht0, zero_mul, add_zero] using H'

include ht ht0 in
/-- The order-two quotient reads the residue of the second coefficient
when the linear coefficient already has order four. -/
theorem quotient_at_two (c1 c2 c3 e u v : R)
    (hc1 : t^4 ∣ c1) (hu : res u ≠ 0)
    (hg : t^2*(u*v) = t*c1 + t^2*c2 + t^3*c3 + t^4*e) :
    res v = res c2 / res u := by
  obtain ⟨w,hw⟩ := hc1
  apply residue_divided_difference res t u c2 (c3+t*(t*w+e)) v 2 ht ht0 hu
  rw [hw] at hg
  linear_combination hg

include ht ht0 in
/-- An order-three difference forces the degree-two residue to vanish when
the linear term already has order four. -/
theorem second_coeff_zero (c1 c2 c3 e u : R)
    (hc1 : t^4 ∣ c1)
    (hg : t^3*u = t*c1 + t^2*c2 + t^3*c3 + t^4*e) :
    res c2 = 0 := by
  obtain ⟨w,hw⟩ := hc1
  have H : t^2*(t*u) = t^2*(c2+t*(c3+t*(t*w+e))) := by
    rw [hw] at hg
    linear_combination hg
  have H' := congrArg res (mul_left_cancel₀ (pow_ne_zero _ ht) H)
  simp only [map_mul, map_add, ht0, zero_mul, add_zero] at H'
  exact H'.symm

include ht ht0 in
/-- The order-three quotient reads the residue of the cubic term. -/
theorem quotient_at_three (c1 c2 c3 e u v : R)
    (hc1 : t^4 ∣ c1) (hc2 : t^4 ∣ c2) (hu : res u ≠ 0)
    (hg : t^3*(u*v) = t*c1 + t^2*c2 + t^3*c3 + t^4*e) :
    res v = res c3 / res u := by
  obtain ⟨w,hw⟩ := hc1
  obtain ⟨q,hq⟩ := hc2
  apply residue_divided_difference res t u c3 (t*w+t^2*q+e) v 3 ht ht0 hu
  rw [hw,hq] at hg
  linear_combination hg

end
end SapioMorpheus.Quinary
