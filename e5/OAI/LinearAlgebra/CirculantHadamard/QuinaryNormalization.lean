module

public import Mathlib.Tactic.LinearCombination
public import OAI.LinearAlgebra.CirculantHadamard.QuinaryPairedValues

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryNormalization

open scoped BigOperators
open CyclotomicRingsQ QuinaryBlocks IsLocalRing PrimeComponentsM
open QuinaryInvolution QuinaryRamification QuinaryFirstDigit QuinaryPairedValues
open AlternatingLocalization
open SapioMorpheus.Quinary

noncomputable section

variable {m : ℕ} [NeZero m] {M : MaximalSpectrum (B m)}

structure Normalized (M : MaximalSpectrum (B m)) (F : ℕ → B m) where
  α : ℕ
  unit : Fin 5 → (R M)ˣ
  value : ∀ j, algebraMap (B m) (R M) (F j.val) = tLocal m M ^ α * (unit j : R M)
  residue_eq : ∀ j, residue (R M) (unit j : R M) = residue (R M) (unit 0 : R M)

namespace Normalized

variable {F : ℕ → B m}

def ofExists
    (h : ∃ (α : ℕ) (u : Fin 5 → (R M)ˣ), ∀ j,
      algebraMap (B m) (R M) (F j.val) = tLocal m M ^ α * (u j : R M) ∧
        residue (R M) (u j : R M) = residue (R M) (u 0 : R M)) : Normalized M F :=
  ⟨h.choose, h.choose_spec.choose, fun j => (h.choose_spec.choose_spec j).1,
    fun j => (h.choose_spec.choose_spec j).2⟩

def quotient (D : Normalized M F) (j : Fin 5) : (R M)ˣ := D.unit j / D.unit 0

def lead (D : Normalized M F) : k M := residue (R M) (D.unit 0 : R M)

theorem lead_ne_zero (D : Normalized M F) : D.lead ≠ 0 :=
  ((D.unit 0).isUnit.map (residue (R M))).ne_zero

theorem quotient_residue (D : Normalized M F) (j : Fin 5) :
    residue (R M) (D.quotient j : R M) = 1 := by
  let ψ := Units.map (residue (R M)).toMonoidHom
  have H : ψ (D.unit j) = ψ (D.unit 0) := Units.ext (D.residue_eq j)
  change (↑(ψ (D.unit j / D.unit 0)) : k M) = 1
  rw [map_div, H]
  simp

theorem quotient_value (D : Normalized M F) (j : Fin 5) :
    algebraMap (B m) (R M) (F j.val) =
      algebraMap (B m) (R M) (F 0) * (D.quotient j : R M) := by
  have H : (D.unit 0 : R M) * (D.quotient j : R M) = (D.unit j : R M) := by
    have H' : D.unit 0 * D.quotient j = D.unit j := by
      rw [mul_comm, quotient, div_mul_cancel]
    exact congrArg (Units.coeHom (R M)) H'
  rw [D.value j, show (0 : ℕ) = (0 : Fin 5).val from rfl, D.value 0, mul_assoc, H]

theorem quotient_coeff_exists (D : Normalized M F) (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal)
    (j : Fin 5) : ∃ c : R M, (D.quotient j : R M) = 1+tLocal m M*c := by
  have H : (D.quotient j : R M)-1 ∈ maximalIdeal (R M) := by
    apply (residue_eq_zero_iff _).mp
    rw [map_sub, map_one, D.quotient_residue, sub_self]
  rw [maximalIdeal_eq_t m hm5 M h5, Ideal.mem_span_singleton] at H
  obtain ⟨c,hc⟩ := H
  exact ⟨c, by rw [← hc]; ring⟩

def coeff (D : Normalized M F) (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal)
    (j : Fin 5) : R M := (D.quotient_coeff_exists hm5 h5 j).choose

theorem coeff_spec (D : Normalized M F) (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal)
    (j : Fin 5) : (D.quotient j : R M) = 1+tLocal m M*D.coeff hm5 h5 j :=
  (D.quotient_coeff_exists hm5 h5 j).choose_spec

def firstOrder (D : Normalized M F) (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal)
    (j : ZMod 5) : k M := residue (R M) (D.coeff hm5 h5 j)

theorem difference (D : Normalized M F) (hm5 : ¬ 5 ∣ m) (h5 : (5 : B m) ∈ M.asIdeal)
    (j : Fin 5) :
    algebraMap (B m) (R M) (F j.val) - algebraMap (B m) (R M) (F 0) =
      tLocal m M^(D.α+1) * ((D.unit 0 : R M) * D.coeff hm5 h5 j) := by
  rw [D.quotient_value j, D.coeff_spec hm5 h5 j,
    show (0 : ℕ) = (0 : Fin 5).val from rfl, D.value 0, pow_succ]
  ring

end Normalized

variable {hm : 0 < m} {hm5 : ¬ 5 ∣ m} {h5 : (5 : B m) ∈ M.asIdeal}
variable {S : Finset (PrimeIndex m)} {f : ZMod 5 × ZMod m → ZMod 5}

include h5 in
theorem rowSum_residue_zero (b : Bool) (j : ℕ) :
    residue (R M) (algebraMap (B m) (R M) (rowSum hm S b f j)) = 0 := by
  let : CharP (k M) 5 := residue_charP M 5 Nat.prime_five h5
  let ψ : B m →+* k M := (residue (R M)).comp (algebraMap (B m) (R M))
  have hz : ψ (zetaInB m) = 1 :=
    residue_root_eq_one M 5 Nat.prime_five h5 _ (zetaInB_primitive m).pow_eq_one
  change ψ (rowSum hm S b f j) = 0
  simp only [rowSum, map_sum, map_mul, map_pow, hz, one_pow, mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hzero : (5 : k M) = 0 := CharP.cast_eq_zero (k M) 5
  simp [nsmul_eq_mul, hzero]

include h5 in
theorem positive_order (b : Bool) (D : Normalized M (rowSum hm S b f)) : 0 < D.α := by
  by_contra! h
  have ha : D.α = 0 := Nat.eq_zero_of_le_zero h
  have H := congrArg (residue (R M)) (D.value 0)
  rw [rowSum_residue_zero (h5 := h5), ha, pow_zero, one_mul] at H
  exact D.lead_ne_zero H.symm

variable (h : ProductElem QuinticRing m)
variable (hh : h * CyclicRing.groupStar h = ((5*m : ℕ) : ProductElem QuinticRing m))
variable (hf : ∀ a, h.coeff a = quinticZeta5 ^ (f a).val)

include hh hf in
theorem paired_norm (b : Bool) (j : ℕ) :
    algebraMap (B m) (R M) (rowSum hm S b f j) *
      localAction m hm5 M h5 (algebraMap (B m) (R M) (rowSum hm S (!b) f j)) =
      ((5*m : ℕ) : R M) := by
  rw [localAction_algebraMap, action_rowSum, Bool.not_not, ← map_mul,
    rowSum_norm hm hm5 S h hh f hf b j, map_natCast]

include hh hf h5 hm5 in
theorem paired_order (b : Bool) (D : Normalized M (rowSum hm S b f))
    (D' : Normalized M (rowSum hm S (!b) f)) : D.α + D'.α = 4 := by
  let t := tLocal m M
  let σ := localAction m hm5 M h5
  let z := algebraMap (B m) (R M) (star (zetaInB m))
  have hz : IsUnit z :=
    isUnit_iff_dvd_one.mpr ⟨_, by simpa only [mul_comm] using (local_zeta_mul_star m M).symm⟩
  obtain ⟨v,hv⟩ := tLocal_associated_five m hm5 M
  have hv' : t^4 * (v : R M) = 5 := hv
  have hme : IsUnit (m : R M) :=
    coprime_natCast_isUnit M.asIdeal 5 m (Nat.prime_five.coprime_iff_not_dvd.mpr hm5) h5
  have HU : IsUnit ((D.unit 0 : R M) * (-z)^D'.α * σ (D'.unit 0 : R M)) :=
    (((D.unit 0).isUnit).mul (hz.neg.pow _)).mul ((D'.unit 0).isUnit.map σ.toMonoidHom)
  have Hv : IsUnit ((v : R M) * m) := v.isUnit.mul hme
  have hnot (x : R M) (hx : IsUnit x) : ¬ t ∣ x := by
    rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_t m hm5 M h5, mem_maximalIdeal, mem_nonunits_iff]
    exact not_not_intro hx
  refine RamifiedComparison.pow_eq_of_mul_eq (tLocal_ne_zero m M) (hnot _ HU) (hnot _ Hv) ?_
  have H := paired_norm (M := M) (h5 := h5) (S := S) (hm := hm) (hm5 := hm5) h hh hf b 0
  change algebraMap (B m) (R M) (rowSum hm S b f (0 : Fin 5).val) *
    σ (algebraMap (B m) (R M) (rowSum hm S (!b) f (0 : Fin 5).val)) = _ at H
  rw [D.value 0, D'.value 0, map_mul, map_pow] at H
  change t^D.α * ↑(D.unit 0) * (σ t ^ D'.α * σ ↑(D'.unit 0)) = _ at H
  have ht : σ t = t * (-z) := by
    rw [show σ t = _ from localAction_t m hm5 M h5]
    change -t * z = t * -z
    ring
  rw [ht, mul_pow, Nat.cast_mul, Nat.cast_ofNat, ← hv'] at H
  rw [pow_add]
  linear_combination H

include hh hf in
theorem paired_firstOrder (b : Bool) (D : Normalized M (rowSum hm S b f))
    (D' : Normalized M (rowSum hm S (!b) f)) (j : ZMod 5) :
    D.firstOrder hm5 h5 j = D'.firstOrder hm5 h5 j := by
  let t := tLocal m M
  let φ := algebraMap (B m) (R M)
  let r := residue (R M)
  let σ := localAction m hm5 M h5
  let z := φ (star (zetaInB m))
  let c := D.coeff hm5 h5 j
  let c' := D'.coeff hm5 h5 j
  have ht0 : r t = 0 := by
    apply (residue_eq_zero_iff _).mpr
    rw [maximalIdeal_eq_t m hm5 M h5]
    exact Ideal.subset_span (Set.mem_singleton_iff.mpr (show t = tLocal m M from rfl))
  have hz : r z = 1 :=
    residue_root_eq_one M 5 Nat.prime_five h5 _ (by rw [← star_pow, (zetaInB_primitive m).pow_eq_one, star_one])
  have ht : σ t = -t*z := localAction_t m hm5 M h5
  have H0 := paired_norm (M := M) (h5 := h5) (S := S) (hm := hm) (hm5 := hm5) h hh hf b 0
  have Hj := paired_norm (M := M) (h5 := h5) (S := S) (hm := hm) (hm5 := hm5) h hh hf b j.val
  change φ (rowSum hm S b f j.val) * σ (φ (rowSum hm S (!b) f j.val)) = _ at Hj
  change φ (rowSum hm S b f 0) * σ (φ (rowSum hm S (!b) f 0)) = _ at H0
  have E := D.quotient_value (show Fin 5 from j)
  have E' := D'.quotient_value (show Fin 5 from j)
  change φ (rowSum hm S b f j.val) = _ at E
  change φ (rowSum hm S (!b) f j.val) = _ at E'
  rw [E, E', map_mul] at Hj
  have H : (D.quotient j : R M) * σ (D'.quotient j : R M) = 1 := by
    apply mul_left_cancel₀ (a := ((5*m : ℕ) : R M))
    · have hne : ((5*m : ℕ) : B m) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) hm.ne')
      have hi := IsLocalization.injective (R M) M.asIdeal.primeCompl_le_nonZeroDivisors
      simpa only [φ, map_natCast] using (map_ne_zero_iff φ hi).mpr hne
    rw [mul_one, ← H0]
    linear_combination Hj - H0
  rw [D.coeff_spec hm5 h5 (show Fin 5 from j), D'.coeff_spec hm5 h5 (show Fin 5 from j),
    map_add, map_one, map_mul] at H
  change (1+t*c)*(1+σ t*σ c') = 1 at H
  rw [ht] at H
  have H' : t*(c-z*σ c'-t*c*z*σ c') = t*0 := by linear_combination H
  have Hres := congrArg r (mul_left_cancel₀ (tLocal_ne_zero m M) H')
  simp only [map_sub, map_mul, ht0, hz, zero_mul, one_mul, sub_zero, map_zero] at Hres
  change r c - residue (R M) (localAction m hm5 M h5 c') = 0 at Hres
  rw [localAction_residue] at Hres
  exact sub_eq_zero.mp Hres

end
end OAI.CirculantHadamard.QuinaryNormalization
