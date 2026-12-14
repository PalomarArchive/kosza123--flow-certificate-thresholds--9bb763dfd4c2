module

public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicRingsQ
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryCyclotomic

open CyclotomicRingsQ NumberField

noncomputable section

abbrev conductor (m : ℕ) : ℕ := orderOfSet m.primeFactors
abbrev eta (m : ℕ) : ℂ := etaOf m.primeFactors
abbrev Field (m : ℕ) := IntermediateField.adjoin ℚ ({eta m} : Set ℂ)

theorem conductor_pos (m : ℕ) : 0 < conductor m :=
  orderOfSet_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

instance conductorNeZero (m : ℕ) : NeZero (conductor m) := ⟨(conductor_pos m).ne'⟩

theorem eta_primitive (m : ℕ) (hm : ¬ 5 ∣ m) : IsPrimitiveRoot (eta m) (conductor m) :=
  etaOf_isPrimitiveRoot _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => ne_five_of_mem_primeFactors hm hp)

def fieldRoot (m : ℕ) : Field m :=
  ⟨eta m, IntermediateField.subset_adjoin ℚ ({eta m} : Set ℂ) (Set.mem_singleton _)⟩

theorem fieldRoot_primitive (m : ℕ) (hm : ¬ 5 ∣ m) :
    IsPrimitiveRoot (fieldRoot m) (conductor m) :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp (eta_primitive m hm)

theorem cyclotomic (m : ℕ) (hm : ¬ 5 ∣ m) :
    IsCyclotomicExtension {conductor m} ℚ (Field m) := by
  change IsCyclotomicExtension {conductor m} ℚ
    (IntermediateField.adjoin ℚ ({eta m} : Set ℂ)).toSubalgebra
  have hi : IsIntegral ℚ (eta m) := by
    apply IsIntegral.of_pow (conductor_pos m)
    rw [(eta_primitive m hm).pow_eq_one]
    exact isIntegral_one
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  exact (eta_primitive m hm).adjoin_isCyclotomicExtension ℚ

/-- Identify the concrete coefficient ring with the algebraic integers. -/
def integersEquiv (m : ℕ) (hm : ¬ 5 ∣ m) : B m ≃ₐ[ℤ] 𝓞 (Field m) := by
  letI : IsCyclotomicExtension {conductor m} ℚ (Field m) := cyclotomic m hm
  let C := Algebra.adjoin ℤ ({fieldRoot m} : Set (Field m))
  let v : Field m →ₐ[ℤ] ℂ :=
    (IntermediateField.adjoin ℚ ({eta m} : Set ℂ)).val.restrictScalars ℤ
  letI : IsIntegralClosure C ℤ (Field m) :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (fieldRoot_primitive m hm)
  have heq : C.map v = B m := by
    change (Algebra.adjoin ℤ ({fieldRoot m} : Set (Field m))).map v = B m
    rw [AlgHom.map_adjoin_singleton]
    change Algebra.adjoin ℤ ({eta m} : Set ℂ) = B m
    exact (rootRing_eq_singleton _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (fun _ hp => ne_five_of_mem_primeFactors hm hp)).symm
  exact ((C.equivMapOfInjective v v.injective).trans (Subalgebra.equivOfEq _ _ heq)).symm.trans
    (IsIntegralClosure.equiv ℤ C (Field m) (𝓞 (Field m)))

end
end OAI.CirculantHadamard.QuinaryCyclotomic
