module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  Derived from OpenAI file AlternatingTorsion.lean by systematic modification,
  via an intermediate copy with small hand-written proof adjustments.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingField
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingLocalizationE
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicTorsionE
public import OAI.LinearAlgebra.CirculantHadamard.PrimeCharacterEvaluationsE
public import OAI.LinearAlgebra.CirculantHadamard.ResidueTorsion

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

/-!
# Over the Eisenstein ring the alternating product has torsion prime to 3

The index is the full set of prime divisors of u. The local comparison and
all-maximal-ideal argument are applied to the actual partial evaluations of
the given constant-norm group-ring element. No edge-comparison, integrality,
complex-norm, or torsion conclusion is assumed.
-/

noncomputable section

namespace CirculantHadamard.TernaryNorm

open CyclotomicRingsE PrimeComponentsM PrimeCharacterEvaluationsE
open AlternatingLocalization AlternatingLocalizationE

/-- The single fixed field element used for every prime-direction comparison. -/
abbrev alternatingValue (u : ℕ) (hu : 0 < u)
    (x : CyclicRing.Elem EisensteinRing (u)) : FractionRing (B u) :=
  alternatingProduct (Finset.univ : Finset (PrimeIndex u))
    (fun S => algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu S x))

/-- Denominator removal and all complex homomorphisms are discharged for the
actual character values before invoking Kronecker's criterion. -/
theorem exists_integral_alternating_root_of_unity (u : ℕ) [NeZero (u)]
    (hu : 1 < u) (hu3 : ¬ 3 ∣ u) (x : CyclicRing.Elem EisensteinRing (u))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u) ((u : ℕ) : EisensteinRing)) :
    ∃ z : B u,
      algebraMap (B u) (FractionRing (B u)) z =
        alternatingValue u (lt_trans Nat.zero_lt_one hu) x ∧
      ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  classical
  let hu0 : 0 < u := lt_trans Nat.zero_lt_one hu
  obtain ⟨z, hz⟩ := exists_integral_alternatingProduct u hu0 hu3 x hx
  refine ⟨z, hz, BE_root_of_unity u z ?_⟩
  intro σ
  have ht : (Finset.univ : Finset (PrimeIndex u)).Nonempty := by
    obtain ⟨p, hp⟩ := primes_nonempty hu
    exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩
  have hne : ∀ S ⊆ (Finset.univ : Finset (PrimeIndex u)),
      algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu0 S x) ≠ 0 := by
    intro S _ hS
    apply subsetEvaluation_ne_zero u hu0 S x hx
    apply IsFractionRing.injective (B u) (FractionRing (B u))
    simpa only [map_zero] using hS
  exact norm_hom_integral_alternatingProduct
    (algebraMap (B u) (FractionRing (B u)))
    (IsFractionRing.injective (B u) (FractionRing (B u)))
    Finset.univ ht (fun S => subsetEvaluation u hu0 S x) z hne hz σ (Real.sqrt (u : ℝ))
    (Real.sqrt_pos.mpr (by exact_mod_cast hu0)) (fun S _ => subsetEvaluation_map_norm u hu0 S x hx σ)

/-- The same alternating product is killed by a power of every actual prime
dividing u. The maximal ideal and characteristic-p residue field are built
from the concrete integral coefficient ring. -/
theorem alternatingProduct_prime_power_torsion (u : ℕ) [NeZero (u)]
    (hu : 1 < u) (hu3 : ¬ 3 ∣ u) (x : CyclicRing.Elem EisensteinRing (u))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u) ((u : ℕ) : EisensteinRing))
    (p : PrimeIndex u) :
    ∃ a : ℕ, (alternatingValue u (lt_trans Nat.zero_lt_one hu) x) ^ (p.val ^ a) = 1 := by
  classical
  let hu0 : 0 < u := lt_trans Nat.zero_lt_one hu
  obtain ⟨z, hz, hfinite⟩ := exists_integral_alternating_root_of_unity u hu hu3 x hx
  have hp : p.val.Prime := prime_of_mem p.property
  obtain ⟨m, hm, _, hpm⟩ := exists_maximal_ideal_over_nat_prime_of_charZero (B u) hp
  let M : MaximalSpectrum (B u) := ⟨m, hm⟩
  let : Algebra (B u) (AtMaximal (B u) M) := BE_local_algebra u M
  obtain ⟨v, hv, hvres⟩ :=
    exists_local_unit_alternatingProduct u hu0 hu3 x hx p M hpm
  have hlocal : algebraMap (B u) (AtMaximal (B u) M) z =
      (v : AtMaximal (B u) M) :=
    local_representative_eq (FractionRing (B u)) M z v (hz.trans hv.symm)
  let : CharP (IsLocalRing.ResidueField (AtMaximal (B u) M)) p.val :=
    residue_charP M p.val hp hpm
  let f : B u →+* IsLocalRing.ResidueField (AtMaximal (B u) M) :=
    (IsLocalRing.residue (AtMaximal (B u) M)).comp
      (algebraMap (B u) (AtMaximal (B u) M))
  have hres : f z = 1 := by
    change IsLocalRing.residue (AtMaximal (B u) M)
      (algebraMap (B u) (AtMaximal (B u) M) z) = 1
    rw [hlocal]
    exact hvres
  obtain ⟨a, ha⟩ := exists_prime_power_of_residue_one f z hp hres hfinite
  refine ⟨a, ?_⟩
  have h := congrArg (algebraMap (B u) (FractionRing (B u))) ha
  simpa only [map_pow, map_one, hz] using h

/-- The actual subset-character product has a positive torsion exponent prime to 3.
The norm `u` may be even. -/
theorem alternatingProduct_torsion_prime_to_three (u : ℕ) [NeZero (u)]
    (hu : 1 < u) (hu3 : ¬ 3 ∣ u) (x : CyclicRing.Elem EisensteinRing (u))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u) ((u : ℕ) : EisensteinRing)) :
    ∃ m : ℕ, 0 < m ∧ ¬ 3 ∣ m ∧
      (alternatingValue u (lt_trans Nat.zero_lt_one hu) x) ^ m = 1 := by
  classical
  have hx' : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u) ((u : ℕ) : EisensteinRing) := by
    simpa only [Nat.cast_pow] using hx
  obtain ⟨p, hp⟩ := primes_nonempty hu
  obtain ⟨a, ha⟩ := alternatingProduct_prime_power_torsion u hu hu3 x hx' ⟨p, hp⟩
  exact ⟨p ^ a, pow_pos (prime_of_mem hp).pos _, fun h => ne_three_of_mem_primeFactors hu3 hp
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime_of_mem hp)).mp
      (Nat.prime_three.dvd_of_dvd_pow h)).symm, ha⟩

/-- With two distinct prime directions the single fixed product is one. -/
theorem alternatingProduct_eq_one_of_two_primes (u : ℕ) [NeZero (u)]
    (hu : 1 < u) (hu3 : ¬ 3 ∣ u) (x : CyclicRing.Elem EisensteinRing (u))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u) ((u : ℕ) : EisensteinRing))
    (p q : PrimeIndex u) (hpq : p ≠ q) :
    alternatingValue u (lt_trans Nat.zero_lt_one hu) x = 1 := by
  obtain ⟨a, ha⟩ := alternatingProduct_prime_power_torsion u hu hu3 x hx p
  obtain ⟨b, hb⟩ := alternatingProduct_prime_power_torsion u hu hu3 x hx q
  have hcop : Nat.Coprime (p.val ^ a) (q.val ^ b) :=
    Nat.coprime_pow_primes a b (prime_of_mem p.property) (prime_of_mem q.property)
      (fun h => hpq (Subtype.ext h))
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  have hd1 : orderOf (alternatingValue u (lt_trans Nat.zero_lt_one hu) x) ∣ 1 := by
    simpa only [hcop.gcd_eq_one] using hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd1)

end CirculantHadamard.TernaryNorm

end

end OAI
