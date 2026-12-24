module

/-
  Modified or added on 2026-12-09 by Filip Majchrzak (SAPIO MORPHEUS project).
  Derived from OpenAI file CyclotomicTorsion.lean by systematic modification.
  OpenAI originals: https://github.com/openai/math, commit 231fff3d, directory lean/.
  Licensed under the Apache License, Version 2.0; see LICENSE and NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicRingsE
public import OAI.LinearAlgebra.CirculantHadamard.Kronecker

/- Module port for E3, December 2026. Provenance in NOTICE. -/
@[expose] public section


namespace OAI

/-!
# Kronecker's criterion in the actual alternating coefficient ring

The finite generator and root-of-unity hypotheses are discharged for the
literal ring `B u = ℤ[omega, rho_p : p ∣ u]`. The modulus-one hypothesis follows
for alternating products by clearing the actual product denominator and
evaluating the norm identities.
-/

namespace CirculantHadamard

theorem BE_root_of_unity (u : ℕ) (z : CyclotomicRingsE.B u)
    (hz : ∀ σ : CyclotomicRingsE.B u →+* ℂ, ‖σ z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  apply finite_adjoin_root_of_unity
    (({CyclotomicRingsE.omega} : Set ℂ) ∪ CyclotomicRingsE.rho '' (u.primeFactors : Set ℕ))
    ((Set.finite_singleton CyclotomicRingsE.omega).union
      (u.primeFactors.finite_toSet.image CyclotomicRingsE.rho)) ?_ z hz
  intro ζ hζ
  rcases hζ with hI | ⟨p, hp, rfl⟩
  · have hζI : ζ = CyclotomicRingsE.omega := Set.mem_singleton_iff.mp hI
    subst ζ
    exact ⟨3, by decide, CyclotomicRingsE.omega_pow_three⟩
  · have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact ⟨p, hprime.pos, CyclotomicRingsE.rho_pow p hprime.ne_zero⟩

end CirculantHadamard

end OAI
