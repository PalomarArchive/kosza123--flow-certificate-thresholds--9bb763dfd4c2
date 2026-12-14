module

/-
Adapted from E3 v1.5 (CyclotomicTorsionE.lean), DOI 10.5281/zenodo.25027793.
Upstream OpenAI math, commit 231fff3d. Apache-2.0. See NOTICE.
-/
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicRingsQ
public import OAI.LinearAlgebra.CirculantHadamard.Kronecker

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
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

theorem BQ_root_of_unity (u : ℕ) (z : CyclotomicRingsQ.B u)
    (hz : ∀ σ : CyclotomicRingsQ.B u →+* ℂ, ‖σ z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  apply finite_adjoin_root_of_unity
    (({CyclotomicRingsQ.zeta5} : Set ℂ) ∪ CyclotomicRingsQ.rho '' (u.primeFactors : Set ℕ))
    ((Set.finite_singleton CyclotomicRingsQ.zeta5).union
      (u.primeFactors.finite_toSet.image CyclotomicRingsQ.rho)) ?_ z hz
  intro ζ hζ
  rcases hζ with hI | ⟨p, hp, rfl⟩
  · have hζI : ζ = CyclotomicRingsQ.zeta5 := Set.mem_singleton_iff.mp hI
    subst ζ
    exact ⟨5, by decide, CyclotomicRingsQ.zeta5_pow_five⟩
  · have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact ⟨p, hprime.pos, CyclotomicRingsQ.rho_pow p hprime.ne_zero⟩

end CirculantHadamard

end OAI
