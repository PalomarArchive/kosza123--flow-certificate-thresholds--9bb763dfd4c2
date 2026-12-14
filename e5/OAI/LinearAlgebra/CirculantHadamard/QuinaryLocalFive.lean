module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryEvaluations

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryLocalFive

open scoped BigOperators
open CyclotomicRingsQ QuinaryBlocks QuinaryRamification QuinaryEvaluations
open PrimeComponentsM AlternatingLocalization IsLocalRing

noncomputable section

private theorem unitsOfExactPowers {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (t : R) (ht : t ≠ 0) (hspan : maximalIdeal R = Ideal.span {t})
    (α : ℕ) (f : Fin 5 → R)
    (hhj : ∀ j, t ^ α ∣ f j ∧ ¬ t ^ (α+1) ∣ f j ∧ t ^ (α+1) ∣ f j - f 0) :
    ∃ u : Fin 5 → Rˣ, ∀ j,
      f j = t ^ α * (u j : R) ∧ residue R (u j : R) = residue R (u 0 : R) := by
  have hu (j : Fin 5) : ∃ v : Rˣ, f j = t ^ α * (v : R) := by
    obtain ⟨q,hq⟩ := (hhj j).1
    have hqu : IsUnit q := by
      by_contra hn
      have hqmem : q ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hn
      rw [hspan, Ideal.mem_span_singleton] at hqmem
      obtain ⟨v,hv⟩ := hqmem
      have hbad : t ^ (α + 1) ∣ f j :=
        ⟨v, by rw [hq, hv, pow_succ, mul_assoc]⟩
      exact (hhj j).2.1 hbad
    exact ⟨hqu.unit, by simpa only [IsUnit.unit_spec] using hq⟩
  choose v hv using hu
  refine ⟨v, fun j => ⟨hv j, ?_⟩⟩
  obtain ⟨d,hd⟩ := (hhj j).2.2
  have hd' : t ^ α * ((v j : R) - (v 0 : R)) = t ^ α * (t * d) := by
    rw [mul_sub, ← hv j, ← hv 0, ← mul_assoc, ← pow_succ]
    exact hd
  have hdiff := mul_left_cancel₀ (pow_ne_zero _ ht) hd'
  have htres : residue R t = 0 := (residue_eq_zero_iff t).mpr
    (by rw [hspan]; exact Ideal.subset_span (by simp))
  have final := congrArg (residue R) hdiff
  simpa only [map_sub, map_mul, htres, zero_mul, sub_eq_zero] using final


set_option maxHeartbeats 1000000 in
/-- Lemma A for any coefficient-weighted sum with the known scalar norm. -/
theorem normalizedSum (m : ℕ) (hm5 : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal)
    {A : Type*} [Fintype A] (c r : A → B m) (hr : ∀ a, r a ^ 5 = 1)
    (f : ℕ → B m) (hexp' : ∀ j, f j = ∑ a, c a * (r a) ^ j)
    (hnorm : ∀ j, f j * star (f j) = ((5*m : ℕ) : B m)) :
    ∃ (α : ℕ) (u : Fin 5 → (AtMaximal (B m) M)ˣ), ∀ j,
      algebraMap _ _ (f j.val) = tLocal m M ^ α * (u j : AtMaximal (B m) M) ∧
      residue (AtMaximal (B m) M) (u j : AtMaximal (B m) M) =
        residue (AtMaximal (B m) M) (u 0 : AtMaximal (B m) M) := by
  classical
  let R := AtMaximal (B m) M
  let φ : B m →+* R := algebraMap (B m) R
  let t : R := tLocal m M
  have ht : t ≠ 0 := tLocal_ne_zero m M
  have hspan : maximalIdeal R = Ideal.span {t} := maximalIdeal_eq_t m hm5 M h5
  have hmax : (Ideal.span {t}).IsMaximal := hspan ▸ maximalIdeal.isMaximal R
  have hexp (j : ℕ) : (∑ a, φ (c a) * (φ (r a)) ^ j) = φ (f j) := by
    simp only [hexp', map_sum, map_mul, map_pow]
  have hexpStar (j : ℕ) : (∑ a, φ (star (c a)) * (φ (star (r a))) ^ j) = φ (star (f j)) := by
    rw [hexp', star_sum, map_sum]
    simp only [star_mul, star_pow, map_mul, map_pow, mul_comm]
  have hroot (x : B m) (hx : x ^ 5 = 1) : t ∣ φ x - 1 := by
    rw [← Ideal.mem_span_singleton, ← hspan]
    apply (residue_eq_zero_iff (φ x - 1)).mp
    rw [map_sub, map_one, sub_eq_zero]
    exact residue_root_eq_one M 5 Nat.prime_five h5 x hx
  have hsr (a : A) : (star (r a)) ^ 5 = 1 := by
    rw [← star_pow, hr, star_one]
  obtain ⟨w, hw⟩ := tLocal_associated_five m hm5 M
  have hw' : t ^ 4 * (w : R) = 5 := hw
  have hpy : t ∣ (5 : R) := ⟨t ^ 3 * (w : R), by rw [← hw']; ring⟩
  have hmUnit : IsUnit (m : R) :=
    coprime_natCast_isUnit M.asIdeal 5 m (Nat.prime_five.coprime_iff_not_dvd.mpr hm5) h5
  let ν : R := (w : R) * m
  have hν : ¬ t ∣ ν := by
    rw [← Ideal.mem_span_singleton, ← hspan, mem_maximalIdeal, mem_nonunits_iff]
    exact not_not_intro (w.isUnit.mul hmUnit)
  have hprod (j : ℕ) :
      (∑ a, φ (c a) * (φ (r a)) ^ j) * (∑ a, φ (star (c a)) * (φ (star (r a))) ^ j)
        = t ^ (5 - 1) * ν := by
    rw [hexp, hexpStar, ← map_mul, hnorm]
    simp only [ν, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast]
    change (5 : R) * (m : R) = t ^ 4 * ((w : R) * m)
    rw [← mul_assoc, hw']
  obtain ⟨α, ha⟩ := RamifiedComparison.ramified_comparison_core 5 Nat.prime_five t ht
    hmax hpy Finset.univ Finset.univ (fun a => φ (c a)) (fun a => φ (r a))
    (fun a => φ (star (c a))) (fun a => φ (star (r a)))
    (fun a _ => hroot (r a) (hr a)) (fun a _ => hroot (star (r a)) (hsr a))
    ν hν (fun j _ => hprod j)
  have hhj (j : Fin 5) : t ^ α ∣ φ (f j.val) ∧ ¬ t ^ (α+1) ∣ φ (f j.val) ∧
      t ^ (α+1) ∣ φ (f j.val) - φ (f 0) := by
    simpa only [hexp] using ha j.val j.isLt
  obtain ⟨u, hu⟩ := unitsOfExactPowers t ht hspan α (fun j => φ (f j.val)) hhj
  exact ⟨α, u, hu⟩

/-- Lemma A for the actual subset evaluations at a place above five. -/
theorem normalized (m : ℕ) [NeZero m] (hm : 0 < m) (hm5 : ¬ 5 ∣ m)
    (h : ProductElem QuinticRing m)
    (hh : h * CyclicRing.groupStar h = ((5 * m : ℕ) : ProductElem QuinticRing m))
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal)
    (S : Finset (PrimeIndex m)) :
    ∃ (α : ℕ) (u : Fin 5 → (AtMaximal (B m) M)ˣ), ∀ j,
      algebraMap _ _ (g m hm h j.val S) = tLocal m M ^ α * (u j : AtMaximal (B m) M) ∧
      residue (AtMaximal (B m) M) (u j : AtMaximal (B m) M) =
        residue (AtMaximal (B m) M) (u 0 : AtMaximal (B m) M) := by
  refine normalizedSum m hm5 M h5
    (fun a : ZMod 5 × ZMod m => quinticToB m (h.coeff a) *
      PrimeCharacterEvaluationsQ.subsetCharacter m hm S (Multiplicative.ofAdd a.2))
    (fun a => zetaInB m ^ a.1.val) (fun a => ?_) (fun j => g m hm h j S)
    (fun j => g_sum m hm h j S) (fun j => g_norm m hm h hh j S)
  rw [← pow_mul, mul_comm, pow_mul, (zetaInB_primitive m).pow_eq_one, one_pow]

end
end OAI.CirculantHadamard.QuinaryLocalFive
