module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryLocalFive
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingField
public import OAI.LinearAlgebra.CirculantHadamard.CyclotomicTorsionQ
public import OAI.LinearAlgebra.CirculantHadamard.ResidueTorsion

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryAlternating

open scoped BigOperators
open CyclotomicRingsQ QuinaryBlocks QuinaryRamification QuinaryEvaluations
open PrimeComponentsM PrimeCharacterEvaluationsQ AlternatingLocalization AlternatingLocalizationQ IsLocalRing

noncomputable section

variable {m : ℕ} [NeZero m] {hm : 0 < m}
variable {h : ProductElem QuinticRing m}
variable (hh : h * CyclicRing.groupStar h = ((5 * m : ℕ) : ProductElem QuinticRing m))

abbrev frac (m : ℕ) := FractionRing (B m)

abbrev cube (m : ℕ) : Finset (PrimeIndex m) := Finset.univ

def ratio (m : ℕ) (hm : 0 < m) (h : ProductElem QuinticRing m)
    (j : Fin 5) (S : Finset (PrimeIndex m)) : frac m :=
  algebraMap _ _ (g m hm h j.val S) / algebraMap _ _ (g m hm h 0 S)

def U (m : ℕ) (hm : 0 < m) (h : ProductElem QuinticRing m) (j : Fin 5) : frac m :=
  alternatingProduct (cube m) (ratio m hm h j)

theorem U_div (j : Fin 5) :
    U m hm h j =
      alternatingProduct (cube m) (fun S => algebraMap _ _ (g m hm h j.val S)) /
      alternatingProduct (cube m) (fun S => algebraMap _ _ (g m hm h 0 S)) := by
  unfold U ratio
  rw [alternatingProduct_div]

include hh in
theorem localRatioFive (hm5 : ¬ 5 ∣ m) (M : MaximalSpectrum (B m))
    (h5 : (5 : B m) ∈ M.asIdeal) (j : Fin 5) (S : Finset (PrimeIndex m)) :
    ∃ v : (AtMaximal (B m) M)ˣ,
      toFraction (frac m) M (v : AtMaximal (B m) M) = ratio m hm h j S ∧
      residue (AtMaximal (B m) M) (v : AtMaximal (B m) M) = 1 := by
  let R := AtMaximal (B m) M
  let toK := (toFraction (frac m) M).toRingHom
  let toUnitsK := toK.toMonoidHom.comp (Units.coeHom R)
  let toResidue := (Units.map (residue R).toMonoidHom)
  obtain ⟨α, u, hu⟩ := QuinaryLocalFive.normalized m hm hm5 h hh M h5 S
  refine ⟨u j / u 0, ?_, ?_⟩
  · have H (i : Fin 5) :
        algebraMap (B m) (frac m) (g m hm h i.val S) =
          toK (tLocal m M) ^ α * toUnitsK (u i) := by
      change _ = toK (tLocal m M) ^ α * toK (u i)
      calc
        _ = toK (algebraMap (B m) R (g m hm h i.val S)) :=
          ((toFraction (frac m) M).commutes _).symm
        _ = _ := by rw [(hu i).1, map_mul, map_pow]
    have ht : toK (tLocal m M) ≠ 0 :=
      (map_ne_zero_iff _ (toFraction_injective (frac m) M)).2 (tLocal_ne_zero m M)
    change toUnitsK (u j / u 0) = _
    rw [map_div, ratio, H j]
    rw [show (0 : ℕ) = (0 : Fin 5).val from rfl, H 0,
      mul_div_mul_left _ _ (pow_ne_zero _ ht)]
  · have hres : toResidue (u j) = toResidue (u 0) :=
      Units.ext (by exact (hu j).2)
    change ((toResidue (u j / u 0) : (ResidueField R)ˣ) : ResidueField R) = 1
    rw [map_div, hres]
    simp

include hh in
theorem localUFive (hm5 : ¬ 5 ∣ m) (M : MaximalSpectrum (B m))
    (h5 : (5 : B m) ∈ M.asIdeal) (j : Fin 5) :
    ∃ v : (AtMaximal (B m) M)ˣ,
      toFraction (frac m) M (v : AtMaximal (B m) M) = U m hm h j ∧
      residue (AtMaximal (B m) M) (v : AtMaximal (B m) M) = 1 := by
  classical
  let R := AtMaximal (B m) M
  choose v hv using fun S => localRatioFive hh hm5 M h5 j S
  let fromUnit : Rˣ →* frac m :=
    (toFraction (frac m) M).toRingHom.toMonoidHom.comp (Units.coeHom R)
  let fromRes : Rˣ →* ResidueField R := (residue R).toMonoidHom.comp (Units.coeHom R)
  refine ⟨alternatingProduct (cube m) v, ?_, ?_⟩
  · change fromUnit _ = _
    rw [map_alternatingProduct, U]
    exact alternatingProduct_congr _ _ _ (fun S _ => (hv S).1)
  · change fromRes _ = 1
    rw [map_alternatingProduct, ← alternatingProduct_one (G := ResidueField R) (cube m)]
    exact alternatingProduct_congr _ _ _ (fun S _ => (hv S).2)

private theorem localDivide (j : Fin 5) (M : MaximalSpectrum (B m))
    {u v : (AtMaximal (B m) M)ˣ}
    (hu : toFraction (frac m) M (u : AtMaximal (B m) M) =
      alternatingProduct (cube m) (fun S => algebraMap _ _ (g m hm h j.val S)))
    (hv : toFraction (frac m) M (v : AtMaximal (B m) M) =
      alternatingProduct (cube m) (fun S => algebraMap _ _ (g m hm h 0 S))) :
    toFraction (frac m) M ((u / v : (AtMaximal (B m) M)ˣ) : AtMaximal (B m) M) =
      U m hm h j := by
  let f : (AtMaximal (B m) M)ˣ →* frac m :=
    (toFraction (frac m) M).toRingHom.toMonoidHom.comp (Units.coeHom _)
  change f (u / v) = _
  rw [map_div, U_div]
  exact congrArg₂ (· / ·) hu hv

include hh in
theorem localUPrime (hm5 : ¬ 5 ∣ m) (q : PrimeIndex m)
    (M : MaximalSpectrum (B m)) (hq : (q.val : B m) ∈ M.asIdeal) (j : Fin 5) :
    ∃ v : (AtMaximal (B m) M)ˣ,
      toFraction (frac m) M (v : AtMaximal (B m) M) = U m hm h j ∧
      residue (AtMaximal (B m) M) (v : AtMaximal (B m) M) = 1 := by
  obtain ⟨u, hu, hru⟩ := AlternatingLocalizationQ.exists_local_unit_alternatingProduct m hm hm5
    (evalPhase m h j.val) (evalPhase_norm m h hh j.val) q M hq
  obtain ⟨v, hv, hrv⟩ := AlternatingLocalizationQ.exists_local_unit_alternatingProduct m hm hm5
    (evalPhase m h 0) (evalPhase_norm m h hh 0) q M hq
  refine ⟨u/v, localDivide j M hu hv, ?_⟩
  let f := Units.map (residue (AtMaximal (B m) M)).toMonoidHom
  have he : f u = f v := Units.ext (hru.trans hrv.symm)
  change (↑(f (u/v)) : ResidueField (AtMaximal (B m) M)) = 1
  rw [map_div, he]
  simp

include hh in
theorem localUAway (M : MaximalSpectrum (B m))
    (havoid : ∀ p ∈ (5*m).primeFactors, (p : B m) ∉ M.asIdeal) (j : Fin 5) :
    ∃ v : (AtMaximal (B m) M)ˣ,
      toFraction (frac m) M (v : AtMaximal (B m) M) = U m hm h j := by
  have norm (i : ℕ) (S : Finset (PrimeIndex m)) :
      g m hm h i S * (star (g m hm h i S) * ((5*m : ℕ) : B m)) =
        ((5*m : ℕ) : B m)^2 := by rw [← mul_assoc, g_norm m hm h hh, sq]
  let get (i : ℕ) := exists_local_unit_away (K := frac m) M (5*m)
    (Nat.mul_ne_zero (by decide) hm.ne') (cube m) (g m hm h i)
    (fun S => star (g m hm h i S) * ((5*m : ℕ) : B m)) (fun S _ => norm i S) havoid
  obtain ⟨u, hu⟩ := get j.val
  obtain ⟨v, hv⟩ := get 0
  exact ⟨u/v, localDivide j M hu hv⟩

include hh in
theorem integralU (hm5 : ¬ 5 ∣ m) (j : Fin 5) :
    ∃ z : B m, algebraMap _ _ z = U m hm h j := by
  apply exists_base_of_localization_images
  intro M
  by_cases h5 : (5 : B m) ∈ M.asIdeal
  · obtain ⟨v, hv, _⟩ := localUFive hh hm5 M h5 j
    exact ⟨v, hv⟩
  by_cases hq : ∃ q : PrimeIndex m, (q.val : B m) ∈ M.asIdeal
  · obtain ⟨q, hq⟩ := hq
    obtain ⟨v, hv, _⟩ := localUPrime hh hm5 q M hq j
    exact ⟨v, hv⟩
  have havoid (p : ℕ) (hp : p ∈ (5*m).primeFactors) : (p : B m) ∉ M.asIdeal := by
    intro hpm
    have hprime := Nat.prime_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with Hp | Hp
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_five).mp Hp
      obtain rfl := hp5
      exact h5 (by exact_mod_cast hpm)
    · exact hq ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hprime, Hp, hm.ne'⟩⟩, hpm⟩
  obtain ⟨v, hv⟩ := localUAway hh M havoid j
  exact ⟨v, hv⟩

include hh in
theorem integralURoot (hm1 : 1 < m) (hm5 : ¬ 5 ∣ m) (j : Fin 5) :
    ∃ z : B m, algebraMap _ _ z = U m hm h j ∧ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  obtain ⟨z, hz⟩ := integralU hh hm5 j
  refine ⟨z, hz, BQ_root_of_unity m z ?_⟩
  intro σ
  obtain ⟨p, hp⟩ := primes_nonempty hm1
  have ht : (cube m).Nonempty := ⟨⟨p,hp⟩, Finset.mem_univ _⟩
  let F : B m →+* frac m := algebraMap _ _
  let f : Finset (PrimeIndex m) → B m := fun S =>
    g m hm h j.val S * star (g m hm h 0 S)
  have hc : F ((5*m : ℕ) : B m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) hm.ne'))
  have H (S : Finset (PrimeIndex m)) : F (f S) = ratio m hm h j S * F ((5*m : ℕ) : B m) := by
    simp only [f, ratio, map_mul]
    rw [← g_norm m hm h hh 0 S, map_mul, ← mul_assoc, div_mul_cancel₀ _]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (g_ne_zero m hm h hh 0 S)
  have hf : F z = alternatingProduct (cube m) (fun S => F (f S)) := by
    rw [hz, U]
    simp_rw [H]
    let c : (frac m)ˣ := Units.mk0 (F ((5*m : ℕ) : B m)) hc
    have hc' : alternatingProduct (cube m) (fun _ => F ((5*m : ℕ) : B m)) = 1 := by
      have h := congrArg (Units.coeHom (frac m)) (alternatingProduct_const (cube m) ht c)
      rw [map_alternatingProduct, map_one] at h
      exact h
    rw [alternatingProduct_mul, hc', mul_one]
  refine norm_hom_integral_alternatingProduct F (IsFractionRing.injective _ _)
    (cube m) ht f z ?_ hf σ
    (Real.sqrt ((5*m : ℕ) : ℝ) * Real.sqrt ((5*m : ℕ) : ℝ))
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))) ?_
  · intro S _
    rw [H]
    exact mul_ne_zero (div_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (g_ne_zero m hm h hh _ _))
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (g_ne_zero m hm h hh _ _))) hc
  · intro S _
    simp only [f, map_mul, map_star_B, norm_mul, norm_star, g]
    rw [subsetEvaluation_map_norm m hm S _ (evalPhase_norm m h hh j.val),
        subsetEvaluation_map_norm m hm S _ (evalPhase_norm m h hh 0)]

private theorem pow_eq_one_at_place {p : ℕ} (hp : p.Prime)
    (M : MaximalSpectrum (B m)) (hpm : (p : B m) ∈ M.asIdeal)
    (z : B m) (j : Fin 5) (hz : algebraMap (B m) (frac m) z = U m hm h j)
    (ht : ∃ n : ℕ, 0 < n ∧ z ^ n = 1)
    (v : (AtMaximal (B m) M)ˣ)
    (hv : toFraction (frac m) M (v : AtMaximal (B m) M) = U m hm h j)
    (hres : residue (AtMaximal (B m) M) (v : AtMaximal (B m) M) = 1) :
    ∃ a : ℕ, U m hm h j ^ (p ^ a) = 1 := by
  letI : CharP (ResidueField (AtMaximal (B m) M)) p := residue_charP M p hp hpm
  let f : B m →+* ResidueField (AtMaximal (B m) M) :=
    (residue _).comp (algebraMap (B m) (AtMaximal (B m) M))
  have hs : f z = 1 := by
    change residue _ (algebraMap (B m) (AtMaximal (B m) M) z) = 1
    rw [local_representative_eq (frac m) M z v (hz.trans hv.symm), hres]
  obtain ⟨a, ha⟩ := exists_prime_power_of_residue_one f z hp hs ht
  exact ⟨a, by simpa only [map_pow, map_one, hz] using
    (congrArg (algebraMap (B m) (frac m)) ha)⟩

include hh in
/-- The alternating quotient attached to an actual quinary group-ring row is one. -/
theorem U_eq_one (hm1 : 1 < m) (hm5 : ¬ 5 ∣ m) (j : Fin 5) : U m hm h j = 1 := by
  obtain ⟨z, hz, ht⟩ := integralURoot hh hm1 hm5 j
  obtain ⟨M, hM, _, h5⟩ :=
    exists_maximal_ideal_over_nat_prime_of_charZero (B m) Nat.prime_five
  obtain ⟨v, hv, hres⟩ := localUFive hh hm5 ⟨M,hM⟩ h5 j
  obtain ⟨a, ha⟩ :=
    pow_eq_one_at_place Nat.prime_five ⟨M,hM⟩ h5 z j hz ht v hv hres
  obtain ⟨q, hq⟩ := primes_nonempty hm1
  have hqprime := prime_of_mem hq
  obtain ⟨Q, hQ, _, hQq⟩ :=
    exists_maximal_ideal_over_nat_prime_of_charZero (B m) hqprime
  obtain ⟨w, hw, hwres⟩ := localUPrime hh hm5 ⟨q,hq⟩ ⟨Q,hQ⟩ hQq j
  obtain ⟨b, hb⟩ :=
    pow_eq_one_at_place hqprime ⟨Q,hQ⟩ hQq z j hz ht w hw hwres
  have hcop := Nat.coprime_pow_primes a b Nat.prime_five hqprime
    (ne_five_of_mem_primeFactors hm5 hq).symm
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  have hd1 : orderOf (U m hm h j) ∣ 1 := by simpa only [hcop.gcd_eq_one] using hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd1)

end
end OAI.CirculantHadamard.QuinaryAlternating
