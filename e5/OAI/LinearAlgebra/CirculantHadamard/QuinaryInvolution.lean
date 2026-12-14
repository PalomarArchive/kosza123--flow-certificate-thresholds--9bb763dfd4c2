module

public import OAI.LinearAlgebra.CirculantHadamard.QuinaryLocalFive
public import Mathlib.FieldTheory.Finite.Basic

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace OAI.CirculantHadamard.QuinaryInvolution

open CyclotomicRingsQ QuinaryCyclotomic QuinaryRamification NumberField
open AlternatingLocalization IsLocalRing PrimeCharacterEvaluationsQ

noncomputable section

def radical (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors, q

theorem radical_coprime_five (m : ℕ) (hm : ¬ 5 ∣ m) : (radical m).Coprime 5 := by
  apply Nat.Coprime.symm
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes Nat.prime_five (Nat.prime_of_mem_primeFactors hq)).mpr
    (ne_five_of_mem_primeFactors hm hq).symm

/-- CRT lift of minus one modulo five and one modulo the squarefree conductor
of the character values. Fermat's congruence gives the first property. -/
def exponent (m : ℕ) : ℕ := 1 + 3 * radical m ^ 4

theorem exponent_mod_five (m : ℕ) (hm : ¬ 5 ∣ m) : exponent m ≡ 4 [MOD 5] := by
  have H := Nat.ModEq.pow_card_sub_one_eq_one Nat.prime_five (radical_coprime_five m hm)
  change radical m ^ 4 ≡ 1 [MOD 5] at H
  exact (Nat.ModEq.refl 1).add (H.mul_left 3)

theorem exponent_mod_q (m q : ℕ) (hq : q ∈ m.primeFactors) : exponent m ≡ 1 [MOD q] := by
  have hdiv : q ∣ radical m := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
  have hz : 3 * radical m ^ 4 ≡ 0 [MOD q] := by
    change 3 * radical m ^ 4 % q = 0 % q
    rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd ((hdiv.pow (by decide : 4 ≠ 0)).mul_left 3)]
  exact (Nat.ModEq.refl 1).add hz

theorem exponent_coprime (m : ℕ) (hm : ¬ 5 ∣ m) :
    (exponent m).Coprime (conductor m) := by
  change (exponent m).Coprime (5 * radical m)
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    apply Nat.prime_five.coprime_iff_not_dvd.mpr
    intro hp
    have H := exponent_mod_five m hm
    change exponent m % 5 = 4 % 5 at H
    rw [Nat.mod_eq_zero_of_dvd hp] at H
    omega
  · unfold exponent
    rw [pow_succ, ← mul_assoc, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _

def action (m : ℕ) (hm : ¬ 5 ∣ m) : B m ≃+* B m := by
  let : IsCyclotomicExtension {conductor m} ℚ (Field m) := cyclotomic m hm
  let : NumberField (Field m) := IsCyclotomicExtension.numberField {conductor m} ℚ _
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod (conductor m) (Field m)).symm
    (ZMod.unitOfCoprime (exponent m) (exponent_coprime m hm))
  exact ((integersEquiv m hm).toRingEquiv.trans
    (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv)).trans
    (integersEquiv m hm).toRingEquiv.symm

theorem action_pow (m : ℕ) (hm : ¬ 5 ∣ m) (x : B m)
    (hx : x ^ conductor m = 1) : action m hm x = x ^ exponent m := by
  let : IsCyclotomicExtension {conductor m} ℚ (Field m) := cyclotomic m hm
  let : NumberField (Field m) := IsCyclotomicExtension.numberField {conductor m} ℚ _
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod (conductor m) (Field m)).symm
    (ZMod.unitOfCoprime (exponent m) (exponent_coprime m hm))
  let e := (integersEquiv m hm).toRingEquiv
  have hp : (e x) ^ conductor m = 1 := by rw [← map_pow, hx, map_one]
  apply e.injective
  change e (e.symm (σ • e x)) = e (x ^ exponent m)
  rw [e.apply_symm_apply, IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq
    (conductor m) (Field m) σ hp]
  simp only [σ, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast, map_pow]
  exact (pow_eq_pow_mod _ hp).symm

theorem action_zeta (m : ℕ) (hm : ¬ 5 ∣ m) :
    action m hm (zetaInB m) = star (zetaInB m) := by
  have hz := zetaInB_primitive m
  rw [action_pow m hm _ ((hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_right 5 _)),
    pow_eq_pow_mod _ hz.pow_eq_one]
  have H : exponent m % 5 = 4 := exponent_mod_five m hm
  rw [H]
  exact Subtype.ext (star_zeta5.symm)

theorem action_root (m : ℕ) (hm : ¬ 5 ∣ m) (q : PrimeComponentsM.PrimeIndex m) :
    action m hm (rhoB m q) = rhoB m q := by
  have hq1 := (Nat.prime_of_mem_primeFactors q.property).one_lt
  have hp := rhoB_pow m q
  have hdiv : q.val ∣ conductor m :=
    (Finset.dvd_prod_of_mem (fun q : ℕ => q) q.property).trans (dvd_mul_left _ 5)
  obtain ⟨c, hc⟩ := hdiv
  have hpow : rhoB m q ^ conductor m = 1 := by rw [hc, pow_mul, hp, one_pow]
  rw [action_pow m hm _ hpow, pow_eq_pow_mod _ hp]
  have H : exponent m % q.val = 1 % q.val := exponent_mod_q m q.val q.property
  rw [H, Nat.mod_eq_of_lt hq1, pow_one]

/-- The selected Galois action is the identity on the residue field at five. -/
theorem action_residue (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) (x : B m) :
    residue (AtMaximal (B m) M) (algebraMap (B m) _ (action m hm x)) =
      residue (AtMaximal (B m) M) (algebraMap (B m) _ x) := by
  let R := AtMaximal (B m) M
  let r : B m →+* ResidueField R := (residue R).comp (algebraMap (B m) R)
  change r (action m hm x) = r x
  rcases x with ⟨x, hx⟩
  refine Algebra.adjoin_induction
    (p := fun b hb => r (action m hm (⟨b,hb⟩ : B m)) = r ⟨b,hb⟩) ?_ ?_ ?_ ?_ hx
  · intro b hb
    rcases hb with (h | ⟨q,hq,rfl⟩)
    · rcases h with rfl
      change r (action m hm (zetaInB m)) = r (zetaInB m)
      have hr : r (zetaInB m) = 1 :=
        residue_root_eq_one M 5 Nat.prime_five h5 _ (zetaInB_primitive m).pow_eq_one
      rw [action_zeta, show star (zetaInB m) = zetaInB m ^ 4 from Subtype.ext star_zeta5,
        map_pow, hr, one_pow]
    · change r (action m hm (rhoB m ⟨q,hq⟩)) = r (rhoB m ⟨q,hq⟩)
      rw [action_root]
  · intro a
    change r (action m hm (a : B m)) = r (a : B m)
    rw [map_intCast]
  · intro a b ha hb Ha Hb
    change r (action m hm ((⟨a,ha⟩ : B m) + ⟨b,hb⟩)) = r ((⟨a,ha⟩ : B m) + ⟨b,hb⟩)
    simp only [map_add, Ha, Hb]
  · intro a b ha hb Ha Hb
    change r (action m hm ((⟨a,ha⟩ : B m) * ⟨b,hb⟩)) = r ((⟨a,ha⟩ : B m) * ⟨b,hb⟩)
    simp only [map_mul, Ha, Hb]

private theorem action_mem (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) (x : B m) :
    action m hm x ∈ M.asIdeal ↔ x ∈ M.asIdeal := by
  let R := AtMaximal (B m) M
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff R M.asIdeal (action m hm x),
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff R M.asIdeal x,
    ← residue_eq_zero_iff, ← residue_eq_zero_iff, action_residue m hm M h5]

theorem action_primeCompl (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) :
    M.asIdeal.primeCompl.map (action m hm).toMonoidHom = M.asIdeal.primeCompl := by
  ext x
  rw [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact fun h => ha ((action_mem m hm M h5 a).mp h)
  · intro hx
    refine ⟨(action m hm).symm x, ?_, (action m hm).apply_symm_apply x⟩
    exact fun h => hx (by simpa using (action_mem m hm M h5 _).mpr h)

/-- The resulting action on the actual localization at each place above five. -/
def localAction (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) :
    AtMaximal (B m) M ≃+* AtMaximal (B m) M :=
  IsLocalization.ringEquivOfRingEquiv _ _ (action m hm) (action_primeCompl m hm M h5)

theorem localAction_algebraMap (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) (x : B m) :
    localAction m hm M h5 (algebraMap (B m) _ x) =
      algebraMap (B m) _ (action m hm x) :=
  IsLocalization.ringEquivOfRingEquiv_eq (action_primeCompl m hm M h5) x

theorem localAction_residue (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) (x : AtMaximal (B m) M) :
    residue _ (localAction m hm M h5 x) = residue _ x := by
  let R := AtMaximal (B m) M
  let r := residue R
  let φ := algebraMap (B m) R
  let σ := localAction m hm M h5
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj M.asIdeal.primeCompl x
  change x * φ b = φ a at hab
  have H := congrArg (r.comp σ.toRingHom) hab
  change r (σ (x * φ b)) = r (σ (φ a)) at H
  rw [map_mul, map_mul] at H
  change r (σ x) * residue R (localAction m hm M h5 (algebraMap (B m) R b)) =
    residue R (localAction m hm M h5 (algebraMap (B m) R a)) at H
  rw [localAction_algebraMap, localAction_algebraMap,
    action_residue m hm M h5, action_residue m hm M h5] at H
  have H' := congrArg r hab
  simp only [map_mul] at H'
  have hb : r (φ b) ≠ 0 := (IsLocalization.map_units R b).map r |>.ne_zero
  exact mul_right_cancel₀ hb (H.trans H'.symm)

theorem local_zeta_mul_star (m : ℕ) (M : MaximalSpectrum (B m)) :
    algebraMap (B m) (AtMaximal (B m) M) (zetaInB m) *
      algebraMap (B m) (AtMaximal (B m) M) (star (zetaInB m)) = 1 := by
  rw [← map_mul, show star (zetaInB m) = zetaInB m ^ 4 from Subtype.ext star_zeta5,
    ← pow_succ', (zetaInB_primitive m).pow_eq_one, map_one]

theorem localAction_t (m : ℕ) (hm : ¬ 5 ∣ m)
    (M : MaximalSpectrum (B m)) (h5 : (5 : B m) ∈ M.asIdeal) :
    localAction m hm M h5 (tLocal m M) = -(tLocal m M) *
      algebraMap (B m) (AtMaximal (B m) M) (star (zetaInB m)) := by
  unfold tLocal tGlobal
  rw [localAction_algebraMap, map_sub, action_zeta, map_one]
  simp only [map_sub, map_one, neg_sub, sub_mul, one_mul, local_zeta_mul_star]

theorem action_character (m : ℕ) (hm5 : ¬ 5 ∣ m) (hm : 0 < m)
    (S : Finset (PrimeComponentsM.PrimeIndex m)) (x : ZMod m) :
    action m hm5 (subsetCharacter m hm S (Multiplicative.ofAdd x)) =
      subsetCharacter m hm S (Multiplicative.ofAdd x) := by
  classical
  simp only [subsetCharacter, rootsCharacter, MonoidHom.finsetProd_apply, map_prod,
    componentCharacter_apply, map_pow, action_root]


end
end OAI.CirculantHadamard.QuinaryInvolution
