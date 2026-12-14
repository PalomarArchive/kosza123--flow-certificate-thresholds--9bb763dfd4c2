module

public import QuinaryResidue
public import OAI.LinearAlgebra.CirculantHadamard.AlternatingProducts

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


namespace SapioMorpheus.Quinary

open scoped BigOperators
open OAI.CirculantHadamard

section

variable {J : Type*} [DecidableEq J] {k : Type*} [Field k]

private def TableIndex (J : Type*) :=
  {i : Finset J × Bool // i.1 = ∅ → i.2 = false}

private def cubeIndex : Finset J ↪ TableIndex J where
  toFun S := ⟨(S,false), fun _ => rfl⟩
  inj' := fun {_ _} h => congrArg (fun i : TableIndex J => i.val.1) h

private def flipIndex (i : TableIndex J) : TableIndex J :=
  if h : i.val.1.card = 0 then i else
    ⟨(i.val.1,!i.val.2), fun h' => h (Finset.card_eq_zero.mpr h') |>.elim⟩

private theorem flip_empty (i : TableIndex J) (h : i.val.1 = ∅) : flipIndex i = i :=
  dif_pos (Finset.card_eq_zero.mpr h)

private theorem flip_nonempty (i : TableIndex J) (h : i.val.1 ≠ ∅) :
    flipIndex i = ⟨(i.val.1,!i.val.2), fun h' => (h h').elim⟩ :=
  dif_neg (fun hc => h (Finset.card_eq_zero.mp hc))

/-- Feed the subset characters and their inverses into the E5 residue table.
The empty subset is its own inverse and occurs only once. -/
theorem no_paired_subset_table (T : Finset J)
    (A : Finset J → Bool → ℕ) (M U : Finset J → Bool → k)
    (L : Finset J → Bool → ZMod 5 → k)
    (htriv : A ∅ false = A ∅ true)
    (hpair : ∀ S, A S false + A S true = 4)
    (hsym : ∀ S, L S false = L S true)
    (hlinear : ∀ S b, A S b ≠ 2 → secondDifference (L S b) = 0)
    (hquad : ∀ S b, A S b = 2 →
      secondDifference (L S b) = 2 * M S b / U S b)
    (hlead : ∀ S b, U S b ≠ 0)
    (hzero : ∀ S ≠ ∅, A S false = 2 → M S false * M S true = 0)
    (hfirst : M ∅ false ≠ 0) (htwo : (2 : k) ≠ 0)
    (halt : ∀ j, ∑ S ∈ T.powerset, (subsetSign S : k) * L S false j = 0) : False := by
  refine no_residue_table (T.powerset.map cubeIndex) (cubeIndex ∅) flipIndex
    (fun i => A i.val.1 i.val.2) (fun i => (subsetSign i.val.1 : k))
    (fun i => M i.val.1 i.val.2) (fun i => U i.val.1 i.val.2)
    (fun i => L i.val.1 i.val.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfirst htwo ?_
  · exact Finset.mem_map.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), rfl⟩
  · change (subsetSign (∅ : Finset J) : k) = 1
    rw [subsetSign_empty, Int.cast_one]
  · exact flip_empty (cubeIndex ∅) rfl
  · rintro ⟨⟨S,b⟩,hb⟩
    by_cases h : S = ∅
    · subst S
      have hbf : b = false := hb rfl
      subst b
      change A ∅ false + A (flipIndex (cubeIndex ∅)).val.1 (flipIndex (cubeIndex ∅)).val.2 = _
      rw [flip_empty (cubeIndex ∅) rfl]
      change A ∅ false + A ∅ false = 4
      have hp := hpair ∅
      rwa [← htriv] at hp
    · change A S b + A (flipIndex ⟨(S,b),hb⟩).val.1 (flipIndex ⟨(S,b),hb⟩).val.2 = _
      rw [flip_nonempty ⟨(S,b),hb⟩ h]
      cases b
      · exact hpair S
      · rw [add_comm]
        exact hpair S
  · rintro ⟨⟨S,b⟩,hb⟩ j
    by_cases h : S = ∅
    · simp [flipIndex, h]
    · change L S b j = L (flipIndex ⟨(S,b),hb⟩).val.1 (flipIndex ⟨(S,b),hb⟩).val.2 j
      rw [flip_nonempty ⟨(S,b),hb⟩ h]
      cases b
      · exact congrFun (hsym S) j
      · exact congrFun (hsym S).symm j
  · intro i
    exact hlinear _ _
  · intro i
    exact hquad _ _
  · intro i
    exact hlead _ _
  · rintro ⟨⟨S,b⟩,hb⟩ hi ha
    have hS : S ≠ ∅ := by
      intro h
      subst S
      have hh : b = false := hb rfl
      subst b
      exact hi rfl
    change M S b * M (flipIndex ⟨(S,b),hb⟩).val.1 (flipIndex ⟨(S,b),hb⟩).val.2 = 0
    rw [flip_nonempty ⟨(S,b),hb⟩ hS]
    cases b
    · exact hzero S hS ha
    · rw [mul_comm]
      apply hzero S hS
      change A S true = 2 at ha
      have H := hpair S
      omega
  · intro j
    rw [Finset.sum_map]
    exact halt j

end
end SapioMorpheus.Quinary
