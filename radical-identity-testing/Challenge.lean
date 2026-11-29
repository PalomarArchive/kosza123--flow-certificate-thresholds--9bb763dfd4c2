module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Radical identity testing: the algebraic part

Independent statement surface for Comparator. This module imports Mathlib only and has theorem
holes only; it does not import the proof development. The definitions in namespace `Rit` are
copied verbatim (code unchanged, docstrings expanded) from the proof development, so that
Comparator can check that the Solution uses exactly these definitions.

Radical identity testing asks whether an integer arithmetic circuit `C` vanishes at the
nonnegative real radicals `a_1^(1/d_1), …, a_n^(1/d_n)`. The preprint *Radical identity testing is
in coRP* (F. Majchrzak, version 1.1, doi:10.5281/zenodo.24663993) gives a randomized algorithm
with one-sided error: write every radicand over a common basis `b_1, …, b_m` (pairwise coprime,
`> 1`, no perfect powers) with a common root degree `D = 2^s · D0`, `D0` odd; draw candidate primes
`p_k = B'·k − 1` with `B' = 2^(max s 2)`; for an admissible `p_k` choose `D`-th roots of the `b_j`
in the field with `p_k^2` elements and evaluate `C` there.

What is stated below and proved in the Solution:

* `PalomarRit.besicovitchPrimes`: Besicovitch's theorem for primes, without hypotheses.
* `PalomarRit.exists_root_galoisField`: existence of the `2^s · D0`-th roots in `GaloisField p 2`,
  without hypotheses beyond the arithmetic conditions on `p`, `s`, `D0`.
* `PalomarRit.rit_main_density_only_size`: the assembled algebraic statement (zero values are
  always accepted; if at least `θ K` of the candidates `k ≤ K` are admissible, then a nonzero value
  is detected at least at `θ K - Λ` of them, with the explicit `Λ = 3σ·4^σ`), with this counting
  form `DensityHypothesis` of the density of admissible primes as the only hypothesis that is not
  elementary data.

What is not formalized, and is not claimed here:

* the density of admissible primes. `DensityHypothesis` is an explicit assumption of the main
  statement; the preprint derives it from the prime number theorem for arithmetic progressions of
  Thorner and Zaman, and that derivation is not in Lean;
* the normalization algorithm that produces the coherent basis and the presentation, and the size
  bounds: both enter as hypotheses (`IsCoherentPresentation` and the inequalities in `σ`);
* the running time, primality testing, the random choice of `k`, and the amplification of the
  success probability. The statement "RIT is in coRP" is therefore not itself a formal statement
  of this module.
-/

@[expose] public section

namespace Rit

/-- Division-free integer arithmetic circuits with `n` inputs, as expression trees: integer
constants, inputs indexed by `Fin n`, and the gates `add`, `sub`, `mul`.
(A circuit with shared gates evaluates to the same value as its unfolded tree.) -/
inductive Circuit (n : ℕ) : Type where
  | const : ℤ → Circuit n
  | input : Fin n → Circuit n
  | add : Circuit n → Circuit n → Circuit n
  | sub : Circuit n → Circuit n → Circuit n
  | mul : Circuit n → Circuit n → Circuit n

namespace Circuit

variable {n : ℕ}

/-- Evaluation of a circuit in a commutative ring at the input vector `v` (constants are mapped
by the canonical ring homomorphism `ℤ → S`). -/
def eval {S : Type*} [CommRing S] (v : Fin n → S) : Circuit n → S
  | const c => (c : S)
  | input i => v i
  | add C₁ C₂ => eval v C₁ + eval v C₂
  | sub C₁ C₂ => eval v C₁ - eval v C₂
  | mul C₁ C₂ => eval v C₁ * eval v C₂

end Circuit

/-- Number of nodes of a circuit (expression tree). -/
def Circuit.size {n : ℕ} : Circuit n → ℕ
  | .const _ => 1
  | .input _ => 1
  | .add C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1
  | .sub C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1
  | .mul C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1

/-- Largest absolute value of a constant of the circuit (`0` if there is none). -/
def Circuit.maxConst {n : ℕ} : Circuit n → ℕ
  | .const c => c.natAbs
  | .input _ => 0
  | .add C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)
  | .sub C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)
  | .mul C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)

/-- The nonnegative real `D`-th root `x ^ (1/D)` of a natural number `x` (real power). -/
noncomputable def realRoot (D : ℕ) (x : ℕ) : ℝ := (x : ℝ) ^ ((D : ℝ)⁻¹)

section

variable (m D : ℕ) (b : Fin m → ℕ)

/-- Coherent realization of the original inputs from a family `z` of roots of the bases:
input `i` is `c_i * ∏_j z_j ^ (r i j)`. -/
def coherentInput {S : Type*} [CommRing S] {n : ℕ} (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (z : Fin m → S) : Fin n → S :=
  fun i => (c i : S) * ∏ j, z j ^ r i j

variable {m D b}

/-- Data of a coherent presentation of the original inputs `a_i ^ (1/d_i)` over the basis `b`
with common root degree `D`: for every `i`, `d_i > 0` and either `a_i = 0` and `c_i = 0`, or
`c_i = 1`, `a_i = ∏_j b_j ^ (e i j)` and `d_i * r i j = D * e i j` for all `j`. -/
def IsCoherentPresentation {n : ℕ} (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ) :
    Prop :=
  ∀ i, 0 < d i ∧ ((a i = 0 ∧ c i = 0) ∨
    (c i = 1 ∧ a i = ∏ j, b j ^ e i j ∧ ∀ j, d i * r i j = D * e i j))

end

/-- **Besicovitch's theorem for primes** (as a proposition): for every finite set `P` of primes
and every `D ≥ 1`, the `D ^ |P|` real numbers `∏_{q ∈ P} q ^ (e_q / D)`, `0 ≤ e_q < D`, are
linearly independent over `ℚ`. -/
def BesicovitchPrimes : Prop :=
  ∀ (P : Finset ℕ) (D : ℕ), (∀ q ∈ P, q.Prime) → 0 < D →
    LinearIndependent ℚ (fun e : P → Fin D => ∏ q : P, realRoot D (q : ℕ) ^ (e q : ℕ))

/-- The `k`-th candidate `B' * k - 1` (truncated subtraction in `ℕ`). -/
def candidate (B' k : ℕ) : ℕ := B' * k - 1

/-- Admissible candidates: `p = B' * k - 1` is prime and `gcd (p - 1, D0) = 1`. -/
def Admissible (B' D0 k : ℕ) : Prop :=
  (candidate B' k).Prime ∧ Nat.Coprime (candidate B' k - 1) D0

/-- Decidability of admissibility (primality and coprimality of natural numbers). -/
instance (B' D0 : ℕ) : DecidablePred (Admissible B' D0) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of admissible `k ∈ [1, K]`. -/
def admissibleCount (B' D0 K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (Admissible B' D0)).card

/-- **The density hypothesis (counting form).** At least `θ * K` of the candidates `k ∈ [1, K]`
are admissible. This is an assumption wherever it appears; it is not proved in Lean. -/
def DensityHypothesis (B' D0 K : ℕ) (θ : ℝ) : Prop :=
  θ * K ≤ admissibleCount B' D0 K

/-- The progression modulus `B' = max (2 ^ s) 4 = 2 ^ (max s 2)`. -/
def progModulus (s : ℕ) : ℕ := 2 ^ max s 2

/-- The field with `p ^ 2` elements used by a trial (`GaloisField p 2`, for a prime `p`). -/
abbrev Fp2 (p : ℕ) (hp : p.Prime) : Type := @GaloisField p ⟨hp⟩ 2

end Rit

namespace PalomarRit

open Rit

/-- **Besicovitch's theorem for primes, without hypotheses.** For distinct primes `q ∈ P` and
`D ≥ 1`, the products `∏_{q ∈ P} q ^ (e_q / D)` with `0 ≤ e_q < D` (positive real roots) are
linearly independent over `ℚ`. -/
theorem besicovitchPrimes : BesicovitchPrimes := by
  sorry

/-- **Roots in the field with `p ^ 2` elements.** Let `p` be prime with `2 ^ t ∣ p + 1` for some
`t ≥ 2`, let `D0` be odd with `gcd (p - 1, D0) = 1`, and let `s ≤ t`. Then every element `a` of
`ZMod p` has a `(2 ^ s * D0)`-th root in `GaloisField p 2`. (The zero element is included.) -/
theorem exists_root_galoisField (p : ℕ) [Fact p.Prime] (t : ℕ) (_ht : 2 ≤ t)
    (hpt : 2 ^ t ∣ p + 1) (D0 : ℕ) (hodd : Odd D0) (hcop : Nat.Coprime (p - 1) D0)
    (s : ℕ) (hst : s ≤ t) (a : ZMod p) :
    ∃ z : GaloisField p 2, z ^ (2 ^ s * D0) = algebraMap (ZMod p) (GaloisField p 2) a := by
  sorry

open Classical in
/-- **Assembled algebraic statement, with the density of admissible primes as the only
hypothesis that is not elementary data.**

Data: a basis `b_1, …, b_m` of integers `> 1`, pairwise coprime and not perfect powers
(`c ^ k = b_j` forces `k = 1`); a circuit `C` with `n` inputs; radicands `a_i` and root indices
`d_i`; a coherent presentation over `b` with root degree `D = 2 ^ s * D0`, `D0` odd; one size
parameter `σ ≥ 1` bounding `m`, and bounding by `2 ^ σ` the numbers `D`, `∏_j b_j`, every `a_i`,
`∏_i d_i`, every constant of `C` and the number of nodes of `C`; and `K`, `θ` with the density
hypothesis for the candidates `p_k = B' * k - 1`, `B' = 2 ^ (max s 2)`. Write `Λ = 3σ·4^σ` and
`α = C(a_1^(1/d_1), …, a_n^(1/d_n))` (real value, nonnegative real roots). Then:

1. if `α = 0`, then for every prime `p` and every family `w` of `D`-th roots of the `b_j` in
   `GaloisField p 2`, the circuit evaluated at the coherent inputs built from `w` is `0`;
2. for every admissible candidate `p_k`, such a root family exists in the field with `p_k ^ 2`
   elements;
3. if `α ≠ 0`, then for every choice `z` of root families at the admissible candidates, at least
   `θ K - Λ` of the `k ∈ [1, K]` are admissible and give a nonzero value, and at most
   `(1 - θ) K + Λ` of them do not (they are not admissible, or give the value `0`).

The statement holds for all `K` and `θ`. For given `K` and `θ`, `hdens` is a finite counting
condition, and it is assumed here, not proved. The analytic input of the preprint (its
Proposition 5.7, derived from the prime number theorem for arithmetic progressions of Thorner and
Zaman) provides, for `K = 2 ^ J` with `J` linear in the input size, a `θ` for which `θ K` exceeds
the bound on bad candidates; that input is not formalized. The normalization data and the size
bounds are hypotheses. Nothing is said about running time, primality testing or probability
amplification. -/
theorem rit_main_density_only_size (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j)) (hb : ∀ j, 1 < b j)
    (hnp : ∀ j, ∀ c k : ℕ, c ^ k = b j → k = 1)
    (C : Circuit n) (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ)
    (hpres : IsCoherentPresentation (D := 2 ^ s * D0) (b := b) a d c e r)
    (σ : ℕ) (hσ : 1 ≤ σ) (hm : m ≤ σ) (hδ : 2 ^ s * D0 ≤ 2 ^ σ) (hbase : ∏ j, b j ≤ 2 ^ σ)
    (hrad : ∀ i, a i ≤ 2 ^ σ) (hdeg : ∏ i, d i ≤ 2 ^ σ) (hconst : C.maxConst ≤ 2 ^ σ)
    (hsize : C.size ≤ 2 ^ σ)
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ) :
    (C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) = 0 →
      ∀ (p : ℕ) [Fact p.Prime] (w : Fin m → GaloisField p 2),
        (∀ j, w j ^ (2 ^ s * D0) = (b j : GaloisField p 2)) →
        C.eval (coherentInput m c r w) = 0) ∧
    (∀ k (hk : Admissible (progModulus s) D0 k),
      ∃ w : Fin m → Fp2 (candidate (progModulus s) k) hk.1,
        ∀ j, w j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1)) ∧
    (C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) ≠ 0 →
      ∀ (z : ∀ k (hk : Admissible (progModulus s) D0 k),
          Fin m → Fp2 (candidate (progModulus s) k) hk.1),
        (∀ k hk j, z k hk j ^ (2 ^ s * D0) =
          (b j : Fp2 (candidate (progModulus s) k) hk.1)) →
        θ * K - ((3 * σ * 4 ^ σ : ℕ) : ℝ) ≤
          (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ∧
        (((Finset.Icc 1 K).filter (fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ≤
          (1 - θ) * K + ((3 * σ * 4 ^ σ : ℕ) : ℝ)) := by
  sorry

end PalomarRit
