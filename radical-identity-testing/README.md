# Radical identity testing modulo random primes: the algebraic part in Lean 4

Lean 4 / Mathlib formalization of the algebraic part of the preprint
*Radical identity testing is in coRP* (Filip Majchrzak, version 1.1, 29 November 2026,
[doi:10.5281/zenodo.24663993](https://doi.org/10.5281/zenodo.24663993); not peer-reviewed),
prepared for the [Palomar registry](https://palomar-registry.org) as a Challenge/Solution pair for
Lean FRO's Comparator. This directory is a self-contained Lake project.

**What the formal statements do not say.** The preprint's headline claim, that radical identity
testing is in coRP, is *not* a formal statement here. The density of admissible primes is an
explicit hypothesis; the normalization of the input and all size bounds are hypotheses; running
time, primality testing, random sampling and probability amplification are not formalized.

## The problem

Radical identity testing (RIT) asks whether an integer arithmetic circuit `C` vanishes at the
nonnegative real radicals `a_1^(1/d_1), …, a_n^(1/d_n)`. Balaji, Nosan, Shirmohammadi and
Worrell (LICS 2022, [doi:10.1145/3531130.3533331](https://doi.org/10.1145/3531130.3533331))
formulated the problem and placed it in coNP under GRH. The preprint gives a randomized algorithm
with one-sided error. It writes every radicand over a common basis `b_1, …, b_m` (pairwise
coprime, `> 1`, no perfect powers) with a common root degree `D = 2^s · D0`, `D0` odd; draws
candidates `p_k = B'·k − 1` with `B' = 2^(max s 2)`; and, for an admissible candidate (prime, with
`gcd(p_k − 1, D0) = 1`), evaluates `C` in the field with `p_k^2` elements at products of chosen
`D`-th roots of the `b_j`. The formalized part shows that this evaluation never turns a zero
value into a nonzero one, and that, if at least `θK` of the candidates `k ≤ K` are admissible, a
nonzero value is detected at least at `θK − 3σ·4^σ` of them.

## The compared statements

`Challenge.lean` (245 lines, imports Mathlib only) states three theorems; `Solution.lean` repeats the
statements byte for byte and proves each one by the published theorem of the same name in namespace
`Rit`. `comparator.json` compares all three.

```lean
/-- Besicovitch's theorem for primes, without hypotheses. -/
theorem PalomarRit.besicovitchPrimes : BesicovitchPrimes
-- BesicovitchPrimes : ∀ (P : Finset ℕ) (D : ℕ), (∀ q ∈ P, q.Prime) → 0 < D →
--   LinearIndependent ℚ (fun e : P → Fin D => ∏ q : P, realRoot D (q : ℕ) ^ (e q : ℕ))

/-- Roots in the field with p^2 elements, without further hypotheses. -/
theorem PalomarRit.exists_root_galoisField (p : ℕ) [Fact p.Prime] (t : ℕ) (_ht : 2 ≤ t)
    (hpt : 2 ^ t ∣ p + 1) (D0 : ℕ) (hodd : Odd D0) (hcop : Nat.Coprime (p - 1) D0)
    (s : ℕ) (hst : s ≤ t) (a : ZMod p) :
    ∃ z : GaloisField p 2, z ^ (2 ^ s * D0) = algebraMap (ZMod p) (GaloisField p 2) a

/-- The assembled algebraic statement (statement abbreviated here; see Challenge.lean). -/
theorem PalomarRit.rit_main_density_only_size (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ}
    (b : Fin m → ℕ) (hcop : …) (hb : ∀ j, 1 < b j) (hnp : …)   -- normalization data
    (C : Circuit n) (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ)
    (hpres : IsCoherentPresentation (D := 2 ^ s * D0) (b := b) a d c e r)
    (σ : ℕ) (hσ : 1 ≤ σ) (hm : m ≤ σ) …                        -- size bounds by 2^σ
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ) :
    (zero value ⇒ value 0 at every prime and every root family) ∧
    (root families exist at every admissible candidate) ∧
    (nonzero value ⇒ at least θK − 3σ·4^σ of the k ≤ K are admissible with nonzero value,
                     at most (1 − θ)K + 3σ·4^σ are not)
```

In words, for the main statement: let the bases be pairwise coprime, `> 1` and not perfect powers;
let `(a, d, c, e, r)` be a coherent presentation of the radicals `a_i^(1/d_i)` over the bases with
root degree `D = 2^s·D0`; let `σ ≥ 1` bound `m` and bound by `2^σ` the numbers `D`, `∏ b_j`, every
`a_i`, `∏ d_i`, every constant of `C` and the number of nodes of `C`; and assume that at least
`θK` of the candidates `k ∈ [1, K]` are admissible. Then (1) if the real value `α` of the circuit
is `0`, the circuit evaluated at the coherent inputs built from any family of `D`-th roots of the
`b_j` in `GaloisField p 2` is `0`, for every prime `p`; (2) at every admissible candidate such a
root family exists; (3) if `α ≠ 0`, then for every choice of root families at least
`θK − 3σ·4^σ` of the `k ≤ K` are admissible and give a nonzero value, and at most
`(1 − θ)K + 3σ·4^σ` do not.

## Hypotheses, gaps and divergences

* **Density.** `DensityHypothesis B' D0 K θ` says `θ·K ≤ #{k ∈ [1, K] : p_k is prime and
  gcd(p_k − 1, D0) = 1}` with `p_k = B'k − 1`. For given `K` and `θ` it is a finite counting
  condition, and the main
  statement holds for all `K` and `θ`. Its content is the analytic input of the preprint
  (Proposition 5.7, derived from the prime number theorem for arithmetic progressions of Thorner and
  Zaman, Math. Z. 306 (2024)), which provides a useful `θ` for `K = 2^J` with `J` linear in the
  input size. That input is **not** formalized.
* **Normalization and sizes.** The basis, the coherent presentation (`IsCoherentPresentation`) and
  the size inequalities are hypotheses. The normalization algorithm of Lemma 2.1 is not formalized,
  and the size parameter `σ` is not derived from an input encoding.
* **Not formalized:** running time, primality testing, the random choice of `k`, the nonsquare
  search, probability amplification, Theorem 2 (nested radicals), Corollary 3 (one-prime
  certificates).
* **Divergences from the written proof.** The statements use `GaloisField p 2` instead of the
  concrete model `F_p[I]/(I^2+1)`. The norm bound has the constant `3σ·4^σ` instead of
  `(s+1)·4^s`; it is proved without complex embeddings (coordinate bounds in the monomial basis,
  the Leibniz bound `|det M| ≤ n!·B^n`, and `N_{Z[β]}(x) = N_A(x)^[Q(β):Q(γ)]`). Circuits are
  expression trees; `RitSLP` shows that circuits with shared gates unfold to trees with the same
  value, the same constants and fewer than `2^(g+1)` nodes, but this is not part of the compared
  statements. Besicovitch's theorem is proved only for primes, by a standard argument (minimal
  binomials of real radicals, vanishing traces of irrational radicals, `q`-adic valuations), not
  by Besicovitch's original proof.
* **Degenerate cases.** Radicands `a_i = 0` are allowed (`c_i = 0`); the root indices satisfy
  `d_i > 0` by `IsCoherentPresentation`. Real powers are Mathlib's `Real.rpow`, with
  `0^(1/d) = 0` for `d > 0`.

## The definitions to read

All in `Challenge.lean`, namespace `Rit`, copied verbatim from the proof development (Comparator
checks that the Solution uses exactly these): `Circuit` (expression trees with integer constants,
inputs, `add`, `sub`, `mul`), `Circuit.eval` (evaluation in a commutative ring), `Circuit.size`
(number of nodes), `Circuit.maxConst` (largest absolute value of a constant), `coherentInput`
(input `i` realized as `c_i · ∏_j z_j^(r i j)`), `realRoot` (`x^(1/D)` as a real power),
`IsCoherentPresentation`, `BesicovitchPrimes`, `candidate` (`B'k − 1`), `Admissible`, its
decidability instance, `admissibleCount`, `DensityHypothesis`, `progModulus` (`2^(max s 2)`) and
`Fp2` (`GaloisField p 2`).

## How to check

Requirements: [elan](https://github.com/leanprover/elan), git, about 8 GB of free disk space.

```bash
lake exe cache get                 # pre-built Mathlib for the pinned commit
./scripts/check.sh                 # sources, statements, build, axiom reports, kernel replay
./scripts/verify-comparator.sh     # lake comparator as Palomar runs it (needs bubblewrap)
```

`scripts/check.sh` fails unless: every `.lean` file starts with `module` and has at most 10,000
lines, `Challenge.lean` is within 1,000 lines and 100 KiB; no `sorry`, `admit`, `axiom`, `unsafe` or
`native_decide` occurs outside the Challenge; the three statements of `Solution.lean` are
byte-identical to those of `Challenge.lean`; everything builds; the 127 `#print axioms` reports of
`RitAxioms.lean` list only `propext`, `Classical.choice`, `Quot.sound`; and `leanchecker` replays
the 16 proof modules and the Solution. With `MATHLIB_DIR=/path/to/mathlib4` it compiles the files
with `lean` directly against a Mathlib checkout at the pinned commit instead of using Lake.

Recorded outputs are in `logs/`: `check_output.txt`, `axiom_reports.txt`, and
`comparator_local.txt` (a local run of the toolchain's `lake comparator` on exports of Challenge
and Solution, accepted by Lean's kernel, NanoDa and con-ron, and in a `--paranoid` run also by
`leanchecker-paranoid`, `lean4lean` and `con-leche`; two negative controls are rejected). That local
run used `--inadvisably-no-sandbox` because `bubblewrap` was not available; the registry's own
verification is the authoritative mechanical check.

| Pin | Value |
| --- | --- |
| Lean | `4.37.0-rc1`, see `lean-toolchain` |
| Mathlib | commit `a6b5aff9c06c92731993815d424d92521d08d94c`, see `lakefile.toml`, `lake-manifest.json` |

## The proof development

The 17 `Rit*.lean` files are the Lean supplement of the preprint (Zenodo version 1.1, archive
`rit-lean-v1.1.zip`), ported to Lean's module system. The port changed no declaration name,
statement or proof:

* every file starts with `module`, imports are `public import`, and the declarations are in an
  `@[expose] public section`;
* `RitBesicovitch` imports `Mathlib.Algebra.Ring.Hom.InjSurj` explicitly (for
  `Function.Injective.isDomain`, no longer visible through transitive private imports);
* `Circuit.size` and `Circuit.maxConst` were moved verbatim from `RitNormBound` to `RitCircuit`,
  next to `Circuit.eval`. In one file Lean reuses the pattern-matching auxiliary of `Circuit.eval`
  for them; the move makes the proof development elaborate them exactly as the one-file Challenge
  does, which Comparator requires.

| Module | Content |
| --- | --- |
| `RitRoots` | roots of order `2^s·D0` in a field with `p^2` elements; correctness of the explicit root formula |
| `RitCircuit` | circuits, evaluation, size; the presentation ring `ℤ[T]/(T_j^D − b_j)` and its universal property; coherent inputs |
| `RitNorm` | `p` divides the norm of an element killed by a homomorphism to a field of characteristic `p`; at most `log₂ |N|` prime factors |
| `RitBesicovitch`, `RitFree` | real evaluation, one-sided error, freeness of rank `D^m` (unconditional), norms in the presentation ring |
| `RitDensity` | candidates, admissibility, `DensityHypothesis`, counting of bad candidates |
| `RitMain`, `RitOrder` | assembly with named hypotheses; the order generated by the inputs |
| `RitReduction` | Besicovitch for primes implies independence of the reduced monomials of the coherent basis |
| `RitBesicovitchProof` | proof of `BesicovitchPrimes` |
| `RitNormBound`, `RitOrderNorm` | the explicit norm bound, `log₂ |N| ≤ 3σ·4^σ`; norm of the order equals the field norm |
| `RitDensityOnly` | assembled statements with `DensityHypothesis` as the only named hypothesis |
| `RitSLP` | circuits with shared gates unfold to trees |
| `RitExamples`, `RitExamplesDensityOnly` | concrete instances showing that all hypotheses are satisfiable |
| `RitAxioms` | `#print axioms` for 127 declarations |

## What is trusted

The Lean 4 kernel (and, for Comparator, the independent checkers named above); the three standard
axioms; Mathlib at the pinned commit; Lake; and the reading of the definitions in `Challenge.lean`.
Lean certifies the theorems for these definitions; that they mean what the preprint means is a
matter of reading them.

## Novelty, authorship and licence

Novelty and correctness of the preprint have not been confirmed by external experts. The author is
not aware of an earlier formalization of these results; no systematic search of formal libraries
has been recorded.

The human author, Filip Majchrzak, directed the research and publication decisions and is
responsible for the content. The statements, proofs, manuscript and Lean formalization were
produced with SAPIO MORPHEUS, a research program designed and built by Filip Majchrzak that steers
general-purpose AI models (OpenAI ChatGPT/Codex and Anthropic Claude) through fixed procedures. The
module-system port and the Comparator wrapper were prepared with Anthropic Claude assistance in
the same program. No external expert has reviewed the formalization.

The repository licence (file `LICENSE` at the repository root) is Apache-2.0 and covers this
directory. The preprint and its Zenodo supplement are distributed under CC BY 4.0.
