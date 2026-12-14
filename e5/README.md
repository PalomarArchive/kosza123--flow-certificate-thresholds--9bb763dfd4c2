# E5 · comparison project

[Theorem 1 of the E5 paper](https://doi.org/10.5281/zenodo.25085272) concerns perfect sequences and circulant Butson Hadamard matrices. This directory contains the Lean 4.35.0 port of the v1.1 development. The package pins the matching Mathlib revision in the manifest.

## Statements

1. **PalomarE5.quinary_iff.** Let $m$ be positive with $5 \nmid m$. There exists a function on the integers modulo $5m$ taking values in the fifth roots of unity and having zero periodic autocorrelation at each nonzero shift exactly when $m=1$. The Lean instance `[NeZero m]` expresses positivity for natural numbers. The proof includes the length-five construction in [QuinaryWitness](OAI/LinearAlgebra/CirculantHadamard/QuinaryWitness.lean).
2. **PalomarE5.no_shift_invariant_butson.** Let $m>1$ with $5 \nmid m$. A complex matrix of order $5m$ with fifth-root entries and orthogonal rows cannot be invariant under a simultaneous one-step cyclic shift in any independent enumerations of its rows and columns. Orthogonality is written as $M M^* = (5m)I$, since all entries have modulus one. In [E5Butson](E5Butson.lean), iterating the shift sends positions $(0,j-i)$ to $(i,j)$, so each entry depends on $j-i$ in the given enumerations. Row and column permutations preserve the matrix identity. This proves the nonexistence direction in matrix form.

The theorem concerns a length divisible by five exactly once. It leaves out all lengths divisible by 25, and the matrix statement requires cyclic symmetry. The separate corollary of the paper concerning arbitrary lengths is outside the comparison. Novelty is unconfirmed.

## Reproduce the checks

From this directory, using elan and the pinned dependency versions, run

```sh
lake exe cache get
lake build
lake env lean AxiomCheck.lean
lake comparator --config comparator.json
```

On Linux the last command requires bubblewrap with user namespaces available. [Challenge](Challenge.lean) imports only Mathlib and contains two deliberate statement placeholders. Warnings about these two placeholders are expected. [Solution](Solution.lean) imports the actual proof independently and has no proof gaps. Its two statements use only the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The two files are never imported together. The comparison checks the statements and replays the proofs. The separate GitHub Actions workflow runs the full Palomar mechanical preflight for this commit. Its outcome is independent of registration and editorial review.

## Inspect the proof

Start at [QuinaryTheorem](OAI/LinearAlgebra/CirculantHadamard/QuinaryTheorem.lean). The proof passes to the cyclic product indexed by five and $m$, compares character evaluations locally above five, and pairs the leading terms at inverse characters. At valuation two a quadratic moment from Feng's argument controls the second difference. The distinction between trivial and nontrivial characters contradicts the alternating product. [QuinaryResidue](QuinaryResidue.lean) contains the finite-field contradiction.

The method draws on OpenAI's circulant Hadamard proof, the earlier ternary development, the prime-once ramified comparison lemma and Tao Feng's moment argument. The finite-index version of the Butson predicate is reproduced in its own namespace from Formal Conjectures. The project requires no checkout of those earlier repositories.

[Source metadata](formalization.yaml) · [File provenance](../NOTICE) · [Apache 2.0](../LICENSE)

Filip Majchrzak directed the SAPIO MORPHEUS research project. AI agents produced the mathematical arguments, formal proof, documentation and tests under that direction. This release reports author-side checks. No independent human review is claimed.
