# Perfect ternary sequences

Filip Majchrzak · [E3, version 1.6](https://doi.org/10.5281/zenodo.25085487)

[Statements](e3/Challenge.lean) · [Proofs](e3/Solution.lean) · [Source history](NOTICE)

When three divides the length exactly once, a periodic sequence of complex cube roots of unity with zero autocorrelation off the origin exists exactly at length three. The example is (1, 1, ω), with ω a primitive cube root of unity. This resolves the stated part of the perfect sequence existence question, including lengths for which factoring the cofactor into distinct primes is insufficient.

The comparison uses cyclic addition in Z/(3m) and complex conjugation. A circulant matrix with entry f(j−i) has off-diagonal row inner products given by the same periodic correlations. The matrix theorem excludes such matrices when m exceeds one. General complex Hadamard matrices, noncyclic variants and lengths divisible by nine are outside the claim.

The proof splits the cyclic group using coprimality with three. It combines character evaluations with the alternating product method from the OpenAI circulant Hadamard development. A residue calculation over the Eisenstein integers supplies the ternary contradiction. See TernaryBridge, TernaryEndgame and TernaryMain in [the proof library](e3/OAI/LinearAlgebra/CirculantHadamard). The separate E5 result in Palomar concerns a different alphabet and uses a different final calculation.

This branch contains the substantive Lean sources. The public entry points are interfaces to those sources. The author directed AI-assisted work as detailed in the preprint and metadata. No external refereeing or novelty determination is claimed.

Use the pinned Lean and Mathlib revisions. Run the following in the e3 directory.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator comparator.json
```
