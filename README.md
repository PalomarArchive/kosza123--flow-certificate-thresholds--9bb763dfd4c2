# Perfect quinary sequences in Lean 4

**Filip Majchrzak** · [ORCID](https://orcid.org/0009-0007-3475-8900) · SAPIO MORPHEUS

[Read the two statements](e5/Challenge.lean) · [Inspect the proofs](e5/Solution.lean) · [Read the paper](https://doi.org/10.5281/zenodo.25085272) · [Build instructions](e5/README.md)

A fifth root of unity can encode one of five phases. A perfect sequence has zero correlation with every nontrivial cyclic shift of itself. Of the lengths divisible by five exactly once, **only length five admits a perfect quinary sequence**.

For instance, take a primitive fifth root of unity $\zeta$ and the sequence $1,\zeta,\zeta^4,\zeta^4,\zeta$. At a nonzero shift $s$, the phase difference between positions $x+s$ and $x$ is $2sx+s^2$ modulo five. These differences run through all five residues, so the five roots sum to zero. The hard direction rules out *all* larger lengths $5m$ with $5\nmid m$ at once. The result leaves multiples of 25 open to other arguments.

The code in [e5/](e5/) is a Lean 4.35.0 port of the [E5 v1.1 archive](https://doi.org/10.5281/zenodo.25085272). It also gives a way to use the result on a matrix specified by its entries and symmetries. See [the two lemmas on finite indices](e5/E5Butson.lean).

## Three Lean projects

[One-page overview with links to papers and code (PDF)](Filip-Majchrzak-Lean-4.pdf) · [LaTeX source](overview.tex)

| Project | Scope of the Lean proof | Sources |
| --- | --- | --- |
| Spanning trees per edge | The strict general multigraph bound and an explicit family proving sharpness. The stronger planar conjecture is outside the result. | [Paper](https://doi.org/10.5281/zenodo.25027741) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000110&version=1) |
| Perfect quinary sequences | The exact existence criterion above and the corresponding exclusion for circulant matrices. | [Paper](https://doi.org/10.5281/zenodo.25085272) · [Proof](e5/Solution.lean) |
| Radical identity testing | Algebraic results including linear independence for prime radicals and a counting theorem conditional on prime density. The analytic estimate and full complexity conclusion remain outside the registered proof. | [Paper](https://doi.org/10.5281/zenodo.25027736) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000013&version=1) |

The two registry links point to specific source revisions. This branch carries the quinary project. The other two proofs are linked for context.

## Provenance

Filip Majchrzak designed SAPIO MORPHEUS and directed the projects. AI agents contributed mathematical arguments, Lean proofs, checks and writing. OpenAI Codex prepared this port and overview. [Formalization metadata](e5/formalization.yaml) and [NOTICE](NOTICE) give the sources and credits. There is no claim of external peer review or priority. This snapshot is distributed under [Apache-2.0](LICENSE).
