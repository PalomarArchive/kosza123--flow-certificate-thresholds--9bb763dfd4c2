# Palomar candidate status

Facts as of the commit that adds this directory (prepared 29 November 2026).

- Project path in the repository: `radical-identity-testing` (a self-contained Lake project).
  Comparator configuration: `radical-identity-testing/comparator.json`; metadata:
  `radical-identity-testing/formalization.yaml`; licence: `LICENSE` at the repository root
  (Apache-2.0).
- Source: *Radical identity testing is in coRP*, version 1.1, https://doi.org/10.5281/zenodo.24663993.
  The proof development is the Lean supplement of that record (`rit-lean-v1.1.zip`), ported to the
  module system without changing any declaration name, statement or proof (see `README.md`).
- Candidate: independent Challenge (Mathlib imports only, three theorem holes; one inductive type,
  thirteen fixed definitions and one instance copied verbatim from the proof development), Solution with
  byte-identical statements, three compared theorems, no definition holes (`definition_names` is
  empty), permitted axioms `propext`, `Quot.sound`, `Classical.choice`, pinned Lean and Mathlib.
- Local checks run before submission (outputs in `logs/`):
  - full build of the 16 proof modules, Challenge and Solution against Mathlib
    `a6b5aff9c06c92731993815d424d92521d08d94c` with Lean `v4.37.0-rc1`;
  - no `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` outside the Challenge; 127 axiom
    reports with only the three standard axioms; `leanchecker` replay of 17 modules;
  - the toolchain's `lake comparator`, run on `leanexport` exports of Challenge and Solution with
    the external kernels NanoDa and con-ron: accepted; with `--paranoid` (all six bundled kernels):
    accepted; two negative controls (a changed constant in a statement, a changed definition):
    rejected. These runs used `--inadvisably-no-sandbox` (no `bubblewrap` on the machine) and did
    not exercise `lake build` or `lake exe cache get`; Palomar's own workflow builds the project
    from the manifest and is the authoritative mechanical check.
- External expert review and historical priority have not been established.
