# Hodge Cycles — Shared Lean 4 Foundations

Shared Lean 4 library, definitions, and minimal transitive upstream closure supporting the Crab Research formalizations of Hodge-cycle preprints.

## Contents

- `OAI/`: Exact minimal transitive import closure (5,845 modules) of the accompanying Hodge-cycle formalizations, incorporated from [`openai/math`](https://github.com/openai/math) at commit `0364b3e06d1c3b91010358658966a9ae79491f15` (Apache-2.0).
- `HodgeLean/`: Shared Weil-action, Hodge-structure, symplectic, and Lefschetz infrastructure, including modules adapted from [`benzsevern/g34-lean`](https://github.com/benzsevern/g34-lean) at commit `57fd3cbcd409e8d5a825972cdcf21f0c55c19540` (Apache-2.0) and backported to Lean `v4.34.1`.
- `HodgeShared.lean`, `HodgeShared/Sanity.lean`, `HodgeShared/AxiomAudit.lean`: Root sanity module and centralized axiom audit.
- `Specs/Definitions/`: Shared formal definitions (`WeilType`, `SplitUnitaryDomain`, `FermatOrbit`, `SchoenLattice`). Zero `sorry` across the repository.
- `Proofs/Shared/SH_G3_ProjectionParam.lean`: Characteristic-free projection, norm-derivative, remainder-degree, parameter-count, and affine Bézout/point-count lemmas (depends only on Mathlib).
- `tools/kernel_check.py`, `tools/pack_cache.py`: Verification and cache-packaging utilities.

## Downstream Repositories

- [`CrabResearch/cm-orbit-small-hodge-lean4`](https://github.com/CrabResearch/cm-orbit-small-hodge-lean4) — *Small Hodge classes on powers along a CM isogeny orbit* (`10.5281/zenodo.25692460`)
- [`CrabResearch/fermat-3l-cycle-fields-lean4`](https://github.com/CrabResearch/fermat-3l-cycle-fields-lean4) — *Fields of definition for cycles on Fermat hypersurfaces of degree 3ℓ* (`10.5281/zenodo.25692377`)
- [`CrabResearch/schoen-cup-weil-ranks-lean4`](https://github.com/CrabResearch/schoen-cup-weil-ranks-lean4) — *Cup products on Schoen surfaces and the ranks of Weil classes* (`10.5281/zenodo.25692480`)

## Environment

- Lean: `leanprover/lean4:v4.34.1`
- Mathlib commit: `d13f23b723b8a846827a245b89c10fc7d3f11612`

## Verification

From the repository root (after fetching Mathlib cache via `lake exe cache get`, or restoring the matching `proof-cache-<commit>-linux` release archive):

```bash
lake build
lake env lean --trust=0 HodgeShared/AxiomAudit.lean
```

All audited endpoints depend strictly on Lean's standard foundational axioms: `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

Original project files are licensed under the MIT License (`LICENSE`). Upstream modules from `openai/math` and `benzsevern/g34-lean` retain the Apache License 2.0 (`LICENSE-APACHE-2.0`); see `NOTICE` for exact commit attributions.
