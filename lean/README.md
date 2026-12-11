# Thurston's Earthquake Metric Asymmetry and Short Geodesics

This Lean 4.35.0 library formalizes **22 unconditional theorems** (zero external hypotheses, zero custom axioms, zero `sorry` in proof modules) from the 21-page `v1.62` paper *Thurston's earthquake metric has unbounded asymmetry, and short earthquakes are geodesics*. [Paper archive](https://doi.org/10.5281/zenodo.24972923)

| Printed result | Standalone Comparator targets (`lean/RegistryChallenge.lean`) |
| --- | --- |
| Theorem 1.1 (collar calculation) | `Earthquake.collar_dilation`, `Earthquake.collar_divergence` |
| Theorem 1.2(2) (convex-hull step) | `Earthquake.twist_cube` |
| Theorem 1.5 (coordinate kernels) | `Earthquake.torus_action_kernel`, `Earthquake.cross_ratio_kernel` |
| Theorem 1.6(3)–(4) (modular model) | `Earthquake.torus_square_orbit` |
| Lemma 4.1(1) (Penner shears) | `Earthquake.markoff_shears`, `Earthquake.stretch_endpoints` |
| Proposition 4.3(1) | `Earthquake.crossing_angle_bound` |
| Theorem 5.4 | `Earthquake.retraction_blowup` |

Twelve supporting unconditional theorems in `Earthquake/` establish the six anharmonic cross-ratio relabelings, harmonic square points, Möbius derivative formula, regular pants-hexagon seam offset and uniform radial error bound `5` (**Lemma 4.2(3)**), finite warped-collar stretch estimate, and crossing-length derivative. Surface-level identifications, earthquake and Thurston norms on general measured laminations, and the global theorems (**Theorems 1.1–1.6** at surface level, **Proposition 5.1**, **Lemma 5.2**, **Proposition 5.3**) sit outside this formalization and are listed explicitly in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

Run `bash scripts/check.sh` with pinned Lean and Mathlib `v4.35.0` to build and audit all `22` mapped declarations (`PrintAxioms.lean` and `AUDIT.md`). Run `lake comparator --config=comparator.json` to compare the `10` standalone headline statements and solutions (`RegistryChallenge.lean`, 103 lines, carries `10` deliberate statement-side `sorry` placeholders; all `14` proof modules under `Earthquake.lean`, `Earthquake/*`, and `RegistrySolution.lean` have zero `sorry` and zero custom axioms). [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Axiom audit](AUDIT.md) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
