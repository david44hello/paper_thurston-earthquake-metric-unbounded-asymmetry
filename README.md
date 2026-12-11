# Thurston's Earthquake Metric Asymmetry and Short Geodesics — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.62 (December 8, 2026)  
**Paper:** *Thurston's earthquake metric has unbounded asymmetry, and short earthquakes are geodesics* (21 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24972922 (v1.62: https://doi.org/10.5281/zenodo.24972923)  
**Hexagon:** https://hexagonmath.org/2612.00803

## Scope of the Lean 4 Formalization

This branch carries a **100% unconditional** Apache-2.0 Lean 4.35.0 formalization of **22 theorems** across **14 zero-sorry proof modules** (`lean/Earthquake.lean`, `12` submodules under `lean/Earthquake/`, and `lean/RegistrySolution.lean`; `16` `.lean` files total) from *Thurston's earthquake metric has unbounded asymmetry, and short earthquakes are geodesics* (`v1.62`):

- **Ten standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 103 lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 10 deliberate statement-side `sorry` placeholders):**
  1. **Theorem 1.6 (once-punctured-torus modular model):** `Earthquake.torus_square_orbit` — a point `z` in the upper half-plane has an `SL(2, ℤ)` stabilizer with complex derivative `-1` iff `z` lies in the `SL(2, ℤ)`-orbit of `i`.
  2. **Theorem 1.5 (coordinate action kernels):** `Earthquake.torus_action_kernel` (`SL(2, ℤ)` action kernel `{±1}` on the upper half-plane) and `Earthquake.cross_ratio_kernel` (Klein four-group `V_4` of puncture permutations preserving the 4-point cross-ratio).
  3. **Lemma 4.1(1) (exact Penner-shear flat-face theorem):** `Earthquake.markoff_shears` (Markoff cubic identity) and `Earthquake.stretch_endpoints` (strict positivity `0 < width u`, eventual existence and uniqueness of Penner-shear derivative solutions, and limits `(u, t ± width u)` as `k → ±∞`).
  4. **Theorem 1.2(2) (convex-hull perturbation step):** `Earthquake.twist_cube` — perturbed hypercube vertices of radius `R` with coordinate error `≤ E` contain the radius-`r` cube in their convex hull whenever `0 ≤ r` and `r + E ≤ R`.
  5. **Theorem 1.1 (collar calculation & divergence):** `Earthquake.collar_dilation` (exact radial logarithmic stretch derivative `1 / (ε √(1 - ε²) collar ε)` and nonpositive angular derivative) and `Earthquake.collar_divergence` (`√(1 - ε²) collar ε / log(2/ε) → 1` and `→ +∞` as `ε → 0⁺`).
  6. **Theorem 5.4 (non-Lipschitz blowup of the Fenchel–Nielsen retraction):** `Earthquake.retraction_blowup` (limit `(L/2) tanh(L/4)` as `a → +∞` and unboundedness over `L > 0`).
  7. **Proposition 4.3(1) (crossing-angle bound):** `Earthquake.crossing_angle_bound` (`1 + (2.05 - u/2) tanh(u/2) ≤ 1.995` for all `u ≥ 0`).
- **Twelve supporting unconditional theorems (`lean/Earthquake/`):** prove `tanh_monotone`, `collar_identities`, `warped_collar_stretch`, `width_pos`, `endpoint_decay`, `shear_determinant`, `cross_ratio_anharmonic`, `harmonic_square_points`, `mobius_derivative`, `hexagon_offset`, `pants_radial_estimate` (uniform error bound `5` in **Lemma 4.2(3)**), and `crossing_length_derivative`.

All `14` proof modules (`Earthquake.lean`, `Earthquake/*`, `RegistrySolution.lean`) build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing `10` deliberate `sorry` placeholders.

**Not formalized in Lean:** Surface-level Teichmüller identifications, earthquake and Thurston norms on general measured laminations, global surface-level non-reversibility (**Theorem 1.1** global), global short earthquake geodesicity (**Theorem 1.2** global), Weil–Petersson boundary-stratum metric coincidence (**Theorem 1.3**, **Proposition 5.1**, **Lemma 5.2**, **Proposition 5.3**), local ambient geodesicity (**Theorem 1.4**), global mapping-class-group isometry classification (**Theorem 1.5** global), and general-surface symmetric-norm classification (**Theorem 1.6** general surfaces).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Earthquake/`, `12` submodules + `Earthquake.lean`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification scripts (`scripts/check.sh`, `scripts/audit.py`, `scripts/kernel_replay.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
