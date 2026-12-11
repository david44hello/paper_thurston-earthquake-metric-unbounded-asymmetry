# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.62`
manuscript (*Thurston's earthquake metric has unbounded asymmetry, and short earthquakes are
geodesics*, Dave Goel, December 8, 2026, 21 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `10` declarations in `comparator.json` belong to namespace `Earthquake`, are **100%
unconditional** (zero external hypotheses), are checked with exact definition matching
(`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **`Earthquake.torus_square_orbit`** (**Theorem 1.6(3)–(4)**, once-punctured-torus modular model,
   `Earthquake/Modular.lean`): `z : UpperHalfPlane` has an `SL(2, ℤ)` stabilizer with complex
   derivative `-1` iff `z` lies in the `SL(2, ℤ)`-orbit of `UpperHalfPlane.I`.
2. **`Earthquake.torus_action_kernel`** & **`Earthquake.cross_ratio_kernel`** (**Theorem 1.5**
   coordinate models, `Earthquake/Modular.lean`, `Earthquake/Sphere.lean`): `SL(2, ℤ)` kernel `{±1}`
   on `UpperHalfPlane`, and Klein four-group `V_4` of puncture permutations preserving the 4-point
   cross-ratio of every injective complex quadruple.
3. **`Earthquake.markoff_shears`** & **`Earthquake.stretch_endpoints`** (**Lemma 4.1(1)**,
   `Earthquake/Face.lean`): Markoff cubic trace identity and eventual existence, uniqueness, and
   exact limits `(u, t ± width u)` with `0 < width u` for the Penner-shear derivative system as
   `k → ±∞`.
4. **`Earthquake.twist_cube`** (**Theorem 1.2(2)** convex-hull step, `Earthquake/Cube.lean`): in
   every finite dimension, perturbed signed radius-`R` hypercube vertices with error `≤ E` contain
   the radius-`r` cube in their convex hull whenever `0 ≤ r` and `r + E ≤ R`.
5. **`Earthquake.collar_dilation`** & **`Earthquake.collar_divergence`** (**Theorem 1.1** collar
   calculation & eq. (1.1), `Earthquake/Collar.lean`): exact radial log-stretch derivative
   `1 / (ε √(1 - ε²) collar ε)`, nonpositive angular stretch derivative on `|r| ≤ collar ε`, and
   `√(1 - ε²) collar ε / log(2/ε) → 1` and `→ +∞` as `ε → 0⁺`.
6. **`Earthquake.retraction_blowup`** (**Theorem 5.4**, `Earthquake/Retraction.lean`): normalized
   projected stretch converges to `(L/2) tanh(L/4)` as `a → +∞` and is unbounded over `L > 0`.
7. **`Earthquake.crossing_angle_bound`** (**Proposition 4.3(1)**, `Earthquake/Axis.lean`):
   `1 + (2.05 - u/2) tanh(u/2) ≤ 1.995` for all `u ≥ 0`.

## 2. Supporting Unconditional Modules (`Earthquake/`, `12` Additional Audited Theorems)

All `14` zero-sorry proof modules (`Earthquake.lean` + `12` `Earthquake/*` submodules +
`RegistrySolution.lean`, `16` `.lean` files total, `22/22` public theorems) build cleanly strictly
on `[propext, Classical.choice, Quot.sound]`:

- `Axis.lean` (`tanh_monotone`), `Collar.lean` (`collar_identities`), `WarpedCollar.lean`
  (`warped_collar_stretch`), `Decay.lean` (`width_pos`, `endpoint_decay`), `Face.lean`
  (`shear_determinant`), `HarmonicPoints.lean` (`cross_ratio_anharmonic`,
  `harmonic_square_points`), `Modular.lean` (`mobius_derivative`), `Pants.lean` (`hexagon_offset`,
  `pants_radial_estimate` — **Lemma 4.2(3)** uniform error bound `5`), and `Retraction.lean`
  (`crossing_length_derivative`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- Surface-level Teichmüller identifications and earthquake/Thurston norms on general measured
  laminations;
- Global surface-level non-reversibility (**Theorem 1.1** global) and global short earthquake
  geodesicity (**Theorem 1.2** global);
- Weil–Petersson boundary-stratum metric coincidence (**Theorem 1.3**, **Proposition 5.1**,
  **Lemma 5.2**, **Proposition 5.3**) and local ambient geodesicity (**Theorem 1.4**);
- Global mapping-class-group isometry classification (**Theorem 1.5** global) and general-surface
  symmetric-norm classification (**Theorem 1.6** general surfaces).

## 4. Verification

Pending independent cold verification receipts (`scripts/check.sh`, `PrintAxioms.lean`,
`scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed `bwrap` `lake comparator`).
