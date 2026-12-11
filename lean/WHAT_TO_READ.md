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

Independently verified from a cold clone of the frozen bundle on Lean 4.35.0 (`zero` errors across
all `14` zero-sorry proof modules; `10` deliberate statement-side `sorry` placeholders confined to
`RegistryChallenge.lean`):

- **Cold `scripts/check.sh`:** `Build completed successfully` (`3,299` jobs, zero errors),
  `FROZEN_STATEMENTS_SHA256SUMS` `2/2 OK`, `Audited 22 distinct declarations across 8 mapped rows
  (6 unmapped)`, `AUDIT.md` exact match, clean git working tree.
- **Axiom Audit (`PrintAxioms.lean` + all-theorem probe):** All `22/22` public theorems across
  `Earthquake/*` depend strictly on `[propext, Classical.choice, Quot.sound]` (zero custom axioms,
  zero `native_decide`).
- **Whole-Library Kernel Replay (`7/7` kernels):** `leanchecker` `.olean` replay (`12` leaf modules
  + `1` declaration-free parent `Earthquake` = `13` inventoried, `180 s`, peak RSS `3.0 GB`) +
  `leanexport` (`62/62` safe names, `35,833` declaration records, `225,359,515` B, SHA-256
  `923be65e...`, `0` unsafe/partial) accepted by all `6/6` bundled export checkers (`leanchecker
  --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` `35,830` decls,
  bundled `nanoda` `37,571` decls, `con-leche --verified` `35,833` decls, `con-ron --verified`
  `35,833` decls) plus standalone `nanoda 0.4.32` (`37,571` decls, zero typechecker errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, all `10` targets, `"definition_names": []`):**
  1. Standard (`3,300` jobs): `Your solution is okay!`;
  2. External standalone `nanoda 0.4.32`: `Your solution is okay!`;
  3. `--paranoid` (all `6/6` bundled kernels: `leanchecker-paranoid`, `lean4lean` `35,689` decls,
     bundled `nanoda`, `con-leche --verified` `35,692` decls, `con-ron --verified` `35,692` decls,
     Lean default): `Your solution is okay!`;
  4. Negative-control mutation (`≤ 1.995 -> ≤ 1.994` in `Earthquake.crossing_angle_bound`):
     rejected (`exit 1`).
