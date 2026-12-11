# Proof notes for the frozen v1.62 paper

The ten headline targets certify the square punctured-torus orbit in the modular model, the
four-puncture permutation kernel, the two Penner shear limits, and the quantitative estimates used
in the paper's asymmetry, calibration, and retraction arguments.

## Symmetry and the modular action

`Earthquake.torus_square_orbit` proves that a point `z` in the upper half-plane has an `SL(2, ℤ)`
stabilizer with complex derivative `-1` precisely when `z` lies in the modular orbit of `i`. The
proof transports the factor `c z + d` by conjugation; in the fundamental domain its square is `-1`,
forcing `c = ±1`, `d = 0`, and `z = i`. Conversely, `z ↦ -1/z` realizes derivative `-1` at `i`.
This is the once-punctured-torus case of Theorem 1.6(3)–(4) under the modular identification.

`Earthquake.torus_action_kernel` computes the kernel `{±1}` of the `SL(2, ℤ)` action on the upper
half-plane. `Earthquake.cross_ratio_kernel` gives the Klein four-group `V_4` of puncture
permutations preserving the cross-ratio of every injective complex quadruple (coordinate models for
Theorem 1.5). `Earthquake/HarmonicPoints.lean` also identifies all six anharmonic relabelings and
the three harmonic cross-ratio values with fixed-point derivative `-1`.

## Pinching, shear tangents, pants offsets, and calibration

- **Theorem 1.1 collar calculation (`collar_dilation`, `collar_divergence`, `warped_collar_stretch`):**
  In a circumference-one collar of radius `R = arcosh(1/ε)`, the derivative of the logarithmic
  radial stretch is `1 / (ε √(1 - ε²) R)` and the logarithmic angular stretch derivative is
  nonpositive throughout `|r| ≤ R`. The resulting lower-bound profile diverges with ratio
  `√(1 - ε²) R / log(2/ε) → 1`. `WarpedCollar.lean` verifies the finite tangent-metric stretch
  bound for the explicit radial map between two collars.
- **Lemma 4.1(1) (`markoff_shears`, `stretch_endpoints`, `shear_determinant`):**
  The traces satisfy the Markoff cubic equation. Writing `v = k u + τ/2` uses `(v, u)` as local
  velocity coordinates with normalized determinant identically `1`, giving uniqueness for each integer
  twist without inverting a singular matrix and proving convergence to `(u, τ ± width u)` with
  `0 < width u`.
- **Lemma 4.2(3) (`hexagon_offset`, `pants_radial_estimate`):**
  Rewriting the hexagon ratio as a ratio of two sums of hyperbolic cosines gives a regular formula
  at `b = 0` covering both genuine cuffs and cusps, differentiating along simultaneous exponential
  dilation to prove the uniform error bound `5`.
- **Theorem 1.2(2) (`twist_cube`), Proposition 4.3(1) (`crossing_angle_bound`), and Theorem 5.4 (`retraction_blowup`):**
  Separating-functional proof of perturbed hypercube convex-hull containment (`r + E ≤ R`),
  crossing-angle factor `≤ 1.995` for all `u ≥ 0`, and explicit crossing-length retraction stretch
  converging to `(L/2) tanh(L/4)` and blowing up as `L → +∞`.
