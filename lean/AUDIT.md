# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 8 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Earthquake.collar_dilation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.collar_divergence` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.collar_identities` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.cross_ratio_anharmonic` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.cross_ratio_kernel` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.crossing_angle_bound` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.crossing_length_derivative` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.endpoint_decay` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.harmonic_square_points` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.hexagon_offset` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.markoff_shears` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.mobius_derivative` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.pants_radial_estimate` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.retraction_blowup` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.shear_determinant` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.stretch_endpoints` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.tanh_monotone` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.torus_action_kernel` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.torus_square_orbit` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.twist_cube` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.warped_collar_stretch` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake.width_pos` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
