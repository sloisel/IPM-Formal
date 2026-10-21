# IPM-Formal

Lean 4 formalization accompanying the paper *Regularity and the complexity of
interior-point methods for convex variational problems* (S. Loisel).

Every definition of the paper is formalized, and every numbered result and algorithm is stated
and proved, with no `sorry` and with the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) only.  The statements are the paper's; the few hypotheses that the Lean makes
explicit (a tolerance below the initial gap, at least one variable, at least one interior vertex)
are listed in `formalization.tex`, together with notes on the proofs and on the one claim of the
paper that could not be proved and was removed (the count with the speed).   `statements.tex` sets
every statement of the paper side by side with a transcription of the Lean statement in the
paper's notation, with the differences flagged, for checking faithfulness without reading Lean.

## Contents

`Formal/Defs/` holds the definitions, `Formal/` the statements, one file per part of the paper.

| file                                | contents                                                     |
| ----------------------------------- | ------------------------------------------------------------ |
| `Formal/Defs/Barriers.lean`         | cones, self-concordant barriers, local norms (Section 2.1)   |
| `Formal/Defs/Conic.lean`            | the program, the central path, proximities, Newton steps, stability constants |
| `Formal/Defs/Algorithms.lean`       | Algorithms 1, 2 and 3                                        |
| `Formal/Defs/GeneralCones.lean`     | Assumption 5.1, `Λ*` and `Λ₀`                                |
| `Formal/Defs/Variational.lean`      | discretized variational problems (Section 6)                 |
| `Formal/Defs/Mesh.lean`             | the one-dimensional meshes, the discrete Green's function, the family of Section 7.3 |
| `Formal/Defs/PredictorCorrector.lean` | Algorithm 4                                                |

The Lean identifiers `θ`, `θmin`, `ωθ`, `rθ` are the paper's averaging weights `ν_k`, `ν_min`,
`ω_ν`, `r_ν`, and `ν` (in `Nondeg`, `IsRegularChart`) is the paper's coefficient `κ` of `-log ρ` at
a regular boundary point.

The definitions are in the paper's units of the averaged barrier `F_θ`. The classical arguments
of Sections 3 and 4.4 are carried out in the normalized units of `F_θ / θ_min`, through the
internal definitions and the dictionary of `Formal/Normalized.lean`; the theorems with the suffix
`_n` are these normalized forms, and the theorems below state the paper's results.

The algorithms are transition relations on their states, in exact arithmetic, following the
pseudocode line by line; the statements about an algorithm quantify over its runs.

| paper                                                    | Lean (namespace `IPM`)                                   |
| -------------------------------------------------------- | -------------------------------------------------------- |
| Algorithm 1                                              | `ConicProgram.Step`, `Reach`, `Fails`                    |
| Algorithm 2                                              | `ConicProgram.LevelStep`, `LevelRun`, `Alg2Reach`, `Alg2Out`, `DefaultMu` |
| Algorithm 3                                              | `ConicProgram.truncA`, `Alg3Reach`                       |
| Algorithm 4                                              | `ConicProgram.IsPCDirs`, `pcSearch`, `PCCertificate`, `PCStep`, `PCReach` |
| Assumption 2.2                                           | `ConicProgram.Standing`                                  |
| Definitions 2.4 and 4.1                                  | `ConicProgram.prox`, `proxTwo`, `proxInf`, `InNbhd2`, `InNbhd` |
| Definition 4.5                                           | `ConicProgram.StabBound`, `stab`, `SpeedBound`, `speed`  |
| Assumption 5.1                                           | `ConicProgram.Nondeg`, `IsNondeg`                        |
| Theorem 2.1 (a) to (e): facts on barriers                | `barrier_dikin`, `barrier_homogeneity`, `barrier_dual_interior`, `barrier_gradient_remainder`, `barrier_value_bounds`, `varpiStar_le` |
| Proposition 2.3: the central path                        | `ConicProgram.central_path`                              |
| Theorem 3.1: the classical bound                         | `ConicProgram.classical_bound`                           |
| Proposition 3.2: the starting pair                       | `ConicProgram.starting_pair`                             |
| Proposition 3.3: the output of the initial phase         | `ConicProgram.initial_phase_output`                      |
| Lemma 4.2: duality gap                                   | `ConicProgram.duality_gap`                               |
| Lemma 4.3: reducing the target                           | `ConicProgram.reducing_target`                           |
| Lemma 4.4: one Newton step                               | `ConicProgram.one_newton_step`                           |
| Lemma 4.6: elementary properties                         | `ConicProgram.stability_elementary`, `speed_on_path`     |
| Corollary 4.7: the two sources of the Newton step        | `ConicProgram.two_sources`                               |
| Lemma 4.8: continuation of `Λ_∞`                          | `ConicProgram.continuation_stab`, `continuation_stab_point` |
| Lemma 4.9: distance from proximity                      | `ConicProgram.distance_from_proximity`                   |
| Theorem 4.10 (a), (b), (c): the per-node bound           | `ConicProgram.per_node_bound_a`, `_b`, `_c`              |
| Lemma 4.12: one level                                    | `ConicProgram.one_level`                                 |
| Lemma 4.13: the starting points of the levels            | `ConicProgram.level_starts`                              |
| Theorem 4.14: the multigrid initial phase                | `multigrid_initial_phase`                                |
| Lemma 5.2: the solution and the path                     | `ConicProgram.solution_and_path`                         |
| Theorem 5.3: the limit                                   | `ConicProgram.limit_of_stability`                        |
| Lemma 6.1: reduction to gradient fields                  | `reduction_to_gradients`                                 |
| Lemma 6.2: the limit                                     | `limit_regular`                                          |
| Lemma 6.3: eliminating the slack                         | `eliminating_slack`                                      |
| Lemma 6.4: smoothing near regular gradients              | `smoothing`                                              |
| Theorem 6.5: the end of the path                         | `end_of_path`                                            |
| Proposition 7.1: one dimension                           | `one_dimension`                                          |
| Lemma 7.2: discrete gradients                            | `discrete_gradients_1d`                                  |
| Theorem 7.3: one dimension                               | `one_dimension_mesh`                                     |
| Lemma 7.4: stability from the Green's function           | `green_stability`                                        |
| Theorem 7.5: higher dimensions                           | `higher_dimensions`                                      |
| Theorem 7.9: the bound is attained                       | `bound_attained`                                         |
| The support bound (41) and the certificate of Algorithm 4 | `support_bound`, `ConicProgram.pc_certificate`, `pc_sound` |

Each will be proved in the development and checked to rest on Lean's standard axioms alone.

`Challenge.lean` is the Palomar challenge file: it imports only Mathlib and states the main
theorems (Theorems 4.10, 5.3, 6.5 and 7.5 and Proposition 7.1) with `sorry` bodies.  It is
generated by `scripts/make-challenge.py`, which copies the statements and every definition they
use verbatim from the development, so that the two cannot drift apart; edit the development and
rerun the script, never the challenge file.

## Layout, and why

Only the proof is versioned here, a small amount of `.lean` source.  Everything it
depends on is *declared*, not stored:

    lean-toolchain           the compiler version, leanprover/lean4:v4.35.0-rc2
    lakefile.toml            what we require: mathlib at the tag v4.35.0-rc2
    lake-manifest.json       the exact commit of mathlib and of its transitive dependencies

These are the pins of the [Palomar](https://palomar-registry.org/) starter template
(PalomarRegistry/PalomarTemplate), which follows the registry's current requirements:
Lean v4.35.0-rc2 or later, the first toolchain that ships `lake comparator`, and Lean's
module system in every source file (a `module` header, `public import` for imports the
public interface needs, at most 10,000 lines per file).

`.lake/` holds the fetched packages and all build output, about 8 GB, most of it
mathlib's compiled `.olean` files.  It is derived, so it is gitignored.  It is also
marked so that Dropbox does not sync it, with Dropbox's own flag and with the one it
honours when it runs on macOS File Provider:

    xattr -w com.dropbox.ignored 1 .lake
    xattr -w 'com.apple.fileprovider.ignore#P' 1 .lake

The marking must be in place before anything is written to `.lake/`, or Dropbox starts
uploading several gigabytes.  `scripts/setup.sh` does it first, so use that script to
(re)create `.lake/`, including after an `rm -rf .lake`.

## Build

    bash scripts/setup.sh        # marks .lake, checks the sources, fetches mathlib's cache, builds

or, once `.lake/` exists and is marked:

    python3 scripts/check-lean-sources.py
    lake exe cache get
    lake build                            # the development (no sorry)
    python3 scripts/make-challenge.py     # regenerate Challenge.lean (--check: verify it is current)
    lake build Challenge                  # the challenge (sorry warnings expected)

## Palomar

The registry's layout will be completed with the first registered theorem, as in the
template: `Challenge.lean` states the theorems with `sorry` bodies and imports only
mathlib, `Solution.lean` proves them by importing the development, `comparator.json`
names them for `lake comparator`, and `formalization.yaml` carries the registry
metadata.  `scripts/check-lean-sources.py` is the template's check of the source
requirements.

## License

Apache 2.0 (see `LICENSE`), as in the Palomar starter template.  Mathlib, on which this
development depends, is separately licensed; it is fetched by `lake`, not redistributed here.
