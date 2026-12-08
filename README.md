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
The definitions that the main theorems use are gathered in `Formal/Defs/Core.lean`, in the order of
the paper; the other files of `Formal/Defs/` import it and hold the remaining definitions of their
part.

| file                                | contents                                                     |
| ----------------------------------- | ------------------------------------------------------------ |
| `Formal/Defs/Core.lean`             | every definition of the main statements: cones, barriers and local norms, the program, the central path, proximities, Newton steps, stability constants, Algorithms `alg:main`, `alg:start` and `alg:refine`, Assumption `a:nondeg` with `Λ*` and `Λ₀`, discretized variational problems, the one-dimensional meshes, the discrete Green's function, the family of Section `s:sharp` |
| `Formal/Defs/Barriers.lean`         | the other definitions on barriers (Section `s:barriers`)             |
| `Formal/Defs/Conic.lean`            | the other per-node quantities: the central dual, dual and `ℓ²` norms, `ℓ²` proximities, the speed, the constants of the initial phase |
| `Formal/Defs/Algorithms.lean`       | the other definitions of Algorithm `alg:start`: `LevelRun`, `DefaultMu`, resolved stages    |
| `Formal/Defs/Variational.lean`      | the other definitions on variational problems (Section `s:varprob`)    |
| `Formal/Defs/Mesh.lean`             | the other definitions in one dimension (Section `s:mesh1d`)          |
| `Formal/Defs/PredictorCorrector.lean` | Algorithm `alg:pc`                                                |

The Lean identifiers `θ`, `θmin`, `ωθ`, `rθ` are the paper's averaging weights `ν_k`, `ν_min`,
`ω_ν`, `r_ν`, and `ν` (in `Nondeg`, `IsRegularChart`) is the paper's coefficient `κ` of `-log ρ` at
a regular boundary point.

The definitions are in the paper's units of the averaged barrier `F_θ`. The classical arguments
of Sections `s:classical` and `s:initial` are carried out in the normalized units of `F_θ / θ_min`, through the
internal definitions and the dictionary of `Formal/Normalized.lean`; the theorems with the suffix
`_n` are these normalized forms, and the theorems below state the paper's results.

The algorithms are transition relations on their states, in exact arithmetic, following the
pseudocode line by line; the statements about an algorithm quantify over its runs.

| paper                                                    | Lean (namespace `IPM`)                                   |
| -------------------------------------------------------- | -------------------------------------------------------- |
| Algorithm `alg:main`                                              | `ConicProgram.Step`, `Reach`, `Fails`                    |
| Algorithm `alg:start`                                              | `ConicProgram.LevelStep`, `LevelRun`, `Alg2Reach`, `Alg2Out`, `DefaultMu`; along stages: `IsStages`, `ConicProgram.Alg2SReach`, `Alg2SOut`, `Alg2AnyOut` |
| Algorithm `alg:refine`                                              | `ConicProgram.truncA`, `Alg3Reach`                       |
| Algorithm `alg:pc`                                              | `ConicProgram.IsPCDirs`, `pcSearch`, `PCCertificate`, `PCStep`, `PCReach` |
| Assumption `a:standing`                                           | `ConicProgram.Standing`                                  |
| Definitions `d:nbhd` and `d:nbhdinf`                                  | `ConicProgram.prox`, `proxTwo`, `proxInf`, `InNbhd2`, `InNbhd` |
| Definition `d:constants`                                           | `ConicProgram.StabBound`, `stab` (and the auxiliary `SpeedBound`, `speed`) |
| Assumption `a:nondeg`                                           | `ConicProgram.Nondeg`, `IsNondeg`                        |
| Theorem `t:facts` (a) to (e): facts on barriers                | `barrier_dikin`, `barrier_homogeneity`, `barrier_dual_interior`, `barrier_gradient_remainder`, `barrier_value_bounds`, `varpiStar_le` |
| Proposition `p:path`: the central path                        | `ConicProgram.central_path`                              |
| Theorem `t:classical`: the classical bound                         | `ConicProgram.classical_bound`                           |
| Proposition `p:start`: the starting pair                       | `ConicProgram.starting_pair`                             |
| Proposition `p:output`: the output of the initial phase         | `ConicProgram.initial_phase_output`                      |
| Lemma `l:gapinf`: duality gap                                   | `ConicProgram.duality_gap`                               |
| Lemma `l:targetinf`: reducing `μ`                                  | `ConicProgram.reducing_target`                           |
| Lemma `l:newtoninf`: one Newton step                               | `ConicProgram.one_newton_step`                           |
| Lemma `l:constants`: elementary properties                         | `ConicProgram.stability_elementary` (`speed_on_path` is beyond the paper) |
| Corollary `c:step`: the two sources of the Newton step        | `ConicProgram.two_sources`                               |
| Lemma `l:propagation`: continuation of `Λ_∞`                          | `ConicProgram.continuation_stab`, `continuation_stab_point` |
| Lemma `l:distance`: distance from proximity                      | `ConicProgram.distance_from_proximity`                   |
| Theorem `t:main` (a), (b), (c): the per-node bound           | `ConicProgram.per_node_bound_a`, `_b`, `_c` (from an output of Algorithm `alg:start`: `per_node_bound_a_alg2`, `_b_alg2`, through `alg2_start_pair`) |
| Lemma `l:level`: one stage                                    | `ConicProgram.one_level`                                 |
| Lemma `l:levelstart`: the starting points of the stages            | `ConicProgram.level_starts`, `stage_starts`              |
| Theorem `t:initial` (a), (b), (c): the multigrid initial phase  | `ConicProgram.multigrid_initial_phase_a`, `_b`, `_c` (with `ConicProgram.Resolved`, `resLevel`, `descMu`, `descK`, `descLev`) |
| beyond the paper (Euclidean conditions, once sketched after Theorem `t:initial`) | `multigrid_initial_phase_euclid`                         |
| Lemma `l:nondeg`: the solution and the path                     | `ConicProgram.solution_and_path`                         |
| Theorem `t:layered`: the limit                                   | `ConicProgram.limit_of_stability`                        |
| Lemma `l:reduction`: reduction to gradient fields                  | `reduction_to_gradients`                                 |
| Lemma `l:limitreg`: the limit                                     | `limit_regular`                                          |
| Lemma `l:slack`: eliminating the slack                         | `eliminating_slack`                                      |
| Lemma `l:smoothing`: smoothing near regular gradients              | `smoothing`                                              |
| Theorem `t:endpath`: the end of the path                         | `end_of_path`                                            |
| Proposition `p:1d`: one dimension                           | `one_dimension`                                          |
| Lemma `l:grad1d`: discrete gradients                            | `discrete_gradients_1d`                                  |
| Theorem `t:mesh1d`: one dimension                               | `one_dimension_mesh`                                     |
| Lemma `l:green`: stability from the Green's function           | `green_stability`                                        |
| Theorem `t:mesh2d`: higher dimensions                           | `higher_dimensions`                                      |
| Theorem `t:sharp`: the bound is attained                       | `bound_attained`                                         |
| The support bound (e:support) and the certificate of Algorithm `alg:pc` | `support_bound`, `ConicProgram.pc_certificate`, `pc_sound` |

The paper's results are cited, here and in the Lean sources, by their LaTeX labels; `paper-labels.md`,
generated from the paper's sources by `scripts/paper-labels.py`, gives their numbers in the current
version of the paper (`paper-labels.tex` does the same for `statements.tex` and `formalization.tex`).
Each will be proved in the development and checked to rest on Lean's standard axioms alone.

`Challenge.lean` is the Palomar challenge file: it imports only Mathlib and states the main
theorems (Theorems `t:main`, `t:layered`, `t:endpath`, `t:mesh2d` and `t:sharp` and Proposition `p:1d`) with `sorry` bodies.  It is
generated by `scripts/make-challenge.py`, which copies the module `Formal/Defs/Core.lean` whole,
in order, and the statements verbatim from the development, so that the two cannot drift apart;
edit the development and rerun the script, never the challenge file.  The definitions are copied
as one module rather than picked from several because Lean names the auxiliary proofs that it
abstracts out of a definition (an instance argument, say) after the first declaration of the
module that needs them; `lake comparator` compares these auxiliary constants too, so the challenge
and the development agree only if both elaborate the same definitions in the same order in one
module.  The script fails if a main statement uses a definition outside `Formal/Defs/Core.lean`.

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
    python3 scripts/paper-labels.py       # regenerate paper-labels.md/.tex from ../focm.{tex,aux} (--check)
    lake build Challenge                  # the challenge (sorry warnings expected)
    bash scripts/audit-axioms.sh          # every declaration: no sorry, standard axioms only
    bash scripts/verify-comparator.sh     # Solution against Challenge (Linux, needs bubblewrap;
                                          # elsewhere add --inadvisably-no-sandbox)

## Palomar

The layout is that of the [Palomar](https://palomar-registry.org/) starter template.
`Challenge.lean` states the main theorems with `sorry` bodies and imports only mathlib.
`Solution.lean` imports the development, which proves them under the same names.
`comparator.json` names them for `lake comparator`, which checks that each has the same
statement in the two modules, with the same definitions, that its proof uses no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`, and that Lean's kernel and the
toolchain's independent kernels (NanoDa, con-ron) accept it.  `formalization.yaml`, the
registry metadata, will come with the registration.  `scripts/check-lean-sources.py` is
the template's check of the source requirements.

## Continuous integration

`.github/workflows/ci.yml` runs on every push: the source requirements, that
`Challenge.lean` is current, the build, `scripts/audit-axioms.sh` and
`scripts/verify-comparator.sh`.  `lake build` only warns about a `sorry`; the last two
steps are the ones that reject it, the first for every declaration of the development
and the second, with the comparison of the statements, for the theorems of the challenge.

## License

Apache 2.0 (see `LICENSE`), as in the Palomar starter template.  Mathlib, on which this
development depends, is separately licensed; it is fetched by `lake`, not redistributed here.
