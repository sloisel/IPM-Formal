module

public import Formal.Defs.Conic

/-!
# Algorithms `alg:main`, `alg:start` and `alg:refine`

Sections `s:newton`, `s:start` and `s:refine` of the paper.
The algorithms are formalized, in exact arithmetic, as transition relations on their states,
following the pseudocode line by line.  A run is a chain of transitions from the initial state,
and the statements about an algorithm quantify over its runs.  Each transition is determined by
its state: the Newton steps are unique under the standing hypotheses, and every choice in the
pseudocode is made by a rule (the largest passing reduction, the largest Armijo step).

The definitions of this part that the statements of the main theorems use are in
`Formal.Defs.Core`, which this file imports; this file holds the others.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-- The coarsest level that resolves `μ` (Theorem `t:initial` (c)): the least `i ≥ 1` with
`μ² m_i ≥ C_R²`, where `m_i = dim V i` (and `0` if there is none). -/
def resLevel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (V : ℕ → Submodule ℝ X)
    (CR μ : ℝ) : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ CR ^ 2 ≤ μ ^ 2 * Module.finrank ℝ (V i)}

/-- The values `μ̂_s` of `μ` along the stages of Theorem `t:initial` (c): `1/μ̂_s = min(1/μ° + (s - 1) δ,
1/μ₀)` for `s ≥ 1`, so that `1/μ` grows by `δ` (the paper's increment `θ`) from stage to stage until
`μ` reaches `μ₀`. -/
def descMu (μ₀ μc δ : ℝ) (s : ℕ) : ℝ := 1 / min (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀)

/-- The number `K = ⌈(1/μ₀ - 1/μ°) / δ⌉` of the stages of Theorem `t:initial` (c) that lower `μ`. -/
def descK (μ₀ μc δ : ℝ) : ℕ := ⌈(1 / μ₀ - 1 / μc) / δ⌉₊

/-- The levels of the stages of Theorem `t:initial` (c): the coarsest level that resolves `μ̂_s` and,
after the stage `K + 1`, at which `μ` has reached `μ₀`, one more level per stage. -/
def descLev {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (V : ℕ → Submodule ℝ X)
    (CR μ₀ μc δ : ℝ) (s : ℕ) : ℕ :=
  resLevel V CR (descMu μ₀ μc δ s) + (s - 1 - descK μ₀ μc δ)

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (P : ConicProgram X)

/-! ### Algorithm `alg:start`: the initial phase, multigrid centering along stages -/

/-- `LevelRun V μ βi xs m x`: the loop on the level `V` of Algorithm `alg:start`, with the radius
`β_i`, started at `xs`, reaches `x` after `m` Newton steps. -/
inductive LevelRun (V : Submodule ℝ X) (μ βi : ℝ) (xs : X) : ℕ → X → Prop
  | start : LevelRun V μ βi xs 0 xs
  | step {m : ℕ} {x x' : X} :
      LevelRun V μ βi xs m x → P.LevelStep V μ βi x x' → LevelRun V μ βi xs (m + 1) x'

/-- The value (e:mu0) that line 1 of Algorithm `alg:start` gives to `μ₀` when it is not prescribed:
`μ₀ = -cᵀM(u₀)⁻¹b / bᵀM(u₀)⁻¹b` with `b = Gᵀ Θ ∇F(u₀)`, or `1` if this value is not positive;
here `z = M(u₀)⁻¹ b`. -/
def DefaultMu (x₀ : X) (μ₀ : ℝ) : Prop :=
  ∃ z : X,
    (∀ d, P.mForm (P.u x₀) z d =
      ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x₀ k)) (P.G k d)) ∧
    μ₀ = (let v := -P.c z / ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x₀ k)) (P.G k z)
          if 0 < v then v else 1)

/-! ### Algorithm `alg:start` along stages

`Alg2Reach` and `Alg2Out` are Algorithm `alg:start` with the default stages `(1, μ₀), …, (J, μ₀)`;
the following are Algorithm `alg:start` along any stages `(lev s, mu s)`, `s = 1, …, S`. -/

/-- The stage `(i, μ)` of Algorithm `alg:start` is *resolved* (Section `s:initial`), with the
constants `C_I`, `C_A` and `C_R` and `m_i = dim V i`, if `μ² m_i ≥ C_R²` and the central point
`x(μ)`, with `u = u(μ)`, satisfies (I) `κ_i(u) ≤ C_I m_i^{1/2}` and (A) the per-node distances `r_k
= ‖(Gw + a - u)_k‖_{u_k}` of some `w ∈ x₀ + V i` to `u` satisfy `max_k r_k ≤ 1/10` and `(∑_k θ_k
r_k²)^{1/2} ≤ C_A / (μ m_i)`. -/
def Resolved (V : ℕ → Submodule ℝ X) (x₀ : X) (CI CA CR : ℝ) (i : ℕ) (μ : ℝ) : Prop :=
  CR ^ 2 ≤ μ ^ 2 * Module.finrank ℝ (V i) ∧ ∃ xc, P.IsCentral μ xc ∧
    P.KappaBound (V i) (P.u xc) (CI * Real.sqrt (Module.finrank ℝ (V i))) ∧
    ∃ w, w - x₀ ∈ V i ∧ P.maxNorm (P.u xc) (P.u w - P.u xc) ≤ 1 / 10 ∧
      P.norm2 (P.u xc) (P.u w - P.u xc) ≤ CA / (μ * Module.finrank ℝ (V i))

end ConicProgram

end IPM
