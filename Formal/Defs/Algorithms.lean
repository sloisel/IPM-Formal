module

public import Formal.Defs.Conic

/-!
# Algorithms 1, 2 and 3 (Sections 2.3, 2.4 and 2.5)

The algorithms are formalized, in exact arithmetic, as transition relations on their states,
following the pseudocode line by line.  A run is a chain of transitions from the initial state,
and the statements about an algorithm quantify over its runs.  Each transition is determined by
its state: the Newton steps are unique under the standing hypotheses, and every choice in the
pseudocode is made by a rule (the largest passing reduction, the largest Armijo step).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-- The bound `r̄ = 2√β / (1 + 2√β)` on the per-node size of a step of Algorithm 1 (line 1). -/
def rbar (β : ℝ) : ℝ := 2 * Real.sqrt β / (1 + 2 * Real.sqrt β)

/-- The radius `β_i` of the level `i` of Algorithm 2: `β_c` on the coarser levels `i < J`, and
`β` on the finest level `J`. -/
def levelRad (J : ℕ) (βc β : ℝ) (i : ℕ) : ℝ := if i < J then βc else β

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A state `(x, λ, μ)` of the path-following algorithms. -/
structure State (P : ConicProgram X) where
  /-- The primal point. -/
  x : X
  /-- The dual point. -/
  l : P.Y
  /-- The parameter. -/
  μ : ℝ

variable (P : ConicProgram X)

/-! ### Algorithm 1: path following with one Newton step per reduction -/

/-- The reduction `α` passes the test of line 7 of Algorithm 1 at `(x, μ)` with the radius `β`,
where `d` is the Newton step (14) towards `(1 - α) μ` (lines 5 and 6): the step is at most `r̄`
in the local norm at every node, and the new pair has nodal proximity at most `β` at
`(1 - α) μ`. -/
def Passes (β μ α : ℝ) (x d : X) : Prop :=
  P.IsNewtonStep ((1 - α) * μ) x d ∧
    ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ rbar β ∧
      P.prox (x + d) (P.newtonDual ((1 - α) * μ) x d) ((1 - α) * μ) k ≤ β

/-- One iteration of Algorithm 1 from the state `s` (lines 3 to 10): the search of lines 4 to 8
tries the reductions of `A` from the largest down and accepts the first that passes, that is the
largest `α ∈ A` that passes, and the state moves to the Newton pair towards `(1 - α) μ`. -/
def Step (β : ℝ) (A : Set ℝ) (s s' : P.State) : Prop :=
  ∃ α ∈ A, ∃ d, P.Passes β s.μ α s.x d ∧
    (∀ α' ∈ A, ∀ d', P.Passes β s.μ α' s.x d' → α' ≤ α) ∧
    s' = ⟨s.x + d, P.newtonDual ((1 - α) * s.μ) s.x d, (1 - α) * s.μ⟩

/-- `Reach j s`: Algorithm 1, started at the state `s₀` with the radius `β`, the reductions `A`
and the tolerance `ε`, reaches the state `s` after `j` iterations; the loop continues while the
duality gap exceeds `ε` (line 2), and returns `(x, λ)` once it does not. -/
inductive Reach (β ε : ℝ) (A : Set ℝ) (s₀ : P.State) : ℕ → P.State → Prop
  | start : Reach β ε A s₀ 0 s₀
  | step {j : ℕ} {s s' : P.State} :
      Reach β ε A s₀ j s → ε < P.gap s.x s.l → P.Step β A s s' → Reach β ε A s₀ (j + 1) s'

/-- Algorithm 1 fails at the state `s` (line 9): the duality gap exceeds `ε`, and no reduction
of `A` passes the test. -/
def Fails (β ε : ℝ) (A : Set ℝ) (s : P.State) : Prop :=
  ε < P.gap s.x s.l ∧ ¬ ∃ s', P.Step β A s s'

/-! ### Algorithm 2: the initial phase, multigrid centering at `μ₀` -/

/-- The Armijo condition of line 9 of Algorithm 2 for the step `γ d` with the decrement `δ`:
`φ(x + γd; μ) ≤ φ(x; μ) - γδ²/4`, where `φ(·; μ)` is `+∞` outside the strictly feasible set. -/
def Armijo (μ : ℝ) (x d : X) (δ γ : ℝ) : Prop :=
  P.Interior (x + γ • d) ∧ P.φ μ (x + γ • d) ≤ P.φ μ x - γ * δ ^ 2 / 4

/-- One damped Newton step of the loop on the level `V` of Algorithm 2 (lines 5 to 10), from `x`
to `x'`: the Newton step `Δx` on the level (lines 5 to 7), whose decrement exceeds
`θ_min^{1/2} β_i` (line 8), and the largest step `γ` among `1, 1/2, 1/4, …` that satisfies the
Armijo condition (line 9). -/
def LevelStep (V : Submodule ℝ X) (μ βi : ℝ) (x x' : X) : Prop :=
  ∃ d, P.IsNewtonStepOn V μ x d ∧ Real.sqrt P.θmin * βi < P.decrement μ x d ∧
    ∃ m : ℕ, P.Armijo μ x d (P.decrement μ x d) ((1 / 2) ^ m) ∧
      (∀ m' < m, ¬ P.Armijo μ x d (P.decrement μ x d) ((1 / 2) ^ m')) ∧
      x' = x + ((1 : ℝ) / 2) ^ m • d

/-- The loop on the level `V` stops at `x` (line 8): its Newton decrement is at most
`θ_min^{1/2} β_i`. -/
def LevelDone (V : Submodule ℝ X) (μ βi : ℝ) (x : X) : Prop :=
  ∃ d, P.IsNewtonStepOn V μ x d ∧ P.decrement μ x d ≤ Real.sqrt P.θmin * βi

/-- `LevelRun V μ βi xs m x`: the loop on the level `V` of Algorithm 2, with the radius `β_i`,
started at `xs`, reaches `x` after `m` Newton steps. -/
inductive LevelRun (V : Submodule ℝ X) (μ βi : ℝ) (xs : X) : ℕ → X → Prop
  | start : LevelRun V μ βi xs 0 xs
  | step {m : ℕ} {x x' : X} :
      LevelRun V μ βi xs m x → P.LevelStep V μ βi x x' → LevelRun V μ βi xs (m + 1) x'

/-- The value (17) that line 1 of Algorithm 2 gives to `μ₀` when it is not prescribed:
`μ₀ = -cᵀM(u₀)⁻¹b / bᵀM(u₀)⁻¹b` with `b = Gᵀ Θ ∇F(u₀)`, or `1` if this value is not positive;
here `z = M(u₀)⁻¹ b`. -/
def DefaultMu (x₀ : X) (μ₀ : ℝ) : Prop :=
  ∃ z : X,
    (∀ d, P.mForm (P.u x₀) z d =
      ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x₀ k)) (P.G k d)) ∧
    μ₀ = (let v := -P.c z / ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x₀ k)) (P.G k z)
          if 0 < v then v else 1)

/-- `Alg2Reach m (i, mᵢ, x)`: Algorithm 2, run from `x₀` with the levels `V 1 ⊆ ⋯ ⊆ V J`, the
radii `β_c` (coarser levels) and `β` (finest level) and the parameter `μ₀`, reaches the point `x`
on the level `i` after `m` Newton steps in all, `mᵢ` of them on the level `i` (lines 2 to 12). -/
inductive Alg2Reach (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) :
    ℕ → ℕ × ℕ × X → Prop
  | start : Alg2Reach V J βc β μ₀ x₀ 0 (1, 0, x₀)
  | step {m i mi : ℕ} {x x' : X} : Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelStep (V i) μ₀ (levelRad J βc β i) x x' →
      Alg2Reach V J βc β μ₀ x₀ (m + 1) (i, mi + 1, x')
  | next {m i mi : ℕ} {x : X} : Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelDone (V i) μ₀ (levelRad J βc β i) x → i < J →
      Alg2Reach V J βc β μ₀ x₀ m (i + 1, 0, x)

/-- `Alg2Out m s`: Algorithm 2 returns the state `s = (x, λ, μ₀)` after `m` Newton steps in all:
the loop on the finest level has stopped at `x`, with the decrement at most `θ_min^{1/2} β`, and
`λ = -μ₀ Θ (∇F(u) + H(u) Δu)` with the Newton step `Δu = GΔx` of that level (lines 13 and 14). -/
def Alg2Out (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) (m : ℕ) (s : P.State) :
    Prop :=
  ∃ mi d, P.Alg2Reach V J βc β μ₀ x₀ m (J, mi, s.x) ∧ P.IsNewtonStepOn (V J) μ₀ s.x d ∧
    P.decrement μ₀ s.x d ≤ Real.sqrt P.θmin * β ∧ s.l = P.newtonDual μ₀ s.x d ∧ s.μ = μ₀

/-! ### Algorithm 3: path following with radius refinement -/

/-- The reductions `A_β = {α ∈ A : α > α_min} ∪ {α_min}`, `α_min = β / √ϑ_max`, of line 3 of
Algorithm 3. -/
def truncA (A : Set ℝ) (β : ℝ) : Set ℝ :=
  {α ∈ A | β / Real.sqrt P.ϑmax < α} ∪ {β / Real.sqrt P.ϑmax}

/-- A state of Algorithm 3: the current radius `β`, the starting state `(x_start, λ_start, μ₀)`
of the current call of Algorithm 1, and the current state of that call. -/
structure Alg3State where
  /-- The current radius. -/
  β : ℝ
  /-- The starting state of the current call of Algorithm 1. -/
  start : P.State
  /-- The current state of the current call of Algorithm 1. -/
  cur : P.State

/-- `Alg3Reach c i r t`: Algorithm 3, run from `x₀` with the levels `V 1 ⊆ ⋯ ⊆ V J` and the
radius `β_c` for Algorithm 2, the starting radius `β₀`, the parameter `μ₀`, the tolerance `ε`
and the reductions `A`, reaches the state `t` after `c` calls of Algorithm 1, `i` iterations of
Algorithm 1 in all (an iteration whose search fails included), and `r` Newton steps in the
re-centerings of line 7.  Line 1 runs
Algorithm 2 from `x₀` with the radii `min(β_c, β₀)` and `β₀`; each call of Algorithm 1 uses the
current radius `β` and the reductions `A_β` (lines 3 and 4); when it fails, the radius is divided
by `4` (line 6) and the starting pair is re-centered at the same `μ₀` by Algorithm 2 on the
single level `X` with the new radius (line 7).  The algorithm returns the current pair once its
duality gap is at most `ε`. -/
inductive Alg3Reach (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β₀ μ₀ ε : ℝ) (A : Set ℝ) (x₀ : X) :
    ℕ → ℕ → ℕ → P.Alg3State → Prop
  | start {m : ℕ} {s : P.State} : P.Alg2Out V J (min βc β₀) β₀ μ₀ x₀ m s →
      Alg3Reach V J βc β₀ μ₀ ε A x₀ 1 0 0 ⟨β₀, s, s⟩
  | iter {c i r : ℕ} {t : P.Alg3State} {s' : P.State} : Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      ε < P.gap t.cur.x t.cur.l → P.Step t.β (P.truncA A t.β) t.cur s' →
      Alg3Reach V J βc β₀ μ₀ ε A x₀ c (i + 1) r ⟨t.β, t.start, s'⟩
  | refine {c i r m : ℕ} {t : P.Alg3State} {s : P.State} :
      Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t → P.Fails t.β ε (P.truncA A t.β) t.cur →
      P.Alg2Out (fun _ => ⊤) 1 (t.β / 4) (t.β / 4) t.start.μ t.start.x m s →
      Alg3Reach V J βc β₀ μ₀ ε A x₀ (c + 1) (i + 1) (r + m) ⟨t.β / 4, s, s⟩

end ConicProgram

end IPM
