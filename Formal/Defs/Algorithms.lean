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
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-- The bound `r̄ = 2√β / (1 + 2√β)` on the per-node size of a step of Algorithm `alg:main` (line
1). -/
def rbar (β : ℝ) : ℝ := 2 * Real.sqrt β / (1 + 2 * Real.sqrt β)

/-- The radius `β_i` of the level `i` of Algorithm `alg:start`: `β_c` on the coarser levels `i < J`,
and `β` on the finest level `J`. -/
def levelRad (J : ℕ) (βc β : ℝ) (i : ℕ) : ℝ := if i < J then βc else β

/-- Stages of Algorithm `alg:start` for the levels `1, …, J`: the stage `s = 1, …, S` works on the
level `lev s` with the value `mu s > 0` of `μ`; the level does not decrease, `μ` does not increase,
and the last stage is on the finest level `J`. -/
def IsStages (lev : ℕ → ℕ) (mu : ℕ → ℝ) (S J : ℕ) : Prop :=
  1 ≤ S ∧ lev S = J ∧ (∀ s, 1 ≤ s → s ≤ S → 1 ≤ lev s ∧ lev s ≤ J ∧ 0 < mu s) ∧
    ∀ s, 1 ≤ s → s < S → lev s ≤ lev (s + 1) ∧ mu (s + 1) ≤ mu s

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

/-- A state `(x, λ, μ)` of the path-following algorithms. -/
structure State (P : ConicProgram X) where
  /-- The primal point. -/
  x : X
  /-- The dual point. -/
  l : P.Y
  /-- The parameter. -/
  μ : ℝ

variable (P : ConicProgram X)

/-! ### Algorithm `alg:main`: path following with one Newton step per reduction -/

/-- The reduction `α` passes the test of line 7 of Algorithm `alg:main` at `(x, μ)` with the radius
`β`, where `d` is the Newton step (e:newton) towards `(1 - α) μ` (lines 5 and 6): the step is at
most `r̄` in the local norm at every node, and the new pair has nodal proximity at most `β` at `(1 -
α) μ`. -/
def Passes (β μ α : ℝ) (x d : X) : Prop :=
  P.IsNewtonStep ((1 - α) * μ) x d ∧
    ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ rbar β ∧
      P.prox (x + d) (P.newtonDual ((1 - α) * μ) x d) ((1 - α) * μ) k ≤ β

/-- One iteration of Algorithm `alg:main` from the state `s` (lines 3 to 10): the search of lines 4
to 8 tries the reductions of `A` from the largest down and accepts the first that passes, that is
the largest `α ∈ A` that passes, and the state moves to the Newton pair towards `(1 - α) μ`. -/
def Step (β : ℝ) (A : Set ℝ) (s s' : P.State) : Prop :=
  ∃ α ∈ A, ∃ d, P.Passes β s.μ α s.x d ∧
    (∀ α' ∈ A, ∀ d', P.Passes β s.μ α' s.x d' → α' ≤ α) ∧
    s' = ⟨s.x + d, P.newtonDual ((1 - α) * s.μ) s.x d, (1 - α) * s.μ⟩

/-- `Reach j s`: Algorithm `alg:main`, started at the state `s₀` with the radius `β`, the reductions
`A` and the tolerance `ε`, reaches the state `s` after `j` iterations; the loop continues while the
duality gap exceeds `ε` (line 2), and returns `(x, λ)` once it does not. -/
inductive Reach (β ε : ℝ) (A : Set ℝ) (s₀ : P.State) : ℕ → P.State → Prop
  | start : Reach β ε A s₀ 0 s₀
  | step {j : ℕ} {s s' : P.State} :
      Reach β ε A s₀ j s → ε < P.gap s.x s.l → P.Step β A s s' → Reach β ε A s₀ (j + 1) s'

/-- Algorithm `alg:main` fails at the state `s` (line 9): the duality gap exceeds `ε`, and no
reduction of `A` passes the test. -/
def Fails (β ε : ℝ) (A : Set ℝ) (s : P.State) : Prop :=
  ε < P.gap s.x s.l ∧ ¬ ∃ s', P.Step β A s s'

/-! ### Algorithm `alg:start`: the initial phase, multigrid centering along stages -/

/-- The Armijo condition of line 9 of Algorithm `alg:start` for the step `γ d` with the decrement
`δ`: `φ(x + γd; μ) ≤ φ(x; μ) - γδ²/4`, where `φ(·; μ)` is `+∞` outside the strictly feasible set. -/
def Armijo (μ : ℝ) (x d : X) (δ γ : ℝ) : Prop :=
  P.Interior (x + γ • d) ∧ P.φ μ (x + γ • d) ≤ P.φ μ x - γ * δ ^ 2 / 4

/-- One damped Newton step of the loop on the level `V` of Algorithm `alg:start` (lines 5 to 10),
from `x` to `x'`: the Newton step `Δx` on the level (lines 5 to 7), whose decrement exceeds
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

/-- `Alg2Reach m (i, mᵢ, x)`: Algorithm `alg:start` with the default stages, run from `x₀` with the
levels `V 1 ⊆ ⋯ ⊆ V J`, the radii `β_c` (coarser levels) and `β` (finest level) and the parameter
`μ₀`, reaches the point `x` on the level `i` after `m` Newton steps in all, `mᵢ` of them on the
level `i` (lines 2 to 12). -/
inductive Alg2Reach (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) :
    ℕ → ℕ × ℕ × X → Prop
  | start : Alg2Reach V J βc β μ₀ x₀ 0 (1, 0, x₀)
  | step {m i mi : ℕ} {x x' : X} : Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelStep (V i) μ₀ (levelRad J βc β i) x x' →
      Alg2Reach V J βc β μ₀ x₀ (m + 1) (i, mi + 1, x')
  | next {m i mi : ℕ} {x : X} : Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelDone (V i) μ₀ (levelRad J βc β i) x → i < J →
      Alg2Reach V J βc β μ₀ x₀ m (i + 1, 0, x)

/-- `Alg2Out m s`: Algorithm `alg:start` returns the state `s = (x, λ, μ₀)` after `m` Newton steps
in all: the loop on the finest level has stopped at `x`, with the decrement at most `θ_min^{1/2} β`,
and `λ = -μ₀ Θ (∇F(u) + H(u) Δu)` with the Newton step `Δu = GΔx` of that level (lines 13 and 14).
-/
def Alg2Out (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) (m : ℕ) (s : P.State) :
    Prop :=
  ∃ mi d, P.Alg2Reach V J βc β μ₀ x₀ m (J, mi, s.x) ∧ P.IsNewtonStepOn (V J) μ₀ s.x d ∧
    P.decrement μ₀ s.x d ≤ Real.sqrt P.θmin * β ∧ s.l = P.newtonDual μ₀ s.x d ∧ s.μ = μ₀

/-! ### Algorithm `alg:start` along stages

`Alg2Reach` and `Alg2Out` are Algorithm `alg:start` with the default stages `(1, μ₀), …, (J, μ₀)`;
the following are Algorithm `alg:start` along any stages `(lev s, mu s)`, `s = 1, …, S`. -/

/-- `Alg2SReach m (s, mₛ, x)`: Algorithm `alg:start`, run from `x₀` with the levels `V`, along the
stages `(lev s, mu s)`, `s = 1, …, S`, with the radius `β_c` in every stage but the last and `β` in
the last, reaches the point `x` in the stage `s` after `m` Newton steps in all, `mₛ` of them in the
stage `s` (lines 2 to 12). -/
inductive Alg2SReach (V : ℕ → Submodule ℝ X) (lev : ℕ → ℕ) (mu : ℕ → ℝ) (S : ℕ) (βc β : ℝ)
    (x₀ : X) : ℕ → ℕ × ℕ × X → Prop
  | start : Alg2SReach V lev mu S βc β x₀ 0 (1, 0, x₀)
  | step {m s ms : ℕ} {x x' : X} : Alg2SReach V lev mu S βc β x₀ m (s, ms, x) →
      P.LevelStep (V (lev s)) (mu s) (levelRad S βc β s) x x' →
      Alg2SReach V lev mu S βc β x₀ (m + 1) (s, ms + 1, x')
  | next {m s ms : ℕ} {x : X} : Alg2SReach V lev mu S βc β x₀ m (s, ms, x) →
      P.LevelDone (V (lev s)) (mu s) (levelRad S βc β s) x → s < S →
      Alg2SReach V lev mu S βc β x₀ m (s + 1, 0, x)

/-- `Alg2SOut m s`: Algorithm `alg:start` along the stages returns the state `s = (x, λ, μ)` after
`m` Newton steps in all: the loop of the last stage has stopped at `x`, with the decrement at most
`θ_min^{1/2} β`, `λ = -μ Θ (∇F(u) + H(u) Δu)` with the Newton step `Δu = GΔx` of that stage, and `μ
= mu S` (lines 13 and 14). -/
def Alg2SOut (V : ℕ → Submodule ℝ X) (lev : ℕ → ℕ) (mu : ℕ → ℝ) (S : ℕ) (βc β : ℝ) (x₀ : X)
    (m : ℕ) (s : P.State) : Prop :=
  ∃ ms d, P.Alg2SReach V lev mu S βc β x₀ m (S, ms, s.x) ∧
    P.IsNewtonStepOn (V (lev S)) (mu S) s.x d ∧
    P.decrement (mu S) s.x d ≤ Real.sqrt P.θmin * β ∧ s.l = P.newtonDual (mu S) s.x d ∧
    s.μ = mu S

/-- The output of Algorithm `alg:start` along some stages that end at `(J, μ₀)`. -/
def Alg2AnyOut (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) (m : ℕ) (s : P.State) :
    Prop :=
  ∃ (lev : ℕ → ℕ) (mu : ℕ → ℝ) (S : ℕ), IsStages lev mu S J ∧ mu S = μ₀ ∧
    P.Alg2SOut V lev mu S βc β x₀ m s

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

/-! ### Algorithm `alg:refine`: path following with radius refinement -/

/-- The reductions `A_β = {α ∈ A : α > α_min} ∪ {α_min}`, `α_min = β / √ϑ_max`, of line 3 of
Algorithm `alg:refine`. -/
def truncA (A : Set ℝ) (β : ℝ) : Set ℝ :=
  {α ∈ A | β / Real.sqrt P.ϑmax < α} ∪ {β / Real.sqrt P.ϑmax}

/-- A state of Algorithm `alg:refine`: the current radius `β`, the starting state `(x_start,
λ_start, μ₀)` of the current call of Algorithm `alg:main`, and the current state of that call. -/
structure Alg3State where
  /-- The current radius. -/
  β : ℝ
  /-- The starting state of the current call of Algorithm `alg:main`. -/
  start : P.State
  /-- The current state of the current call of Algorithm `alg:main`. -/
  cur : P.State

/-- `Alg3Reach c i r t`: Algorithm `alg:refine`, run from `x₀` with the levels `V 1 ⊆ ⋯ ⊆ V J` and
the radius `β_c` for Algorithm `alg:start`, the starting radius `β₀`, the parameter `μ₀`, the
tolerance `ε` and the reductions `A`, reaches the state `t` after `c` calls of Algorithm `alg:main`,
`i` iterations of Algorithm `alg:main` in all (an iteration whose search fails included), and `r`
Newton steps in the re-centerings of line 7. Line 1 runs Algorithm `alg:start` from `x₀`, along any
stages that end at `(J, μ₀)`, with the radii `min(β_c, β₀)` and `β₀`; each call of Algorithm
`alg:main` uses the current radius `β` and the reductions `A_β` (lines 3 and 4); when it fails, the
radius is divided by `4` (line 6) and the starting pair is re-centered at the same `μ₀` by Algorithm
`alg:start` on the single level `X` with the new radius (line 7). The algorithm returns the current
pair once its duality gap is at most `ε`. -/
inductive Alg3Reach (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β₀ μ₀ ε : ℝ) (A : Set ℝ) (x₀ : X) :
    ℕ → ℕ → ℕ → P.Alg3State → Prop
  | start {m : ℕ} {s : P.State} : P.Alg2AnyOut V J (min βc β₀) β₀ μ₀ x₀ m s →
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
