module

public import Mathlib

/-!
# The definitions of the main statements

Every definition that the statements of the main theorems use, in the order of the paper: cones and
self-concordant barriers (Section `s:barriers`), the conic program, its central path, proximities,
Newton steps and stability constants (Sections `s:problem`, `s:newton`, `s:nbhd` and
`s:continuation`), Algorithms `alg:main`, `alg:start` and `alg:refine`, Assumption `a:nondeg` with
`Λ*` and `Λ₀` (Section `s:apriorigen`), discretized variational problems (Section `s:varprob`), the
one-dimensional meshes of Section `s:mesh1d`, the nodal bilinear form and discrete Green's function
of Section `s:mesh2d`, and the family of Section `s:sharp`.  The other definitions of the
development are in the other files of `Formal/Defs/`, which import this one.

`scripts/make-challenge.py` copies the body of this module, whole and in order, into
`Challenge.lean`.  Lean names the auxiliary proofs that it abstracts out of a definition (such as
an instance argument) after the first declaration of the module that needs them, so the challenge
and the development generate the same auxiliary constants, and hence the same definitions, only if
they elaborate the same declarations in the same order in one module.  Keep in this file exactly
the definitions that the main statements need.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

section Barriers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A closed convex cone with nonempty interior that contains no line. -/
def IsRegularCone (K : Set E) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (∀ u ∈ K, ∀ τ : ℝ, 0 < τ → τ • u ∈ K) ∧ (interior K).Nonempty ∧
    ∀ v ∈ K, -v ∈ K → v = 0

/-- The dual cone `K* = {w : ⟨w, v⟩ ≥ 0 for all v ∈ K}`. -/
def dualCone (K : Set E) : Set E := {w | ∀ v ∈ K, 0 ≤ inner ℝ w v}

/-- The Hessian `∇²F(u)` of `F` at `u`, as an operator: the derivative of the gradient. -/
def hessOp (F : E → ℝ) (u : E) : E →L[ℝ] E := fderiv ℝ (gradient F) u

/-- The second derivative `D²F(u)[v, v] = ⟨∇²F(u) v, v⟩`. -/
def hess (F : E → ℝ) (u v : E) : ℝ := inner ℝ (hessOp F u v) v

/-- The third derivative `∇³F(u)[v, w]`, a vector: the derivative of the Hessian of `F` at `u` in
the direction `v`, applied to `w`, so that `D³F(u)[v, v, v] = ⟨∇³F(u)[v, v], v⟩`. -/
def third (F : E → ℝ) (u v w : E) : E := fderiv ℝ (hessOp F) u v w

/-- The norm `‖v‖_W = ⟨W v, v⟩^{1/2}` of a positive definite weight `W`. -/
def wNorm (W : E →L[ℝ] E) (v : E) : ℝ := Real.sqrt (inner ℝ (W v) v)

/-- The dual norm `sup {⟨w, v⟩ : ‖v‖_W ≤ 1}`, `⟨W⁻¹ w, w⟩^{1/2}` for a positive definite `W`. -/
def wDualNorm (W : E →L[ℝ] E) (w : E) : ℝ :=
  sSup ((fun v => inner ℝ w v) '' {v | wNorm W v ≤ 1})

/-- The local norm `‖v‖_u = (D²F(u)[v, v])^{1/2}` of a barrier `F` at `u`. -/
def localNorm (F : E → ℝ) (u v : E) : ℝ := wNorm (hessOp F u) v

/-- The dual local norm `‖w‖*_u = (wᵀ ∇²F(u)⁻¹ w)^{1/2}`. -/
def dualLocalNorm (F : E → ℝ) (u w : E) : ℝ := wDualNorm (hessOp F u) w

/-- `F` is a `ϑ`-logarithmically homogeneous self-concordant barrier for the cone `K` (Section
`s:barriers`): `C³` and strictly convex on the interior, `+∞` at the boundary,
`|D³F(u)[v, v, v]| ≤ 2 (D²F(u)[v, v])^{3/2}` and `F(τu) = F(u) - ϑ log τ` for `τ > 0`. -/
def IsLHSCBarrier (K : Set E) (F : E → ℝ) (ϑ : ℝ) : Prop :=
  ContDiffOn ℝ 3 F (interior K) ∧ StrictConvexOn ℝ (interior K) F ∧
    (∀ u ∈ frontier K, Tendsto F (𝓝[interior K] u) atTop) ∧
    (∀ u ∈ interior K, ∀ v : E, |inner ℝ (third F u v v) v| ≤ 2 * hess F u v ^ (3 / 2 : ℝ)) ∧
    ∀ u ∈ interior K, ∀ τ : ℝ, 0 < τ → F (τ • u) = F u - ϑ * Real.log τ

/-- `u₀` is a regular boundary point of `K` for `F` with the `C²` chart `(U, ν, ρ, F̃)` (Section
`s:apriorigen`): on `U ∈ 𝓝 u₀`, `K = {ρ ≥ 0}`, `∇ρ ≠ 0`, `ρ(u₀) = 0`, `F = -ν log ρ + F̃` inside. -/
def IsRegularChart (K : Set E) (F : E → ℝ) (u₀ : E) (U : Set E) (ν : ℝ) (ρ Ft : E → ℝ) :
    Prop :=
  U ∈ 𝓝 u₀ ∧ 0 < ν ∧ ρ u₀ = 0 ∧ ContDiffOn ℝ 2 ρ U ∧ ContDiffOn ℝ 2 Ft U ∧
    (∀ y ∈ U, fderiv ℝ ρ y ≠ 0) ∧ K ∩ U = {y ∈ U | 0 ≤ ρ y} ∧
    ∀ y ∈ U ∩ interior K, F y = -ν * Real.log (ρ y) + Ft y

end Barriers

/-- The data of the conic program (P) of Section `s:problem`: at each of the `n` nodes `k`, a cone
`K k ⊆ ℝ^{N k}`, a barrier `F k` of parameter `ϑ k`, the averaging weight `θ k`, the blocks `G k` of
`G` and `a k` of the offset (the constraint is `G k x + a k ∈ K k`), and the objective `c`. -/
structure ConicProgram (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The number of nodes. -/
  n : ℕ
  /-- The dimension of the cone at each node. -/
  N : Fin n → ℕ
  /-- The cone at each node. -/
  K : (k : Fin n) → Set (EuclideanSpace ℝ (Fin (N k)))
  /-- The barrier at each node. -/
  F : (k : Fin n) → EuclideanSpace ℝ (Fin (N k)) → ℝ
  /-- The barrier parameter at each node. -/
  ϑ : Fin n → ℝ
  /-- The averaging weights of the barrier `F_θ = ∑ θ_k F_k`. -/
  θ : Fin n → ℝ
  /-- The blocks of the linear map `G`. -/
  G : (k : Fin n) → X →L[ℝ] EuclideanSpace ℝ (Fin (N k))
  /-- The blocks of the offset `a`. -/
  a : (k : Fin n) → EuclideanSpace ℝ (Fin (N k))
  /-- The objective `x ↦ cᵀx`. -/
  c : X →L[ℝ] ℝ

/-- Levels for Algorithm `alg:start`: `V i = range R_i`, `i = 1, …, J`, nested, with `V J = X`. -/
def IsHierarchy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : ℕ → Submodule ℝ X) (J : ℕ) : Prop :=
  1 ≤ J ∧ (∀ i, 1 ≤ i → i < J → V i ≤ V (i + 1)) ∧ V J = ⊤

namespace ConicProgram

/-- The conic program with the same cone `K₀ ⊆ ℝ^N`, barrier `F₀` and parameter `ϑ₀` at every node,
as in the example of Section `s:problem` and in Sections `s:initial`, `s:varprob` and `s:mesh`. -/
@[reducible] def uniform (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n N : ℕ)
    (K0 : Set (EuclideanSpace ℝ (Fin N))) (F0 : EuclideanSpace ℝ (Fin N) → ℝ) (ϑ0 : ℝ)
    (θ : Fin n → ℝ) (G : Fin n → X →L[ℝ] EuclideanSpace ℝ (Fin N))
    (a : Fin n → EuclideanSpace ℝ (Fin N)) (c : X →L[ℝ] ℝ) : ConicProgram X where
  n := n
  N := fun _ => N
  K := fun _ => K0
  F := fun _ => F0
  ϑ := fun _ => ϑ0
  θ := θ
  G := G
  a := a
  c := c

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : ConicProgram X)

/-- The space `Y = ℝ^{N_1} × ⋯ × ℝ^{N_n}` of the cone variables and of the duals. -/
abbrev Y : Type := ∀ k : Fin P.n, EuclideanSpace ℝ (Fin (P.N k))

/-- A block diagonal weight `W = blockdiag(W_1, …, W_n)`, an operator on each node space. -/
abbrev Weight : Type :=
  ∀ k : Fin P.n, EuclideanSpace ℝ (Fin (P.N k)) →L[ℝ] EuclideanSpace ℝ (Fin (P.N k))

/-- The vector `Gx ∈ Y`. -/
def Gv (x : X) : P.Y := fun k => P.G k x

/-- The cone point `u = Gx + a`. -/
def u (x : X) : P.Y := fun k => P.G k x + P.a k

/-- `θ_min = min_k θ_k`. -/
def θmin : ℝ := ⨅ k, P.θ k

/-- `ϑ̄ = ∑_k θ_k ϑ_k`, the averaged barrier parameter. -/
def ϑbar : ℝ := ∑ k, P.θ k * P.ϑ k

/-- `ϑ_max = max_k ϑ_k`. -/
def ϑmax : ℝ := ⨆ k, P.ϑ k

/-- The pairing `⟨a, λ⟩`. -/
def dualVal (l : P.Y) : ℝ := ∑ k, inner ℝ (P.a k) (l k)

/-- The dual equation `Gᵀλ = c`. -/
def DualEq (l : P.Y) : Prop := ∀ x, ∑ k, inner ℝ (l k) (P.G k x) = P.c x

/-- `x` is strictly feasible: `Gx + a` is interior to the cone at every node. -/
def Interior (x : X) : Prop := ∀ k, P.u x k ∈ interior (P.K k)

/-- `x` is feasible for (P). -/
def Feasible (x : X) : Prop := ∀ k, P.u x k ∈ P.K k

/-- `x` solves (P). -/
def IsSolution (x : X) : Prop := P.Feasible x ∧ ∀ x', P.Feasible x' → P.c x ≤ P.c x'

/-- `λ` is feasible for (D): `Gᵀλ = c` and `λ ∈ K*`. -/
def DualFeasible (l : P.Y) : Prop := P.DualEq l ∧ ∀ k, l k ∈ dualCone (P.K k)

/-- `λ` solves (D): it maximizes `-⟨a, λ⟩` over the feasible set of (D). -/
def IsDualSolution (l : P.Y) : Prop :=
  P.DualFeasible l ∧ ∀ l', P.DualFeasible l' → -P.dualVal l' ≤ -P.dualVal l

/-- `(x, λ)` is a strictly feasible pair. -/
def StrictlyFeasible (x : X) (l : P.Y) : Prop :=
  P.Interior x ∧ (∀ k, l k ∈ interior (dualCone (P.K k))) ∧ P.DualEq l

/-- The standing hypotheses: the cones and their barriers, `θ_k > 0`, `∑ θ_k = 1`, and Assumption
`a:standing` (`G` injective, (P) and (D) strictly feasible). -/
structure Standing : Prop where
  pos : 0 < P.n
  cone : ∀ k, IsRegularCone (P.K k)
  barrier : ∀ k, IsLHSCBarrier (P.K k) (P.F k) (P.ϑ k)
  ϑ_ge_one : ∀ k, 1 ≤ P.ϑ k
  θ_pos : ∀ k, 0 < P.θ k
  θ_sum : ∑ k, P.θ k = 1
  injective : ∀ x, P.Gv x = 0 → x = 0
  primal : ∃ x, P.Interior x
  dual : ∃ l : P.Y, (∀ k, l k ∈ interior (dualCone (P.K k))) ∧ P.DualEq l

/-- The duality gap `⟨λ, u⟩`. -/
def gap (x : X) (l : P.Y) : ℝ := ∑ k, inner ℝ (l k) (P.u x k)

/-- The barrier function `φ(x; μ) = cᵀx / μ + F_θ(Gx + a)`. -/
def φ (μ : ℝ) (x : X) : ℝ := P.c x / μ + ∑ k, P.θ k * P.F k (P.u x k)

/-- `x` is the central point `x(μ)`: it minimizes `φ(·; μ)` over the strictly feasible set. -/
def IsCentral (μ : ℝ) (x : X) : Prop :=
  P.Interior x ∧ ∀ x', P.Interior x' → P.φ μ x ≤ P.φ μ x'

/-! ### Norms -/

/-- The Hessian weight `H(y) = blockdiag(∇²F_1(y_1), …, ∇²F_n(y_n))`. -/
def H (y : P.Y) : P.Weight := fun k => hessOp (P.F k) (y k)

/-- `‖v‖_{W,∞} = max_k ⟨W_k v_k, v_k⟩^{1/2}`. -/
def wMax (W : P.Weight) (v : P.Y) : ℝ := ⨆ k, wNorm (W k) (v k)

/-- The per-node local maximum norm `‖v‖_{y,∞} = max_k ‖v_k‖_{y_k}` (Section `s:pernbhd`). -/
def maxNorm (y v : P.Y) : ℝ := P.wMax (P.H y) v

/-! ### Proximity and neighborhoods (Definitions `d:nbhd` and `d:nbhdinf`) -/

/-- The centrality residual `ψ(x, λ; μ) = Θ⁻¹λ / μ + ∇F(u)`. -/
def resid (x : X) (l : P.Y) (μ : ℝ) : P.Y :=
  fun k => (P.θ k * μ)⁻¹ • l k + gradient (P.F k) (P.u x k)

/-- The nodal proximity `π_k(x, λ; μ) = ‖ψ_k‖*_{u_k}`. -/
def prox (x : X) (l : P.Y) (μ : ℝ) (k : Fin P.n) : ℝ :=
  dualLocalNorm (P.F k) (P.u x k) (P.resid x l μ k)

/-- The per-node neighborhood `N_∞(β; μ)` (Definition `d:nbhdinf`). -/
def InNbhd (β μ : ℝ) (x : X) (l : P.Y) : Prop :=
  P.StrictlyFeasible x l ∧ ∀ k, P.prox x l μ k ≤ β

/-! ### The Newton step (Section `s:newton`) -/

/-- `∇φ(x; μ)ᵀ d = cᵀd / μ + ⟨Θ∇F(u), Gd⟩`, the derivative of `φ(·; μ)` at `x` along `d`. -/
def gradPhi (μ : ℝ) (x d : X) : ℝ :=
  P.c d / μ + ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d)

/-- The bilinear form `zᵀ M(y) d` of the Newton matrix `M(y) = Gᵀ Θ H(y) G`. -/
def mForm (y : P.Y) (z d : X) : ℝ :=
  ∑ k, P.θ k * inner ℝ (hessOp (P.F k) (y k) (P.G k z)) (P.G k d)

/-- The quadratic model of `φ(x + d; μ) - φ(x; μ)` at `x`. -/
def newtonModel (μ : ℝ) (x d : X) : ℝ := P.gradPhi μ x d + P.mForm (P.u x) d d / 2

/-- `d` is the Newton step for `φ(·; μ)` at `x` restricted to the subspace `V`: it minimizes the
quadratic model over `V`, that is `d = R Δz` with `RᵀM(u)R Δz = -Rᵀg` for a basis `R` of `V`. -/
def IsNewtonStepOn (V : Submodule ℝ X) (μ : ℝ) (x d : X) : Prop :=
  d ∈ V ∧ ∀ d' ∈ V, P.newtonModel μ x d ≤ P.newtonModel μ x d'

/-- `d` is the Newton step `-M(u)⁻¹ (c/μ + Gᵀ Θ ∇F(u))` for `φ(·; μ)` at `x`. -/
def IsNewtonStep (μ : ℝ) (x d : X) : Prop := ∀ d', P.newtonModel μ x d ≤ P.newtonModel μ x d'

/-- The Newton decrement `δ = (-gᵀd)^{1/2}` of the step `d`, `g = ∇φ(x; μ)`. -/
def decrement (μ : ℝ) (x d : X) : ℝ := Real.sqrt (-P.gradPhi μ x d)

/-- The dual of the Newton step `d` towards `μ`: `λ + Δλ = -μ Θ (∇F(u) + H(u) G d)` (e:newton). -/
def newtonDual (μ : ℝ) (x d : X) : P.Y :=
  fun k => -(μ * P.θ k) • (gradient (P.F k) (P.u x k) + hessOp (P.F k) (P.u x k) (P.G k d))

/-! ### The stability constant (Definition `d:constants` and Section `s:continuation`) -/

/-- The quadratic form `vᵀ Θ W v`. -/
def wForm (W : P.Weight) (v : P.Y) : ℝ := ∑ k, P.θ k * inner ℝ (W k (v k)) (v k)

/-- `Gz = Q_W v`: `Gz` is the `Θ W`-orthogonal projection of `v` onto the range of `G`. -/
def IsProjW (W : P.Weight) (v : P.Y) (z : X) : Prop :=
  ∀ x, P.wForm W (P.Gv z - v) ≤ P.wForm W (P.Gv x - v)

/-- `L` bounds the stability constant `Λ_∞(W) = sup_{v ≠ 0} ‖Q_W v‖_{W,∞} / ‖v‖_{W,∞}`. -/
def StabBoundW (W : P.Weight) (L : ℝ) : Prop :=
  ∀ v z, P.IsProjW W v z → P.wMax W (P.Gv z) ≤ L * P.wMax W v

/-- The stability constant `Λ_∞(W)` (Section `s:continuation`). -/
def stabW (W : P.Weight) : ℝ := sInf {L | 0 ≤ L ∧ P.StabBoundW W L}

/-- `L` bounds the stability constant `Λ_∞(y) = Λ_∞(H(y))` (Definition `d:constants`). -/
def StabBound (y : P.Y) (L : ℝ) : Prop := P.StabBoundW (P.H y) L

/-- The stability constant `Λ_∞(y)` (Definition `d:constants`). -/
def stab (y : P.Y) : ℝ := P.stabW (P.H y)

end ConicProgram

/-- The bound `r̄ = 2√β / (1 + 2√β)` on the per-node size of a step of Algorithm `alg:main`. -/
def rbar (β : ℝ) : ℝ := 2 * Real.sqrt β / (1 + 2 * Real.sqrt β)

/-- The radius `β_i` of the level `i` of Algorithm `alg:start`: `β_c` if `i < J`, else `β`. -/
def levelRad (J : ℕ) (βc β : ℝ) (i : ℕ) : ℝ := if i < J then βc else β

/-- Stages of Algorithm `alg:start` for the levels `1, …, J`: stage `s ≤ S` is on level `lev s` with
`μ = mu s > 0`; levels do not decrease, `μ` does not increase, the last level is `J`. -/
def IsStages (lev : ℕ → ℕ) (mu : ℕ → ℝ) (S J : ℕ) : Prop :=
  1 ≤ S ∧ lev S = J ∧ (∀ s, 1 ≤ s → s ≤ S → 1 ≤ lev s ∧ lev s ≤ J ∧ 0 < mu s) ∧
    ∀ s, 1 ≤ s → s < S → lev s ≤ lev (s + 1) ∧ mu (s + 1) ≤ mu s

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
`β`, `d` being the Newton step (e:newton) towards `(1 - α) μ` (lines 5, 6): at every node the step
is at most `r̄` in the local norm and the new pair has proximity at most `β` at `(1 - α) μ`. -/
def Passes (β μ α : ℝ) (x d : X) : Prop :=
  P.IsNewtonStep ((1 - α) * μ) x d ∧
    ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ rbar β ∧
      P.prox (x + d) (P.newtonDual ((1 - α) * μ) x d) ((1 - α) * μ) k ≤ β

/-- One iteration of Algorithm `alg:main` from `s` (lines 3 to 10): the search (lines 4 to 8) takes
the largest `α ∈ A` that passes, and the state moves to the Newton pair towards `(1 - α) μ`. -/
def Step (β : ℝ) (A : Set ℝ) (s s' : P.State) : Prop :=
  ∃ α ∈ A, ∃ d, P.Passes β s.μ α s.x d ∧
    (∀ α' ∈ A, ∀ d', P.Passes β s.μ α' s.x d' → α' ≤ α) ∧
    s' = ⟨s.x + d, P.newtonDual ((1 - α) * s.μ) s.x d, (1 - α) * s.μ⟩

/-- `Reach j s`: Algorithm `alg:main`, from `s₀` with the radius `β`, the reductions `A` and the
tolerance `ε`, reaches `s` after `j` iterations; it runs while the gap exceeds `ε` (line 2). -/
inductive Reach (β ε : ℝ) (A : Set ℝ) (s₀ : P.State) : ℕ → P.State → Prop
  | start : Reach β ε A s₀ 0 s₀
  | step {j : ℕ} {s s' : P.State} :
      Reach β ε A s₀ j s → ε < P.gap s.x s.l → P.Step β A s s' → Reach β ε A s₀ (j + 1) s'

/-- Algorithm `alg:main` fails at `s` (line 9): the gap exceeds `ε`, no reduction of `A` passes. -/
def Fails (β ε : ℝ) (A : Set ℝ) (s : P.State) : Prop :=
  ε < P.gap s.x s.l ∧ ¬ ∃ s', P.Step β A s s'

/-! ### Algorithm `alg:start`: the initial phase, multigrid centering along stages -/

/-- The Armijo condition of line 9 of Algorithm `alg:start` for the step `γ d` with the decrement
`δ`: `φ(x + γd; μ) ≤ φ(x; μ) - γδ²/4`, where `φ(·; μ)` is `+∞` outside the strictly feasible set. -/
def Armijo (μ : ℝ) (x d : X) (δ γ : ℝ) : Prop :=
  P.Interior (x + γ • d) ∧ P.φ μ (x + γ • d) ≤ P.φ μ x - γ * δ ^ 2 / 4

/-- One damped Newton step on the level `V` in Algorithm `alg:start` (lines 5 to 10), from `x` to
`x'`: the Newton step `Δx` on the level, with a decrement above `θ_min^{1/2} β_i` (line 8), times
the largest `γ ∈ {1, 1/2, 1/4, …}` that satisfies the Armijo condition (line 9). -/
def LevelStep (V : Submodule ℝ X) (μ βi : ℝ) (x x' : X) : Prop :=
  ∃ d, P.IsNewtonStepOn V μ x d ∧ Real.sqrt P.θmin * βi < P.decrement μ x d ∧
    ∃ m : ℕ, P.Armijo μ x d (P.decrement μ x d) ((1 / 2) ^ m) ∧
      (∀ m' < m, ¬ P.Armijo μ x d (P.decrement μ x d) ((1 / 2) ^ m')) ∧
      x' = x + ((1 : ℝ) / 2) ^ m • d

/-- The loop on the level `V` stops at `x` (line 8): its decrement is at most `θ_min^{1/2} β_i`. -/
def LevelDone (V : Submodule ℝ X) (μ βi : ℝ) (x : X) : Prop :=
  ∃ d, P.IsNewtonStepOn V μ x d ∧ P.decrement μ x d ≤ Real.sqrt P.θmin * βi

/-- `Alg2Reach m (i, mᵢ, x)`: Algorithm `alg:start` with the default stages, from `x₀`, the levels
`V 1 ⊆ ⋯ ⊆ V J`, the radii `β_c` (coarser levels) and `β` (finest level) and `μ₀`, reaches `x` on
the level `i` after `m` Newton steps, `mᵢ` of them on the level `i` (lines 2 to 12). -/
inductive Alg2Reach (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) :
    ℕ → ℕ × ℕ × X → Prop
  | start : Alg2Reach V J βc β μ₀ x₀ 0 (1, 0, x₀)
  | step {m i mi : ℕ} {x x' : X} : Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelStep (V i) μ₀ (levelRad J βc β i) x x' →
      Alg2Reach V J βc β μ₀ x₀ (m + 1) (i, mi + 1, x')
  | next {m i mi : ℕ} {x : X} : Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelDone (V i) μ₀ (levelRad J βc β i) x → i < J →
      Alg2Reach V J βc β μ₀ x₀ m (i + 1, 0, x)

/-- `Alg2Out m s`: Algorithm `alg:start` returns `s = (x, λ, μ₀)` after `m` Newton steps: the loop
on the finest level has stopped at `x`, with the decrement at most `θ_min^{1/2} β`, and
`λ = -μ₀ Θ (∇F(u) + H(u) GΔx)` with the Newton step `Δx` of that level (lines 13 and 14). -/
def Alg2Out (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) (m : ℕ) (s : P.State) :
    Prop :=
  ∃ mi d, P.Alg2Reach V J βc β μ₀ x₀ m (J, mi, s.x) ∧ P.IsNewtonStepOn (V J) μ₀ s.x d ∧
    P.decrement μ₀ s.x d ≤ Real.sqrt P.θmin * β ∧ s.l = P.newtonDual μ₀ s.x d ∧ s.μ = μ₀

/-! ### Algorithm `alg:start` along stages

`Alg2Reach`, `Alg2Out` have the default stages `(1, μ₀), …, (J, μ₀)`; the following, any stages. -/

/-- `Alg2SReach m (s, mₛ, x)`: Algorithm `alg:start` from `x₀` with the levels `V`, along the stages
`(lev s, mu s)`, `s ≤ S`, with the radius `β_c`, and `β` in the last stage, reaches `x` in the stage
`s` after `m` Newton steps, `mₛ` of them in the stage `s` (lines 2 to 12). -/
inductive Alg2SReach (V : ℕ → Submodule ℝ X) (lev : ℕ → ℕ) (mu : ℕ → ℝ) (S : ℕ) (βc β : ℝ)
    (x₀ : X) : ℕ → ℕ × ℕ × X → Prop
  | start : Alg2SReach V lev mu S βc β x₀ 0 (1, 0, x₀)
  | step {m s ms : ℕ} {x x' : X} : Alg2SReach V lev mu S βc β x₀ m (s, ms, x) →
      P.LevelStep (V (lev s)) (mu s) (levelRad S βc β s) x x' →
      Alg2SReach V lev mu S βc β x₀ (m + 1) (s, ms + 1, x')
  | next {m s ms : ℕ} {x : X} : Alg2SReach V lev mu S βc β x₀ m (s, ms, x) →
      P.LevelDone (V (lev s)) (mu s) (levelRad S βc β s) x → s < S →
      Alg2SReach V lev mu S βc β x₀ m (s + 1, 0, x)

/-- `Alg2SOut m s`: Algorithm `alg:start` along the stages returns `s = (x, λ, mu S)` after `m`
Newton steps: the last stage has stopped at `x`, with a decrement at most `θ_min^{1/2} β`, and
`λ = -(mu S) Θ (∇F(u) + H(u) GΔx)` with its Newton step `Δx` (lines 13 and 14). -/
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

/-! ### Algorithm `alg:refine`: path following with radius refinement -/

/-- `A_β = {α ∈ A : α > β/√ϑ_max} ∪ {β/√ϑ_max}`, line 3 of Algorithm `alg:refine`. -/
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

/-- `Alg3Reach c i r t`: Algorithm `alg:refine`, from `x₀` with the levels `V 1 ⊆ ⋯ ⊆ V J`, the
radius `β_c` for Algorithm `alg:start`, the starting radius `β₀`, `μ₀`, `ε` and `A`, reaches `t`
after `c` calls of Algorithm `alg:main`, `i` iterations of it (failed searches included) and `r`
Newton steps in the re-centerings of line 7. Line 1 runs Algorithm `alg:start` from `x₀` along any
stages that end at `(J, μ₀)`, with the radii `min(β_c, β₀)` and `β₀`; each call of Algorithm
`alg:main` uses the current radius `β` and `A_β` (lines 3, 4); when it fails, `β` is divided by `4`
(line 6) and the starting pair is re-centered at `μ₀` by Algorithm `alg:start` on the single level
`X` with the new radius (line 7). It returns once the gap is at most `ε`. -/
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

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The data of Assumption `a:nondeg`: solutions `xs` of (P) and `ls` of (D), the active nodes
`act`, and at each active node a chart `(U, ν, ρ, F̃)` and `τ` with `λ*_k = τ_k ∇ρ_k(u*_k)`. -/
structure Nondeg (P : ConicProgram X) where
  /-- The primal solution `x*`. -/
  xs : X
  /-- The dual solution `λ*`. -/
  ls : P.Y
  /-- The active nodes. -/
  act : Finset (Fin P.n)
  /-- The chart neighborhoods. -/
  U : (k : Fin P.n) → Set (EuclideanSpace ℝ (Fin (P.N k)))
  /-- The coefficients of the logarithms in the charts. -/
  ν : Fin P.n → ℝ
  /-- The defining functions of the boundaries. -/
  ρ : (k : Fin P.n) → EuclideanSpace ℝ (Fin (P.N k)) → ℝ
  /-- The smooth parts of the barriers in the charts. -/
  Ft : (k : Fin P.n) → EuclideanSpace ℝ (Fin (P.N k)) → ℝ
  /-- The multipliers. -/
  τ : Fin P.n → ℝ

variable {P : ConicProgram X}

/-- The curvature form `B_k(v) = -τ_k D²ρ_k(u*_k)[v, v]` at an active node, which on the
tangent space is `|λ*_k|` times the second fundamental form of the boundary. -/
def Nondeg.B (D : P.Nondeg) (k : Fin P.n) (v : EuclideanSpace ℝ (Fin (P.N k))) : ℝ :=
  -(D.τ k) * hess (D.ρ k) (P.u D.xs k) v

/-- The critical subspace `X₀ = {x : ∇ρ_k(u*_k)ᵀ G_k x = 0 for every active k}`. -/
def Nondeg.X0 (D : P.Nondeg) : Set X :=
  {x | ∀ k ∈ D.act, fderiv ℝ (D.ρ k) (P.u D.xs k) (P.G k x) = 0}

/-- `w` is a field tangent to the boundaries at the active nodes, `w ∈ T_𝒜`. -/
def Nondeg.Tangent (D : P.Nondeg) (w : P.Y) : Prop :=
  ∀ k ∈ D.act, fderiv ℝ (D.ρ k) (P.u D.xs k) (w k) = 0

/-- `(G_k z)_k = 𝒫_B w`, `B`-orthogonal projection of `w` onto `𝒯 = {(G_k x)_{k∈𝒜} : x ∈ X₀}`. -/
def Nondeg.IsProjB (D : P.Nondeg) (w : P.Y) (z : X) : Prop :=
  z ∈ D.X0 ∧ ∀ x ∈ D.X0,
    ∑ k ∈ D.act, D.B k (P.G k z - w k) ≤ ∑ k ∈ D.act, D.B k (P.G k x - w k)

/-- The norm `max_{k ∈ 𝒜} θ_k^{-1/2} ‖w_k‖_{B_k}`. -/
def Nondeg.bNorm (D : P.Nondeg) (w : P.Y) : ℝ :=
  ⨆ k ∈ D.act, Real.sqrt (D.B k (w k) / P.θ k)

/-- The tangential stability constant `Λ*` (Section `s:apriorigen`): that of `𝒫_B` in `bNorm`. -/
def Nondeg.lamStar (D : P.Nondeg) : ℝ :=
  sInf {L | 0 ≤ L ∧ ∀ w z, D.Tangent w → D.IsProjB w z →
    D.bNorm (fun k => P.G k z) ≤ L * D.bNorm w}

/-- `Λ₀` (Section `s:apriorigen`), the limit of `Λ_∞(u(μ))` (Theorem `t:layered`), as the paper's
supremum with the normal parts eliminated, `ζ_k² = θ_k - ‖w_k‖²_{B_k}`. -/
def Nondeg.lamZero (D : P.Nondeg) : ℝ :=
  sSup {r | ∃ w z, D.Tangent w ∧ D.bNorm w ≤ 1 ∧ D.IsProjB w z ∧
    r = ⨆ k ∈ D.act,
      Real.sqrt (1 - D.B k (w k) / P.θ k + D.B k (P.G k z) / P.θ k)}

variable (P)

/-- Assumption `a:nondeg`: `xs`, `ls` solve (P), (D); inactive nodes are interior; at active nodes
`u*_k` is a regular boundary point with the chart and `λ*_k = τ_k ∇ρ_k(u*_k)`; (a) strict
complementarity, (b) independence of the active `G_kᵀ∇ρ_k(u*_k)`, (c) second-order sufficiency. -/
def IsNondeg (D : P.Nondeg) : Prop :=
  P.IsSolution D.xs ∧ P.IsDualSolution D.ls ∧
  (∀ k, k ∉ D.act → P.u D.xs k ∈ interior (P.K k)) ∧
  (∀ k ∈ D.act, IsRegularChart (P.K k) (P.F k) (P.u D.xs k) (D.U k) (D.ν k) (D.ρ k) (D.Ft k)) ∧
  (∀ k ∈ D.act, D.ls k = D.τ k • gradient (D.ρ k) (P.u D.xs k) ∧ 0 < D.τ k) ∧
  LinearIndependent ℝ (fun k : D.act => (fderiv ℝ (D.ρ k) (P.u D.xs k)).comp (P.G k)) ∧
  ∀ x ∈ D.X0, x ≠ 0 → 0 < ∑ k ∈ D.act, D.B k (P.G k x)

end ConicProgram

section Variational

variable {d : ℕ}

/-- The embedding `ℝ^d → ℝ^{d+2}`, `q ↦ (0, 0, q)`. -/
def shiftQ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Matrix.of fun (i : Fin (d + 2)) (j : Fin d) =>
      if (i : ℕ) = (j : ℕ) + 2 then (1 : ℝ) else 0))

/-- The point `(s, t, q)` of `ℝ × ℝ × ℝ^d = ℝ^{d+2}`. -/
def stq (s t : ℝ) (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 2)) :=
  s • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1 + shiftQ q

/-- The integrand `ℰ(q) = inf {s : (s, 1, q) ∈ K₀}`, the lower boundary of the slice `t = 1`. -/
def energy (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {s | stq s 1 q ∈ K0}

/-- The smoothed integrand `g(q; μ) = min {s + μ F₀(s, 1, q) : (s, 1, q) ∈ int K₀}` of
Lemma `l:slack`. -/
def smoothedEnergy (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (μ : ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun s => s + μ * F0 (stq s 1 q)) '' {s | stq s 1 q ∈ interior K0})

/-- `q` is a regular gradient (Section `s:varproblems`): `(ℰ(q), 1, q)` is a regular boundary point
of `K₀` for `F₀` with `∂_s ρ ≠ 0`, `ρ` and `F̃₀` of class `C³`, and `∇²ℰ(q)` positive definite. -/
def IsRegularGradient (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ U ν ρ Ft, IsRegularChart K0 F0 (stq (energy K0 q) 1 q) U ν ρ Ft ∧
    ContDiffOn ℝ 3 ρ U ∧ ContDiffOn ℝ 3 Ft U ∧
    fderiv ℝ ρ (stq (energy K0 q) 1 q) (stq 1 0 0) ≠ 0) ∧
  ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < hess (energy K0) q v

/-- A finite element discretization of a convex variational problem (Section `s:varproblems`), in
coordinates: `V_h⁰ ≅ ℝ^m`, the nodal gradients `z ↦ ∇z_h(ξ_k)` and `∇y_h^∂(ξ_k)`, the load term
`z ↦ ∑_k ω_k f(ξ_k) z_h(ξ_k)`, the quadrature weights `ω_k` and the averaging weights `θ_k`. -/
structure Discretization (d : ℕ) where
  /-- The dimension of `V_h⁰`. -/
  m : ℕ
  /-- The number of nodes. -/
  n : ℕ
  /-- The nodal gradients of the unknowns. -/
  grad : Fin n → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- The nodal gradients of the boundary data. -/
  gradBd : Fin n → EuclideanSpace ℝ (Fin d)
  /-- The load term of the objective. -/
  load : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
  /-- The quadrature weights. -/
  ω : Fin n → ℝ
  /-- The averaging weights. -/
  θ : Fin n → ℝ

namespace Discretization

variable (D : Discretization d)

/-- The free variables `x = (y_h - y_h^∂, s)`. -/
abbrev Var : Type := EuclideanSpace ℝ (Fin D.m) × (Fin D.n → ℝ)

/-- The conic program of the discretization, with `K₀`, `F₀` at every node, `G_k x = (s_k, 0,
∇z_h(ξ_k))`, `a_k = (0, 1, ∇y_h^∂(ξ_k))` and the objective `∑_k ω_k s_k` plus the load term. -/
@[reducible] def toConic (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) : ConicProgram D.Var :=
  ConicProgram.uniform D.Var D.n (d + 2) K0 F0 ϑ0 D.θ
    (fun k =>
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight
          (EuclideanSpace.single 0 1) +
        shiftQ.comp ((D.grad k).comp (ContinuousLinearMap.fst ℝ _ _)))
    (fun k => stq 0 1 (D.gradBd k))
    (D.load.comp (ContinuousLinearMap.fst ℝ _ _) +
      ∑ k, D.ω k • (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The nodal gradient `∇y_h(ξ_k)` of the point `x`. -/
def nodalGrad (x : D.Var) (k : Fin D.n) : EuclideanSpace ℝ (Fin d) :=
  D.gradBd k + D.grad k x.1

/-- `ω_θ = min_k ω_k / θ_k` (e:wtheta). -/
def ωθ : ℝ := ⨅ k, D.ω k / D.θ k

/-- `r_θ = max_k (ω_k / θ_k) / ω_θ` (e:wtheta). -/
def rθ : ℝ := (⨆ k, D.ω k / D.θ k) / D.ωθ

/-- `G z = 𝒫_W q`: the nodal gradient field of `z` is the projection of `q` onto
`𝒬 = {(∇z_h(ξ_k))_k}`, orthogonal for `∑_k θ_k W_k(·)`, each `W k` a quadratic form on `ℝ^d`. -/
def IsGradProj (W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ) (q : Fin D.n → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin D.m)) : Prop :=
  ∀ z', ∑ k, D.θ k * W k (D.grad k z - q k) ≤ ∑ k, D.θ k * W k (D.grad k z' - q k)

/-- `L` bounds the stability constant `Λ_{∞,𝒬}(W)` of `𝒫_W` in the maximum over the nodes of
the norms `W_k(·)^{1/2}` (Section `s:reduction`). -/
def GradStabBound (W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  ∀ q z, D.IsGradProj W q z →
    (⨆ k, Real.sqrt (W k (D.grad k z))) ≤ L * ⨆ k, Real.sqrt (W k (q k))

/-- The stability constant `Λ_{∞,𝒬}(W)` (Section `s:reduction`). -/
def gradStab (W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {L | 0 ≤ L ∧ D.GradStabBound W L}

/-- The weights `W*_k = (ω_k / θ_k) ∇²ℰ(q*_k)` at `xs` (Lemma `l:limitreg`): `Λ* = Λ_{∞,𝒬}(W*)`. -/
def wStar (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (xs : D.Var) :
    Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun k v => D.ω k / D.θ k * hess (energy K0) (D.nodalGrad xs k) v

end Discretization

/-- The constants of Theorem `t:endpath` for the set `R` of regular gradients: `δ`, `μ̄`, `L₁`, `L₂`
as in Lemma `l:smoothing` (on the closed `δ`-neighborhood `R_δ` of `R`, which consists of regular
gradients), a lower bound `λ₋ > 0` on the eigenvalues of `∇²ℰ` on `R_δ`, and `L₃` with `(1 - L₃|q' -
q|) ∇²ℰ(q) ⪯ ∇²ℰ(q') ⪯ (1 + L₃|q' - q|) ∇²ℰ(q)` for `q ∈ R`, `|q' - q| ≤ δ`. -/
structure EndConstants (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (R : Set (EuclideanSpace ℝ (Fin d)))
    (δ μbar L1 L2 lam L3 : ℝ) : Prop where
  pos : 0 < δ ∧ 0 < μbar ∧ 0 < lam
  regular : ∀ q ∈ Metric.cthickening δ R, IsRegularGradient K0 F0 q
  grad : ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar →
    ‖gradient (smoothedEnergy K0 F0 μ) q - gradient (energy K0) q‖ ≤ L1 * μ
  hessCmp : ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar → ∀ v,
    (1 - L2 * μ) * hess (energy K0) q v ≤ hess (smoothedEnergy K0 F0 μ) q v ∧
      hess (smoothedEnergy K0 F0 μ) q v ≤ (1 + L2 * μ) * hess (energy K0) q v
  eig : ∀ q ∈ Metric.cthickening δ R, ∀ v, lam * ‖v‖ ^ 2 ≤ hess (energy K0) q v
  lip : ∀ q ∈ R, ∀ q', ‖q' - q‖ ≤ δ → ∀ v,
    (1 - L3 * ‖q' - q‖) * hess (energy K0) q v ≤ hess (energy K0) q' v ∧
      hess (energy K0) q' v ≤ (1 + L3 * ‖q' - q‖) * hess (energy K0) q v

end Variational

/-! ### One dimension (Section `s:mesh1d`) -/

/-- A partition of `[v 0, v (K + 1)]` into `K + 1` elements `(v e, v (e + 1))`, `v` increasing. -/
structure Mesh1 where
  /-- The number of interior vertices. -/
  K : ℕ
  /-- The vertices. -/
  v : Fin (K + 2) → ℝ
  /-- The vertices increase. -/
  mono : StrictMono v

namespace Mesh1

variable (T : Mesh1)

/-- The length `|e|` of the element `e`. -/
def len (e : Fin (T.K + 1)) : ℝ := T.v e.succ - T.v e.castSucc

/-- The element of the node `k`: the vertex rule puts two nodes on every element. -/
def elemOf (k : Fin (2 * (T.K + 1))) : Fin (T.K + 1) := ⟨k / 2, Nat.div_lt_of_lt_mul k.2⟩

/-- The vertex at the node `k`: the left end of its element for even `k`, the right end for odd. -/
def vert (k : Fin (2 * (T.K + 1))) : Fin (T.K + 2) :=
  if (k : ℕ) % 2 = 0 then (T.elemOf k).castSucc else (T.elemOf k).succ

/-- The value at the vertex `i` of the function of `V_h⁰` with the interior vertex values `z`:
the functions of `V_h⁰` vanish at both ends. -/
def vval (i : Fin (T.K + 2)) : EuclideanSpace ℝ (Fin T.K) →L[ℝ] ℝ :=
  if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ T.K then
    EuclideanSpace.proj (⟨i - 1, Nat.sub_one_lt_of_le h.1 h.2⟩ : Fin T.K)
  else 0

/-- The values of the boundary data `y_h^∂` at the vertices: `y₋`, `y₊` at the ends, `0` inside. -/
def bval (yl yr : ℝ) (i : Fin (T.K + 2)) : ℝ :=
  if (i : ℕ) = 0 then yl else if (i : ℕ) = T.K + 1 then yr else 0

/-- The constant gradient on the element `e` of the function of `V_h⁰` with vertex values `z`. -/
def slope (e : Fin (T.K + 1)) : EuclideanSpace ℝ (Fin T.K) →L[ℝ] ℝ :=
  (T.len e)⁻¹ • (T.vval e.succ - T.vval e.castSucc)

/-- The constant gradient of the boundary data on the element `e`. -/
def bslope (yl yr : ℝ) (e : Fin (T.K + 1)) : ℝ :=
  (T.bval yl yr e.succ - T.bval yl yr e.castSucc) / T.len e

/-- The vertex-rule discretization of `min ∫ (ℰ(y') + f y)`, `y = y₋`, `y₊` at the ends (Section
`s:mesh1d`): nodes of weight `|e| / 2` at both ends of each element `e`, with the weight `θ e`. -/
@[reducible] def disc (f : ℝ → ℝ) (yl yr : ℝ) (θe : Fin (T.K + 1) → ℝ) : Discretization 1 where
  m := T.K
  n := 2 * (T.K + 1)
  grad k := (T.slope (T.elemOf k)).smulRight (EuclideanSpace.single 0 1)
  gradBd k := EuclideanSpace.single 0 (T.bslope yl yr (T.elemOf k))
  load := ∑ k : Fin (2 * (T.K + 1)),
    (T.len (T.elemOf k) / 2 * f (T.v (T.vert k))) • T.vval (T.vert k)
  ω k := T.len (T.elemOf k) / 2
  θ k := θe (T.elemOf k)

end Mesh1

/-! ### Higher dimensions (Section `s:mesh2d`) -/

namespace Discretization

variable {d : ℕ} (D : Discretization d)

/-- The bilinear form `a_D(v, w) = ∑_k ω_k ∇v(ξ_k) · D_k ∇w(ξ_k)`, a coefficient `D_k` per node. -/
def aForm (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v w : EuclideanSpace ℝ (Fin D.m)) : ℝ :=
  ∑ k, D.ω k * inner ℝ (D.grad k v) (Dk k (D.grad k w))

/-- `g` is the discrete Green's function `𝒢` of `k₀`, `η`: `a_D(v, 𝒢) = η · ∇v(ξ_{k₀})`, all `v`. -/
def IsGreen (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (k₀ : Fin D.n) (η : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin D.m)) : Prop :=
  ∀ v, D.aForm Dk v g = inner ℝ η (D.grad k₀ v)

/-- `‖∇g‖_{1,h} = ∑_k ω_k |∇g(ξ_k)|`. -/
def gradL1 (g : EuclideanSpace ℝ (Fin D.m)) : ℝ := ∑ k, D.ω k * ‖D.grad k g‖

/-- The bound (e:green): `max_k ‖D_k‖ ‖∇𝒢‖_{1,h} ≤ C_G log n` for all `k₀` and `η`, `|η| = 1`. -/
def GreenBound (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (CG : ℝ) : Prop :=
  ∀ k₀ η, ‖η‖ = 1 → ∀ g, D.IsGreen Dk k₀ η g → (⨆ k, ‖Dk k‖) * D.gradL1 g ≤ CG * Real.log D.n

end Discretization

/-! ### The family of Section `s:sharp` -/

namespace Sharp

/-- The cone `K₂ = {(s, t, q) : s ≥ 0, t ≥ 0, st ≥ q²}` in `ℝ × ℝ × ℝ¹` (`s:problem`, `p = 2`). -/
def K2 : Set (EuclideanSpace ℝ (Fin (1 + 2))) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 ≤ v 0 * v 1}

/-- The barrier `F₀(s, t, q) = -log(st - q²) - ½ log s - ½ log t` of `K₂` (Section `s:problem`). -/
def F2 (v : EuclideanSpace ℝ (Fin (1 + 2))) : ℝ :=
  -Real.log (v 0 * v 1 - v 2 ^ 2) - Real.log (v 0) / 2 - Real.log (v 1) / 2

/-- The meshes of Section `s:sharp`: the interval `(0, 1)` cut into a first element of length `ℓ`
and `K ≥ 1` further elements of length `(1 - ℓ)/K`. -/
structure IsSharpMesh (T : Mesh1) (ℓ : ℝ) : Prop where
  one_le : 1 ≤ T.K
  left : T.v 0 = 0
  len_zero : T.len 0 = ℓ
  len_ne_zero : ∀ e : Fin (T.K + 1), e ≠ 0 → T.len e = (1 - ℓ) / T.K

end Sharp

end IPM
