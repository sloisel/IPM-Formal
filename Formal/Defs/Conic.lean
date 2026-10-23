module

public import Formal.Defs.Barriers

/-!
# The conic program, its central path and the per-node quantities

Sections `s:problem`, `s:newton` and `s:nbhd` of the paper.
A node space `ℝ^{N_k}` is `EuclideanSpace ℝ (Fin (N k))`.  The free variables of the program live
in a finite-dimensional real normed space `X`, and the objective `x ↦ cᵀx` is a continuous linear
functional on it.  The paper's suprema over nonzero vectors are written as least admissible
constants (`sInf` of the set of valid bounds); a statement `Λ_∞(W) ≤ L` is written
`StabBoundW W L`, and similarly for the other constants.  The maxima over the nodes are `⨆ k`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-- The data of the conic program (P) of Section `s:problem`: `n` nodes, at each node `k` a cone
`K k ⊆ ℝ^{N k}` with a barrier `F k` of parameter `ϑ k`, the averaging weights `θ k`, the
blocks `G k` of the linear map `G` and the components `a k` of the offset, so that the
constraint reads `G k x + a k ∈ K k` at every node, and the objective `c`. -/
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

/-- A hierarchy of levels for Algorithm `alg:start`: the ranges `V i = range R_i`, `i = 1, …, J`,
nested and with `V J = X`. -/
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

/-- The standing hypotheses: the cones and their barriers, the averaging weights
(`θ_k > 0`, `∑ θ_k = 1`), and Assumption `a:standing` (`G` injective, (P) and (D) strictly
feasible). -/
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

/-- The dual `λ(μ) = -μ Θ ∇F(u)` of the central point (Proposition `p:path`). -/
def centralDual (μ : ℝ) (x : X) : P.Y := fun k => -(μ * P.θ k) • gradient (P.F k) (P.u x k)

/-! ### Norms -/

/-- The Hessian weight `H(y) = blockdiag(∇²F_1(y_1), …, ∇²F_n(y_n))`. -/
def H (y : P.Y) : P.Weight := fun k => hessOp (P.F k) (y k)

/-- `‖v‖_{W,∞} = max_k ⟨W_k v_k, v_k⟩^{1/2}`. -/
def wMax (W : P.Weight) (v : P.Y) : ℝ := ⨆ k, wNorm (W k) (v k)

/-- `‖w‖*_{W,∞} = max_k ⟨W_k⁻¹ w_k, w_k⟩^{1/2}`. -/
def wDualMax (W : P.Weight) (w : P.Y) : ℝ := ⨆ k, wDualNorm (W k) (w k)

/-- The per-node local maximum norm `‖v‖_{y,∞} = max_k ‖v_k‖_{y_k}` (Section `s:pernbhd`). -/
def maxNorm (y v : P.Y) : ℝ := P.wMax (P.H y) v

/-- Its dual `‖w‖*_{y,∞} = max_k ‖w_k‖*_{y_k}`. -/
def dualMaxNorm (y w : P.Y) : ℝ := P.wDualMax (P.H y) w

/-- The weighted norm `‖v‖_{y,2} = (∑_k θ_k ‖v_k‖²_{y_k})^{1/2}`, the local norm of `F_θ`
(Section `s:problem`). -/
def norm2 (y v : P.Y) : ℝ :=
  Real.sqrt (∑ k, P.θ k * localNorm (P.F k) (y k) (v k) ^ 2)

/-- Its dual `‖w‖*_{y,2} = (∑_k θ_k (‖w_k‖*_{y_k})²)^{1/2}`. -/
def dualNorm2 (y w : P.Y) : ℝ :=
  Real.sqrt (∑ k, P.θ k * dualLocalNorm (P.F k) (y k) (w k) ^ 2)

/-! ### Proximity and neighborhoods (Definitions `d:nbhd` and `d:nbhdinf`) -/

/-- The centrality residual `ψ(x, λ; μ) = Θ⁻¹λ / μ + ∇F(u)`. -/
def resid (x : X) (l : P.Y) (μ : ℝ) : P.Y :=
  fun k => (P.θ k * μ)⁻¹ • l k + gradient (P.F k) (P.u x k)

/-- The nodal proximity `π_k(x, λ; μ) = ‖ψ_k‖*_{u_k}`. -/
def prox (x : X) (l : P.Y) (μ : ℝ) (k : Fin P.n) : ℝ :=
  dualLocalNorm (P.F k) (P.u x k) (P.resid x l μ k)

/-- The proximity `Π_2 = (∑_k θ_k π_k²)^{1/2}`. -/
def proxTwo (x : X) (l : P.Y) (μ : ℝ) : ℝ := P.dualNorm2 (P.u x) (P.resid x l μ)

/-- The per-node proximity `Π_∞ = max_k π_k`. -/
def proxInf (x : X) (l : P.Y) (μ : ℝ) : ℝ := ⨆ k, P.prox x l μ k

/-- The `ℓ²` neighborhood `N_2(β; μ)` (Definition `d:nbhd`). -/
def InNbhd2 (β μ : ℝ) (x : X) (l : P.Y) : Prop :=
  P.StrictlyFeasible x l ∧ P.proxTwo x l μ ≤ β

/-- The per-node neighborhood `N_∞(β; μ)` (Definition `d:nbhdinf`). -/
def InNbhd (β μ : ℝ) (x : X) (l : P.Y) : Prop :=
  P.StrictlyFeasible x l ∧ ∀ k, P.prox x l μ k ≤ β

/-! ### The Newton step (Section `s:newton`) -/

/-- `∇φ(x; μ)ᵀ d = cᵀd / μ + ⟨Θ∇F(u), Gd⟩`, the derivative of `φ(·; μ)` at `x` in the
direction `d`. -/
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

/-! ### The stability constant (Definition `d:constants` and Section `s:continuation`)

The speed `σ_∞(y)` below is an auxiliary quantity of the Lean, which the paper bounds by
`√ϑ_max Λ_∞(y)` through Lemma `l:targetinf`.
-/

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

/-- `Gz = Q_y v`, the `Θ H(y)`-orthogonal projection of `v` onto the range of `G`. -/
def IsProj (y v : P.Y) (z : X) : Prop := P.IsProjW (P.H y) v z

/-- `L` bounds the stability constant `Λ_∞(y) = Λ_∞(H(y))` (Definition `d:constants`). -/
def StabBound (y : P.Y) (L : ℝ) : Prop := P.StabBoundW (P.H y) L

/-- The stability constant `Λ_∞(y)` (Definition `d:constants`). -/
def stab (y : P.Y) : ℝ := P.stabW (P.H y)

/-- `s` bounds the speed `σ_∞(y) = ‖Q_y y‖_{y,∞}`, which the paper no longer names: it bounds it by
`√ϑ_max Λ_∞(y)` through Lemma `l:targetinf` (Corollary `c:step`). -/
def SpeedBound (y : P.Y) (s : ℝ) : Prop := ∀ z, P.IsProj y y z → P.maxNorm y (P.Gv z) ≤ s

/-- The speed `σ_∞(y)`, an auxiliary quantity of the Lean (see `SpeedBound`). -/
def speed (y : P.Y) : ℝ := sInf {s | 0 ≤ s ∧ P.SpeedBound y s}

/-- `κ` bounds `κ_i(y) = max {‖v‖_{y,∞} / ‖v‖_{y,2} : v ∈ G V \ {0}}` for the level `V`
(Section `s:initial`). -/
def KappaBound (V : Submodule ℝ X) (y : P.Y) (κ : ℝ) : Prop :=
  ∀ d ∈ V, P.maxNorm y (P.Gv d) ≤ κ * P.norm2 y (P.Gv d)

/-- `κ_i(y)` for the level `V` (Section `s:initial`). -/
def kappa (V : Submodule ℝ X) (y : P.Y) : ℝ := sInf {κ | 0 ≤ κ ∧ P.KappaBound V y κ}

/-- The weighted Bregman distance `b̄(x) = ∑_k θ_k b_k(x)` of Lemma `l:levelstart`, from the central
point `xc` to `x`. -/
def bbar (xc x : X) : ℝ :=
  ∑ k, P.θ k * bregman (P.F k) (P.u xc k) (P.u x k)

/-- `x̂` minimizes `φ(·; μ₀)` over the strictly feasible points of the affine space `x₀ + V`, as
the `x̂_i` of (e:sweep). -/
def IsLevelMin (μ₀ : ℝ) (x₀ : X) (V : Submodule ℝ X) (xh : X) : Prop :=
  P.Interior xh ∧ xh - x₀ ∈ V ∧ ∀ x, P.Interior x → x - x₀ ∈ V → P.φ μ₀ xh ≤ P.φ μ₀ x

/-- The infimum of `φ(·; μ₀)` over the strictly feasible points of `x₀ + V`. -/
def affMin (μ₀ : ℝ) (x₀ : X) (V : Submodule ℝ X) : ℝ :=
  sInf (P.φ μ₀ '' {x | P.Interior x ∧ x - x₀ ∈ V})

end ConicProgram

end IPM
