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

The definitions of this part that the statements of the main theorems use are in
`Formal.Defs.Core`, which this file imports; this file holds the others.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : ConicProgram X)

/-- The dual `λ(μ) = -μ Θ ∇F(u)` of the central point (Proposition `p:path`). -/
def centralDual (μ : ℝ) (x : X) : P.Y := fun k => -(μ * P.θ k) • gradient (P.F k) (P.u x k)

/-! ### Norms -/

/-- `‖w‖*_{W,∞} = max_k ⟨W_k⁻¹ w_k, w_k⟩^{1/2}`. -/
def wDualMax (W : P.Weight) (w : P.Y) : ℝ := ⨆ k, wDualNorm (W k) (w k)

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

/-- The proximity `Π_2 = (∑_k θ_k π_k²)^{1/2}`. -/
def proxTwo (x : X) (l : P.Y) (μ : ℝ) : ℝ := P.dualNorm2 (P.u x) (P.resid x l μ)

/-- The per-node proximity `Π_∞ = max_k π_k`. -/
def proxInf (x : X) (l : P.Y) (μ : ℝ) : ℝ := ⨆ k, P.prox x l μ k

/-- The `ℓ²` neighborhood `N_2(β; μ)` (Definition `d:nbhd`). -/
def InNbhd2 (β μ : ℝ) (x : X) (l : P.Y) : Prop :=
  P.StrictlyFeasible x l ∧ P.proxTwo x l μ ≤ β

/-! ### The stability constant (Definition `d:constants` and Section `s:continuation`)

The speed `σ_∞(y)` below is an auxiliary quantity of the Lean, which the paper bounds by
`√ϑ_max Λ_∞(y)` through Lemma `l:targetinf`.
-/

/-- `Gz = Q_y v`, the `Θ H(y)`-orthogonal projection of `v` onto the range of `G`. -/
def IsProj (y v : P.Y) (z : X) : Prop := P.IsProjW (P.H y) v z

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
