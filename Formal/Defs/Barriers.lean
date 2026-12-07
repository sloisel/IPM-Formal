module

public import Formal.Defs.Core

/-!
# Cones and self-concordant barriers (Section `s:barriers`)

The cones of the paper live in finite-dimensional real inner product spaces, in practice the node
spaces `ℝ^N = EuclideanSpace ℝ (Fin N)`.  Derivatives are Fréchet derivatives: `gradient F u` is
`∇F(u)`, `hessOp F u` is the Hessian `∇²F(u)` as an operator (the derivative of the gradient),
`hess F u v = ⟨∇²F(u) v, v⟩ = D²F(u)[v, v]`, and `third F u v w = ∇³F(u)[v, w]` is the derivative of
the Hessian in the direction `v`, applied to `w`.

The definitions of this part that the statements of the main theorems use are in
`Formal.Defs.Core`, which this file imports; this file holds the others.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

section Barriers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The operator `W` is symmetric positive definite. -/
def IsPosDef (W : E →L[ℝ] E) : Prop :=
  (∀ v w, inner ℝ (W v) w = inner ℝ v (W w)) ∧ ∀ v, v ≠ 0 → 0 < inner ℝ (W v) v

/-- The Bregman distance `F(y) - F(y°) - ⟨∇F(y°), y - y°⟩` of `F` from `y°` to `y`. -/
def bregman (F : E → ℝ) (y₀ y : E) : ℝ := F y - F y₀ - inner ℝ (gradient F y₀) (y - y₀)

end Barriers

/-- `ϖ(r) = r - log(1 + r)`, the lower bound of Theorem `t:facts` (e). -/
def varpi (r : ℝ) : ℝ := r - Real.log (1 + r)

/-- `ϖ_*(r) = -r - log(1 - r)`, the upper bound of Theorem `t:facts` (e). -/
def varpiStar (r : ℝ) : ℝ := -r - Real.log (1 - r)

end IPM
