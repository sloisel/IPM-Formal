module

public import Mathlib

/-!
# Cones and self-concordant barriers (Section `s:barriers`)

The cones of the paper live in finite-dimensional real inner product spaces, in practice the node
spaces `ℝ^N = EuclideanSpace ℝ (Fin N)`.  Derivatives are Fréchet derivatives: `gradient F u` is
`∇F(u)`, `hessOp F u` is the Hessian `∇²F(u)` as an operator (the derivative of the gradient),
`hess F u v = ⟨∇²F(u) v, v⟩ = D²F(u)[v, v]`, and `third F u v w = ∇³F(u)[v, w]` is the derivative of
the Hessian in the direction `v`, applied to `w`.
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

/-- The operator `W` is symmetric positive definite. -/
def IsPosDef (W : E →L[ℝ] E) : Prop :=
  (∀ v w, inner ℝ (W v) w = inner ℝ v (W w)) ∧ ∀ v, v ≠ 0 → 0 < inner ℝ (W v) v

/-- The norm `‖v‖_W = ⟨W v, v⟩^{1/2}` of a positive definite weight `W`. -/
def wNorm (W : E →L[ℝ] E) (v : E) : ℝ := Real.sqrt (inner ℝ (W v) v)

/-- The dual norm `sup {⟨w, v⟩ : ‖v‖_W ≤ 1}`, which is `⟨W⁻¹ w, w⟩^{1/2}` for a positive definite
weight `W`. -/
def wDualNorm (W : E →L[ℝ] E) (w : E) : ℝ :=
  sSup ((fun v => inner ℝ w v) '' {v | wNorm W v ≤ 1})

/-- The local norm `‖v‖_u = (D²F(u)[v, v])^{1/2}` of a barrier `F` at `u`. -/
def localNorm (F : E → ℝ) (u v : E) : ℝ := wNorm (hessOp F u) v

/-- The dual local norm `‖w‖*_u = (wᵀ ∇²F(u)⁻¹ w)^{1/2}`. -/
def dualLocalNorm (F : E → ℝ) (u w : E) : ℝ := wDualNorm (hessOp F u) w

/-- `F` is a `ϑ`-logarithmically homogeneous self-concordant barrier for the cone `K`
(Section `s:barriers`, after Nesterov and Nemirovskii): three times continuously differentiable and
strictly convex on the interior, tending to `+∞` at the boundary, with
`|D³F(u)[v, v, v]| ≤ 2 (D²F(u)[v, v])^{3/2}` and `F(τu) = F(u) - ϑ log τ` for `τ > 0`. -/
def IsLHSCBarrier (K : Set E) (F : E → ℝ) (ϑ : ℝ) : Prop :=
  ContDiffOn ℝ 3 F (interior K) ∧ StrictConvexOn ℝ (interior K) F ∧
    (∀ u ∈ frontier K, Tendsto F (𝓝[interior K] u) atTop) ∧
    (∀ u ∈ interior K, ∀ v : E, |inner ℝ (third F u v v) v| ≤ 2 * hess F u v ^ (3 / 2 : ℝ)) ∧
    ∀ u ∈ interior K, ∀ τ : ℝ, 0 < τ → F (τ • u) = F u - ϑ * Real.log τ

/-- `u₀` is a regular boundary point of `K` for `F`, with the chart `(U, ν, ρ, F̃)` of Section
`s:apriorigen`: on the neighborhood `U` of `u₀`, `K` is `{ρ ≥ 0}` with `∇ρ ≠ 0`, `ρ(u₀) = 0`, and `F
= -ν log ρ + F̃` on the interior, with `ρ` and `F̃` twice continuously differentiable. -/
def IsRegularChart (K : Set E) (F : E → ℝ) (u₀ : E) (U : Set E) (ν : ℝ) (ρ Ft : E → ℝ) :
    Prop :=
  U ∈ 𝓝 u₀ ∧ 0 < ν ∧ ρ u₀ = 0 ∧ ContDiffOn ℝ 2 ρ U ∧ ContDiffOn ℝ 2 Ft U ∧
    (∀ y ∈ U, fderiv ℝ ρ y ≠ 0) ∧ K ∩ U = {y ∈ U | 0 ≤ ρ y} ∧
    ∀ y ∈ U ∩ interior K, F y = -ν * Real.log (ρ y) + Ft y

/-- The Bregman distance `F(y) - F(y°) - ⟨∇F(y°), y - y°⟩` of `F` from `y°` to `y`. -/
def bregman (F : E → ℝ) (y₀ y : E) : ℝ := F y - F y₀ - inner ℝ (gradient F y₀) (y - y₀)

end Barriers

/-- `ϖ(r) = r - log(1 + r)`, the lower bound of Theorem `t:facts` (e). -/
def varpi (r : ℝ) : ℝ := r - Real.log (1 + r)

/-- `ϖ_*(r) = -r - log(1 - r)`, the upper bound of Theorem `t:facts` (e). -/
def varpiStar (r : ℝ) : ℝ := -r - Real.log (1 - r)

end IPM
