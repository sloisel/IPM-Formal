module

public import Formal.Defs.Conic

/-!
# Nondegeneracy and the limit constants for general cones (Section `s:apriorigen`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The data of the nondegeneracy assumption (Assumption `a:nondeg`): a primal solution `xs`, a dual
solution `ls`, the set `act` of active nodes, and at each active node a regular-boundary chart
`(U, ν, ρ, F̃)` and the multiplier `τ` with `λ*_k = τ_k ∇ρ_k(u*_k)`. -/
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

/-- `(G_k z)_k` is the `B`-orthogonal projection `𝒫_B w` of `w` onto the tangential fields
`𝒯 = {(G_k x)_{k ∈ 𝒜} : x ∈ X₀}`. -/
def Nondeg.IsProjB (D : P.Nondeg) (w : P.Y) (z : X) : Prop :=
  z ∈ D.X0 ∧ ∀ x ∈ D.X0,
    ∑ k ∈ D.act, D.B k (P.G k z - w k) ≤ ∑ k ∈ D.act, D.B k (P.G k x - w k)

/-- The norm `max_{k ∈ 𝒜} θ_k^{-1/2} ‖w_k‖_{B_k}`. -/
def Nondeg.bNorm (D : P.Nondeg) (w : P.Y) : ℝ :=
  ⨆ k ∈ D.act, Real.sqrt (D.B k (w k) / P.θ k)

/-- The tangential stability constant `Λ*` of Section `s:apriorigen`: the stability constant of
`𝒫_B` in the norm `bNorm`. -/
def Nondeg.lamStar (D : P.Nondeg) : ℝ :=
  sInf {L | 0 ≤ L ∧ ∀ w z, D.Tangent w → D.IsProjB w z →
    D.bNorm (fun k => P.G k z) ≤ L * D.bNorm w}

/-- The stability constant `Λ₀` of Section `s:apriorigen`, the limit of `Λ_∞(u(μ))` along the
central path (Theorem `t:layered`), as the paper's supremum over `(ζ, w)` with the normal components
eliminated (`ζ_k² = θ_k - ‖w_k‖²_{B_k}`). -/
def Nondeg.lamZero (D : P.Nondeg) : ℝ :=
  sSup {r | ∃ w z, D.Tangent w ∧ D.bNorm w ≤ 1 ∧ D.IsProjB w z ∧
    r = ⨆ k ∈ D.act,
      Real.sqrt (1 - D.B k (w k) / P.θ k + D.B k (P.G k z) / P.θ k)}

variable (P)

/-- Assumption `a:nondeg`: `xs` and `ls` solve (P) and (D); the inactive nodes are interior; at the
active nodes `u*_k` is a regular boundary point with the given chart and
`λ*_k = τ_k ∇ρ_k(u*_k)`; and (a) strict complementarity, (b) linear independence of the
active constraint gradients `G_kᵀ∇ρ_k(u*_k)`, (c) second-order sufficiency on the critical
subspace. -/
def IsNondeg (D : P.Nondeg) : Prop :=
  P.IsSolution D.xs ∧ P.IsDualSolution D.ls ∧
  (∀ k, k ∉ D.act → P.u D.xs k ∈ interior (P.K k)) ∧
  (∀ k ∈ D.act, IsRegularChart (P.K k) (P.F k) (P.u D.xs k) (D.U k) (D.ν k) (D.ρ k) (D.Ft k)) ∧
  (∀ k ∈ D.act, D.ls k = D.τ k • gradient (D.ρ k) (P.u D.xs k) ∧ 0 < D.τ k) ∧
  LinearIndependent ℝ (fun k : D.act => (fderiv ℝ (D.ρ k) (P.u D.xs k)).comp (P.G k)) ∧
  ∀ x ∈ D.X0, x ≠ 0 → 0 < ∑ k ∈ D.act, D.B k (P.G k x)

end ConicProgram

end IPM
