module

public import Formal.Defs.Conic

/-!
# Discretized variational problems (Section `s:varprob`)

The node space is `ℝ × ℝ × ℝ^d = ℝ^{d+2}`, with the coordinates `(s, t, q)`: `s` is the slack,
`t` is held at `1` by the offset, and `q` is the gradient.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

section Variational

variable {d : ℕ}

/-- The embedding `ℝ^d → ℝ^{d+2}`, `q ↦ (0, 0, q)`. -/
def shiftQ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Matrix.of fun (i : Fin (d + 2)) (j : Fin d) =>
      if (i : ℕ) = (j : ℕ) + 2 then (1 : ℝ) else 0))

/-- The component `q` of the point `(s, t, q)` of `ℝ^{d+2}`. -/
def qOf (v : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d => v (j.addNat 2))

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
of `K₀` for `F₀` at which `∂_s ρ ≠ 0`, with `ρ` and `F̃₀` three times continuously differentiable,
and `∇²ℰ(q)` is positive definite. -/
def IsRegularGradient (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ U ν ρ Ft, IsRegularChart K0 F0 (stq (energy K0 q) 1 q) U ν ρ Ft ∧
    ContDiffOn ℝ 3 ρ U ∧ ContDiffOn ℝ 3 Ft U ∧
    fderiv ℝ ρ (stq (energy K0 q) 1 q) (stq 1 0 0) ≠ 0) ∧
  ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < hess (energy K0) q v

/-- The quadratic form `qᵀ S q` of the Schur complement `S = H_qq - H_qs H_ss⁻¹ H_sq` onto the `q`
coordinates of the `(s, q)` block of `∇²F₀(y)` (Section `s:reduction`), written as the minimum over
`s` of the quadratic form at `(s, 0, q)`. -/
def schur (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (y : EuclideanSpace ℝ (Fin (d + 2)))
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.range fun s : ℝ => hess F0 y (stq s 0 q))

/-- A finite element discretization of a convex variational problem (Section `s:varproblems`), in
coordinates: the space `V_h⁰ ≅ ℝ^m` of the unknowns, the nodal gradients
`z ↦ ∇z_h(ξ_k)`, the nodal gradients `∇y_h^∂(ξ_k)` of the boundary data, the linear part
`z ↦ ∑_k ω_k f(ξ_k) z_h(ξ_k)` of the objective, the quadrature weights `ω_k`, and the
averaging weights `θ_k`. -/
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

/-- The conic program of the discretization, with the cone `K₀` and the barrier `F₀` at every
node: `G_k x = (s_k, 0, ∇z_h(ξ_k))`, `a_k = (0, 1, ∇y_h^∂(ξ_k))`, and the objective
`∑_k ω_k s_k + ∑_k ω_k f(ξ_k) z_h(ξ_k)`. -/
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

/-- `Gz` with `G z = 𝒫_W q`: the nodal gradient field of `z` is the projection of `q` onto the
nodal gradient fields `𝒬 = {(∇z_h(ξ_k))_k}`, orthogonal for `∑_k θ_k W_k(·)`; each `W k` is a
quadratic form on `ℝ^d`. -/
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

/-- The weights `W*_k = (ω_k / θ_k) ∇²ℰ(q*_k)` of Lemma `l:limitreg` at the solution `xs`, so that
`Λ* = Λ_{∞,𝒬}(W*)`. -/
def wStar (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (xs : D.Var) :
    Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun k v => D.ω k / D.θ k * hess (energy K0) (D.nodalGrad xs k) v

/-- The reduced objective `∑_k ω_k g(∇y_h(ξ_k); μ_k) + ∑_k ω_k f(ξ_k) z_h(ξ_k)` of Lemma `l:slack`,
with `μ_k = μ θ_k / ω_k`, up to the constant `∑_k ω_k f(ξ_k) y_h^∂(ξ_k)`. -/
def reduced (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (μ : ℝ) (z : EuclideanSpace ℝ (Fin D.m)) : ℝ :=
  ∑ k, D.ω k * smoothedEnergy K0 F0 (μ * D.θ k / D.ω k) (D.gradBd k + D.grad k z) + D.load z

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
  dmu : ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar →
    ‖deriv (fun μ' => gradient (smoothedEnergy K0 F0 μ') q) μ‖ ≤ L1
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

end IPM
