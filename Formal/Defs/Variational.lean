module

public import Formal.Defs.Conic

/-!
# Discretized variational problems (Section `s:varprob`)

The node space is `ℝ × ℝ × ℝ^d = ℝ^{d+2}`, with the coordinates `(s, t, q)`: `s` is the slack,
`t` is held at `1` by the offset, and `q` is the gradient.

The definitions of this part that the statements of the main theorems use are in
`Formal.Defs.Core`, which this file imports; this file holds the others.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

section Variational

variable {d : ℕ}

/-- The component `q` of the point `(s, t, q)` of `ℝ^{d+2}`. -/
def qOf (v : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d => v (j.addNat 2))

/-- The quadratic form `qᵀ S q` of the Schur complement `S = H_qq - H_qs H_ss⁻¹ H_sq` onto the `q`
coordinates of the `(s, q)` block of `∇²F₀(y)` (Section `s:reduction`), written as the minimum over
`s` of the quadratic form at `(s, 0, q)`. -/
def schur (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (y : EuclideanSpace ℝ (Fin (d + 2)))
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.range fun s : ℝ => hess F0 y (stq s 0 q))

namespace Discretization

variable (D : Discretization d)

/-- The reduced objective `∑_k ω_k g(∇y_h(ξ_k); μ_k) + ∑_k ω_k f(ξ_k) z_h(ξ_k)` of Lemma `l:slack`,
with `μ_k = μ θ_k / ω_k`, up to the constant `∑_k ω_k f(ξ_k) y_h^∂(ξ_k)`. -/
def reduced (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (μ : ℝ) (z : EuclideanSpace ℝ (Fin D.m)) : ℝ :=
  ∑ k, D.ω k * smoothedEnergy K0 F0 (μ * D.θ k / D.ω k) (D.gradBd k + D.grad k z) + D.load z

end Discretization

end Variational

end IPM
