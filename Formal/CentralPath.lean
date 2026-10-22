module

public import Formal.PathProof

/-!
# The central path (Proposition `p:path`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Proposition `p:path`: the central path.** Under Assumption `a:standing`, for every `μ > 0` the
central point `x(μ)`, the minimizer of `φ(·; μ)` over the strictly feasible set, exists and is
unique; with `λ(μ) = -μ Θ ∇F(u(μ))`, the pair `(x(μ), λ(μ))` is strictly feasible, its duality gap
is `ϑ̄ μ`, and `μ ↦ x(μ)` is continuously differentiable with `μ u̇(μ) = Q_{u(μ)} u(μ)` (e:speed),
that is, `G (μ ẋ(μ))` is the projection of `u(μ)`. -/
theorem central_path (P : ConicProgram X) (hP : P.Standing) :
    (∀ μ, 0 < μ → ∃! x, P.IsCentral μ x) ∧
      ∀ xc : ℝ → X, (∀ μ, 0 < μ → P.IsCentral μ (xc μ)) →
        (∀ μ, 0 < μ → P.StrictlyFeasible (xc μ) (P.centralDual μ (xc μ)) ∧
          P.gap (xc μ) (P.centralDual μ (xc μ)) = P.ϑbar * μ) ∧
        ContDiffOn ℝ 1 xc (Set.Ioi 0) ∧
        ∀ μ, 0 < μ → P.IsProj (P.u (xc μ)) (P.u (xc μ)) (μ • deriv xc μ) := by
  refine ⟨fun μ hμ => ?_, fun xc hxc => ⟨fun μ hμ => (hxc μ hμ).strictlyFeasible hP hμ,
    fun μ hμ => (central_contDiffAt hP xc hxc hμ).contDiffWithinAt,
    fun μ hμ => central_deriv_proj hP xc hxc hμ⟩⟩
  obtain ⟨x, hx⟩ := exists_central hP hμ
  exact ⟨x, hx, fun y hy => isCentral_unique hP hy hx⟩

end ConicProgram

end IPM
