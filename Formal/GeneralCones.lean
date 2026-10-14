module

public import Formal.Defs.GeneralCones

/-!
# The limit of the stability constant for general cones (Section 5)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Lemma 5.2: the solution and the path.**  Under Assumption 5.1, `x*` and `λ*` are the unique
solutions of (P) and (D), `(x(μ), λ(μ)) → (x*, λ*)` as `μ → 0`, and, at every active node,
`τ_k(μ) = μ θ_k ν_k / ρ_k(u_k(μ))` tends to `τ_k`. -/
theorem solution_and_path (P : ConicProgram X) (hP : P.Standing) (D : P.Nondeg)
    (hD : P.IsNondeg D) (xc : ℝ → X) (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) :
    (∀ x, P.IsSolution x → x = D.xs) ∧ (∀ l, P.IsDualSolution l → l = D.ls) ∧
      Tendsto xc (𝓝[>] 0) (𝓝 D.xs) ∧
      Tendsto (fun μ => P.centralDual μ (xc μ)) (𝓝[>] 0) (𝓝 D.ls) ∧
      ∀ k ∈ D.act,
        Tendsto (fun μ => μ * P.θ k * D.ν k / D.ρ k (P.u (xc μ) k)) (𝓝[>] 0) (𝓝 (D.τ k)) := by
  sorry

/-- **Theorem 5.3: the limit.**  Under the nondegeneracy assumption, the stability constant
`Λ_∞(u(μ))` of the central path converges as `μ → 0` to the limit `Λ₀`, which lies between
`max(1, Λ*)` and `(1 + Λ*²)^{1/2}`. -/
theorem limit_of_stability (P : ConicProgram X) (hP : P.Standing) (D : P.Nondeg)
    (hD : P.IsNondeg D) (xc : ℝ → X) (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) :
    Tendsto (fun μ => P.stab (P.u (xc μ))) (𝓝[>] 0) (𝓝 D.lamZero) ∧
      max 1 D.lamStar ≤ D.lamZero ∧ D.lamZero ≤ Real.sqrt (1 + D.lamStar ^ 2) := by
  sorry

end ConicProgram

end IPM
