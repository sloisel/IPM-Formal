module

public import Formal.LimitStab

/-!
# The limit of the stability constant for general cones (Section `s:apriorigen`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Lemma `l:nondeg`: the solution and the path.** Under Assumption `a:nondeg`, `x*` and `λ*` are
the unique solutions of (P) and (D), `(x(μ), λ(μ)) → (x*, λ*)` as `μ → 0`, and, at every active
node, `τ_k(μ) = μ θ_k ν_k / ρ_k(u_k(μ))` tends to `τ_k`. -/
theorem solution_and_path (P : ConicProgram X) (hP : P.Standing) (D : P.Nondeg)
    (hD : P.IsNondeg D) (xc : ℝ → X) (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) :
    (∀ x, P.IsSolution x → x = D.xs) ∧ (∀ l, P.IsDualSolution l → l = D.ls) ∧
      Tendsto xc (𝓝[>] 0) (𝓝 D.xs) ∧
      Tendsto (fun μ => P.centralDual μ (xc μ)) (𝓝[>] 0) (𝓝 D.ls) ∧
      ∀ k ∈ D.act,
        Tendsto (fun μ => μ * P.θ k * D.ν k / D.ρ k (P.u (xc μ) k)) (𝓝[>] 0) (𝓝 (D.τ k)) := by
  have hpu : ∀ x, P.IsSolution x → x = D.xs := fun x hx => hD.primal_unique hP hx
  have hdu : ∀ l, P.IsDualSolution l → l = D.ls := fun l hl => hD.dual_unique hP hl
  have hx := central_tendsto_primal hP hD.1 hpu xc hxc
  have hl := central_tendsto_dual hP hD.1 hD.2.1 hdu xc hxc
  exact ⟨hpu, hdu, hx, hl, fun k hk => tau_tendsto hP hD xc hxc hx hl hk⟩

/-- **Theorem `t:layered`: the limit.**  Under the nondegeneracy assumption, the stability constant
`Λ_∞(u(μ))` of the central path converges as `μ → 0`, so that its limit, the stability constant
`Λ₀` of (e:lzero), is the value `lamZero`, which lies between `max(1, Λ*)` and `(1 + Λ*²)^{1/2}`.
(The space `X` is nontrivial: for `X = 0` there is no active node, the maxima over the active
nodes defining `Λ*` and `Λ₀` are empty, and `Λ₀ ≥ 1` fails.) -/
theorem limit_of_stability [Nontrivial X] (P : ConicProgram X) (hP : P.Standing) (D : P.Nondeg)
    (hD : P.IsNondeg D) (xc : ℝ → X) (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) :
    Tendsto (fun μ => P.stab (P.u (xc μ))) (𝓝[>] 0) (𝓝 D.lamZero) ∧
      max 1 D.lamStar ≤ D.lamZero ∧ D.lamZero ≤ Real.sqrt (1 + D.lamStar ^ 2) :=
  ⟨hD.stab_tendsto hP xc hxc, hD.lamZero_bounds hP hD.act_nonempty⟩

end ConicProgram

end IPM
