module

public import Formal.Defs.PredictorCorrector

/-!
# The certificate of Algorithm 4 (Section 8.1)

The analysis does not cover the iteration of Algorithm 4, but the paper states that it stops
with a certificate.  The statements below are the bound (32) on the support function and the
validity of the returned pair.  The coordinate `t` of each node is held at `1` by the offset and
does not enter `G`, and, as Section 8.1 requires for its dual-cone criterion, the cones lie in
the half-space `t ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-- **The support bound (32).**  Let `F` be a `ϑ`-logarithmically homogeneous self-concordant
barrier for the cone `K`, `t` a coordinate, `C = {z ∈ K : z_t = 1}` the slice, and `μ > 0` a
parameter, which Algorithm 4 takes to be `θ_k μ` at the node `k`.  If `ȳ ∈ int K` with `ȳ_t = 1`
has the Newton decrement `δ < 1` for `ȳ ↦ ⟨λ̄, ȳ⟩/μ + F(ȳ)` on the slice, then
`sup_{z ∈ C} -⟨λ̄, z⟩ ≤ -⟨λ̄, ȳ⟩ + μ (ϑ + (δ + √ϑ) δ / (1 - δ))`. -/
theorem support_bound {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ϑ : ℝ} (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ)
    (t : Fin N) (w : EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    {y v : EuclideanSpace ℝ (Fin N)} (hy : y ∈ interior K) (hyt : y t = 1)
    (hv : SliceNewton F t w μ y v) (hδ : sliceDec F w μ y v < 1) :
    ∀ z ∈ K, z t = 1 →
      -inner ℝ w z ≤ -inner ℝ w y + μ * (ϑ + (sliceDec F w μ y v + Real.sqrt ϑ) *
        sliceDec F w μ y v / (1 - sliceDec F w μ y v)) := by
  sorry

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **The certificate of Algorithm 4.**  When the cones lie in the half-space `t ≥ 0`, if the
test of lines 4 to 19 passes at a strictly feasible pair `(x, λ)`, giving `λ̂`, then `(x, λ̂)` is a
primal-dual feasible pair whose duality gap, an upper bound for the suboptimality of `x`, is at
most `ε`. -/
theorem pc_certificate (P : ConicProgram X) (hP : P.Standing) (tc : (k : Fin P.n) → Fin (P.N k))
    (hG : ∀ k x, P.G k x (tc k) = 0) (ha : ∀ k, P.a k (tc k) = 1)
    (hKt : ∀ k, ∀ v ∈ P.K k, 0 ≤ v (tc k)) {ε : ℝ} {x : X} {l lhat : P.Y}
    (hx : P.Interior x) (hl : ∀ k, l k ∈ interior (dualCone (P.K k)))
    (hcert : P.PCCertificate ε tc x l lhat) :
    P.DualFeasible lhat ∧ P.gap x lhat ≤ ε ∧
      ∀ x', P.Feasible x' → P.c x - P.c x' ≤ P.gap x lhat := by
  sorry

/-- **Algorithm 4 stops with a certificate.**  Every pair `(x, λ̂)` that Algorithm 4 returns is a
strictly feasible `x` with a dual feasible `λ̂`, and their duality gap, an upper bound for the
suboptimality of `x`, is at most `ε`. -/
theorem pc_sound (P : ConicProgram X) (hP : P.Standing) (tc : (k : Fin P.n) → Fin (P.N k))
    (hG : ∀ k x, P.G k x (tc k) = 0) (ha : ∀ k, P.a k (tc k) = 1)
    (hKt : ∀ k, ∀ v ∈ P.K k, 0 ≤ v (tc k)) {V : ℕ → Submodule ℝ X} {J : ℕ}
    (hV : IsHierarchy V J) {ε : ℝ} (hε : 0 < ε) {x₀ : X} (hx₀ : P.Interior x₀) :
    ∀ j s, P.PCReach V J ε tc x₀ j s → ∀ lhat, P.PCCertificate ε tc s.x s.l lhat →
      P.Interior s.x ∧ P.DualFeasible lhat ∧ P.gap s.x lhat ≤ ε ∧
        ∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.gap s.x lhat := by
  sorry

end ConicProgram

end IPM
