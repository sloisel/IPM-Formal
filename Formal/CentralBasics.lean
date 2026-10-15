module

public import Formal.ConicBasics

/-!
# First-order facts on central points

The strictly feasible set is open, `φ(·; μ)` is differentiable along lines, and a central point
satisfies `c / μ + Gᵀ Θ ∇F(u) = 0`, so that `λ(μ) = -μ Θ ∇F(u(μ))` satisfies `Gᵀ λ(μ) = c`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

lemma u_add_smul (x d : X) (t : ℝ) (k : Fin P.n) :
    P.u (x + t • d) k = P.u x k + t • P.G k d := by
  simp only [u, map_add, map_smul]
  abel

lemma u_sub_u (x x' : X) (k : Fin P.n) : P.u x k - P.u x' k = P.G k (x - x') := by
  simp only [u, map_sub]
  abel

lemma continuous_u (k : Fin P.n) : Continuous fun x : X => P.u x k :=
  (P.G k).continuous.add continuous_const

/-- The strictly feasible set is open. -/
lemma isOpen_interior_set : IsOpen {x : X | P.Interior x} := by
  have : {x : X | P.Interior x} = ⋂ k, (fun x => P.u x k) ⁻¹' interior (P.K k) := by
    ext x
    simp [Interior]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_interior.preimage (continuous_u k)

/-- The derivative of `φ(·; μ)` along a line, `∇φ(x; μ)ᵀ d = gradPhi μ x d / θ_min`. -/
lemma hasDerivAt_φ_line (hP : P.Standing) (μ : ℝ) {x : X} (hx : P.Interior x) (d : X) :
    HasDerivAt (fun t : ℝ => P.φ μ (x + t • d)) (P.gradPhi μ x d / P.θmin) 0 := by
  unfold φ gradPhi
  have h1 : HasDerivAt (fun t : ℝ => P.c (x + t • d) / μ) (P.c d / μ) 0 := by
    have e : (fun t : ℝ => P.c (x + t • d) / μ) = fun t => P.c x / μ + t * (P.c d / μ) := by
      funext t
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (P.c d / μ)).const_add (P.c x / μ)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin P.n)),
      HasDerivAt (fun t : ℝ => P.θ k * P.F k (P.u (x + t • d) k))
        (P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d)) 0 := by
    intro k _
    have hk : P.u x k + (0 : ℝ) • P.G k d ∈ interior (P.K k) := by simpa using hx k
    have := hasDerivAt_line_F isOpen_interior (hP.barrier k).contDiff hk
    simp only [zero_smul, add_zero] at this
    have e : (fun t : ℝ => P.θ k * P.F k (P.u (x + t • d) k)) =
        fun s => P.θ k * P.F k (P.u x k + s • P.G k d) := by
      funext t
      rw [u_add_smul]
    rw [e]
    exact this.const_mul (P.θ k)
  have h3 : HasDerivAt (fun t : ℝ => ∑ k, P.θ k * P.F k (P.u (x + t • d) k))
      (∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d)) 0 := by
    convert HasDerivAt.sum h2 using 1
    funext t
    simp [Finset.sum_apply]
  exact (h1.add h3).div_const P.θmin

/-- **First-order condition.**  At a central point, `cᵀd / μ + ⟨Θ ∇F(u), G d⟩ = 0` for every
`d`. -/
lemma IsCentral.gradPhi_eq_zero (hP : P.Standing) {μ : ℝ} {x : X} (h : P.IsCentral μ x)
    (d : X) : P.gradPhi μ x d = 0 := by
  have hd := hasDerivAt_φ_line hP μ h.1 d
  have hmin : IsLocalMin (fun t : ℝ => P.φ μ (x + t • d)) 0 := by
    have hcont : Continuous fun t : ℝ => x + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hopen := (isOpen_interior_set (P := P)).preimage hcont
    have h0 : (0 : ℝ) ∈ (fun t : ℝ => x + t • d) ⁻¹' {x | P.Interior x} := by
      simpa using h.1
    filter_upwards [hopen.mem_nhds h0] with t ht
    simpa using h.2 _ ht
  have := hmin.hasDerivAt_eq_zero hd
  rcases div_eq_zero_iff.1 this with h0 | h0
  · exact h0
  · exact absurd h0 hP.θmin_pos.ne'

/-- The dual of a central point satisfies `Gᵀ λ(μ) = c`. -/
lemma IsCentral.dualEq (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {x : X} (h : P.IsCentral μ x) :
    P.DualEq (P.centralDual μ x) := by
  intro d
  have h0 := h.gradPhi_eq_zero hP d
  unfold gradPhi at h0
  have e : ∑ k, inner ℝ (P.centralDual μ x k) (P.G k d) =
      -μ * ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [centralDual, real_inner_smul_left]
    ring
  rw [e]
  have hs : ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d) = -(P.c d / μ) := by
    linarith
  rw [hs]
  field_simp

end ConicProgram

end IPM
