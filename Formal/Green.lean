module

public import Formal.Reduction
public import Formal.Defs.Mesh

/-!
# Stability from the Green's function (Lemma `l:green`)

With the vertex rule, the normal equations of the gradient projection for the weights
`W_k = (ω_k/θ_k) D_τ` read `a_D(z, v) = ∑_k ω_k ⟨D_τ q_k, ∇v|_τ⟩`; testing with the discrete
Green's function `𝒢` of `(τ₀, η)` gives `η · ∇z|_{τ₀} = ∑_k ω_k ⟨D_τ q_k, ∇𝒢|_τ⟩`, bounded by
`‖∇𝒢‖_{L¹} max_k |D_τ q_k|`.  The Green's function exists by the representation of the functionals
dominated by the positive semidefinite form `a_D`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

section OpBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : E →L[ℝ] E}

/-- `|D x|² ≤ ‖D‖ ⟨D x, x⟩` for a positive definite `D`. -/
lemma norm_sq_le_opNorm_mul_inner (hD : IsPosDef D) (x : E) :
    ‖D x‖ ^ 2 ≤ ‖D‖ * inner ℝ (D x) x := by
  have hcs := abs_inner_le_wNorm hD x (D x)
  have h1 := wNorm_sq hD x
  have h2 := wNorm_sq hD (D x)
  have h3 : inner ℝ (D (D x)) (D x) ≤ ‖D‖ * ‖D x‖ ^ 2 := by
    calc inner ℝ (D (D x)) (D x) ≤ ‖D (D x)‖ * ‖D x‖ := real_inner_le_norm _ _
      _ ≤ ‖D‖ * ‖D x‖ * ‖D x‖ := mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)
      _ = ‖D‖ * ‖D x‖ ^ 2 := by ring
  have e : inner ℝ (D x) (D x) = ‖D x‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [e] at hcs
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, h1, h2] at h4
  -- `‖Dx‖⁴ ≤ ⟨Dx, x⟩ ‖D‖ ‖Dx‖²`
  have h5 : (‖D x‖ ^ 2) ^ 2 ≤ inner ℝ (D x) x * (‖D‖ * ‖D x‖ ^ 2) :=
    h4.trans (mul_le_mul_of_nonneg_left h3 (hD.nonneg x))
  rcases (sq_nonneg ‖D x‖).lt_or_eq with hpos | hzero
  · nlinarith [hD.nonneg x]
  · rw [← hzero]
    exact mul_nonneg (norm_nonneg _) (hD.nonneg x)

/-- `⟨D x, x⟩ ≤ ‖D‖ |x|²`. -/
lemma inner_le_opNorm_mul_sq (x : E) : inner ℝ (D x) x ≤ ‖D‖ * ‖x‖ ^ 2 :=
  (real_inner_le_norm _ _).trans (by
    calc ‖D x‖ * ‖x‖ ≤ ‖D‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)
      _ = ‖D‖ * ‖x‖ ^ 2 := by ring)

end OpBounds

namespace ElemDisc

variable {d : ℕ} (ED : ElemDisc d)

/-- `a_D` as a bilinear map. -/
def aLin (Dτ : Fin ED.nel → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin ED.m) →ₗ[ℝ] EuclideanSpace ℝ (Fin ED.m) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => ED.aForm Dτ v w)
    (fun v v' w => by simp only [aForm, map_add, inner_add_left, mul_add, Finset.sum_add_distrib])
    (fun c v w => by
      simp only [aForm, map_smul, real_inner_smul_left, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring)
    (fun v w w' => by simp only [aForm, map_add, inner_add_right, mul_add, Finset.sum_add_distrib])
    (fun c v w => by
      simp only [aForm, map_smul, real_inner_smul_right, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring)

variable {ED}

/-- **The discrete Green's function exists.** -/
lemma exists_green (hED : ED.IsVertexRule)
    {Dτ : Fin ED.nel → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hD : ∀ τ, IsPosDef (Dτ τ)) (τ₀ : Fin ED.nel) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ g, ED.IsGreen Dτ τ₀ η g := by
  have hvol : ∀ τ, 0 < ED.vol τ := hED.2.2.2.1
  have hsym : ∀ v w, ED.aLin Dτ v w = ED.aLin Dτ w v := fun v w => by
    simp only [aLin, LinearMap.mk₂_apply, aForm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    rw [real_inner_comm, (hD τ).1]
  have hpos : ∀ v, 0 ≤ ED.aLin Dτ v v := fun v => by
    simp only [aLin, LinearMap.mk₂_apply, aForm]
    refine Finset.sum_nonneg fun τ _ => mul_nonneg (hvol τ).le ?_
    rw [real_inner_comm]
    exact (hD τ).nonneg _
  -- `η = D_{τ₀} ζ`
  have hinj : Function.Injective
      (Dτ τ₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have := (hD τ₀).2 v hne
    have hv' : Dτ τ₀ v = 0 := hv
    rw [hv', inner_zero_left] at this
    exact lt_irrefl 0 this
  obtain ⟨ζ, hζ⟩ := (LinearMap.injective_iff_surjective.1 hinj) η
  have hζ' : Dτ τ₀ ζ = η := hζ
  let l : EuclideanSpace ℝ (Fin ED.m) →ₗ[ℝ] ℝ :=
    { toFun := fun v => inner ℝ η (ED.egrad τ₀ v)
      map_add' := fun v w => by rw [map_add, inner_add_right]
      map_smul' := fun c v => by rw [map_smul, real_inner_smul_right]; rfl }
  obtain ⟨g, hg, -⟩ := exists_rep_of_dominated (ED.aLin Dτ) hsym hpos l
    (β := inner ℝ (Dτ τ₀ ζ) ζ / ED.vol τ₀) (div_nonneg ((hD τ₀).nonneg ζ) (hvol τ₀).le)
    (fun v => by
      simp only [l, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hζ']
      have hcs := abs_inner_le_wNorm (hD τ₀) ζ (ED.egrad τ₀ v)
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow, wNorm_sq (hD τ₀), wNorm_sq (hD τ₀)] at h1
      have h2 : ED.vol τ₀ * inner ℝ (Dτ τ₀ (ED.egrad τ₀ v)) (ED.egrad τ₀ v) ≤ ED.aLin Dτ v v := by
        simp only [aLin, LinearMap.mk₂_apply, aForm]
        have := Finset.single_le_sum (f := fun τ => ED.vol τ *
          inner ℝ (ED.egrad τ v) (Dτ τ (ED.egrad τ v)))
          (fun τ _ => mul_nonneg (hvol τ).le (by rw [real_inner_comm]; exact (hD τ).nonneg _))
          (Finset.mem_univ τ₀)
        rw [real_inner_comm] at this
        exact this
      rw [div_mul_eq_mul_div, le_div_iff₀ (hvol τ₀)]
      calc inner ℝ (Dτ τ₀ ζ) (ED.egrad τ₀ v) ^ 2 * ED.vol τ₀
          ≤ inner ℝ (Dτ τ₀ ζ) ζ * inner ℝ (Dτ τ₀ (ED.egrad τ₀ v)) (ED.egrad τ₀ v) * ED.vol τ₀ :=
            mul_le_mul_of_nonneg_right h1 (hvol τ₀).le
        _ = inner ℝ (Dτ τ₀ ζ) ζ * (ED.vol τ₀ * inner ℝ (Dτ τ₀ (ED.egrad τ₀ v)) (ED.egrad τ₀ v)) := by
            ring
        _ ≤ inner ℝ (Dτ τ₀ ζ) ζ * ED.aLin Dτ v v :=
            mul_le_mul_of_nonneg_left h2 ((hD τ₀).nonneg ζ))
  refine ⟨g, fun v => ?_⟩
  have := hg v
  rw [hsym] at this
  exact this

/-- Sums over the nodes as sums over the elements, with the vertex rule. -/
lemma sum_nodes (hED : ED.IsVertexRule) (f : Fin ED.nel → ℝ) :
    ∑ k, ED.ω k * f (ED.elem k) = ∑ τ, ED.vol τ * f τ := by
  rw [← Finset.sum_fiberwise Finset.univ ED.elem]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have e : ∀ k ∈ Finset.univ.filter (fun k => ED.elem k = τ),
      ED.ω k * f (ED.elem k) = ED.vol τ / (d + 1) * f τ := fun k hk => by
    rw [hED.2.2.2.2 k, (Finset.mem_filter.1 hk).2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, hED.2.2.1 τ, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Lemma `l:green`: stability from the Green's function.** -/
theorem green_stability_main (hED : ED.IsVertexRule) (hθ : ∀ k, 0 < ED.θ k)
    (Dτ : Fin ED.nel → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hD : ∀ τ, IsPosDef (Dτ τ)) {Γ : ℝ}
    (hG : ∀ τ₀ η, ‖η‖ = 1 → ∀ g, ED.IsGreen Dτ τ₀ η g → ED.gradL1 g ≤ Γ) :
    ED.GradStabBound (fun k v => ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) v) v)
      (Real.sqrt ED.rθ * (⨆ τ, ‖Dτ τ‖) * Γ) := by
  intro q z hz
  have hvol : ∀ τ, 0 < ED.vol τ := hED.2.2.2.1
  have hω : ∀ k, 0 < ED.ω k := fun k => by
    rw [hED.2.2.2.2 k]; exact div_pos (hvol _) (by positivity)
  -- the weights as bilinear forms
  let S : Fin ED.n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := fun k =>
    LinearMap.mk₂ ℝ (fun v w => ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) v) w)
      (fun v v' w => by rw [map_add, inner_add_left]; ring)
      (fun c v w => by rw [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
      (fun v w w' => by rw [inner_add_right]; ring)
      (fun c v w => by rw [real_inner_smul_right, smul_eq_mul]; ring)
  have hSsym : ∀ k p q, S k p q = S k q p := fun k p q => by
    simp only [S, LinearMap.mk₂_apply]
    rw [(hD _).1, real_inner_comm]
  have hSpsd : ∀ k p, 0 ≤ S k p p := fun k p => by
    simp only [S, LinearMap.mk₂_apply]
    exact mul_nonneg (div_nonneg (hω k).le (hθ k).le) ((hD _).nonneg p)
  have hn := (Discretization.isGradProj_iff hθ S hSsym hSpsd q z).1 hz
  -- the constants
  set Ωm := ⨆ k, ED.ω k / ED.θ k with hΩm
  set ωθ := ED.ωθ with hωθ
  set Dm := ⨆ τ, ‖Dτ τ‖ with hDm
  set M := ⨆ k, Real.sqrt (ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) (q k)) (q k)) with hM
  have hDle : ∀ τ, ‖Dτ τ‖ ≤ Dm := fun τ =>
    le_ciSup (f := fun τ => ‖Dτ τ‖) (Set.finite_range _).bddAbove τ
  have hΩle : ∀ k, ED.ω k / ED.θ k ≤ Ωm := fun k =>
    le_ciSup (f := fun k => ED.ω k / ED.θ k) (Set.finite_range _).bddAbove k
  have hωθle : ∀ k, ωθ ≤ ED.ω k / ED.θ k := fun k =>
    ciInf_le (f := fun k => ED.ω k / ED.θ k) (Set.finite_range _).bddBelow k
  have hMle : ∀ k, Real.sqrt (ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) (q k)) (q k)) ≤ M :=
    fun k => le_ciSup (f := fun k => Real.sqrt (ED.ω k / ED.θ k *
      inner ℝ (Dτ (ED.elem k) (q k)) (q k))) (Set.finite_range _).bddAbove k
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun k => Real.sqrt_nonneg _
  have hDm0 : 0 ≤ Dm := Real.iSup_nonneg fun τ => norm_nonneg _
  -- the trivial cases
  rcases Nat.eq_zero_or_pos ED.n with hn0 | hn0
  · have : IsEmpty (Fin ED.n) := by rw [hn0]; infer_instance
    have e2 : M = 0 := by rw [hM]; exact Real.iSup_of_isEmpty _
    rw [e2, mul_zero]
    exact Real.iSup_le (fun k => (IsEmpty.false k).elim) le_rfl
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    have e1 : ∀ k, Real.sqrt (ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) (ED.grad k z))
        (ED.grad k z)) = 0 := fun k => by
      rw [Subsingleton.elim (ED.grad k z) 0]; simp
    have e2 : M = 0 := by
      refine le_antisymm ?_ hM0
      rw [hM]
      exact Real.iSup_le (fun k => by rw [Subsingleton.elim (q k) 0]; simp) le_rfl
    rw [e2, mul_zero]
    exact Real.iSup_le (fun k => (e1 k).le) le_rfl
  haveI : Nonempty (Fin ED.n) := ⟨⟨0, hn0⟩⟩
  have hωθpos : 0 < ωθ := by
    obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => ED.ω k / ED.θ k)
    rw [hωθ, Discretization.ωθ, ← hk]
    exact div_pos (hω k) (hθ k)
  -- `Γ ≥ 0`
  have hΓ0 : 0 ≤ Γ := by
    let η : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 1
    have hη : ‖η‖ = 1 := by simp [η]
    obtain ⟨g, hg⟩ := exists_green hED hD (ED.elem ⟨0, hn0⟩) η
    exact le_trans (Finset.sum_nonneg fun τ _ => mul_nonneg (hvol τ).le (norm_nonneg _))
      (hG _ η hη g hg)
  have hL0 : 0 ≤ Real.sqrt ED.rθ * Dm * Γ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hDm0) hΓ0
  refine Real.iSup_le (fun k₀ => ?_) (mul_nonneg hL0 hM0)
  set τ₀ := ED.elem k₀
  set a := ED.egrad τ₀ z with ha
  have hgrad : ∀ k, ED.grad k = ED.egrad (ED.elem k) := hED.1
  rw [hgrad k₀]
  change Real.sqrt (ED.ω k₀ / ED.θ k₀ * inner ℝ (Dτ τ₀ a) a) ≤ _
  -- `|D q_k| ≤ (D_m / ω_θ)^{1/2} M`
  have hDq : ∀ k, ‖Dτ (ED.elem k) (q k)‖ ≤ Real.sqrt (Dm / ωθ) * M := by
    intro k
    have h1 := norm_sq_le_opNorm_mul_inner (hD (ED.elem k)) (q k)
    have hW := hMle k
    have hwk := (hD (ED.elem k)).nonneg (q k)
    have h2 : inner ℝ (Dτ (ED.elem k) (q k)) (q k) ≤ M ^ 2 / ωθ := by
      have h3 : ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) (q k)) (q k) ≤ M ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hW 2
        rwa [Real.sq_sqrt (mul_nonneg (div_nonneg (hω k).le (hθ k).le) hwk)] at this
      rw [le_div_iff₀ hωθpos]
      calc inner ℝ (Dτ (ED.elem k) (q k)) (q k) * ωθ
          ≤ inner ℝ (Dτ (ED.elem k) (q k)) (q k) * (ED.ω k / ED.θ k) :=
            mul_le_mul_of_nonneg_left (hωθle k) hwk
        _ ≤ M ^ 2 := by linarith
    have h4 : ‖Dτ (ED.elem k) (q k)‖ ^ 2 ≤ (Real.sqrt (Dm / ωθ) * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hDm0 hωθpos.le)]
      calc ‖Dτ (ED.elem k) (q k)‖ ^ 2 ≤ ‖Dτ (ED.elem k)‖ * inner ℝ (Dτ (ED.elem k) (q k)) (q k) :=
            h1
        _ ≤ Dm * (M ^ 2 / ωθ) := mul_le_mul (hDle _) h2 hwk hDm0
        _ = Dm / ωθ * M ^ 2 := by ring
    exact abs_le_of_sq_le_sq' h4 (mul_nonneg (Real.sqrt_nonneg _) hM0) |>.2
  -- `|∇z|_{τ₀}| ≤ (D_m / ω_θ)^{1/2} M Γ`
  have ha_bound : ‖a‖ ≤ Real.sqrt (Dm / ωθ) * M * Γ := by
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM0) hΓ0
    have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    set η := ‖a‖⁻¹ • a with hη
    have hηn : ‖η‖ = 1 := by
      rw [hη, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hapos.ne']
    obtain ⟨g, hg⟩ := exists_green hED hD τ₀ η
    have hgΓ := hG τ₀ η hηn g hg
    -- `|a| = a_D(z, 𝒢)`
    have h1 : ED.aForm Dτ z g = ‖a‖ := by
      rw [hg z, hη, real_inner_smul_left, ← ha, real_inner_self_eq_norm_sq]
      field_simp
    -- the normal equations with `𝒢`
    have h2 := hn g
    have e1 : ∑ k, ED.θ k * S k (ED.grad k z - q k) (ED.grad k g) =
        ∑ k, ED.ω k * inner ℝ (Dτ (ED.elem k) (ED.egrad (ED.elem k) z)) (ED.egrad (ED.elem k) g) -
          ∑ k, ED.ω k * inner ℝ (Dτ (ED.elem k) (q k)) (ED.egrad (ED.elem k) g) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [S, hgrad k, map_sub, LinearMap.sub_apply, LinearMap.mk₂_apply, inner_sub_left]
      have := hθ k
      field_simp
    rw [e1, sub_eq_zero] at h2
    have e2 : ∑ k, ED.ω k * inner ℝ (Dτ (ED.elem k) (ED.egrad (ED.elem k) z))
        (ED.egrad (ED.elem k) g) = ED.aForm Dτ z g := by
      rw [sum_nodes hED (fun τ => inner ℝ (Dτ τ (ED.egrad τ z)) (ED.egrad τ g)), aForm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [(hD τ).1]
    rw [e2, h1] at h2
    -- bound the right side
    calc ‖a‖ = ∑ k, ED.ω k * inner ℝ (Dτ (ED.elem k) (q k)) (ED.egrad (ED.elem k) g) := h2
      _ ≤ ∑ k, ED.ω k * (Real.sqrt (Dm / ωθ) * M * ‖ED.egrad (ED.elem k) g‖) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hω k).le
          calc inner ℝ (Dτ (ED.elem k) (q k)) (ED.egrad (ED.elem k) g)
              ≤ ‖Dτ (ED.elem k) (q k)‖ * ‖ED.egrad (ED.elem k) g‖ := real_inner_le_norm _ _
            _ ≤ Real.sqrt (Dm / ωθ) * M * ‖ED.egrad (ED.elem k) g‖ :=
                mul_le_mul_of_nonneg_right (hDq k) (norm_nonneg _)
      _ = Real.sqrt (Dm / ωθ) * M * ED.gradL1 g := by
          rw [show (∑ k, ED.ω k * (Real.sqrt (Dm / ωθ) * M * ‖ED.egrad (ED.elem k) g‖)) =
            Real.sqrt (Dm / ωθ) * M * ∑ k, ED.ω k * ‖ED.egrad (ED.elem k) g‖ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
            sum_nodes hED (fun τ => ‖ED.egrad τ g‖)]
          rfl
      _ ≤ Real.sqrt (Dm / ωθ) * M * Γ :=
          mul_le_mul_of_nonneg_left hgΓ (mul_nonneg (Real.sqrt_nonneg _) hM0)
  -- the value at the node
  have hwa := inner_le_opNorm_mul_sq (D := Dτ τ₀) a
  have hrθ : ED.rθ = Ωm / ωθ := rfl
  have hval : ED.ω k₀ / ED.θ k₀ * inner ℝ (Dτ τ₀ a) a ≤
      (Real.sqrt ED.rθ * Dm * Γ * M) ^ 2 := by
    have hΩ := hΩle k₀
    have h0 : 0 ≤ ED.ω k₀ / ED.θ k₀ := div_nonneg (hω k₀).le (hθ k₀).le
    have h1 : inner ℝ (Dτ τ₀ a) a ≤ Dm * ‖a‖ ^ 2 :=
      hwa.trans (mul_le_mul_of_nonneg_right (hDle τ₀) (sq_nonneg _))
    have h2 : ‖a‖ ^ 2 ≤ Dm / ωθ * M ^ 2 * Γ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ha_bound 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hDm0 hωθpos.le)] at this
      exact this
    have hrθ0 : 0 ≤ ED.rθ := by
      rw [hrθ]
      exact div_nonneg (Real.iSup_nonneg fun k => div_nonneg (hω k).le (hθ k).le) hωθpos.le
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrθ0, hrθ]
    calc ED.ω k₀ / ED.θ k₀ * inner ℝ (Dτ τ₀ a) a ≤ Ωm * (Dm * (Dm / ωθ * M ^ 2 * Γ ^ 2)) :=
          mul_le_mul hΩ (h1.trans (mul_le_mul_of_nonneg_left h2 hDm0))
            ((hD τ₀).nonneg a) (le_trans h0 hΩ)
      _ = Ωm / ωθ * Dm ^ 2 * Γ ^ 2 * M ^ 2 := by ring
  calc Real.sqrt (ED.ω k₀ / ED.θ k₀ * inner ℝ (Dτ τ₀ a) a)
      ≤ Real.sqrt ((Real.sqrt ED.rθ * Dm * Γ * M) ^ 2) := Real.sqrt_le_sqrt hval
    _ = Real.sqrt ED.rθ * Dm * Γ * M := Real.sqrt_sq (mul_nonneg hL0 hM0)

end ElemDisc

end IPM
