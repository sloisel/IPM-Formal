module

public import Formal.Defs.Barriers

/-!
# Calculus for functions of class `C³` on an open set

For `F` three times continuously differentiable on an open set `U` of a real inner product space:
the smoothness of `gradient F` and `hessOp F`, the derivatives of `F`, `∇F` and `∇²F` along lines,
and the symmetries of `∇²F` and `∇³F`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology InnerProductSpace

namespace IPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The inverse of the Riesz map, as a real continuous linear map. -/
def dualSymm : StrongDual ℝ E →L[ℝ] E where
  toFun L := (InnerProductSpace.toDual ℝ E).symm L
  map_add' L M := map_add _ L M
  map_smul' c L := by simp
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

lemma gradient_eq_dualSymm (F : E → ℝ) : gradient F = fun y => dualSymm (fderiv ℝ F y) := rfl

lemma inner_dualSymm (L : StrongDual ℝ E) (w : E) : inner ℝ (dualSymm L) w = L w :=
  toDual_symm_apply

lemma hasDerivAt_line (y v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add y

section Smooth

variable {F : E → ℝ} {U : Set E}

lemma contDiffOn_fderiv_of_C3 (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) :
    ContDiffOn ℝ 2 (fderiv ℝ F) U :=
  hF.fderiv_of_isOpen hU (by norm_num)

lemma contDiffOn_gradient (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) :
    ContDiffOn ℝ 2 (gradient F) U := by
  rw [gradient_eq_dualSymm]
  exact dualSymm.contDiff.comp_contDiffOn (contDiffOn_fderiv_of_C3 hU hF)

lemma contDiffOn_hessOp (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) :
    ContDiffOn ℝ 1 (hessOp F) U :=
  (contDiffOn_gradient hU hF).fderiv_of_isOpen hU (by norm_num)

lemma differentiableAt_of_C3 (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) :
    DifferentiableAt ℝ F y :=
  (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)

lemma differentiableAt_fderiv_of_C3 (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E}
    (hy : y ∈ U) : DifferentiableAt ℝ (fderiv ℝ F) y :=
  ((contDiffOn_fderiv_of_C3 hU hF).differentiableOn (by norm_num)).differentiableAt
    (hU.mem_nhds hy)

lemma differentiableAt_gradient (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) :
    DifferentiableAt ℝ (gradient F) y :=
  ((contDiffOn_gradient hU hF).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)

lemma differentiableAt_hessOp (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) :
    DifferentiableAt ℝ (hessOp F) y :=
  ((contDiffOn_hessOp hU hF).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)

lemma continuousOn_of_C3 (hF : ContDiffOn ℝ 3 F U) : ContinuousOn F U := hF.continuousOn

lemma continuousOn_gradient (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) :
    ContinuousOn (gradient F) U :=
  (contDiffOn_gradient hU hF).continuousOn

lemma continuousOn_hessOp (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) :
    ContinuousOn (hessOp F) U :=
  (contDiffOn_hessOp hU hF).continuousOn

/-- `⟨∇F(y), v⟩ = DF(y) v`. -/
lemma inner_gradient (F : E → ℝ) (y v : E) : inner ℝ (gradient F y) v = fderiv ℝ F y v := by
  rw [gradient_eq_dualSymm, inner_dualSymm]

/-- `∇²F(y) = (∇ ∘ D²F(y))`: `⟨∇²F(y) v, w⟩ = D²F(y)[v, w]`. -/
lemma inner_hessOp (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) (v w : E) :
    inner ℝ (hessOp F y v) w = fderiv ℝ (fderiv ℝ F) y v w := by
  have hd := differentiableAt_fderiv_of_C3 hU hF hy
  have h : HasFDerivAt (gradient F) (dualSymm.comp (fderiv ℝ (fderiv ℝ F) y)) y := by
    rw [gradient_eq_dualSymm]
    exact dualSymm.hasFDerivAt.comp y hd.hasFDerivAt
  unfold hessOp
  rw [h.fderiv, ContinuousLinearMap.comp_apply, inner_dualSymm]

/-- The Hessian is symmetric. -/
lemma hessOp_symm (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) (v w : E) :
    inner ℝ (hessOp F y v) w = inner ℝ v (hessOp F y w) := by
  have hs : IsSymmSndFDerivAt ℝ F y :=
    (hF.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp; norm_num)
  rw [real_inner_comm (hessOp F y w) v, inner_hessOp hU hF hy, inner_hessOp hU hF hy, hs]

lemma hessOp_symm' (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) (v w : E) :
    inner ℝ (hessOp F y v) w = inner ℝ (hessOp F y w) v := by
  rw [hessOp_symm hU hF hy, real_inner_comm]

/-! ### Derivatives along lines -/

lemma hasDerivAt_line_F (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y v : E} {t : ℝ}
    (ht : y + t • v ∈ U) :
    HasDerivAt (fun s => F (y + s • v)) (inner ℝ (gradient F (y + t • v)) v) t := by
  have h := (differentiableAt_of_C3 hU hF ht).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line y v t)
  rw [inner_gradient]
  exact h

lemma hasDerivAt_line_grad (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y v : E} (w : E) {t : ℝ}
    (ht : y + t • v ∈ U) :
    HasDerivAt (fun s => inner ℝ (gradient F (y + s • v)) w)
      (inner ℝ (hessOp F (y + t • v) v) w) t := by
  have h1 := (differentiableAt_gradient hU hF ht).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_line y v t)
  have h2 := h1.inner ℝ (hasDerivAt_const t w)
  simpa [hessOp] using h2

lemma hasDerivAt_line_hess (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y v : E} (z w : E)
    {t : ℝ} (ht : y + t • v ∈ U) :
    HasDerivAt (fun s => inner ℝ (hessOp F (y + s • v) z) w)
      (inner ℝ (third F (y + t • v) v z) w) t := by
  have h1 := (differentiableAt_hessOp hU hF ht).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_line y v t)
  have h2 := h1.clm_apply (hasDerivAt_const t z)
  have h3 := h2.inner ℝ (hasDerivAt_const t w)
  simpa [third] using h3

/-! ### Symmetries of the third derivative -/

/-- `∇³F(y)[v, z] = ∇³F(y)[z, v]`. -/
lemma third_symm12 (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) (v z : E) :
    third F y v z = third F y z v := by
  have hs : IsSymmSndFDerivAt ℝ (gradient F) y :=
    ((contDiffOn_gradient hU hF).contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt
      (by simp)
  exact hs v z

/-- `⟨∇³F(y)[v, z], w⟩ = ⟨∇³F(y)[v, w], z⟩`. -/
lemma third_symm23 (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {y : E} (hy : y ∈ U) (v z w : E) :
    inner ℝ (third F y v z) w = inner ℝ (third F y v w) z := by
  have hy' : y + (0 : ℝ) • v ∈ U := by simpa using hy
  have h1 := hasDerivAt_line_hess hU hF (v := v) z w hy'
  have h2 := hasDerivAt_line_hess hU hF (v := v) w z hy'
  have heq : (fun s : ℝ => inner ℝ (hessOp F (y + s • v) z) w) =ᶠ[𝓝 0]
      fun s => inner ℝ (hessOp F (y + s • v) w) z := by
    have hcont : ContinuousAt (fun s : ℝ => y + s • v) 0 :=
      (hasDerivAt_line y v 0).continuousAt
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • v ∈ U :=
      hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hy)
    filter_upwards [hmem] with s hs
    exact hessOp_symm' hU hF hs z w
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa using this

end Smooth

end IPM
