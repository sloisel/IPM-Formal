module

public import Formal.Defs.Algorithms
public import Formal.Barriers
public import Formal.Lib.Riesz

/-!
# Basic facts on the conic program

Consequences of the standing hypotheses, the bilinear forms `zᵀ Gᵀ Θ W G x`, and the existence,
uniqueness and normal equations of Newton steps and weighted projections.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : ConicProgram X)

/-! ### Consequences of the standing hypotheses -/

section Standing

variable {P}

lemma Standing.nonempty (hP : P.Standing) : Nonempty (Fin P.n) := ⟨⟨0, hP.pos⟩⟩

lemma Standing.θmin_le (hP : P.Standing) (k : Fin P.n) : P.θmin ≤ P.θ k :=
  ciInf_le (Set.finite_range _).bddBelow k

lemma Standing.θmin_pos (hP : P.Standing) : 0 < P.θmin := by
  have := hP.nonempty
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := P.θ)
  unfold θmin; rw [← hk]; exact hP.θ_pos k

lemma Standing.θ_le_one (hP : P.Standing) (k : Fin P.n) : P.θ k ≤ 1 := by
  rw [← hP.θ_sum]
  exact Finset.single_le_sum (fun j _ => (hP.θ_pos j).le) (Finset.mem_univ k)

lemma Standing.θmin_le_one (hP : P.Standing) : P.θmin ≤ 1 :=
  (hP.θmin_le ⟨0, hP.pos⟩).trans (hP.θ_le_one _)

lemma Standing.ϑ_le_ϑmax (hP : P.Standing) (k : Fin P.n) : P.ϑ k ≤ P.ϑmax :=
  le_ciSup (Set.finite_range _).bddAbove k

lemma Standing.ϑmax_ge_one (hP : P.Standing) : 1 ≤ P.ϑmax :=
  (hP.ϑ_ge_one ⟨0, hP.pos⟩).trans (hP.ϑ_le_ϑmax _)

lemma Standing.ϑmax_pos (hP : P.Standing) : 0 < P.ϑmax := lt_of_lt_of_le one_pos hP.ϑmax_ge_one

lemma Standing.ϑbar_ge_one (hP : P.Standing) : 1 ≤ P.ϑbar := by
  unfold ϑbar
  calc (1 : ℝ) = ∑ k, P.θ k * 1 := by simp [hP.θ_sum]
    _ ≤ ∑ k, P.θ k * P.ϑ k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hP.ϑ_ge_one k) (hP.θ_pos k).le

lemma Standing.ϑbar_pos (hP : P.Standing) : 0 < P.ϑbar := lt_of_lt_of_le one_pos hP.ϑbar_ge_one

lemma Standing.ϑbar_le_ϑmax (hP : P.Standing) : P.ϑbar ≤ P.ϑmax := by
  unfold ϑbar
  calc ∑ k, P.θ k * P.ϑ k ≤ ∑ k, P.θ k * P.ϑmax :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hP.ϑ_le_ϑmax k) (hP.θ_pos k).le
    _ = P.ϑmax := by rw [← Finset.sum_mul, hP.θ_sum, one_mul]

lemma Standing.ϑ_pos (hP : P.Standing) (k : Fin P.n) : 0 < P.ϑ k :=
  lt_of_lt_of_le one_pos (hP.ϑ_ge_one k)

/-- The Hessian of a nodal barrier at an interior point is positive definite. -/
lemma Standing.posDef (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k)) (k : Fin P.n) :
    IsPosDef (P.H y k) :=
  barrier_hessOp_posDef (hP.barrier k) (hy k)

lemma Standing.posDef_u (hP : P.Standing) {x : X} (hx : P.Interior x) (k : Fin P.n) :
    IsPosDef (P.H (P.u x) k) :=
  hP.posDef hx k

lemma Gv_injective_of (hinj : ∀ x, P.Gv x = 0 → x = 0) {x : X} (hx : x ≠ 0) :
    ∃ k, P.G k x ≠ 0 := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  exact hx (hinj x (funext h))

lemma Standing.Gv_injective (hP : P.Standing) {x : X} (hx : x ≠ 0) : ∃ k, P.G k x ≠ 0 :=
  Gv_injective_of hP.injective hx

end Standing

/-! ### The bilinear forms `zᵀ Gᵀ Θ W G x` -/

/-- The bilinear form `(z, x) ↦ ∑_k θ_k ⟨W_k G_k z, G_k x⟩`. -/
def wBilin (W : P.Weight) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z x => ∑ k, P.θ k * inner ℝ (W k (P.G k z)) (P.G k x))
    (fun z₁ z₂ x => by
      simp only [map_add, inner_add_left, mul_add, Finset.sum_add_distrib])
    (fun c z x => by
      simp only [map_smul, real_inner_smul_left, Finset.mul_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => by ring)
    (fun z x₁ x₂ => by
      simp only [map_add, inner_add_right, mul_add, Finset.sum_add_distrib])
    (fun c z x => by
      simp only [map_smul, real_inner_smul_right, Finset.mul_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => by ring)

lemma wBilin_apply (W : P.Weight) (z x : X) :
    P.wBilin W z x = ∑ k, P.θ k * inner ℝ (W k (P.G k z)) (P.G k x) := rfl

lemma mForm_eq_wBilin (y : P.Y) (z x : X) : P.mForm y z x = P.wBilin (P.H y) z x := rfl

variable {P}

lemma wBilin_symm {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (z x : X) :
    P.wBilin W z x = P.wBilin W x z := by
  simp only [wBilin_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [(hW k).symm]

lemma wBilin_nonneg (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (x : X) :
    0 ≤ P.wBilin W x x := by
  rw [wBilin_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hθ k).le ((hW k).nonneg _)

lemma wBilin_pos (hθ : ∀ k, 0 < P.θ k) (hinj : ∀ x, P.Gv x = 0 → x = 0) {W : P.Weight}
    (hW : ∀ k, IsPosDef (W k)) {x : X} (hx : x ≠ 0) : 0 < P.wBilin W x x := by
  rw [wBilin_apply]
  obtain ⟨k, hk⟩ := Gv_injective_of hinj hx
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hθ j).le ((hW j).nonneg _))
    ⟨k, Finset.mem_univ k, mul_pos (hθ k) ((hW k).2 _ hk)⟩

/-! ### Newton steps -/

variable (P)

/-- The linear functional `d ↦ -θ_min ∇φ(x; μ)ᵀ d`. -/
def negGradPhi (μ : ℝ) (x : X) : X →ₗ[ℝ] ℝ :=
  -(((μ⁻¹ • P.c + ∑ k, P.θ k • (innerSL ℝ (gradient (P.F k) (P.u x k))).comp (P.G k) :
    X →L[ℝ] ℝ)) : X →ₗ[ℝ] ℝ)

lemma negGradPhi_apply (μ : ℝ) (x d : X) : P.negGradPhi μ x d = -P.gradPhi μ x d := by
  simp only [negGradPhi, gradPhi, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
    add_apply, FunLike.coe_smul, FunLike.coe_sum,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]

lemma newtonModel_eq (μ : ℝ) (x d : X) :
    P.newtonModel μ x d = P.wBilin (P.H (P.u x)) d d / 2 - P.negGradPhi μ x d := by
  rw [negGradPhi_apply, newtonModel, mForm_eq_wBilin]
  ring

variable {P}

/-- The normal equations of the Newton step. -/
lemma isNewtonStep_iff (hP : P.Standing) {μ : ℝ} {x d : X} (hx : P.Interior x) :
    P.IsNewtonStep μ x d ↔ ∀ d', P.mForm (P.u x) d d' = -P.gradPhi μ x d' := by
  have hW := hP.posDef_u hx
  constructor
  · intro h d'
    have := rep_of_minimizes (P.wBilin (P.H (P.u x))) (wBilin_symm hW)
      (wBilin_nonneg hP.θ_pos hW) (P.negGradPhi μ x)
      (fun d'' => by rw [← newtonModel_eq, ← newtonModel_eq]; exact h d'') d'
    rw [negGradPhi_apply] at this
    exact this
  · intro h d'
    rw [newtonModel_eq, newtonModel_eq]
    exact rep_minimizes _ (wBilin_symm hW) (wBilin_nonneg hP.θ_pos hW) _
      (fun d'' => by rw [negGradPhi_apply]; exact h d'') d'

/-- The Newton step exists. -/
lemma exists_newtonStep [FiniteDimensional ℝ X] (hP : P.Standing) (μ : ℝ) {x : X}
    (hx : P.Interior x) : ∃ d, P.IsNewtonStep μ x d := by
  obtain ⟨d, hd, -⟩ := exists_unique_rep (P.wBilin (P.H (P.u x)))
    (fun _ hz => wBilin_pos hP.θ_pos hP.injective (hP.posDef_u hx) hz) (P.negGradPhi μ x)
  exact ⟨d, (isNewtonStep_iff hP hx).2 fun d' => by rw [← negGradPhi_apply]; exact hd d'⟩

/-- The Newton step is unique. -/
lemma newtonStep_unique (hP : P.Standing) {μ : ℝ} {x d₁ d₂ : X} (hx : P.Interior x)
    (h₁ : P.IsNewtonStep μ x d₁) (h₂ : P.IsNewtonStep μ x d₂) : d₁ = d₂ := by
  have e₁ := (isNewtonStep_iff hP hx).1 h₁
  have e₂ := (isNewtonStep_iff hP hx).1 h₂
  by_contra hne
  have hpos := wBilin_pos hP.θ_pos hP.injective (hP.posDef_u hx) (sub_ne_zero.2 hne)
  have : P.wBilin (P.H (P.u x)) (d₁ - d₂) (d₁ - d₂) = 0 := by
    rw [LinearMap.map_sub₂]
    have a := e₁ (d₁ - d₂)
    have b := e₂ (d₁ - d₂)
    rw [mForm_eq_wBilin] at a b
    rw [a, b, sub_self]
  linarith

/-! ### Weighted projections -/

variable (P)

/-- The linear functional `x ↦ ∑_k θ_k ⟨W_k v_k, G_k x⟩`. -/
def projRhs (W : P.Weight) (v : P.Y) : X →ₗ[ℝ] ℝ where
  toFun x := ∑ k, P.θ k * inner ℝ (W k (v k)) (P.G k x)
  map_add' x₁ x₂ := by
    simp only [map_add, inner_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, real_inner_smul_right, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

variable {P}

lemma wForm_sub_eq {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v : P.Y) (z : X) :
    P.wForm W (P.Gv z - v) = P.wBilin W z z - 2 * P.projRhs W v z + P.wForm W v := by
  simp only [wForm, wBilin_apply, projRhs, LinearMap.coe_mk, AddHom.coe_mk, Gv, Pi.sub_apply,
    map_sub, inner_sub_left, inner_sub_right]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hW k).symm (P.G k z) (v k)]
  ring

/-- The normal equations of a weighted projection. -/
lemma isProjW_iff (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v : P.Y)
    (z : X) : P.IsProjW W v z ↔ ∀ x, P.wBilin W z x = P.projRhs W v x := by
  constructor
  · intro h x
    refine rep_of_minimizes _ (wBilin_symm hW) (wBilin_nonneg hθ hW) _ (fun x' => ?_) x
    have := h x'
    rw [wForm_sub_eq hW, wForm_sub_eq hW] at this
    linarith
  · intro h x
    rw [wForm_sub_eq hW, wForm_sub_eq hW]
    have := rep_minimizes _ (wBilin_symm hW) (wBilin_nonneg hθ hW) _ h x
    linarith

/-- The weighted projection exists. -/
lemma exists_isProjW [FiniteDimensional ℝ X] (hθ : ∀ k, 0 < P.θ k)
    (hinj : ∀ x, P.Gv x = 0 → x = 0) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v : P.Y) :
    ∃ z, P.IsProjW W v z := by
  obtain ⟨z, hz, -⟩ := exists_unique_rep (P.wBilin W) (fun _ hx => wBilin_pos hθ hinj hW hx)
    (P.projRhs W v)
  exact ⟨z, (isProjW_iff hθ hW v z).2 hz⟩

/-- The weighted projection is unique. -/
lemma isProjW_unique (hθ : ∀ k, 0 < P.θ k) (hinj : ∀ x, P.Gv x = 0 → x = 0) {W : P.Weight}
    (hW : ∀ k, IsPosDef (W k)) {v : P.Y} {z₁ z₂ : X} (h₁ : P.IsProjW W v z₁)
    (h₂ : P.IsProjW W v z₂) : z₁ = z₂ := by
  have e₁ := (isProjW_iff hθ hW v z₁).1 h₁
  have e₂ := (isProjW_iff hθ hW v z₂).1 h₂
  by_contra hne
  have hpos := wBilin_pos hθ hinj hW (sub_ne_zero.2 hne)
  have : P.wBilin W (z₁ - z₂) (z₁ - z₂) = 0 := by
    rw [LinearMap.map_sub₂, e₁, e₂, sub_self]
  linarith

/-! ### Dual cones, the Newton dual -/

section NewtonDual

lemma smul_mem_interior_dualCone {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ interior (dualCone K)) {c : ℝ} (hc : 0 < c) :
    c • w ∈ interior (dualCone K) := by
  have hopen : IsOpen ((fun z => c • z) '' interior (dualCone K)) :=
    (Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior
  have hsub : (fun z => c • z) '' interior (dualCone K) ⊆ dualCone K := by
    rintro _ ⟨z, hz, rfl⟩ v hv
    rw [real_inner_smul_left]
    exact mul_nonneg hc.le (interior_subset hz v hv)
  exact interior_maximal hsub hopen ⟨w, hw, rfl⟩

/-- The dual of a Newton step satisfies `Gᵀλ = c`. -/
lemma newtonDual_dualEq (hP : P.Standing) {μ : ℝ} (hμ : μ ≠ 0) {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStep μ x d) : P.DualEq (P.newtonDual μ x d) := by
  intro x'
  have h := (isNewtonStep_iff hP hx).1 hd x'
  simp only [mForm, gradPhi] at h
  simp only [newtonDual, real_inner_smul_left, inner_add_left]
  have e : ∑ k, -(μ * P.θ k) * (inner ℝ (gradient (P.F k) (P.u x k)) (P.G k x')
      + inner ℝ (hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k x')) =
      -μ * (∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k x')
        + ∑ k, P.θ k * inner ℝ (hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k x')) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, h]
  field_simp
  ring

/-- `θ_min ∇φ(x; μ)ᵀ d = ∑_k θ_k ⟨ψ_k, G_k d⟩` when `Gᵀλ = c`. -/
lemma gradPhi_eq_resid (hP : P.Standing) {l : P.Y} (hl : P.DualEq l) {μ : ℝ} (hμ : μ ≠ 0)
    (x d : X) : P.gradPhi μ x d = ∑ k, P.θ k * inner ℝ (P.resid x l μ k) (P.G k d) := by
  simp only [gradPhi, resid, inner_add_left, real_inner_smul_left]
  rw [← hl d, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hθ : P.θ k ≠ 0 := (hP.θ_pos k).ne'
  field_simp

end NewtonDual

end ConicProgram

end IPM
