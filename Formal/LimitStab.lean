module

public import Formal.LimitBounds
public import Formal.Lib.Limits

/-!
# The limit of the stability constant (Theorem `t:layered`): the asymptotics of the weights

The Hessian of the barrier in a regular-boundary chart, `∇²F = (ν/ρ²) ∇ρ ∇ρᵀ - (ν/ρ) ∇²ρ + ∇²F̃`,
and the rescaled per-node Gram forms on `X` together with their limits.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set

namespace IPM

section ChartHess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {F : E → ℝ} {u₀ : E} {U : Set E} {ν : ℝ} {ρ Ft : E → ℝ}

/-- The Hessian of the barrier in the chart:
`∇²F(y) v = (ν/ρ²) ⟨∇ρ, v⟩ ∇ρ - (ν/ρ) ∇²ρ v + ∇²F̃ v`. -/
lemma IsRegularChart.hessOp_eq (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E}
    (hyU : y ∈ interior U) (hyK : y ∈ interior K) (v : E) :
    hessOp F y v = (ν / ρ y ^ 2 * inner ℝ (gradient ρ y) v) • gradient ρ y -
      (ν / ρ y) • hessOp ρ y v + hessOp Ft y v := by
  have hρ := h.pos hyU hyK
  have hopen : IsOpen (interior U ∩ interior K) := isOpen_interior.inter isOpen_interior
  have heq : gradient F =ᶠ[𝓝 y] fun z => (-ν * (ρ z)⁻¹) • gradient ρ z + gradient Ft z := by
    filter_upwards [hopen.mem_nhds ⟨hyU, hyK⟩] with z hz
    rw [h.gradient_eq hz.1 hz.2, div_eq_mul_inv, neg_mul]
  have hdρ : HasFDerivAt ρ (fderiv ℝ ρ y) y :=
    (differentiableAt₂ isOpen_interior h.contDiffOn hyU).hasFDerivAt
  have hinv : HasFDerivAt (fun z => (ρ z)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(ρ y ^ 2)⁻¹)).comp (fderiv ℝ ρ y)) y :=
    (hasFDerivAt_inv hρ.ne').comp y hdρ
  have hc := hinv.const_mul (-ν)
  have hg : HasFDerivAt (gradient ρ) (hessOp ρ y) y :=
    (differentiableAt_gradient₂ isOpen_interior h.contDiffOn hyU).hasFDerivAt
  have hgt : HasFDerivAt (gradient Ft) (hessOp Ft y) y :=
    (differentiableAt_gradient₂ isOpen_interior h.contDiffOn_Ft hyU).hasFDerivAt
  have hF := ((hc.smul hg).add hgt).congr_of_eventuallyEq heq
  show fderiv ℝ (gradient F) y v = _
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [← inner_gradient]
  module

end ChartHess

lemma tendsto_clm_apply {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {f : α → E →L[ℝ] F} {g : α → E}
    {f₀ : E →L[ℝ] F} {g₀ : E} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun a => f a (g a)) l (𝓝 (f₀ g₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

/-! ### The objects of the rescaling -/

/-- `φ_k(μ) = ∇ρ_k(u_k(μ))ᵀ G_k`. -/
def Nondeg.phi (D : P.Nondeg) (xc : ℝ → X) (μ : ℝ) (k : Fin P.n) : X →L[ℝ] ℝ :=
  (fderiv ℝ (D.ρ k) (P.u (xc μ) k)).comp (P.G k)

/-- `φ*_k = ∇ρ_k(u*_k)ᵀ G_k`. -/
def Nondeg.phiStar (D : P.Nondeg) (k : Fin P.n) : X →L[ℝ] ℝ :=
  (fderiv ℝ (D.ρ k) (P.u D.xs k)).comp (P.G k)

/-- `τ_k(μ) = μ θ_k ν_k / ρ_k(u_k(μ))`. -/
def Nondeg.tauMu (D : P.Nondeg) (xc : ℝ → X) (μ : ℝ) (k : Fin P.n) : ℝ :=
  μ * P.θ k * D.ν k / D.ρ k (P.u (xc μ) k)

/-- `s_k(μ) = μ θ_k ν_k / ρ_k(u_k(μ))²`, the weight of the normal direction. -/
def Nondeg.sMu (D : P.Nondeg) (xc : ℝ → X) (μ : ℝ) (k : Fin P.n) : ℝ :=
  μ * P.θ k * D.ν k / D.ρ k (P.u (xc μ) k) ^ 2

/-- `r_k(μ) = s_k(μ)^{-1/2} = (μ θ_k ν_k)^{1/2} / τ_k(μ)`. -/
def Nondeg.rMu (D : P.Nondeg) (xc : ℝ → X) (μ : ℝ) (k : Fin P.n) : ℝ :=
  Real.sqrt (μ * P.θ k * D.ν k) / D.tauMu xc μ k

/-- The matrix `Φ(μ)_{ij} = φ_i(μ)(x*_j)`. -/
def Nondeg.Phi (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) :
    Matrix D.act D.act ℝ :=
  fun i j => D.phi xc μ i (xst j)

/-- The dual family `x_j(μ) = ∑_i (Φ(μ)⁻¹)_{ij} x*_i`. -/
def Nondeg.xMu (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (j : D.act) : X :=
  ∑ i, (D.Phi xc xst μ)⁻¹ i j • xst i

/-- The rescaling `S(μ) x = ∑_j r_j(μ) φ*_j(x) x_j(μ) + x - ∑_j φ_j(μ)(x) x_j(μ)`. -/
def Nondeg.Smu (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (x : X) : X :=
  ∑ j : D.act, (D.rMu xc μ j * D.phiStar j x) • D.xMu xc xst μ j +
    (x - ∑ j : D.act, D.phi xc μ j x • D.xMu xc xst μ j)

/-- `π₀ x = x - ∑_j φ*_j(x) x*_j`, the component in `X₀`. -/
def Nondeg.pi0 (D : P.Nondeg) (xst : D.act → X) (x : X) : X :=
  x - ∑ j : D.act, D.phiStar j x • xst j

/-- The weight `C_k(μ) = -τ_k(μ) ∇²ρ_k(u_k(μ)) + μ θ_k ∇²F̃_k(u_k(μ))`. -/
def Nondeg.Cmu (D : P.Nondeg) (xc : ℝ → X) (μ : ℝ) (k : Fin P.n) :
    EuclideanSpace ℝ (Fin (P.N k)) →L[ℝ] EuclideanSpace ℝ (Fin (P.N k)) :=
  -(D.tauMu xc μ k) • hessOp (D.ρ k) (P.u (xc μ) k) + (μ * P.θ k) • hessOp (D.Ft k) (P.u (xc μ) k)

/-- The rescaled Gram forms `M̃_k(μ)(x, y) = μ θ_k ⟨∇²F_k(u_k(μ)) G_k S(μ) x, G_k S(μ) y⟩`. -/
def Nondeg.Mt (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (k : Fin P.n) (x y : X) :
    ℝ :=
  μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (D.Smu xc xst μ x)))
    (P.G k (D.Smu xc xst μ y))

/-- Their limits: `φ*_k(x) φ*_k(y) + B_k(G_k π₀ x, G_k π₀ y)` at the active nodes, `0` elsewhere. -/
def Nondeg.Mstar (D : P.Nondeg) (xst : D.act → X) (k : Fin P.n) (x y : X) : ℝ :=
  if k ∈ D.act then
    D.phiStar k x * D.phiStar k y + D.Bb k (P.G k (D.pi0 xst x)) (P.G k (D.pi0 xst y))
  else 0

variable [FiniteDimensional ℝ X]

/-! ### Limits -/

lemma IsNondeg.phi_tendsto {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {k : Fin P.n} (hk : k ∈ D.act) :
    Tendsto (fun μ => D.phi xc μ k) (𝓝[>] 0) (𝓝 (D.phiStar k)) := by
  have hch := hD.2.2.2.1 k hk
  have hu : Tendsto (fun μ => P.u (xc μ) k) (𝓝[>] 0) (𝓝 (P.u D.xs k)) :=
    ((continuous_u k).tendsto _).comp hx
  have hcont : ContinuousAt (fderiv ℝ (D.ρ k)) (P.u D.xs k) :=
    (hch.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_interior (by norm_num)).continuousAt
      (isOpen_interior.mem_nhds hch.mem_interior)
  have hcomp : Continuous fun L : EuclideanSpace ℝ (Fin (P.N k)) →L[ℝ] ℝ => L.comp (P.G k) :=
    ((ContinuousLinearMap.compL ℝ X (EuclideanSpace ℝ (Fin (P.N k))) ℝ).flip (P.G k)).continuous
  exact (hcomp.tendsto _).comp (hcont.tendsto.comp hu)

lemma IsNondeg.Phi_tendsto {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    Tendsto (D.Phi xc xst) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have := tendsto_clm_apply (hD.phi_tendsto hx i.2) (tendsto_const_nhds (x := xst j))
  rw [hxst] at this
  rw [Matrix.one_apply]
  exact this

lemma IsNondeg.Phi_inv_tendsto {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    Tendsto (fun μ => (D.Phi xc xst μ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hinv : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : Matrix D.act D.act ℝ).det := by
    rw [Matrix.det_one]
    simpa using NormedRing.inverse_continuousAt (1 : ℝˣ)
  have h := continuousAt_matrix_inv (1 : Matrix D.act D.act ℝ) hinv
  have h2 := h.tendsto.comp (hD.Phi_tendsto hx hxst)
  rw [inv_one] at h2
  exact h2

lemma IsNondeg.eventually_isUnit_det {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    ∀ᶠ μ in 𝓝[>] 0, IsUnit (D.Phi xc xst μ).det := by
  have h : Tendsto (fun μ => (D.Phi xc xst μ).det) (𝓝[>] 0) (𝓝 1) := by
    have := (continuous_id.matrix_det.tendsto (1 : Matrix D.act D.act ℝ)).comp
      (hD.Phi_tendsto hx hxst)
    simpa only [Function.comp_def, id, Matrix.det_one] using this
  filter_upwards [h.eventually (isOpen_ne.mem_nhds one_ne_zero)] with μ hμ
  exact isUnit_iff_ne_zero.2 hμ

lemma IsNondeg.xMu_tendsto {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (j : D.act) :
    Tendsto (fun μ => D.xMu xc xst μ j) (𝓝[>] 0) (𝓝 (xst j)) := by
  unfold Nondeg.xMu
  have e : xst j = ∑ i, (1 : Matrix D.act D.act ℝ) i j • xst i := by
    simp [Matrix.one_apply]
  rw [e]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hD.Phi_inv_tendsto hx hxst) i) j).smul_const _

lemma IsNondeg.phi_xMu {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ k j : D.act,
      D.phi xc μ k (D.xMu xc xst μ j) = if k = j then 1 else 0 := by
  filter_upwards [hD.eventually_isUnit_det hx hxst] with μ hμ
  intro k j
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hμ) k) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  simp only [Nondeg.xMu, map_sum, map_smul, smul_eq_mul, Nondeg.Phi]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma IsNondeg.rMu_tendsto {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X} {k : Fin P.n}
    (hk : k ∈ D.act) (hτ : Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) :
    Tendsto (fun μ => D.rMu xc μ k) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun μ : ℝ => Real.sqrt (μ * P.θ k * D.ν k)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun μ : ℝ => Real.sqrt (μ * P.θ k * D.ν k) :=
      Real.continuous_sqrt.comp ((continuous_id.mul continuous_const).mul continuous_const)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have := h1.div hτ (hD.2.2.2.2.1 k hk).2.ne'
  rw [zero_div] at this
  exact this

lemma Nondeg.sMu_mul_rMu_sq (D : P.Nondeg) {xc : ℝ → X} {μ : ℝ} {k : Fin P.n} (hμ : 0 < μ)
    (hθ : 0 < P.θ k) (hν : 0 < D.ν k) (hτ : 0 < D.tauMu xc μ k) :
    D.sMu xc μ k * D.rMu xc μ k ^ 2 = 1 := by
  have hρ : D.ρ k (P.u (xc μ) k) ≠ 0 := by
    intro h0
    unfold Nondeg.tauMu at hτ
    rw [h0, div_zero] at hτ
    exact lt_irrefl 0 hτ
  have hm : 0 < μ * P.θ k * D.ν k := by positivity
  unfold Nondeg.sMu Nondeg.rMu Nondeg.tauMu
  rw [div_pow, Real.sq_sqrt hm.le]
  field_simp

lemma IsNondeg.phi_Smu {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ (k : D.act) (x : X),
      D.phi xc μ k (D.Smu xc xst μ x) = D.rMu xc μ k * D.phiStar k x := by
  filter_upwards [hD.phi_xMu hx hxst] with μ hμ
  intro k x
  simp only [Nondeg.Smu, map_add, map_sub, map_sum, map_smul, smul_eq_mul, hμ, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma IsNondeg.Smu_tendsto {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (xb : X) :
    Tendsto (fun p : ℝ × X => D.Smu xc xst p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 xb) (𝓝 (D.pi0 xst xb)) := by
  have hfst : Tendsto (fun p : ℝ × X => p.1) (𝓝[>] 0 ×ˢ 𝓝 xb) (𝓝[>] 0) := tendsto_fst
  have hsnd : Tendsto (fun p : ℝ × X => p.2) (𝓝[>] 0 ×ˢ 𝓝 xb) (𝓝 xb) := tendsto_snd
  have hxj : ∀ j : D.act, Tendsto (fun p : ℝ × X => D.xMu xc xst p.1 j) (𝓝[>] 0 ×ˢ 𝓝 xb)
      (𝓝 (xst j)) := fun j => (hD.xMu_tendsto hx hxst j).comp hfst
  have h1 : Tendsto (fun p : ℝ × X => ∑ j : D.act, (D.rMu xc p.1 j * D.phiStar j p.2) •
      D.xMu xc xst p.1 j) (𝓝[>] 0 ×ˢ 𝓝 xb) (𝓝 0) := by
    have e : (0 : X) = ∑ j : D.act, ((0 : ℝ) * D.phiStar j xb) • xst j := by simp
    rw [e]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (((hD.rMu_tendsto j.2 (hτ j j.2)).comp hfst).mul
      (((D.phiStar j).continuous.tendsto xb).comp hsnd)).smul (hxj j)
  have h2 : Tendsto (fun p : ℝ × X => p.2 - ∑ j : D.act, D.phi xc p.1 j p.2 • D.xMu xc xst p.1 j)
      (𝓝[>] 0 ×ˢ 𝓝 xb) (𝓝 (D.pi0 xst xb)) :=
    hsnd.sub (tendsto_finsetSum _ fun j _ =>
      (tendsto_clm_apply ((hD.phi_tendsto hx j.2).comp hfst) hsnd).smul (hxj j))
  have := h1.add h2
  rw [zero_add] at this
  exact this

/-- At an active node, near the solution: `μ θ_k ∇²F_k(u_k) = s_k ∇ρ_k ∇ρ_kᵀ + C_k(μ)`. -/
lemma IsNondeg.node_expand {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs)) {k : Fin P.n}
    (hk : k ∈ D.act) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ a b : EuclideanSpace ℝ (Fin (P.N k)),
      μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) a) b =
        D.sMu xc μ k * (fderiv ℝ (D.ρ k) (P.u (xc μ) k) a * fderiv ℝ (D.ρ k) (P.u (xc μ) k) b) +
          inner ℝ (D.Cmu xc μ k a) b := by
  have hch := hD.2.2.2.1 k hk
  have hu : Tendsto (fun μ => P.u (xc μ) k) (𝓝[>] 0) (𝓝 (P.u D.xs k)) :=
    ((continuous_u k).tendsto _).comp hx
  filter_upwards [hu.eventually (isOpen_interior.mem_nhds hch.mem_interior),
    eventually_mem_nhdsWithin] with μ hU hμ
  have hK : P.u (xc μ) k ∈ interior (P.K k) := (hxc μ hμ).1 k
  intro a b
  rw [hch.hessOp_eq hU hK a]
  simp only [Nondeg.Cmu, Nondeg.sMu, Nondeg.tauMu, inner_add_left, inner_sub_left,
    real_inner_smul_left, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ← inner_gradient]
  ring

/-- **The limits of the rescaled Gram forms**, jointly in `(μ, x, y)`. -/
lemma IsNondeg.Mt_tendsto (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (k : Fin P.n)
    (xb yb : X) :
    Tendsto (fun p : ℝ × X × X => D.Mt xc xst p.1 k p.2.1 p.2.2) (𝓝[>] 0 ×ˢ (𝓝 xb ×ˢ 𝓝 yb))
      (𝓝 (D.Mstar xst k xb yb)) := by
  have hfst : Tendsto (fun p : ℝ × X × X => p.1) (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb)) (𝓝[>] 0) := tendsto_fst
  have hx1 : Tendsto (fun p : ℝ × X × X => p.2.1) (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb)) (𝓝 xb) := tendsto_fst.comp tendsto_snd
  have hy1 : Tendsto (fun p : ℝ × X × X => p.2.2) (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb)) (𝓝 yb) := tendsto_snd.comp tendsto_snd
  have hSx : Tendsto (fun p : ℝ × X × X => D.Smu xc xst p.1 p.2.1)
      (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb)) (𝓝 (D.pi0 xst xb)) := by
    have h0 := hD.Smu_tendsto hx hτ hxst xb
    have h1 : Tendsto (fun p : ℝ × X × X => (p.1, p.2.1)) (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb))
        (𝓝[>] 0 ×ˢ 𝓝 xb) := hfst.prodMk hx1
    have h2 := h0.comp h1
    exact h2
  have hSy : Tendsto (fun p : ℝ × X × X => D.Smu xc xst p.1 p.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb)) (𝓝 (D.pi0 xst yb)) := by
    have h0 := hD.Smu_tendsto hx hτ hxst yb
    have h1 : Tendsto (fun p : ℝ × X × X => (p.1, p.2.2)) (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb))
        (𝓝[>] 0 ×ˢ 𝓝 yb) := hfst.prodMk hy1
    have h2 := h0.comp h1
    exact h2
  have hGx := ((P.G k).continuous.tendsto _).comp hSx
  have hGy := ((P.G k).continuous.tendsto _).comp hSy
  have hu : Tendsto (fun μ => P.u (xc μ) k) (𝓝[>] 0) (𝓝 (P.u D.xs k)) :=
    ((continuous_u k).tendsto _).comp hx
  have hμ0 : Tendsto (fun μ : ℝ => μ * P.θ k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun μ : ℝ => μ * P.θ k) (𝓝 0) (𝓝 (0 * P.θ k)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  by_cases hk : k ∈ D.act
  · have hch := hD.2.2.2.1 k hk
    have hHρ : Tendsto (fun μ => hessOp (D.ρ k) (P.u (xc μ) k)) (𝓝[>] 0)
        (𝓝 (hessOp (D.ρ k) (P.u D.xs k))) :=
      ((continuousOn_hessOp₂ isOpen_interior hch.contDiffOn).continuousAt
        (isOpen_interior.mem_nhds hch.mem_interior)).tendsto.comp hu
    have hHt : Tendsto (fun μ => hessOp (D.Ft k) (P.u (xc μ) k)) (𝓝[>] 0)
        (𝓝 (hessOp (D.Ft k) (P.u D.xs k))) :=
      ((continuousOn_hessOp₂ isOpen_interior hch.contDiffOn_Ft).continuousAt
        (isOpen_interior.mem_nhds hch.mem_interior)).tendsto.comp hu
    have hC : Tendsto (fun μ => D.Cmu xc μ k) (𝓝[>] 0)
        (𝓝 (-(D.τ k) • hessOp (D.ρ k) (P.u D.xs k))) := by
      have := ((hτ k hk).neg.smul hHρ).add (hμ0.smul hHt)
      rw [zero_smul, add_zero] at this
      exact this
    have hlim : Tendsto (fun p : ℝ × X × X => D.phiStar k p.2.1 * D.phiStar k p.2.2 +
        inner ℝ (D.Cmu xc p.1 k (P.G k (D.Smu xc xst p.1 p.2.1)))
          (P.G k (D.Smu xc xst p.1 p.2.2))) (𝓝[>] (0 : ℝ) ×ˢ (𝓝 xb ×ˢ 𝓝 yb)) (𝓝 (D.Mstar xst k xb yb)) := by
      rw [Nondeg.Mstar, if_pos hk]
      refine ((((D.phiStar k).continuous.tendsto _).comp hx1).mul
        (((D.phiStar k).continuous.tendsto _).comp hy1)).add ?_
      have := (tendsto_clm_apply (hC.comp hfst) hGx).inner (𝕜 := ℝ) hGy
      simpa [Nondeg.Bb, real_inner_smul_left] using this
    refine hlim.congr' ?_
    have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ 0 < D.tauMu xc μ k ∧
        (∀ a b : EuclideanSpace ℝ (Fin (P.N k)),
          μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) a) b =
            D.sMu xc μ k * (fderiv ℝ (D.ρ k) (P.u (xc μ) k) a *
              fderiv ℝ (D.ρ k) (P.u (xc μ) k) b) + inner ℝ (D.Cmu xc μ k a) b) ∧
        ∀ (j : D.act) (x : X), D.phi xc μ j (D.Smu xc xst μ x) = D.rMu xc μ j * D.phiStar j x :=
      eventually_mem_nhdsWithin.and ((hτ k hk).eventually (lt_mem_nhds (hD.2.2.2.2.1 k hk).2)
        |>.and ((hD.node_expand hxc hx hk).and (hD.phi_Smu hx hxst)))
    filter_upwards [hfst.eventually hev] with p ⟨hμ, hτp, hexp, hphi⟩
    simp only [Nondeg.Mt]
    rw [hexp]
    have h1 := hphi ⟨k, hk⟩ p.2.1
    have h2 := hphi ⟨k, hk⟩ p.2.2
    simp only [Nondeg.phi, ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2]
    have hsr := D.sMu_mul_rMu_sq hμ (hP.θ_pos k) hch.2.1 hτp
    have e : D.sMu xc p.1 k * (D.rMu xc p.1 k * D.phiStar k p.2.1 *
        (D.rMu xc p.1 k * D.phiStar k p.2.2)) =
        D.sMu xc p.1 k * D.rMu xc p.1 k ^ 2 * (D.phiStar k p.2.1 * D.phiStar k p.2.2) := by ring
    rw [e, hsr, one_mul]
  · -- an inactive node
    rw [Nondeg.Mstar, if_neg hk]
    have hint := hD.2.2.1 k hk
    have hH : Tendsto (fun μ => hessOp (P.F k) (P.u (xc μ) k)) (𝓝[>] 0)
        (𝓝 (hessOp (P.F k) (P.u D.xs k))) :=
      ((continuousOn_hessOp isOpen_interior (hP.barrier k).contDiff).continuousAt
        (isOpen_interior.mem_nhds hint)).tendsto.comp hu
    have := (hμ0.comp hfst).mul ((tendsto_clm_apply (hH.comp hfst) hGx).inner (𝕜 := ℝ) hGy)
    rw [zero_mul] at this
    exact this

/-! ### Linearity -/

lemma Nondeg.Smu_add (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (x y : X) :
    D.Smu xc xst μ (x + y) = D.Smu xc xst μ x + D.Smu xc xst μ y := by
  simp only [Nondeg.Smu, map_add, mul_add, add_smul, Finset.sum_add_distrib]
  abel

lemma Nondeg.Smu_smul (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ c : ℝ) (x : X) :
    D.Smu xc xst μ (c • x) = c • D.Smu xc xst μ x := by
  simp only [Nondeg.Smu, map_smul, smul_eq_mul, smul_add, smul_sub, Finset.smul_sum, smul_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]

/-- `S(μ)` as a linear map. -/
def Nondeg.SmuLin (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) : X →ₗ[ℝ] X where
  toFun := D.Smu xc xst μ
  map_add' := D.Smu_add xc xst μ
  map_smul' := D.Smu_smul xc xst μ

lemma Nondeg.Mt_symm (hP : P.Standing) (D : P.Nondeg) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (xst : D.act → X) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin P.n) (x y : X) : D.Mt xc xst μ k x y = D.Mt xc xst μ k y x := by
  have h := (hP.posDef_u (hxc μ hμ).1 k).1 (P.G k (D.Smu xc xst μ x)) (P.G k (D.Smu xc xst μ y))
  simp only [ConicProgram.H] at h
  unfold Nondeg.Mt
  congr 1
  rw [h]
  exact real_inner_comm _ _

lemma Nondeg.Mt_nonneg (hP : P.Standing) (D : P.Nondeg) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (xst : D.act → X) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin P.n) (x : X) : 0 ≤ D.Mt xc xst μ k x x := by
  unfold Nondeg.Mt
  have := barrier_hess_nonneg (hP.barrier k) ((hxc μ hμ).1 k) (P.G k (D.Smu xc xst μ x))
  have hθ := hP.θ_pos k
  unfold hess at this
  positivity

lemma Nondeg.Mt_add_left (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (k : Fin P.n)
    (x x' y : X) : D.Mt xc xst μ k (x + x') y = D.Mt xc xst μ k x y + D.Mt xc xst μ k x' y := by
  simp only [Nondeg.Mt, D.Smu_add, map_add, inner_add_left]; ring

lemma Nondeg.Mt_smul_left (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (k : Fin P.n)
    (c : ℝ) (x y : X) : D.Mt xc xst μ k (c • x) y = c * D.Mt xc xst μ k x y := by
  simp only [Nondeg.Mt, D.Smu_smul, map_smul, real_inner_smul_left]; ring

lemma Nondeg.Mt_smul_right (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ)
    (k : Fin P.n) (c : ℝ) (x y : X) : D.Mt xc xst μ k x (c • y) = c * D.Mt xc xst μ k x y := by
  simp only [Nondeg.Mt, D.Smu_smul, map_smul, real_inner_smul_right]; ring

lemma Nondeg.Mt_add_right (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ)
    (k : Fin P.n) (x y y' : X) :
    D.Mt xc xst μ k x (y + y') = D.Mt xc xst μ k x y + D.Mt xc xst μ k x y' := by
  simp only [Nondeg.Mt, D.Smu_add, map_add, inner_add_right]; ring

/-! ### Properties of the limit forms -/

lemma Nondeg.phiStar_pi0 (D : P.Nondeg) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (k : D.act) (x : X) :
    D.phiStar k (D.pi0 xst x) = 0 := by
  simp only [Nondeg.pi0, map_sub, map_sum, map_smul, smul_eq_mul, hxst, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]

lemma Nondeg.pi0_mem_X0 (D : P.Nondeg) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (x : X) :
    D.pi0 xst x ∈ D.X0 := fun k hk => D.phiStar_pi0 hxst ⟨k, hk⟩ x

lemma Nondeg.pi0_of_mem_X0 (D : P.Nondeg) (xst : D.act → X) {x : X} (hx : x ∈ D.X0) :
    D.pi0 xst x = x := by
  have : ∀ j : D.act, D.phiStar j x = 0 := fun j => hx j j.2
  simp [Nondeg.pi0, this]

lemma Nondeg.pi0_xst (D : P.Nondeg) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (j : D.act) :
    D.pi0 xst (xst j) = 0 := by
  simp only [Nondeg.pi0, hxst, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, sub_self]

lemma Nondeg.pi0_add (D : P.Nondeg) (xst : D.act → X) (x y : X) :
    D.pi0 xst (x + y) = D.pi0 xst x + D.pi0 xst y := by
  simp only [Nondeg.pi0, map_add, add_smul, Finset.sum_add_distrib]; abel

lemma Nondeg.pi0_smul (D : P.Nondeg) (xst : D.act → X) (c : ℝ) (x : X) :
    D.pi0 xst (c • x) = c • D.pi0 xst x := by
  simp only [Nondeg.pi0, map_smul, smul_eq_mul, smul_sub, Finset.smul_sum, smul_smul]

lemma IsNondeg.Mstar_nonneg (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    {xst : D.act → X} (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0)
    (k : Fin P.n) (x : X) : 0 ≤ D.Mstar xst k x x := by
  unfold Nondeg.Mstar
  split_ifs with hk
  · have := hD.B_nonneg hP hk (D.pi0_mem_X0 hxst x k hk)
    rw [D.B_eq] at this
    nlinarith [sq_nonneg (D.phiStar k x)]
  · exact le_rfl

/-- The limit Gram form is positive definite (Assumption `a:nondeg` (c)). -/
lemma IsNondeg.Mstar_pos (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    {xst : D.act → X} (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0)
    {x : X} (hx : x ≠ 0) : 0 < ∑ k, D.Mstar xst k x x := by
  have hnn := fun k => hD.Mstar_nonneg hP hxst k x
  by_contra hle
  push_neg at hle
  have h0 : ∀ k, D.Mstar xst k x x = 0 := fun k =>
    le_antisymm ((Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)).trans hle) (hnn k)
  -- all normal components vanish, so `x ∈ X₀`
  have hX0 : x ∈ D.X0 := by
    intro k hk
    have h := h0 k
    unfold Nondeg.Mstar at h
    rw [if_pos hk] at h
    have hB := hD.B_nonneg hP hk (D.pi0_mem_X0 hxst x k hk)
    rw [D.B_eq] at hB
    have : D.phiStar k x * D.phiStar k x = 0 := by nlinarith [mul_self_nonneg (D.phiStar k x)]
    exact mul_self_eq_zero.1 this
  have hpi := D.pi0_of_mem_X0 xst hX0
  have := hD.2.2.2.2.2.2 x hX0 hx
  have hsum : ∑ k ∈ D.act, D.B k (P.G k x) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have h := h0 k
    unfold Nondeg.Mstar at h
    have hφ : D.phiStar k x = 0 := hX0 k hk
    rw [if_pos hk, hpi, hφ, zero_mul, zero_add] at h
    rw [D.B_eq]
    exact h
  linarith

lemma Nondeg.continuous_Mstar (D : P.Nondeg) (xst : D.act → X) (k : Fin P.n) :
    Continuous fun x : X => D.Mstar xst k x x := by
  unfold Nondeg.Mstar
  split_ifs
  · have hpi : Continuous (D.pi0 xst) :=
      continuous_id.sub (continuous_finsetSum _ fun j _ =>
        (D.phiStar j).continuous.smul continuous_const)
    have hG : Continuous fun x => P.G k (D.pi0 xst x) := (P.G k).continuous.comp hpi
    have hb : Continuous fun x => D.Bb k (P.G k (D.pi0 xst x)) (P.G k (D.pi0 xst x)) := by
      unfold Nondeg.Bb
      exact continuous_const.mul ((hessOp (D.ρ k) (P.u D.xs k)).continuous.comp hG |>.inner hG)
    exact ((D.phiStar k).continuous.mul (D.phiStar k).continuous).add hb
  · exact continuous_const

lemma Nondeg.Mt_zero_left (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (k : Fin P.n)
    (y : X) : D.Mt xc xst μ k 0 y = 0 := by
  simpa using D.Mt_smul_left xc xst μ k 0 0 y

/-- Cauchy–Schwarz for the rescaled forms. -/
lemma Nondeg.Mt_sq_le (hP : P.Standing) (D : P.Nondeg) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (xst : D.act → X) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin P.n) (x y : X) :
    D.Mt xc xst μ k x y ^ 2 ≤ D.Mt xc xst μ k x x * D.Mt xc xst μ k y y := by
  have hW := hP.posDef_u (hxc μ hμ).1 k
  have h := abs_inner_le_wNorm hW (P.G k (D.Smu xc xst μ x)) (P.G k (D.Smu xc xst μ y))
  have hx := wNorm_sq hW (P.G k (D.Smu xc xst μ x))
  have hy := wNorm_sq hW (P.G k (D.Smu xc xst μ y))
  simp only [ConicProgram.H] at h hx hy
  have hc : 0 ≤ μ * P.θ k := (mul_pos hμ (hP.θ_pos k)).le
  unfold Nondeg.Mt
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, hx, hy] at h2
  calc (μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (D.Smu xc xst μ x)))
        (P.G k (D.Smu xc xst μ y))) ^ 2
      = (μ * P.θ k) ^ 2 * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (D.Smu xc xst μ x)))
        (P.G k (D.Smu xc xst μ y)) ^ 2 := by ring
    _ ≤ (μ * P.θ k) ^ 2 * (inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (D.Smu xc xst μ x)))
        (P.G k (D.Smu xc xst μ x)) * inner ℝ (hessOp (P.F k) (P.u (xc μ) k)
          (P.G k (D.Smu xc xst μ y))) (P.G k (D.Smu xc xst μ y))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- Uniform convergence of the rescaled forms on compact sets. -/
lemma IsNondeg.Mt_unif (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) (k : Fin P.n)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ x ∈ K, |D.Mt xc xst μ k x x - D.Mstar xst k x x| < ε := by
  refine IPM.IsCompact.eventually_forall_of_forall_eventually' hK fun xb _ => ?_
  have h1 : Tendsto (fun p : ℝ × X => D.Mt xc xst p.1 k p.2 p.2) (𝓝[>] 0 ×ˢ 𝓝 xb)
      (𝓝 (D.Mstar xst k xb xb)) := by
    have h0 := hD.Mt_tendsto hP hxc hx hτ hxst k xb xb
    have hp : Tendsto (fun p : ℝ × X => (p.1, p.2, p.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 xb)
        (𝓝[>] 0 ×ˢ (𝓝 xb ×ˢ 𝓝 xb)) := tendsto_fst.prodMk (tendsto_snd.prodMk tendsto_snd)
    have h2 := h0.comp hp
    exact h2
  have h2 : Tendsto (fun p : ℝ × X => D.Mstar xst k p.2 p.2) (𝓝[>] 0 ×ˢ 𝓝 xb)
      (𝓝 (D.Mstar xst k xb xb)) := ((D.continuous_Mstar xst k).tendsto xb).comp tendsto_snd
  have h3 := h1.sub h2
  rw [sub_self] at h3
  filter_upwards [h3.eventually (Metric.ball_mem_nhds 0 hε)] with p hp
  simpa [Real.dist_eq] using hp

/-- The rescaled forms are uniformly bounded. -/
lemma IsNondeg.Mt_bound (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    ∃ C : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ k x, D.Mt xc xst μ k x x ≤ C * ‖x‖ ^ 2 := by
  have hS : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
  have hb : ∀ k, ∃ C₀, ∀ x ∈ Metric.sphere (0 : X) 1, ‖D.Mstar xst k x x‖ ≤ C₀ := fun k =>
    hS.exists_bound_of_continuousOn (D.continuous_Mstar xst k).continuousOn
  choose C₀ hC₀ using hb
  refine ⟨∑ k, |C₀ k| + 1, ?_⟩
  have hev := Filter.eventually_all.2 fun k => hD.Mt_unif hP hxc hx hτ hxst k hS one_pos
  filter_upwards [hev] with μ hμ
  intro k x
  have hC : |C₀ k| ≤ ∑ j, |C₀ j| := Finset.single_le_sum (fun j _ => abs_nonneg (C₀ j))
    (Finset.mem_univ k)
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [D.Mt_zero_left, norm_zero]; simp
  · obtain ⟨t, ht⟩ : ∃ t, t = ‖x‖ := ⟨_, rfl⟩
    have htpos : 0 < t := ht ▸ norm_pos_iff.2 hx0
    have hxs : t⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos htpos, ← ht,
        inv_mul_cancel₀ htpos.ne']
    have h1 := hμ k _ hxs
    have h2 := hC₀ k _ hxs
    rw [Real.norm_eq_abs] at h2
    have h3 : D.Mt xc xst μ k (t⁻¹ • x) (t⁻¹ • x) ≤ ∑ j, |C₀ j| + 1 := by
      have := abs_lt.1 h1
      have := (le_abs_self (D.Mstar xst k (t⁻¹ • x) (t⁻¹ • x))).trans h2
      linarith [le_abs_self (C₀ k)]
    rw [D.Mt_smul_left, D.Mt_smul_right] at h3
    rw [← ht]
    have e : D.Mt xc xst μ k x x = t ^ 2 * (t⁻¹ * (t⁻¹ * D.Mt xc xst μ k x x)) := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg t]

/-- **Coercivity:** the total rescaled form is uniformly positive definite. -/
lemma IsNondeg.coercive (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    ∃ κ > 0, ∀ᶠ μ in 𝓝[>] 0, ∀ x, κ * ‖x‖ ^ 2 ≤ ∑ k, D.Mt xc xst μ k x x := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨1, one_pos, Eventually.of_forall fun μ x => ?_⟩
    rw [Subsingleton.elim x 0, norm_zero]
    simp [D.Mt_zero_left]
  have hS : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : X) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : ContinuousOn (fun x => ∑ k, D.Mstar xst k x x) (Metric.sphere 0 1) :=
    (continuous_finsetSum _ fun k _ => D.continuous_Mstar xst k).continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hSne hcont
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀, m₀ = ∑ k, D.Mstar xst k x₀ x₀ := ⟨_, rfl⟩
  have hx₀ne : x₀ ≠ 0 := by
    intro h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀
    exact zero_ne_one hx₀
  have hm₀ : 0 < m₀ := hm₀def ▸ hD.Mstar_pos hP hxst hx₀ne
  have hn : (0 : ℝ) < P.n := by exact_mod_cast hP.pos
  refine ⟨m₀ / 2, by positivity, ?_⟩
  have hε : 0 < m₀ / 2 / P.n := by positivity
  have hev := Filter.eventually_all.2 fun k => hD.Mt_unif hP hxc hx hτ hxst k hS hε
  filter_upwards [hev] with μ hμ
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [D.Mt_zero_left]
  obtain ⟨t, ht⟩ : ∃ t, t = ‖x‖ := ⟨_, rfl⟩
  have htpos : 0 < t := ht ▸ norm_pos_iff.2 hx0
  have hxs : t⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos htpos, ← ht,
      inv_mul_cancel₀ htpos.ne']
  have hlow : m₀ ≤ ∑ k, D.Mstar xst k (t⁻¹ • x) (t⁻¹ • x) := hm₀def ▸ isMinOn_iff.1 hmin _ hxs
  have hclose : ∑ k, D.Mstar xst k (t⁻¹ • x) (t⁻¹ • x) -
      ∑ k, D.Mt xc xst μ k (t⁻¹ • x) (t⁻¹ • x) ≤ m₀ / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ k, (D.Mstar xst k (t⁻¹ • x) (t⁻¹ • x) - D.Mt xc xst μ k (t⁻¹ • x) (t⁻¹ • x))
        ≤ ∑ _k : Fin P.n, m₀ / 2 / P.n := Finset.sum_le_sum fun k _ => by
          have := abs_lt.1 (hμ k _ hxs)
          linarith
      _ = m₀ / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have h1 : m₀ / 2 ≤ ∑ k, D.Mt xc xst μ k (t⁻¹ • x) (t⁻¹ • x) := by linarith
  have e : ∑ k, D.Mt xc xst μ k (t⁻¹ • x) (t⁻¹ • x) = t⁻¹ ^ 2 * ∑ k, D.Mt xc xst μ k x x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.Mt_smul_left, D.Mt_smul_right]
    ring
  rw [e] at h1
  rw [← ht]
  have e2 : ∑ k, D.Mt xc xst μ k x x = t ^ 2 * (t⁻¹ ^ 2 * ∑ k, D.Mt xc xst μ k x x) := by
    field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t) |>.trans_eq' (by ring)

/-- Eventually, `S(μ)` is bijective. -/
lemma IsNondeg.Smu_bijective (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k))) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0) :
    ∀ᶠ μ in 𝓝[>] 0, Function.Bijective (D.SmuLin xc xst μ) := by
  obtain ⟨κ, hκ, hev⟩ := hD.coercive hP hxc hx hτ hxst
  filter_upwards [hev] with μ hμ
  have hinj : Function.Injective (D.SmuLin xc xst μ) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx0 => ?_
    have hS0 : D.Smu xc xst μ x = 0 := hx0
    have h0 : ∀ k, D.Mt xc xst μ k x x = 0 := fun k => by
      simp only [Nondeg.Mt, hS0, map_zero, inner_zero_right, mul_zero]
    have := hμ x
    simp only [h0, Finset.sum_const_zero] at this
    have h2 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-! ### The limit problem -/

/-- `X₀` as a submodule. -/
def Nondeg.X0sub (D : P.Nondeg) : Submodule ℝ X where
  carrier := D.X0
  add_mem' := D.mem_X0_add
  zero_mem' := D.zero_mem_X0
  smul_mem' c _ hx := D.mem_X0_smul c hx

/-- The curvature form `y, y' ↦ B_k(G_k y, G_k y')` on `X₀`. -/
def Nondeg.bForm (D : P.Nondeg) (k : Fin P.n) : D.X0sub →ₗ[ℝ] D.X0sub →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y y' => D.Bb k (P.G k y) (P.G k y'))
    (fun y₁ y₂ y' => by simp only [Submodule.coe_add, map_add, D.Bb_add_left])
    (fun c y y' => by simp only [Submodule.coe_smul, map_smul, D.Bb_smul_left, smul_eq_mul])
    (fun y y₁ y₂ => by simp only [Submodule.coe_add, map_add, D.Bb_add_right])
    (fun c y y' => by simp only [Submodule.coe_smul, map_smul, D.Bb_smul_right, smul_eq_mul])

/-- Functionals on `X₀` dominated by the curvature form are represented by it. -/
lemma IsNondeg.rep_X0 (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {k : Fin P.n}
    (hk : k ∈ D.act) (l : X →ₗ[ℝ] ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ y ∈ D.X0, l y ^ 2 ≤ β * D.B k (P.G k y)) :
    ∃ η ∈ D.X0, (∀ y ∈ D.X0, D.Bb k (P.G k η) (P.G k y) = l y) ∧ D.B k (P.G k η) ≤ β := by
  obtain ⟨η, hη, hηβ⟩ := exists_rep_of_dominated (D.bForm k)
    (fun y y' => hD.Bb_symm hk _ _)
    (fun y => by
      have := hD.B_nonneg hP hk (y.2 k hk)
      rw [D.B_eq] at this
      exact this)
    (l.comp D.X0sub.subtype) hβ (fun y => by
      have := hl y y.2
      rw [D.B_eq] at this
      exact this)
  refine ⟨η, η.2, fun y hy => hη ⟨y, hy⟩, ?_⟩
  rw [D.B_eq]
  exact hηβ

lemma quad_dominated {θ α l b : ℝ} (hθ : 0 < θ) (hα : α ^ 2 ≤ θ)
    (h : ∀ t : ℝ, (t * α + l) ^ 2 ≤ θ * (t ^ 2 + b)) : l ^ 2 ≤ (θ - α ^ 2) * b := by
  rcases hα.lt_or_eq with hlt | heq
  · have hd : 0 < θ - α ^ 2 := by linarith
    have := h (α * l / (θ - α ^ 2))
    have e1 : (α * l / (θ - α ^ 2) * α + l) ^ 2 = l ^ 2 * θ ^ 2 / (θ - α ^ 2) ^ 2 := by
      field_simp; ring
    have e2 : θ * ((α * l / (θ - α ^ 2)) ^ 2 + b) =
        θ * α ^ 2 * l ^ 2 / (θ - α ^ 2) ^ 2 + θ * b := by field_simp
    rw [e1, e2] at this
    have e3 : l ^ 2 * θ ^ 2 / (θ - α ^ 2) ^ 2 - θ * α ^ 2 * l ^ 2 / (θ - α ^ 2) ^ 2 =
        θ * (l ^ 2 / (θ - α ^ 2)) := by field_simp
    have h4 : θ * (l ^ 2 / (θ - α ^ 2)) ≤ θ * b := by linarith
    have h5 : l ^ 2 / (θ - α ^ 2) ≤ b := le_of_mul_le_mul_left h4 hθ
    rw [div_le_iff₀ hd] at h5
    linarith
  · rw [← heq, sub_self, zero_mul]
    by_contra hne
    push_neg at hne
    have hl : l ≠ 0 := fun h0 => by rw [h0] at hne; simp at hne
    have hα0 : α ≠ 0 := fun h0 => by rw [h0] at heq; simp at heq; linarith
    have := h ((θ * b - l ^ 2 + 1) / (2 * α * l))
    have e : ((θ * b - l ^ 2 + 1) / (2 * α * l) * α + l) ^ 2 =
        ((θ * b - l ^ 2 + 1) / (2 * α * l)) ^ 2 * α ^ 2 + (θ * b - l ^ 2 + 1) + l ^ 2 := by
      field_simp; ring
    rw [e, ← heq] at this
    nlinarith [sq_nonneg ((θ * b - l ^ 2 + 1) / (2 * α * l))]

/-- Normal equations imply the minimality defining `𝒫_B`. -/
lemma IsNondeg.isProjB_of_normal (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    (hw : D.Tangent w) {z : X} (hz : z ∈ D.X0)
    (hn : ∀ y ∈ D.X0, ∑ k ∈ D.act, D.Bb k (P.G k z - w k) (P.G k y) = 0) : D.IsProjB w z := by
  refine ⟨hz, fun x hx => ?_⟩
  have hxz := D.mem_X0_sub hx hz
  have e : ∀ k ∈ D.act, D.B k (P.G k x - w k) = D.B k (P.G k z - w k) +
      2 * D.Bb k (P.G k z - w k) (P.G k (x - z)) + D.B k (P.G k (x - z)) := by
    intro k hk
    rw [show P.G k x - w k = (P.G k z - w k) + P.G k (x - z) by rw [map_sub]; abel,
      D.B_add k (hD.Bb_symm hk)]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hn _ hxz, mul_zero, add_zero]
  have : 0 ≤ ∑ k ∈ D.act, D.B k (P.G k (x - z)) :=
    Finset.sum_nonneg fun k hk => hD.B_nonneg hP hk (hxz k hk)
  linarith

/-- **The limit problem is bounded by `Λ₀`.**  If `ℓ_k² ≤ θ_k M*_k` and `M* c = ∑ ℓ_k`, then
`M*_k(c, c) ≤ Λ₀² θ_k` at every node. -/
theorem IsNondeg.limit_upper (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    (hA : D.act.Nonempty) {xst : D.act → X}
    (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0)
    (ℓ : Fin P.n → X →L[ℝ] ℝ) (hℓ : ∀ k y, ℓ k y ^ 2 ≤ P.θ k * D.Mstar xst k y y) (c : X)
    (hc : ∀ y, ∑ k, D.Mstar xst k c y = ∑ k, ℓ k y) (k : Fin P.n) :
    D.Mstar xst k c c ≤ D.lamZero ^ 2 * P.θ k := by
  have hL1 := hD.one_le_lamZero hP hA
  by_cases hk : k ∈ D.act
  swap
  · rw [Nondeg.Mstar, if_neg hk]
    exact mul_nonneg (sq_nonneg _) (hP.θ_pos k).le
  -- the functionals vanish at the inactive nodes
  have hℓin : ∀ j, j ∉ D.act → ∀ y, ℓ j y = 0 := fun j hj y => by
    have := hℓ j y
    rw [Nondeg.Mstar, if_neg hj, mul_zero] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  -- and at the other normal directions
  have hℓoff : ∀ (j : D.act) (i : D.act), i ≠ j → ℓ j (xst i) = 0 := fun j i hij => by
    have := hℓ j (xst i)
    rw [Nondeg.Mstar, if_pos j.2, hxst, if_neg (Ne.symm hij), D.pi0_xst hxst, map_zero,
      D.Bb_zero_left, zero_mul, zero_add, mul_zero] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  -- the normal components of `c`
  have hφc : ∀ j : D.act, D.phiStar j c = ℓ j (xst j) := by
    intro j
    have h := hc (xst j)
    have e1 : ∑ i, D.Mstar xst i c (xst j) = D.phiStar j c := by
      rw [← Finset.sum_subset (Finset.subset_univ D.act) (fun i _ hi => by
        rw [Nondeg.Mstar, if_neg hi])]
      rw [← Finset.sum_coe_sort D.act]
      simp only [Nondeg.Mstar, Finset.coe_mem, if_true, hxst, D.pi0_xst hxst, map_zero,
        D.Bb_zero_right, add_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have e2 : ∑ i, ℓ i (xst j) = ℓ j (xst j) := by
      rw [← Finset.sum_subset (Finset.subset_univ D.act) (fun i _ hi => hℓin i hi _)]
      rw [← Finset.sum_coe_sort D.act]
      rw [Finset.sum_eq_single j (fun i _ hij => hℓoff i j (Ne.symm hij))
        (fun h => absurd (Finset.mem_univ j) h)]
    rw [e1, e2] at h
    exact h
  -- the constraint at `k`
  set kk : D.act := ⟨k, hk⟩ with hkk
  set α := ℓ k (xst kk) with hα
  have hθ := hP.θ_pos k
  have hdom : ∀ (t : ℝ) (y : X), y ∈ D.X0 →
      (t * α + ℓ k y) ^ 2 ≤ P.θ k * (t ^ 2 + D.B k (P.G k y)) := by
    intro t y hy
    have h := hℓ k (t • xst kk + y)
    rw [map_add, map_smul, smul_eq_mul, ← hα] at h
    have e1 : D.phiStar k (t • xst kk + y) = t := by
      have h1 : D.phiStar k (xst kk) = 1 := by
        have := hxst kk kk
        rwa [if_pos rfl] at this
      have h2 : D.phiStar k y = 0 := hy k hk
      rw [map_add, map_smul, smul_eq_mul, h1, mul_one, h2, add_zero]
    have e2 : D.pi0 xst (t • xst kk + y) = y := by
      rw [D.pi0_add, D.pi0_smul, D.pi0_xst hxst, smul_zero, zero_add, D.pi0_of_mem_X0 xst hy]
    rw [Nondeg.Mstar, if_pos hk, e1, e2, ← D.B_eq] at h
    calc (t * α + ℓ k y) ^ 2 ≤ P.θ k * (t * t + D.B k (P.G k y)) := h
      _ = P.θ k * (t ^ 2 + D.B k (P.G k y)) := by ring
  have hα2 : α ^ 2 ≤ P.θ k := by
    have := hdom 1 0 D.zero_mem_X0
    simpa [D.B_eq, D.Bb_zero_left] using this
  -- represent the tangential parts
  have hrep : ∀ j : D.act, ∃ η ∈ D.X0, (∀ y ∈ D.X0, D.Bb j (P.G j η) (P.G j y) = ℓ j y) ∧
      D.B j (P.G j η) ≤ P.θ j - ℓ j (xst j) ^ 2 := by
    intro j
    have hθj := hP.θ_pos j
    have hdomj : ∀ (t : ℝ) (y : X), y ∈ D.X0 →
        (t * ℓ j (xst j) + ℓ j y) ^ 2 ≤ P.θ j * (t ^ 2 + D.B j (P.G j y)) := by
      intro t y hy
      have h := hℓ j (t • xst j + y)
      rw [map_add, map_smul, smul_eq_mul] at h
      have e1 : D.phiStar j (t • xst j + y) = t := by
        have h2 : D.phiStar j y = 0 := hy j j.2
        rw [map_add, map_smul, smul_eq_mul, hxst, if_pos rfl, mul_one, h2, add_zero]
      have e2 : D.pi0 xst (t • xst j + y) = y := by
        rw [D.pi0_add, D.pi0_smul, D.pi0_xst hxst, smul_zero, zero_add, D.pi0_of_mem_X0 xst hy]
      rw [Nondeg.Mstar, if_pos j.2, e1, e2, ← D.B_eq] at h
      calc (t * ℓ j (xst j) + ℓ j y) ^ 2 ≤ P.θ j * (t * t + D.B j (P.G j y)) := h
        _ = P.θ j * (t ^ 2 + D.B j (P.G j y)) := by ring
    have hαj : ℓ j (xst j) ^ 2 ≤ P.θ j := by
      have := hdomj 1 0 D.zero_mem_X0
      simpa [D.B_eq, D.Bb_zero_left] using this
    exact hD.rep_X0 hP j.2 (ℓ j : X →ₗ[ℝ] ℝ) (by linarith) fun y hy =>
      quad_dominated hθj hαj fun t => hdomj t y hy
  choose η hηX0 hηrep hηB using hrep
  -- the tangential field and its projection
  set w : P.Y := fun j => if hj : j ∈ D.act then P.G j (η ⟨j, hj⟩) else 0 with hwdef
  have hwj : ∀ j : D.act, w j = P.G j (η j) := fun j => by
    rw [hwdef]; simp only [dif_pos j.2]
  have hw : D.Tangent w := fun j hj => by
    rw [hwj ⟨j, hj⟩]
    exact hηX0 ⟨j, hj⟩ j hj
  set z := D.pi0 xst c with hz
  have hzX0 : z ∈ D.X0 := D.pi0_mem_X0 hxst c
  have hnorm : ∀ y ∈ D.X0, ∑ j ∈ D.act, D.Bb j (P.G j z - w j) (P.G j y) = 0 := by
    intro y hy
    have h := hc y
    have e1 : ∑ i, D.Mstar xst i c y = ∑ j ∈ D.act, D.Bb j (P.G j z) (P.G j y) := by
      rw [← Finset.sum_subset (Finset.subset_univ D.act) (fun i _ hi => by
        rw [Nondeg.Mstar, if_neg hi])]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hφ : D.phiStar j y = 0 := hy j hj
      rw [Nondeg.Mstar, if_pos hj, hφ, mul_zero, zero_add, D.pi0_of_mem_X0 xst hy]
    have e2 : ∑ i, ℓ i y = ∑ j ∈ D.act, D.Bb j (w j) (P.G j y) := by
      rw [← Finset.sum_subset (Finset.subset_univ D.act) (fun i _ hi => hℓin i hi y)]
      rw [← Finset.sum_coe_sort D.act, ← Finset.sum_coe_sort D.act]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hwj j, hηrep j y hy]
    rw [e1, e2] at h
    simp only [D.Bb_sub_left, Finset.sum_sub_distrib, h, sub_self]
  have hproj := hD.isProjB_of_normal hP hw hzX0 hnorm
  have hw1 : D.bNorm w ≤ 1 := by
    refine biSup_fin_le zero_le_one fun j hj => ?_
    rw [Real.sqrt_le_one]
    have hθj := hP.θ_pos j
    rw [hwj ⟨j, hj⟩, div_le_one hθj]
    have := hηB ⟨j, hj⟩
    nlinarith [sq_nonneg (ℓ j (xst ⟨j, hj⟩))]
  have hmem : D.rval w z ∈ D.lamZeroSet := ⟨w, z, hw, hw1, hproj, rfl⟩
  have hle := le_csSup (hD.lamZeroSet_bdd hP) hmem
  rw [← D.lamZero_eq] at hle
  -- the value at `k`
  have hck : D.Mstar xst k c c = α ^ 2 + D.B k (P.G k z) := by
    rw [Nondeg.Mstar, if_pos hk, hφc kk, ← hz, D.B_eq]
    ring
  have hBw : D.B k (w k) ≤ P.θ k - α ^ 2 := by
    rw [hwj kk]; exact hηB kk
  have hterm : Real.sqrt ((α ^ 2 + D.B k (P.G k z)) / P.θ k) ≤ D.rval w z := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_biSup_fin (f := fun j =>
      Real.sqrt (1 - D.B j (w j) / P.θ j + D.B j (P.G j z) / P.θ j))
      (fun _ => Real.sqrt_nonneg _) hk)
    have : (α ^ 2 + D.B k (P.G k z)) / P.θ k =
        α ^ 2 / P.θ k + D.B k (P.G k z) / P.θ k := add_div _ _ _
    rw [this]
    have h1 : α ^ 2 / P.θ k ≤ 1 - D.B k (w k) / P.θ k := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hθ]
      linarith
    linarith
  have h0 : 0 ≤ (α ^ 2 + D.B k (P.G k z)) / P.θ k :=
    div_nonneg (add_nonneg (sq_nonneg _) (hD.B_nonneg hP hk (hzX0 k hk))) hθ.le
  have h2 : (α ^ 2 + D.B k (P.G k z)) / P.θ k ≤ D.lamZero ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hterm.trans hle) 2
  rw [hck]
  rw [div_le_iff₀ hθ] at h2
  linarith

/-- **Every admissible tangential field is realized in the limit problem.** -/
theorem IsNondeg.limit_lower (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    {xst : D.act → X} (hxst : ∀ i j : D.act, D.phiStar i (xst j) = if i = j then 1 else 0)
    {w : P.Y} {z : X} (hw : D.Tangent w) (hw1 : D.bNorm w ≤ 1) (hz : D.IsProjB w z) :
    ∃ (ξ : Fin P.n → X) (c : X), (∀ k, D.Mstar xst k (ξ k) (ξ k) ≤ P.θ k) ∧
      (∀ y, ∑ k, D.Mstar xst k c y = ∑ k, D.Mstar xst k (ξ k) y) ∧
      ∀ k ∈ D.act,
        D.Mstar xst k c c = P.θ k * (1 - D.B k (w k) / P.θ k + D.B k (P.G k z) / P.θ k) := by
  have hBw : ∀ k ∈ D.act, D.B k (w k) ≤ P.θ k := fun k hk => by
    have h1 := hD.B_le_bNorm hP hw hk
    have hb := D.bNorm_nonneg w
    have h2 : D.bNorm w ^ 2 ≤ 1 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (hP.θ_pos k).le
    linarith
  -- represent `y ↦ B_k(w_k, G_k y)` on `X₀`
  have hrep : ∀ j : D.act, ∃ η ∈ D.X0, (∀ y ∈ D.X0,
      D.Bb j (P.G j η) (P.G j y) = D.Bb j (w j) (P.G j y)) ∧ D.B j (P.G j η) ≤ D.B j (w j) := by
    intro j
    let l : X →ₗ[ℝ] ℝ :=
      { toFun := fun y => D.Bb j (w j) (P.G j y)
        map_add' := fun y y' => by rw [map_add, D.Bb_add_right]
        map_smul' := fun c y => by rw [map_smul, D.Bb_smul_right]; rfl }
    exact hD.rep_X0 hP j.2 l (hD.B_nonneg hP j.2 (hw j j.2)) fun y hy => by
      have := hD.Bb_sq_le hP j.2 (hw j j.2) (hy j j.2)
      rw [D.B_eq, D.B_eq] at this ⊢
      exact this
  choose η hηX0 hηrep hηB using hrep
  -- the normal components
  set ζ : D.act → ℝ := fun j => Real.sqrt (P.θ j - D.B j (w j)) with hζ
  have hζsq : ∀ j : D.act, ζ j ^ 2 = P.θ j - D.B j (w j) := fun j =>
    Real.sq_sqrt (by linarith [hBw j j.2])
  set ξ : Fin P.n → X := fun k => if hk : k ∈ D.act then ζ ⟨k, hk⟩ • xst ⟨k, hk⟩ + η ⟨k, hk⟩
    else 0 with hξdef
  have hξj : ∀ j : D.act, ξ j = ζ j • xst j + η j := fun j => by
    rw [hξdef]; simp only [dif_pos j.2]
  set c : X := ∑ j : D.act, ζ j • xst j + z with hcdef
  have hzX0 := hz.1
  have hφξ : ∀ j : D.act, D.phiStar j (ξ j) = ζ j := fun j => by
    have h2 : D.phiStar j (η j) = 0 := hηX0 j j j.2
    rw [hξj, map_add, map_smul, smul_eq_mul, hxst, if_pos rfl, mul_one, h2, add_zero]
  have hπξ : ∀ j : D.act, D.pi0 xst (ξ j) = η j := fun j => by
    rw [hξj, D.pi0_add, D.pi0_smul, D.pi0_xst hxst, smul_zero, zero_add,
      D.pi0_of_mem_X0 xst (hηX0 j)]
  have hφc : ∀ j : D.act, D.phiStar j c = ζ j := fun j => by
    have h2 : D.phiStar j z = 0 := hzX0 j j.2
    simp only [hcdef, map_add, map_sum, map_smul, smul_eq_mul, hxst, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, h2, add_zero]
  have hπc : D.pi0 xst c = z := by
    rw [hcdef, D.pi0_add, D.pi0_of_mem_X0 xst hzX0]
    have : D.pi0 xst (∑ j : D.act, ζ j • xst j) = 0 := by
      have e : ∀ s : Finset D.act, D.pi0 xst (∑ j ∈ s, ζ j • xst j) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Nondeg.pi0]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, D.pi0_add, D.pi0_smul, D.pi0_xst hxst, smul_zero, zero_add, ih]
      exact e Finset.univ
    rw [this, zero_add]
  refine ⟨ξ, c, fun k => ?_, fun y => ?_, fun k hk => ?_⟩
  · by_cases hk : k ∈ D.act
    · have h1 := hφξ ⟨k, hk⟩
      have h2 := hπξ ⟨k, hk⟩
      rw [Nondeg.Mstar, if_pos hk]
      simp only at h1 h2
      rw [h1, h2, ← D.B_eq]
      have := hζsq ⟨k, hk⟩
      have := hηB ⟨k, hk⟩
      simp only at *
      nlinarith
    · rw [Nondeg.Mstar, if_neg hk]
      exact (hP.θ_pos k).le
  · -- the equations
    have hπy := D.pi0_mem_X0 hxst y
    have hn := hD.projB_normal hP hz hπy
    rw [← Finset.sum_subset (Finset.subset_univ D.act) (fun i _ hi => by
      rw [Nondeg.Mstar, if_neg hi]), ← Finset.sum_subset (Finset.subset_univ D.act)
      (fun i _ hi => by rw [Nondeg.Mstar, if_neg hi])]
    rw [← Finset.sum_coe_sort D.act, ← Finset.sum_coe_sort D.act]
    have e : ∀ j : D.act, D.Mstar xst j c y = ζ j * D.phiStar j y +
        D.Bb j (P.G j z) (P.G j (D.pi0 xst y)) := fun j => by
      rw [Nondeg.Mstar, if_pos j.2, hφc, hπc]
    have e' : ∀ j : D.act, D.Mstar xst j (ξ j) y = ζ j * D.phiStar j y +
        D.Bb j (w j) (P.G j (D.pi0 xst y)) := fun j => by
      rw [Nondeg.Mstar, if_pos j.2, hφξ, hπξ, hηrep j _ hπy]
    simp only [e, e', Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_coe_sort D.act (fun j => D.Bb j (P.G j z) (P.G j (D.pi0 xst y))),
      Finset.sum_coe_sort D.act (fun j => D.Bb j (w j) (P.G j (D.pi0 xst y)))]
    simp only [D.Bb_sub_left, Finset.sum_sub_distrib] at hn
    linarith
  · have h1 := hφc ⟨k, hk⟩
    have hθ := hP.θ_pos k
    rw [Nondeg.Mstar, if_pos hk]
    simp only at h1
    rw [h1, hπc, ← D.B_eq]
    have := hζsq ⟨k, hk⟩
    simp only at this
    field_simp
    nlinarith [this]

/-! ### From the projection to the rescaled forms -/

lemma Nondeg.Mstar_add_left (D : P.Nondeg) (xst : D.act → X) (k : Fin P.n) (x x' y : X) :
    D.Mstar xst k (x + x') y = D.Mstar xst k x y + D.Mstar xst k x' y := by
  unfold Nondeg.Mstar
  split_ifs
  · rw [map_add, D.pi0_add, map_add, D.Bb_add_left]; ring
  · ring

lemma Nondeg.Mstar_smul_left (D : P.Nondeg) (xst : D.act → X) (k : Fin P.n) (c : ℝ) (x y : X) :
    D.Mstar xst k (c • x) y = c * D.Mstar xst k x y := by
  unfold Nondeg.Mstar
  split_ifs
  · rw [map_smul, D.pi0_smul, map_smul, D.Bb_smul_left, smul_eq_mul]; ring
  · ring

/-- The normal equations of the projection, in the rescaled forms. -/
lemma Nondeg.normal_rescaled (hP : P.Standing) (D : P.Nondeg) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (xst : D.act → X) {μ : ℝ} (hμ : 0 < μ)
    {v : P.Y} {z c : X} (hz : P.IsProjW (P.H (P.u (xc μ))) v z) (hc : D.Smu xc xst μ c = z)
    (y : X) : ∑ k, D.Mt xc xst μ k c y =
      ∑ k, μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (v k))
        (P.G k (D.Smu xc xst μ y)) := by
  have hW := hP.posDef_u (hxc μ hμ).1
  have h := (isProjW_iff' hP.θ_pos hW v z).1 hz (D.Smu xc xst μ y)
  simp only [ConicProgram.H, map_sub, inner_sub_left, mul_sub, Finset.sum_sub_distrib] at h
  have e : ∑ k, D.Mt xc xst μ k c y =
      μ * ∑ k, P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k z))
        (P.G k (D.Smu xc xst μ y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nondeg.Mt, hc]; ring
  rw [e, sub_eq_zero.1 h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The pairing with a field of norm `‖v‖_{H,∞}` is dominated by the rescaled form. -/
lemma Nondeg.pairing_sq_le (hP : P.Standing) (D : P.Nondeg) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (xst : D.act → X) {μ : ℝ} (hμ : 0 < μ)
    (v : P.Y) (k : Fin P.n) (y : X) :
    (μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (v k)) (P.G k (D.Smu xc xst μ y))) ^ 2 ≤
      μ * P.wMax (P.H (P.u (xc μ))) v ^ 2 * (P.θ k * D.Mt xc xst μ k y y) := by
  have hW := hP.posDef_u (hxc μ hμ).1 k
  have h := abs_inner_le_wNorm hW (v k) (P.G k (D.Smu xc xst μ y))
  have hv := wNorm_le_wMax (P.H (P.u (xc μ))) v k
  have hy := wNorm_sq hW (P.G k (D.Smu xc xst μ y))
  simp only [ConicProgram.H] at h hv hy
  have h0 : 0 ≤ wNorm (hessOp (P.F k) (P.u (xc μ) k)) (v k) := wNorm_nonneg _ _
  have h1 : 0 ≤ wNorm (hessOp (P.F k) (P.u (xc μ) k)) (P.G k (D.Smu xc xst μ y)) :=
    wNorm_nonneg _ _
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at h2
  have h3 : wNorm (hessOp (P.F k) (P.u (xc μ) k)) (v k) ^ 2 ≤
      P.wMax (P.H (P.u (xc μ))) v ^ 2 := pow_le_pow_left₀ h0 hv 2
  have hθ := hP.θ_pos k
  unfold Nondeg.Mt
  rw [← hy]
  have h4 := mul_le_mul h3 (le_refl (wNorm (hessOp (P.F k) (P.u (xc μ) k))
    (P.G k (D.Smu xc xst μ y)) ^ 2)) (sq_nonneg _) (sq_nonneg _)
  have hμθ : 0 ≤ μ * P.θ k := (mul_pos hμ hθ).le
  calc (μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (v k))
        (P.G k (D.Smu xc xst μ y))) ^ 2
      = (μ * P.θ k) ^ 2 * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (v k))
        (P.G k (D.Smu xc xst μ y)) ^ 2 := by ring
    _ ≤ (μ * P.θ k) ^ 2 * (P.wMax (P.H (P.u (xc μ))) v ^ 2 *
        wNorm (hessOp (P.F k) (P.u (xc μ) k)) (P.G k (D.Smu xc xst μ y)) ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg _)
    _ = _ := by ring

/-- A violation of the bound `L` gives a large rescaled value at some node. -/
lemma Nondeg.viol_rescaled (hP : P.Standing) (D : P.Nondeg) {xc : ℝ → X}
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (xst : D.act → X) {μ : ℝ} (hμ : 0 < μ)
    {v : P.Y} {z c : X} {L : ℝ} (hL : 0 ≤ L) (hc : D.Smu xc xst μ c = z)
    (hv : 0 < P.wMax (P.H (P.u (xc μ))) v)
    (hviol : L * P.wMax (P.H (P.u (xc μ))) v < P.wMax (P.H (P.u (xc μ))) (P.Gv z)) :
    ∃ k, L ^ 2 * P.θ k < D.Mt xc xst μ k
      ((Real.sqrt μ * P.wMax (P.H (P.u (xc μ))) v)⁻¹ • c)
      ((Real.sqrt μ * P.wMax (P.H (P.u (xc μ))) v)⁻¹ • c) := by
  set a := P.wMax (P.H (P.u (xc μ))) v with ha
  have hex : ∃ k, L * a < wNorm (P.H (P.u (xc μ)) k) (P.Gv z k) := by
    by_contra hall
    push_neg at hall
    exact absurd (wMax_le' (mul_nonneg hL hv.le) hall) (not_le.2 hviol)
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_⟩
  have hW := hP.posDef_u (hxc μ hμ).1 k
  have hsq := wNorm_sq hW (P.Gv z k)
  have h1 : (L * a) ^ 2 < wNorm (P.H (P.u (xc μ)) k) (P.Gv z k) ^ 2 :=
    pow_lt_pow_left₀ hk (mul_nonneg hL hv.le) two_ne_zero
  rw [hsq] at h1
  simp only [ConicProgram.H, ConicProgram.Gv] at h1
  have hθ := hP.θ_pos k
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  rw [D.Mt_smul_left, D.Mt_smul_right]
  unfold Nondeg.Mt
  rw [hc]
  have hs : (Real.sqrt μ * a)⁻¹ * ((Real.sqrt μ * a)⁻¹ *
      (μ * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k z)) (P.G k z))) =
      P.θ k * (inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k z)) (P.G k z) / a ^ 2) := by
    have : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    field_simp
    rw [this]
  rw [hs]
  have h2 : L ^ 2 < inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k z)) (P.G k z) / a ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hv 2)]
    calc L ^ 2 * a ^ 2 = (L * a) ^ 2 := by ring
      _ < _ := h1
  nlinarith

lemma exists_seq_of_frequently {p : ℝ → Prop} (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), p μ) :
    ∃ μs : ℕ → ℝ, Tendsto μs atTop (𝓝[>] 0) ∧ ∀ n, p (μs n) := by
  have : ∀ n : ℕ, ∃ μ, μ ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∧ p μ := fun n => by
    obtain ⟨μ, h1, h2⟩ := (h.and_eventually
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))).exists
    exact ⟨μ, h2, h1⟩
  choose μs hμs hp using this
  refine ⟨μs, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hμs n).1⟩, hp⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hμs n).1.le) (fun n => (hμs n).2.le)

lemma Nondeg.Mstar_smul_right (D : P.Nondeg) (xst : D.act → X) (k : Fin P.n) (c : ℝ) (x y : X) :
    D.Mstar xst k x (c • y) = c * D.Mstar xst k x y := by
  unfold Nondeg.Mstar
  split_ifs
  · rw [map_smul, D.pi0_smul, map_smul, D.Bb_smul_right, smul_eq_mul]; ring
  · ring

/-- The rescaled pairing functional `y ↦ a ⟨W v, G_k S(μ) y⟩`. -/
def Nondeg.ell (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (k : Fin P.n)
    (b : EuclideanSpace ℝ (Fin (P.N k))) (a : ℝ) : X →L[ℝ] ℝ :=
  a • ((innerSL ℝ b).comp ((P.G k).comp (LinearMap.toContinuousLinearMap (D.SmuLin xc xst μ))))

lemma Nondeg.ell_apply (D : P.Nondeg) (xc : ℝ → X) (xst : D.act → X) (μ : ℝ) (k : Fin P.n)
    (b : EuclideanSpace ℝ (Fin (P.N k))) (a : ℝ) (y : X) :
    D.ell xc xst μ k b a y = a * inner ℝ b (P.G k (D.Smu xc xst μ y)) := by
  simp [Nondeg.ell, Nondeg.SmuLin]

/-- Under Assumption `a:nondeg`, a nontrivial space has active nodes (by (c)). -/
lemma IsNondeg.act_nonempty [Nontrivial X] {D : P.Nondeg} (hD : P.IsNondeg D) :
    D.act.Nonempty := by
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty] at hA
  obtain ⟨x, hx0⟩ := exists_ne (0 : X)
  have hX0 : x ∈ D.X0 := fun k hk => by rw [hA] at hk; exact absurd hk (Finset.notMem_empty k)
  have := hD.2.2.2.2.2.2 x hX0 hx0
  rw [hA, Finset.sum_empty] at this
  exact lt_irrefl 0 this

/-- **Theorem `t:layered`, the limit:** `Λ_∞(u(μ)) → Λ₀` as `μ → 0`. -/
theorem IsNondeg.stab_tendsto [Nontrivial X] (hP : P.Standing) {D : P.Nondeg}
    (hD : P.IsNondeg D) (xc : ℝ → X) (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) :
    Tendsto (fun μ => P.stab (P.u (xc μ))) (𝓝[>] 0) (𝓝 D.lamZero) := by
  have hA : D.act.Nonempty := hD.act_nonempty
  -- Lemma `l:nondeg`
  have hpu : ∀ x, P.IsSolution x → x = D.xs := fun x hx => hD.primal_unique hP hx
  have hdu : ∀ l, P.IsDualSolution l → l = D.ls := fun l hl => hD.dual_unique hP hl
  have hx := central_tendsto_primal hP hD.1 hpu xc hxc
  have hl := central_tendsto_dual hP hD.1 hD.2.1 hdu xc hxc
  have hτ : ∀ k ∈ D.act, Tendsto (fun μ => D.tauMu xc μ k) (𝓝[>] 0) (𝓝 (D.τ k)) :=
    fun k hk => tau_tendsto hP hD xc hxc hx hl hk
  -- the dual family and the uniform properties of the rescaled forms
  obtain ⟨xst, hxst⟩ := exists_dual_family (φ := fun k : D.act => D.phiStar k) hD.2.2.2.2.2.1
  obtain ⟨κ, hκ, hcoer⟩ := hD.coercive hP hxc hx hτ hxst
  obtain ⟨CM, hCM⟩ := hD.Mt_bound hP hxc hx hτ hxst
  have hbij := hD.Smu_bijective hP hxc hx hτ hxst
  have hθm := hP.θmin_pos
  have hL1 := hD.one_le_lamZero hP hA
  have hgood : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧
      (∀ x, κ * ‖x‖ ^ 2 ≤ ∑ k, D.Mt xc xst μ k x x) ∧
      (∀ k x, D.Mt xc xst μ k x x ≤ CM * ‖x‖ ^ 2) ∧ Function.Bijective (D.SmuLin xc xst μ) :=
    eventually_mem_nhdsWithin.and (hcoer.and (hCM.and hbij))
  have hCM0 : 0 ≤ CM := by
    obtain ⟨μ, hμ, -, hb, -⟩ := hgood.exists
    obtain ⟨x, hx0⟩ := exists_ne (0 : X)
    have h1 := hb ⟨0, hP.pos⟩ x
    have h2 := D.Mt_nonneg hP hxc xst hμ ⟨0, hP.pos⟩ x
    have h3 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
    nlinarith
  -- the joint limits along a sequence
  have hseq : ∀ {μs : ℕ → ℝ}, Tendsto μs atTop (𝓝[>] 0) → ∀ {cs ds : ℕ → X} {cb db : X},
      Tendsto cs atTop (𝓝 cb) → Tendsto ds atTop (𝓝 db) → ∀ k,
        Tendsto (fun n => D.Mt xc xst (μs n) k (cs n) (ds n)) atTop (𝓝 (D.Mstar xst k cb db)) :=
    fun hμs _ _ _ _ hc hd k =>
      (hD.Mt_tendsto hP hxc hx hτ hxst k _ _).comp (hμs.prodMk (hc.prodMk hd))
  have hstab0 : ∀ μ, 0 ≤ P.stab (P.u (xc μ)) := fun μ => Real.sInf_nonneg fun _ h => h.1
  rw [tendsto_order]
  constructor
  · ------------------------------------------------------------------ the lower bound
    intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun μ => lt_of_lt_of_le ha0 (hstab0 μ)
    obtain ⟨r, hr, har⟩ := exists_lt_of_lt_csSup ⟨1, hD.one_mem_lamZeroSet hP hA⟩ ha
    obtain ⟨w, z, hw, hw1, hz, hrdef⟩ := hr
    have hr0 : 0 < r := lt_of_le_of_lt ha0 har
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (r - a) / (2 * r) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; apply div_pos <;> linarith
    have hδ1 : δ < 1 := by
      rw [hδ, div_lt_one (by linarith)]; linarith
    have hδr : a < (1 - δ) * r := by
      rw [hδ]; field_simp; nlinarith
    obtain ⟨ξ, cs, hξ, hcs, hval⟩ := hD.limit_lower hP hxst hw hw1 hz
    have hξμ : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ k,
        D.Mt xc xst μ k ((1 - δ) • ξ k) ((1 - δ) • ξ k) ≤ P.θ k := by
      refine Filter.eventually_all.2 fun k => ?_
      have h1 : Tendsto (fun μ => (1 - δ) ^ 2 * D.Mt xc xst μ k (ξ k) (ξ k)) (𝓝[>] 0)
          (𝓝 ((1 - δ) ^ 2 * D.Mstar xst k (ξ k) (ξ k))) := by
        refine Tendsto.const_mul _ ?_
        have h0 := hD.Mt_tendsto hP hxc hx hτ hxst k (ξ k) (ξ k)
        exact h0.comp (tendsto_id.prodMk (tendsto_const_nhds.prodMk tendsto_const_nhds))
      have h2 : (1 - δ) ^ 2 * D.Mstar xst k (ξ k) (ξ k) < P.θ k := by
        have hθ := hP.θ_pos k
        have : (1 - δ) ^ 2 < 1 := by nlinarith
        calc (1 - δ) ^ 2 * D.Mstar xst k (ξ k) (ξ k) ≤ (1 - δ) ^ 2 * P.θ k :=
              mul_le_mul_of_nonneg_left (hξ k) (sq_nonneg _)
          _ < P.θ k := by nlinarith
      filter_upwards [h1.eventually (gt_mem_nhds h2)] with μ hμ
      rw [D.Mt_smul_left, D.Mt_smul_right]
      nlinarith
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hbad := (hcon.and_eventually (hgood.and hξμ)).mono fun μ h =>
      (⟨h.2.1, h.2.2, le_of_not_gt h.1⟩ : _ ∧ _ ∧ P.stab (P.u (xc μ)) ≤ a)
    obtain ⟨μs, hμs, hps⟩ := exists_seq_of_frequently hbad
    -- the fields, their projections and their preimages
    have hW : ∀ n, ∀ k, IsPosDef (P.H (P.u (xc (μs n))) k) := fun n =>
      hP.posDef_u (hxc _ (hps n).1.1).1
    set v : ℕ → P.Y := fun n k => P.G k (D.Smu xc xst (μs n) ((1 - δ) • ξ k)) with hvdef
    choose zz hzz using fun n => exists_isProjW hP.θ_pos hP.injective (hW n) (v n)
    choose c hc using fun n => (hps n).1.2.2.2.2 (zz n)
    -- the normal equations
    have hN : ∀ n y, ∑ k, D.Mt xc xst (μs n) k (c n) y =
        ∑ k, D.Mt xc xst (μs n) k ((1 - δ) • ξ k) y := fun n y => by
      rw [D.normal_rescaled hP hxc xst (hps n).1.1 (hzz n) (hc n) y]
      rfl
    -- the values at the nodes are at most `a²`
    have hM2 : ∀ n k, D.Mt xc xst (μs n) k (c n) (c n) ≤ a ^ 2 * P.θ k := by
      intro n k
      have hμ := (hps n).1.1
      have hsμ : 0 < Real.sqrt (μs n) := Real.sqrt_pos.2 hμ
      have hvb : P.wMax (P.H (P.u (xc (μs n)))) (v n) ≤ 1 / Real.sqrt (μs n) := by
        refine wMax_le' (by positivity) fun j => ?_
        have hθj := hP.θ_pos j
        have h1 := (hps n).2.1 j
        have h2 := wNorm_sq (hW n j) (v n j)
        have hb : 0 ≤ 1 / Real.sqrt (μs n) := by positivity
        apply le_of_sq_le_sq_of_nonneg hb
        rw [h2, div_pow, one_pow, Real.sq_sqrt hμ.le]
        simp only [hvdef, ConicProgram.H]
        unfold Nondeg.Mt at h1
        rw [le_div_iff₀ hμ]
        nlinarith
      have hval1 := stabBoundW_stabW hP.θ_pos (hW n) (v n) (zz n) (hzz n)
      have hs := (hps n).2.2
      have hGz : P.wMax (P.H (P.u (xc (μs n)))) (P.Gv (zz n)) ≤ a / Real.sqrt (μs n) := by
        calc P.wMax (P.H (P.u (xc (μs n)))) (P.Gv (zz n))
            ≤ P.stab (P.u (xc (μs n))) * P.wMax (P.H (P.u (xc (μs n)))) (v n) := hval1
          _ ≤ a * (1 / Real.sqrt (μs n)) :=
              mul_le_mul hs hvb (wMax_nonneg _ _) ha0
          _ = a / Real.sqrt (μs n) := by ring
      have hk := (wNorm_le_wMax (P.H (P.u (xc (μs n)))) (P.Gv (zz n)) k).trans hGz
      have hk2 := pow_le_pow_left₀ (wNorm_nonneg _ _) hk 2
      rw [wNorm_sq (hW n k), div_pow, Real.sq_sqrt hμ.le] at hk2
      simp only [ConicProgram.H, ConicProgram.Gv] at hk2
      unfold Nondeg.Mt
      have hcz : D.Smu xc xst (μs n) (c n) = zz n := hc n
      rw [hcz]
      rw [le_div_iff₀ hμ] at hk2
      have hθ := hP.θ_pos k
      nlinarith
    -- boundedness of the preimages
    have hM3 : ∀ n, ‖c n‖ ≤ (∑ k, Real.sqrt (P.θ k * CM)) / κ := by
      intro n
      have hμ := (hps n).1.1
      have h1 := (hps n).1.2.1 (c n)
      have h2 : ∀ k, D.Mt xc xst (μs n) k ((1 - δ) • ξ k) (c n) ≤
          Real.sqrt (P.θ k * CM) * ‖c n‖ := by
        intro k
        have hcs := D.Mt_sq_le hP hxc xst hμ k ((1 - δ) • ξ k) (c n)
        have hb1 := (hps n).2.1 k
        have hb2 := (hps n).1.2.2.1 k (c n)
        have hn1 := D.Mt_nonneg hP hxc xst hμ k ((1 - δ) • ξ k)
        have hn2 := D.Mt_nonneg hP hxc xst hμ k (c n)
        have hθ := hP.θ_pos k
        have h3 : D.Mt xc xst (μs n) k ((1 - δ) • ξ k) (c n) ^ 2 ≤
            (Real.sqrt (P.θ k * CM) * ‖c n‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hθ.le hCM0)]
          calc _ ≤ _ := hcs
            _ ≤ P.θ k * (CM * ‖c n‖ ^ 2) := mul_le_mul hb1 hb2 hn2 hθ.le
            _ = _ := by ring
        exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
      have h3 : ∑ k, D.Mt xc xst (μs n) k (c n) (c n) ≤
          (∑ k, Real.sqrt (P.θ k * CM)) * ‖c n‖ := by
        rw [hN n (c n), Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => h2 k
      rw [le_div_iff₀ hκ]
      have hc0 := norm_nonneg (c n)
      rcases hc0.lt_or_eq with hpos | hzero
      · have := h1.trans h3
        nlinarith
      · rw [← hzero, zero_mul]
        exact Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    -- a convergent subsequence
    obtain ⟨cb, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : X)
      ((∑ k, Real.sqrt (P.θ k * CM)) / κ)).tendsto_subseq
      (x := c) fun n => by rw [mem_closedBall_zero_iff]; exact hM3 n
    have hμψ : Tendsto (μs ∘ ψ) atTop (𝓝[>] 0) := hμs.comp hψ.tendsto_atTop
    -- the limit equation forces `cb = (1 - δ) cs`
    have hlimeq : ∀ y, ∑ k, D.Mstar xst k cb y = ∑ k, D.Mstar xst k ((1 - δ) • cs) y := by
      intro y
      have h1 : Tendsto (fun n => ∑ k, D.Mt xc xst (μs (ψ n)) k (c (ψ n)) y) atTop
          (𝓝 (∑ k, D.Mstar xst k cb y)) :=
        tendsto_finsetSum _ fun k _ => hseq hμψ hlim tendsto_const_nhds k
      have h2 : Tendsto (fun n => ∑ k, D.Mt xc xst (μs (ψ n)) k ((1 - δ) • ξ k) y) atTop
          (𝓝 (∑ k, D.Mstar xst k ((1 - δ) • ξ k) y)) :=
        tendsto_finsetSum _ fun k _ => hseq hμψ tendsto_const_nhds tendsto_const_nhds k
      have h3 : (fun n => ∑ k, D.Mt xc xst (μs (ψ n)) k (c (ψ n)) y) =
          fun n => ∑ k, D.Mt xc xst (μs (ψ n)) k ((1 - δ) • ξ k) y := funext fun n => hN _ y
      rw [h3] at h1
      rw [tendsto_nhds_unique h1 h2]
      simp only [D.Mstar_smul_left, ← Finset.mul_sum, hcs y]
    have hcb : cb = (1 - δ) • cs := by
      by_contra hne
      have hd : cb - (1 - δ) • cs ≠ 0 := sub_ne_zero.2 hne
      have hpos := hD.Mstar_pos hP hxst hd
      have h0 : ∑ k, D.Mstar xst k (cb - (1 - δ) • cs) (cb - (1 - δ) • cs) = 0 := by
        have e : ∀ k, D.Mstar xst k (cb - (1 - δ) • cs) (cb - (1 - δ) • cs) =
            D.Mstar xst k cb (cb - (1 - δ) • cs) -
              D.Mstar xst k ((1 - δ) • cs) (cb - (1 - δ) • cs) := fun k => by
          rw [sub_eq_add_neg, D.Mstar_add_left, ← neg_one_smul ℝ ((1 - δ) • cs),
            D.Mstar_smul_left]
          ring
        simp only [e, Finset.sum_sub_distrib, hlimeq, sub_self]
      linarith
    -- the limit of the values
    have hfin : ∀ k ∈ D.act, Real.sqrt (1 - D.B k (w k) / P.θ k + D.B k (P.G k z) / P.θ k) ≤
        a / (1 - δ) := by
      intro k hk
      have hθ := hP.θ_pos k
      have h1 : Tendsto (fun n => D.Mt xc xst (μs (ψ n)) k (c (ψ n)) (c (ψ n))) atTop
          (𝓝 (D.Mstar xst k cb cb)) := hseq hμψ hlim hlim k
      have h2 : D.Mstar xst k cb cb ≤ a ^ 2 * P.θ k :=
        le_of_tendsto' h1 fun n => hM2 (ψ n) k
      rw [hcb, D.Mstar_smul_left, D.Mstar_smul_right, hval k hk] at h2
      set g := 1 - D.B k (w k) / P.θ k + D.B k (P.G k z) / P.θ k with hg
      have h3 : (1 - δ) ^ 2 * g ≤ a ^ 2 := by
        have : (1 - δ) * ((1 - δ) * (P.θ k * g)) = P.θ k * ((1 - δ) ^ 2 * g) := by ring
        rw [this] at h2
        nlinarith
      have h4 : (1 - δ) * Real.sqrt g ≤ a := by
        rcases le_or_gt g 0 with hg0 | hg0
        · rw [Real.sqrt_eq_zero'.2 hg0, mul_zero]; exact ha0
        · have h5 : ((1 - δ) * Real.sqrt g) ^ 2 ≤ a ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hg0.le]; exact h3
          exact abs_le_of_sq_le_sq' h5 ha0 |>.2
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hrle : r ≤ a / (1 - δ) := by
      rw [hrdef]
      exact biSup_fin_le (div_nonneg ha0 (by linarith)) hfin
    rw [le_div_iff₀ (by linarith)] at hrle
    linarith
  · ------------------------------------------------------------------ the upper bound
    intro b hb
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨L', hL'⟩ : ∃ L', L' = (D.lamZero + b) / 2 := ⟨_, rfl⟩
    have hL'1 : D.lamZero < L' := by rw [hL']; linarith
    have hL'2 : L' < b := by rw [hL']; linarith
    have hL'0 : 0 ≤ L' := by linarith
    have hbad : ∃ᶠ μ in 𝓝[>] (0 : ℝ), ∃ v z, ((0 < μ ∧
        (∀ x, κ * ‖x‖ ^ 2 ≤ ∑ k, D.Mt xc xst μ k x x) ∧
        (∀ k x, D.Mt xc xst μ k x x ≤ CM * ‖x‖ ^ 2) ∧ Function.Bijective (D.SmuLin xc xst μ)) ∧
        P.IsProjW (P.H (P.u (xc μ))) v z ∧
        L' * P.wMax (P.H (P.u (xc μ))) v < P.wMax (P.H (P.u (xc μ))) (P.Gv z)) := by
      refine (hcon.and_eventually hgood).mono fun μ ⟨hnot, hg⟩ => ?_
      by_contra hall
      push_neg at hall
      apply hnot
      have hvalid : P.StabBoundW (P.H (P.u (xc μ))) L' := fun v z hz => hall v z hg hz
      have := csInf_le (⟨0, fun _ h => h.1⟩ :
        BddBelow {L | 0 ≤ L ∧ P.StabBoundW (P.H (P.u (xc μ))) L}) ⟨hL'0, hvalid⟩
      exact lt_of_le_of_lt this hL'2
    obtain ⟨μs, hμs, hps⟩ := exists_seq_of_frequently hbad
    choose v zz hg hzz hviol using hps
    have hW : ∀ n, ∀ k, IsPosDef (P.H (P.u (xc (μs n))) k) := fun n =>
      hP.posDef_u (hxc _ (hg n).1).1
    have hvpos : ∀ n, 0 < P.wMax (P.H (P.u (xc (μs n)))) (v n) := by
      intro n
      rcases (wMax_nonneg (P.H (P.u (xc (μs n)))) (v n)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 := stabBoundW_crude hP.θ_pos (hW n) (v n) (zz n) (hzz n)
        have h2 := hviol n
        rw [← h, mul_zero] at h1 h2
        linarith
    choose c' hc' using fun n => (hg n).2.2.2.2 (zz n)
    set sc : ℕ → ℝ := fun n => Real.sqrt (μs n) * P.wMax (P.H (P.u (xc (μs n)))) (v n) with hsc
    have hscpos : ∀ n, 0 < sc n := fun n => mul_pos (Real.sqrt_pos.2 (hg n).1) (hvpos n)
    set c : ℕ → X := fun n => (sc n)⁻¹ • c' n with hcdef
    set ℓ : ℕ → Fin P.n → X →L[ℝ] ℝ := fun n k =>
      D.ell xc xst (μs n) k (hessOp (P.F k) (P.u (xc (μs n)) k) (v n k)) (μs n * P.θ k / sc n)
      with hℓdef
    -- the normal equations
    have hN : ∀ n y, ∑ k, D.Mt xc xst (μs n) k (c n) y = ∑ k, ℓ n k y := by
      intro n y
      have h := D.normal_rescaled hP hxc xst (hg n).1 (hzz n) (hc' n) y
      have e1 : ∑ k, D.Mt xc xst (μs n) k (c n) y =
          (sc n)⁻¹ * ∑ k, D.Mt xc xst (μs n) k (c' n) y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => D.Mt_smul_left xc xst (μs n) k _ _ _
      rw [e1, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hℓdef, D.ell_apply]
      field_simp
    -- domination
    have hdom : ∀ n k y, ℓ n k y ^ 2 ≤ P.θ k * D.Mt xc xst (μs n) k y y := by
      intro n k y
      have hμ := (hg n).1
      have h := D.pairing_sq_le hP hxc xst hμ (v n) k y
      simp only [hℓdef, D.ell_apply]
      have e : (μs n * P.θ k / sc n * inner ℝ (hessOp (P.F k) (P.u (xc (μs n)) k) (v n k))
          (P.G k (D.Smu xc xst (μs n) y))) ^ 2 =
          (μs n * P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc (μs n)) k) (v n k))
          (P.G k (D.Smu xc xst (μs n) y))) ^ 2 / sc n ^ 2 := by
        field_simp
      rw [e, div_le_iff₀ (pow_pos (hscpos n) 2)]
      have e2 : sc n ^ 2 = μs n * P.wMax (P.H (P.u (xc (μs n)))) (v n) ^ 2 := by
        simp only [hsc, mul_pow, Real.sq_sqrt hμ.le]
      rw [e2]
      linarith
    -- the violation
    have hV : ∀ n, ∃ k, L' ^ 2 * P.θ k < D.Mt xc xst (μs n) k (c n) (c n) := fun n =>
      D.viol_rescaled hP hxc xst (hg n).1 hL'0 (hc' n) (hvpos n) (hviol n)
    -- the bounds
    have hℓb : ∀ n k, ‖ℓ n k‖ ≤ Real.sqrt (P.θ k * CM) := by
      intro n k
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
      have h1 := hdom n k y
      have h2 := (hg n).2.2.1 k y
      have hθ := hP.θ_pos k
      have h3 : ℓ n k y ^ 2 ≤ (Real.sqrt (P.θ k * CM) * ‖y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hθ.le hCM0)]
        nlinarith
      rw [Real.norm_eq_abs]
      exact abs_le.2 (abs_le_of_sq_le_sq' h3 (by positivity))
    have hcb : ∀ n, ‖c n‖ ≤ (∑ k, Real.sqrt (P.θ k * CM)) / κ := by
      intro n
      have h1 := (hg n).2.1 (c n)
      have h3 : ∑ k, D.Mt xc xst (μs n) k (c n) (c n) ≤
          (∑ k, Real.sqrt (P.θ k * CM)) * ‖c n‖ := by
        rw [hN n (c n), Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        exact (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hℓb n k) (norm_nonneg _)))
      rw [le_div_iff₀ hκ]
      have hc0 := norm_nonneg (c n)
      rcases hc0.lt_or_eq with hpos | hzero
      · have := h1.trans h3
        nlinarith
      · rw [← hzero, zero_mul]
        exact Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    -- a convergent subsequence of the pairs
    set R₁ := ∑ k, Real.sqrt (P.θ k * CM) + (∑ k, Real.sqrt (P.θ k * CM)) / κ with hR₁
    have hmem : ∀ n, (ℓ n, c n) ∈ Metric.closedBall (0 : (Fin P.n → X →L[ℝ] ℝ) × X) R₁ := by
      intro n
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      have hs0 : 0 ≤ ∑ k, Real.sqrt (P.θ k * CM) := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
      have hc0 : 0 ≤ (∑ k, Real.sqrt (P.θ k * CM)) / κ := div_nonneg hs0 hκ.le
      refine max_le ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
        have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
          Real.sqrt_nonneg (P.θ j * CM)) (Finset.mem_univ k)
        linarith [hℓb n k]
      · linarith [hcb n]
    obtain ⟨⟨ℓs, cb⟩, -, ψ, hψ, hlim⟩ :=
      (isCompact_closedBall (0 : (Fin P.n → X →L[ℝ] ℝ) × X) R₁).tendsto_subseq hmem
    have hμψ : Tendsto (μs ∘ ψ) atTop (𝓝[>] 0) := hμs.comp hψ.tendsto_atTop
    have hℓlim : ∀ k y, Tendsto (fun n => ℓ (ψ n) k y) atTop (𝓝 (ℓs k y)) := fun k y => by
      have h1 : Tendsto (fun n => ℓ (ψ n)) atTop (𝓝 ℓs) := (continuous_fst.tendsto _).comp hlim
      have h2 := (continuous_apply k).tendsto ℓs |>.comp h1
      exact tendsto_clm_apply h2 tendsto_const_nhds
    have hclim : Tendsto (fun n => c (ψ n)) atTop (𝓝 cb) := (continuous_snd.tendsto _).comp hlim
    -- the limit relations
    have hL1' : ∀ k y, ℓs k y ^ 2 ≤ P.θ k * D.Mstar xst k y y := fun k y =>
      le_of_tendsto_of_tendsto' ((hℓlim k y).pow 2)
        ((hseq hμψ tendsto_const_nhds tendsto_const_nhds k).const_mul _) fun n => hdom (ψ n) k y
    have hL2 : ∀ y, ∑ k, D.Mstar xst k cb y = ∑ k, ℓs k y := fun y => by
      have h1 : Tendsto (fun n => ∑ k, D.Mt xc xst (μs (ψ n)) k (c (ψ n)) y) atTop
          (𝓝 (∑ k, D.Mstar xst k cb y)) :=
        tendsto_finsetSum _ fun k _ => hseq hμψ hclim tendsto_const_nhds k
      have h2 : Tendsto (fun n => ∑ k, ℓ (ψ n) k y) atTop (𝓝 (∑ k, ℓs k y)) :=
        tendsto_finsetSum _ fun k _ => hℓlim k y
      have h3 : (fun n => ∑ k, D.Mt xc xst (μs (ψ n)) k (c (ψ n)) y) =
          fun n => ∑ k, ℓ (ψ n) k y := funext fun n => hN _ y
      rw [h3] at h1
      exact tendsto_nhds_unique h1 h2
    have hup := fun k => hD.limit_upper hP hA hxst ℓs hL1' cb hL2 k
    -- the contradiction
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (L' ^ 2 - D.lamZero ^ 2) * P.θmin := ⟨_, rfl⟩
    have hεpos : 0 < ε := by
      rw [hε]; apply mul_pos _ hθm; nlinarith
    have hev : ∀ᶠ n in atTop, ∀ k, D.Mt xc xst (μs (ψ n)) k (c (ψ n)) (c (ψ n)) <
        D.Mstar xst k cb cb + ε :=
      Filter.eventually_all.2 fun k =>
        (hseq hμψ hclim hclim k).eventually (gt_mem_nhds (by linarith))
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨k, hk⟩ := hV (ψ n)
    have h1 := hn k
    have h2 := hup k
    have h3 : ε ≤ (L' ^ 2 - D.lamZero ^ 2) * P.θ k := by
      rw [hε]
      exact mul_le_mul_of_nonneg_left (hP.θmin_le k) (by nlinarith)
    nlinarith

end ConicProgram

end IPM
