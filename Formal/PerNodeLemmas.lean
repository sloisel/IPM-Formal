module

public import Formal.Continuation
public import Formal.AvgHess
public import Formal.CentralBasics
public import Formal.CentralPath

/-!
# The per-node analysis: Lemmas 4.2 to 4.10 (Sections 4.1 and 4.2)
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-! ### Helpers -/

section Helpers

variable {P : ConicProgram X}

lemma sqrt_le_self_of_one_le {t : ℝ} (ht : 1 ≤ t) : Real.sqrt t ≤ t :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- `cᵀx + ⟨a, λ⟩ = ⟨λ, u⟩` when `Gᵀλ = c`. -/
lemma gap_eq_of_dualEq {l : P.Y} (hl : P.DualEq l) (x : X) :
    P.c x + P.dualVal l = P.gap x l := by
  unfold gap dualVal
  rw [← hl x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [u, inner_add_right, real_inner_comm (P.a k)]

/-- Weak duality. -/
lemma weak_duality {l : P.Y} (hl : P.DualEq l) (hlK : ∀ k, l k ∈ dualCone (P.K k)) {x' : X}
    (hx' : P.Feasible x') : 0 ≤ P.c x' + P.dualVal l := by
  rw [gap_eq_of_dualEq hl]
  exact Finset.sum_nonneg fun k _ => hlK k _ (hx' k)

/-- `⟨λ_k, u_k⟩ = θ_k μ (⟨ψ_k, u_k⟩ + ϑ_k)`. -/
lemma inner_l_u (hP : P.Standing) {x : X} (hx : P.Interior x) (l : P.Y) {μ : ℝ} (hμ : μ ≠ 0)
    (k : Fin P.n) :
    inner ℝ (l k) (P.u x k) = P.θ k * μ * (inner ℝ (P.resid x l μ k) (P.u x k) + P.ϑ k) := by
  obtain ⟨-, h2, -, -⟩ := barrier_homogeneity (hP.cone k) (hP.barrier k) (hx k)
  simp only [resid, inner_add_left, real_inner_smul_left, h2]
  have hθ : P.θ k ≠ 0 := (hP.θ_pos k).ne'
  field_simp
  ring

/-- `|⟨ψ_k, u_k⟩| ≤ π_k √ϑ_k`. -/
lemma abs_inner_resid_u (hP : P.Standing) {x : X} (hx : P.Interior x) (l : P.Y) (μ : ℝ)
    (k : Fin P.n) :
    |inner ℝ (P.resid x l μ k) (P.u x k)| ≤ P.prox x l μ k * Real.sqrt (P.ϑ k) := by
  have h := abs_inner_le_wDualNorm_mul (hP.posDef_u hx k) (P.resid x l μ k) (P.u x k)
  obtain ⟨-, -, -, h4⟩ := barrier_homogeneity (hP.cone k) (hP.barrier k) (hx k)
  exact h.trans_eq (by rw [← h4]; rfl)

lemma prox_nonneg (hP : P.Standing) {x : X} (hx : P.Interior x) (l : P.Y) (μ : ℝ)
    (k : Fin P.n) : 0 ≤ P.prox x l μ k :=
  wDualNorm_nonneg (hP.posDef_u hx k) _

lemma prox_le_proxInf (hP : P.Standing) (x : X) (l : P.Y) (μ : ℝ) (k : Fin P.n) :
    P.prox x l μ k ≤ P.proxInf x l μ :=
  le_ciSup (Set.finite_range _).bddAbove k

lemma proxInf_le (hP : P.Standing) {x : X} {l : P.Y} {μ b : ℝ} (h : ∀ k, P.prox x l μ k ≤ b) :
    P.proxInf x l μ ≤ b := by
  have := hP.nonempty
  exact ciSup_le h

/-- The residual at the reduced target. -/
lemma resid_reduce (x : X) (l : P.Y) {μ α : ℝ} (hμ : μ ≠ 0) (hα1 : α ≠ 1) (k : Fin P.n)
    (hθ : P.θ k ≠ 0) :
    P.resid x l ((1 - α) * μ) k =
      (1 - α)⁻¹ • P.resid x l μ k - (α / (1 - α)) • gradient (P.F k) (P.u x k) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
  have e1 : (P.θ k * ((1 - α) * μ))⁻¹ = (1 - α)⁻¹ * (P.θ k * μ)⁻¹ := by
    rw [mul_left_comm, mul_inv]
  have e2 : (1 - α)⁻¹ - α / (1 - α) = 1 := by field_simp
  simp only [resid]
  calc (P.θ k * ((1 - α) * μ))⁻¹ • l k + gradient (P.F k) (P.u x k)
      = ((1 - α)⁻¹ * (P.θ k * μ)⁻¹) • l k
        + ((1 - α)⁻¹ - α / (1 - α)) • gradient (P.F k) (P.u x k) := by rw [e1, e2, one_smul]
    _ = (1 - α)⁻¹ • ((P.θ k * μ)⁻¹ • l k + gradient (P.F k) (P.u x k))
        - (α / (1 - α)) • gradient (P.F k) (P.u x k) := by
        rw [smul_add, smul_smul, sub_smul]; abel

/-- `t ↦ t² / (1 - t)²` is nondecreasing on `[0, 1)`. -/
lemma sq_div_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a ^ 2 / (1 - a) ^ 2 ≤ b ^ 2 / (1 - b) ^ 2 := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - a := by linarith
  rw [← div_pow, ← div_pow]
  apply pow_le_pow_left₀ (div_nonneg ha h2.le)
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- One Newton step at a node: the new cone point is interior, and the nodal proximity of the
Newton pair is at most `r_k² / (1 - r_k)²`. -/
lemma newton_node (hP : P.Standing) {x d : X} (hx : P.Interior x) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin P.n) (hr : localNorm (P.F k) (P.u x k) (P.G k d) < 1) :
    P.u (x + d) k ∈ interior (P.K k) ∧
      P.prox (x + d) (P.newtonDual μ x d) μ k ≤
        localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 /
          (1 - localNorm (P.F k) (P.u x k) (P.G k d)) ^ 2 := by
  have hu : P.u (x + d) k = P.u x k + P.G k d := by
    simp only [u, map_add]; abel
  obtain ⟨hint, -, -, hdual⟩ := barrier_dikin (hP.cone k) (hP.barrier k) (hx k) hr
  have hrem := barrier_gradient_remainder (hP.cone k) (hP.barrier k) (hx k) hr
  set r := localNorm (P.F k) (P.u x k) (P.G k d)
  refine ⟨by rw [hu]; exact hint, ?_⟩
  have hres : P.resid (x + d) (P.newtonDual μ x d) μ k =
      gradient (P.F k) (P.u x k + P.G k d) - gradient (P.F k) (P.u x k)
        - hessOp (P.F k) (P.u x k) (P.G k d) := by
    simp only [resid, newtonDual, hu, smul_smul]
    have hθ : P.θ k ≠ 0 := (hP.θ_pos k).ne'
    rw [show (P.θ k * μ)⁻¹ * -(μ * P.θ k) = -1 by field_simp, neg_one_smul]
    abel
  have h1r : 0 < 1 - r := by linarith
  unfold prox
  rw [hres, hu]
  calc dualLocalNorm (P.F k) (P.u x k + P.G k d)
        (gradient (P.F k) (P.u x k + P.G k d) - gradient (P.F k) (P.u x k)
          - hessOp (P.F k) (P.u x k) (P.G k d))
      ≤ dualLocalNorm (P.F k) (P.u x k)
          (gradient (P.F k) (P.u x k + P.G k d) - gradient (P.F k) (P.u x k)
            - hessOp (P.F k) (P.u x k) (P.G k d)) / (1 - r) := (hdual _).2
    _ ≤ r ^ 2 / (1 - r) / (1 - r) := by gcongr
    _ = r ^ 2 / (1 - r) ^ 2 := by rw [div_div, sq (1 - r)]

lemma norm2_sq (hP : P.Standing) (y v : P.Y) :
    P.norm2 y v ^ 2 = ∑ k, P.θ k / P.θmin * localNorm (P.F k) (y k) (v k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (hP.θ_pos k).le hP.θmin_pos.le) (sq_nonneg _))

lemma localNorm_le_norm2 (hP : P.Standing) (y v : P.Y) (k : Fin P.n) :
    localNorm (P.F k) (y k) (v k) ≤ P.norm2 y v := by
  apply le_of_sq_le_sq_of_nonneg (Real.sqrt_nonneg _)
  show localNorm (P.F k) (y k) (v k) ^ 2 ≤ P.norm2 y v ^ 2
  rw [norm2_sq hP]
  have hw : ∀ j, 0 ≤ P.θ j / P.θmin * localNorm (P.F j) (y j) (v j) ^ 2 := fun j =>
    mul_nonneg (div_nonneg (hP.θ_pos j).le hP.θmin_pos.le) (sq_nonneg _)
  have h1 : 1 ≤ P.θ k / P.θmin := by rw [one_le_div hP.θmin_pos]; exact hP.θmin_le k
  calc localNorm (P.F k) (y k) (v k) ^ 2 ≤ P.θ k / P.θmin * localNorm (P.F k) (y k) (v k) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) h1
    _ ≤ ∑ j, P.θ j / P.θmin * localNorm (P.F j) (y j) (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ k)

lemma proxTwo_sq (hP : P.Standing) (x : X) (l : P.Y) (μ : ℝ) :
    P.proxTwo x l μ ^ 2 = ∑ k, P.θ k / P.θmin * P.prox x l μ k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (hP.θ_pos k).le hP.θmin_pos.le) (sq_nonneg _))

/-- The Newton pair is strictly feasible, with nodal proximities at most `b² / (1 - b)²`, when every
nodal step is at most `b < 1/2`. -/
lemma newton_nodes (hP : P.Standing) {x d : X} (hx : P.Interior x) {μ : ℝ} (hμ : 0 < μ)
    (hd : P.IsNewtonStep μ x d) {b : ℝ} (hb : b < 1 / 2)
    (hk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ b) :
    P.StrictlyFeasible (x + d) (P.newtonDual μ x d) ∧
      ∀ k, P.prox (x + d) (P.newtonDual μ x d) μ k ≤ b ^ 2 / (1 - b) ^ 2 := by
  have hdual := newtonDual_dualEq hP hμ.ne' hx hd
  have hnn : ∀ k, 0 ≤ localNorm (P.F k) (P.u x k) (P.G k d) := fun k => Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := (hnn ⟨0, hP.pos⟩).trans (hk _)
  have hnode := fun k => newton_node hP hx hμ k (by linarith [hk k])
  have hπ : ∀ k, P.prox (x + d) (P.newtonDual μ x d) μ k ≤ b ^ 2 / (1 - b) ^ 2 := fun k =>
    (hnode k).2.trans (sq_div_sq_mono (hnn k) (hk k) (by linarith))
  have hb1 : b ^ 2 / (1 - b) ^ 2 < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  refine ⟨⟨fun k => (hnode k).1, fun k => ?_, hdual⟩, hπ⟩
  have hθμ : 0 < P.θ k * μ := mul_pos (hP.θ_pos k) hμ
  have hc := (barrier_dual_interior (hP.cone k) (hP.barrier k) (hnode k).1).2
    ((P.θ k * μ)⁻¹ • P.newtonDual μ x d k) (lt_of_le_of_lt (hπ k) hb1)
  have := smul_mem_interior_dualCone hc hθμ
  rwa [smul_smul, mul_inv_cancel₀ hθμ.ne', one_smul] at this

/-- The `ℓ²` form of the one-step estimate. -/
lemma newton_proxTwo (hP : P.Standing) {x d : X} (hx : P.Interior x) {μ : ℝ} (hμ : 0 < μ)
    (hr : P.norm2 (P.u x) (P.Gv d) < 1 / 2) :
    P.proxTwo (x + d) (P.newtonDual μ x d) μ ≤
      P.norm2 (P.u x) (P.Gv d) ^ 2 / (1 - P.norm2 (P.u x) (P.Gv d)) ^ 2 := by
  obtain ⟨r₂, hr₂def⟩ : ∃ r₂, r₂ = P.norm2 (P.u x) (P.Gv d) := ⟨_, rfl⟩
  rw [← hr₂def] at hr ⊢
  have hr₂ : 0 ≤ r₂ := by rw [hr₂def]; exact Real.sqrt_nonneg _
  have h1r : 0 < 1 - r₂ := by linarith
  have hw : ∀ k, 0 ≤ P.θ k / P.θmin := fun k => div_nonneg (hP.θ_pos k).le hP.θmin_pos.le
  have hle : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ r₂ := fun k => by
    rw [hr₂def]; exact localNorm_le_norm2 hP (P.u x) (P.Gv d) k
  have hnode := fun k => newton_node hP hx hμ k (by linarith [hle k])
  have hπk : ∀ k, P.prox (x + d) (P.newtonDual μ x d) μ k ^ 2 ≤
      localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 * (r₂ ^ 2 / (1 - r₂) ^ 4) := by
    intro k
    set a := localNorm (P.F k) (P.u x k) (P.G k d) with ha
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hak := hle k
    have h1a : 0 < 1 - a := by linarith
    have h1 := (hnode k).2
    have h2 : 0 ≤ P.prox (x + d) (P.newtonDual μ x d) μ k :=
      wDualNorm_nonneg (barrier_hessOp_posDef (hP.barrier k) (hnode k).1) _
    have h3 : a / (1 - a) ^ 2 ≤ r₂ / (1 - r₂) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : a * (1 - r₂) ^ 2 ≤ r₂ * (1 - r₂) ^ 2 :=
        mul_le_mul_of_nonneg_right hak (sq_nonneg _)
      have e2 : (1 - r₂) ^ 2 ≤ (1 - a) ^ 2 := pow_le_pow_left₀ h1r.le (by linarith) 2
      have e3 : r₂ * (1 - r₂) ^ 2 ≤ r₂ * (1 - a) ^ 2 := mul_le_mul_of_nonneg_left e2 hr₂
      linarith
    calc P.prox (x + d) (P.newtonDual μ x d) μ k ^ 2 ≤ (a ^ 2 / (1 - a) ^ 2) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = a ^ 2 * (a / (1 - a) ^ 2) ^ 2 := by ring
      _ ≤ a ^ 2 * (r₂ / (1 - r₂) ^ 2) ^ 2 := by
          gcongr
      _ = a ^ 2 * (r₂ ^ 2 / (1 - r₂) ^ 4) := by
          field_simp
  have hsum : ∑ k, P.θ k / P.θmin * P.prox (x + d) (P.newtonDual μ x d) μ k ^ 2 ≤
      (r₂ ^ 2 / (1 - r₂) ^ 2) ^ 2 := by
    calc ∑ k, P.θ k / P.θmin * P.prox (x + d) (P.newtonDual μ x d) μ k ^ 2
        ≤ ∑ k, P.θ k / P.θmin * (localNorm (P.F k) (P.u x k) (P.G k d) ^ 2
            * (r₂ ^ 2 / (1 - r₂) ^ 4)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hπk k) (hw k)
      _ = (∑ k, P.θ k / P.θmin * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2)
            * (r₂ ^ 2 / (1 - r₂) ^ 4) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = r₂ ^ 2 * (r₂ ^ 2 / (1 - r₂) ^ 4) := by
          rw [hr₂def, norm2_sq hP]; rfl
      _ = (r₂ ^ 2 / (1 - r₂) ^ 2) ^ 2 := by
          field_simp
  rw [← proxTwo_sq hP] at hsum
  exact le_of_sq_le_sq_of_nonneg (by positivity) hsum

/-- The `ℓ²` size of the Newton step is at most the proximity at the target. -/
lemma newton_norm2_le (hP : P.Standing) {x d : X} {l : P.Y} (h : P.StrictlyFeasible x l)
    {μ : ℝ} (hμ : 0 < μ) (hd : P.IsNewtonStep μ x d) :
    P.norm2 (P.u x) (P.Gv d) ≤ P.proxTwo x l μ := by
  have hx := h.1
  have hw : ∀ k, 0 ≤ P.θ k := fun k => (hP.θ_pos k).le
  obtain ⟨r₂, hr₂def⟩ : ∃ r₂, r₂ = P.norm2 (P.u x) (P.Gv d) := ⟨_, rfl⟩
  obtain ⟨Pt, hPtdef⟩ : ∃ Pt, Pt = P.proxTwo x l μ := ⟨_, rfl⟩
  rw [← hr₂def, ← hPtdef]
  have hr₂ : 0 ≤ r₂ := by rw [hr₂def]; exact Real.sqrt_nonneg _
  have hPt0 : 0 ≤ Pt := by rw [hPtdef]; exact Real.sqrt_nonneg _
  have hθm := hP.θmin_pos
  have hm : P.mForm (P.u x) d d = ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 := by
    simp only [mForm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [localNorm_sq (hP.barrier k) (hx k)]; rfl
  have hA : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 = P.θmin * r₂ ^ 2 := by
    rw [hr₂def, norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    rfl
  have hB : ∑ k, P.θ k * P.prox x l μ k ^ 2 = P.θmin * Pt ^ 2 := by
    rw [hPtdef, proxTwo_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hneq := (isNewtonStep_iff hP hx).1 hd d
  rw [gradPhi_eq_resid hP h.2.2 hμ.ne', hm] at hneq
  have hbound : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 ≤
      ∑ k, P.θ k * P.prox x l μ k * localNorm (P.F k) (P.u x k) (P.G k d) := by
    rw [hneq, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := abs_inner_le_wDualNorm_mul (hP.posDef_u hx k) (P.resid x l μ k) (P.G k d)
    have h2 := neg_le_abs (inner ℝ (P.resid x l μ k) (P.G k d))
    have h3 : -(P.θ k * inner ℝ (P.resid x l μ k) (P.G k d)) ≤
        P.θ k * (P.prox x l μ k * localNorm (P.F k) (P.u x k) (P.G k d)) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (h2.trans h1) (hw k)
    linarith
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ P.θ (fun k => P.prox x l μ k)
    (fun k => localNorm (P.F k) (P.u x k) (P.G k d)) hw
  rw [hA] at hbound
  rw [hA, hB, Real.sqrt_mul hθm.le, Real.sqrt_mul hθm.le, Real.sqrt_sq hPt0,
    Real.sqrt_sq hr₂] at hcs
  have hs : Real.sqrt P.θmin * Real.sqrt P.θmin = P.θmin := Real.mul_self_sqrt hθm.le
  have key : P.θmin * r₂ ^ 2 ≤ P.θmin * (Pt * r₂) := by
    have h1 := hbound.trans hcs
    have h2 : Real.sqrt P.θmin * Pt * (Real.sqrt P.θmin * r₂) =
        (Real.sqrt P.θmin * Real.sqrt P.θmin) * (Pt * r₂) := by ring
    rw [hs] at h2
    linarith
  have key2 : r₂ ^ 2 ≤ Pt * r₂ := le_of_mul_le_mul_left key hθm
  rcases hr₂.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; exact hPt0

end Helpers

/-! ### The per-node neighborhood and the Newton step (Section 4.1) -/

/-- **Lemma 4.2: duality gap.**  If `(x, λ) ∈ N_∞(β; μ)`, then
`(1 - β) ϑ̄ μ ≤ ⟨λ, u⟩ ≤ (1 + β) ϑ̄ μ`, and `cᵀx - c_opt ≤ cᵀx + ⟨a, λ⟩ = ⟨λ, u⟩`. -/
theorem duality_gap (P : ConicProgram X) (hP : P.Standing) {β μ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hμ : 0 < μ) {x : X} {l : P.Y} (h : P.InNbhd β μ x l) :
    (1 - β) * P.ϑbar * μ ≤ P.gap x l ∧ P.gap x l ≤ (1 + β) * P.ϑbar * μ ∧
      (∀ x', P.Feasible x' → P.c x - P.c x' ≤ P.c x + P.dualVal l) ∧
      P.c x + P.dualVal l = P.gap x l := by
  obtain ⟨⟨hx, hlint, hdual⟩, hπ⟩ := h
  have hlK : ∀ k, l k ∈ dualCone (P.K k) := fun k => interior_subset (hlint k)
  have hnode : ∀ k, (1 - β) * (P.θ k * P.ϑ k * μ) ≤ inner ℝ (l k) (P.u x k) ∧
      inner ℝ (l k) (P.u x k) ≤ (1 + β) * (P.θ k * P.ϑ k * μ) := by
    intro k
    rw [inner_l_u hP hx l hμ.ne' k]
    have h1 := abs_inner_resid_u hP hx l μ k
    have h2 : P.prox x l μ k * Real.sqrt (P.ϑ k) ≤ β * P.ϑ k :=
      mul_le_mul (hπ k) (sqrt_le_self_of_one_le (hP.ϑ_ge_one k)) (Real.sqrt_nonneg _) hβ.le
    have hθμ : 0 < P.θ k * μ := mul_pos (hP.θ_pos k) hμ
    obtain ⟨h3, h4⟩ := abs_le.1 (h1.trans h2)
    constructor <;> nlinarith
  have hsum : ∀ c : ℝ, ∑ k, c * (P.θ k * P.ϑ k * μ) = c * P.ϑbar * μ := by
    intro c
    unfold ϑbar
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨?_, ?_, fun x' hx' => ?_, gap_eq_of_dualEq hdual x⟩
  · rw [← hsum]; exact Finset.sum_le_sum fun k _ => (hnode k).1
  · rw [← hsum]; exact Finset.sum_le_sum fun k _ => (hnode k).2
  · have := weak_duality hdual hlK hx'
    linarith

/-- **Lemma 4.3: reducing the target.**  For a strictly feasible pair, `μ > 0` and `0 ≤ α < 1`,
`Π_∞(x, λ; (1 - α) μ) ≤ (Π_∞(x, λ; μ) + α √ϑ_max) / (1 - α)`; and, as recorded in its proof, the
classical `ℓ²` form `Π_2(x, λ; (1 - α) μ) ≤ (Π_2(x, λ; μ) + α √ϑ̂) / (1 - α)`. -/
theorem reducing_target (P : ConicProgram X) (hP : P.Standing) {x : X} {l : P.Y} {μ α : ℝ}
    (h : P.StrictlyFeasible x l) (hμ : 0 < μ) (hα : 0 ≤ α) (hα1 : α < 1) :
    P.proxInf x l ((1 - α) * μ) ≤ (P.proxInf x l μ + α * Real.sqrt P.ϑmax) / (1 - α) ∧
      P.proxTwo x l ((1 - α) * μ) ≤ (P.proxTwo x l μ + α * Real.sqrt P.ϑhat) / (1 - α) := by
  have hx := h.1
  have h1α : 0 < 1 - α := by linarith
  -- the bound at each node
  have hnode : ∀ k, P.prox x l ((1 - α) * μ) k ≤
      (P.prox x l μ k + α * Real.sqrt (P.ϑ k)) / (1 - α) := by
    intro k
    have hW : IsPosDef (hessOp (P.F k) (P.u x k)) := hP.posDef_u hx k
    obtain ⟨-, -, h3, -⟩ := barrier_homogeneity (hP.cone k) (hP.barrier k) (hx k)
    unfold prox dualLocalNorm
    rw [resid_reduce x l hμ.ne' (by linarith) k (hP.θ_pos k).ne']
    calc wDualNorm (hessOp (P.F k) (P.u x k))
          ((1 - α)⁻¹ • P.resid x l μ k - (α / (1 - α)) • gradient (P.F k) (P.u x k))
        ≤ wDualNorm (hessOp (P.F k) (P.u x k)) ((1 - α)⁻¹ • P.resid x l μ k)
          + wDualNorm (hessOp (P.F k) (P.u x k)) ((α / (1 - α)) • gradient (P.F k) (P.u x k)) :=
          wDualNorm_sub_le hW _ _
      _ = (1 - α)⁻¹ * P.prox x l μ k + α / (1 - α) * Real.sqrt (P.ϑ k) := by
          rw [wDualNorm_smul hW, wDualNorm_smul hW, abs_of_pos (inv_pos.2 h1α),
            abs_of_nonneg (div_nonneg hα h1α.le)]
          unfold dualLocalNorm at h3
          rw [h3]; rfl
      _ = (P.prox x l μ k + α * Real.sqrt (P.ϑ k)) / (1 - α) := by field_simp
  constructor
  · refine proxInf_le hP fun k => (hnode k).trans ?_
    gcongr
    · exact prox_le_proxInf hP x l μ k
    · exact hP.ϑ_le_ϑmax k
  · -- weighted Minkowski
    have hw : ∀ k, 0 ≤ P.θ k / P.θmin := fun k => div_nonneg (hP.θ_pos k).le hP.θmin_pos.le
    have hsq : ∀ k, P.prox x l ((1 - α) * μ) k ^ 2 ≤
        ((P.prox x l μ k + α * Real.sqrt (P.ϑ k)) / (1 - α)) ^ 2 := fun k =>
      pow_le_pow_left₀ (prox_nonneg hP hx l _ k) (hnode k) 2
    unfold proxTwo dualNorm2
    calc Real.sqrt (∑ k, P.θ k / P.θmin * dualLocalNorm (P.F k) (P.u x k)
          (P.resid x l ((1 - α) * μ) k) ^ 2)
        ≤ Real.sqrt (∑ k, P.θ k / P.θmin *
            ((P.prox x l μ k + α * Real.sqrt (P.ϑ k)) / (1 - α)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsq k) (hw k)
      _ = Real.sqrt (∑ k, P.θ k / P.θmin * (P.prox x l μ k + α * Real.sqrt (P.ϑ k)) ^ 2)
            / (1 - α) := by
          have e : ∑ k, P.θ k / P.θmin * ((P.prox x l μ k + α * Real.sqrt (P.ϑ k)) / (1 - α)) ^ 2
              = (∑ k, P.θ k / P.θmin * (P.prox x l μ k + α * Real.sqrt (P.ϑ k)) ^ 2)
                / (1 - α) ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [div_pow]; ring
          rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h1α.le]
      _ ≤ (Real.sqrt (∑ k, P.θ k / P.θmin * P.prox x l μ k ^ 2)
            + Real.sqrt (∑ k, P.θ k / P.θmin * (α * Real.sqrt (P.ϑ k)) ^ 2)) / (1 - α) := by
          gcongr
          exact sqrt_sum_add_sq_le _ _ _ _ hw
      _ = (Real.sqrt (∑ k, P.θ k / P.θmin * dualLocalNorm (P.F k) (P.u x k)
            (P.resid x l μ k) ^ 2) + α * Real.sqrt P.ϑhat) / (1 - α) := by
          congr 2
          have e : ∑ k, P.θ k / P.θmin * (α * Real.sqrt (P.ϑ k)) ^ 2 = α ^ 2 * P.ϑhat := by
            unfold ϑhat ϑbar
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, Real.sq_sqrt (hP.ϑ_pos k).le]
            ring
          rw [e, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- **Lemma 4.4: one Newton step.**  Let `(x, λ)` be strictly feasible, `μ⁺ > 0`, `d` the Newton
step (10) towards `μ⁺` and `r_∞ = ‖G d‖_{u,∞}`.  If `r_∞ < 1/2`, the Newton pair
`(x + d, λ + Δλ)` is strictly feasible with `Π_∞ ≤ r_∞² / (1 - r_∞)²` at `μ⁺`.  As recorded in its
proof, the same holds for `r_2 = ‖G d‖_{u,2}` and `Π_2`, and `r_2 ≤ Π_2(x, λ; μ⁺)`. -/
theorem one_newton_step (P : ConicProgram X) (hP : P.Standing) {x d : X} {l : P.Y} {μp : ℝ}
    (h : P.StrictlyFeasible x l) (hμ : 0 < μp) (hd : P.IsNewtonStep μp x d) :
    (P.maxNorm (P.u x) (P.Gv d) < 1 / 2 →
      P.StrictlyFeasible (x + d) (P.newtonDual μp x d) ∧
        P.proxInf (x + d) (P.newtonDual μp x d) μp ≤
          P.maxNorm (P.u x) (P.Gv d) ^ 2 / (1 - P.maxNorm (P.u x) (P.Gv d)) ^ 2) ∧
      (P.norm2 (P.u x) (P.Gv d) < 1 / 2 →
        P.StrictlyFeasible (x + d) (P.newtonDual μp x d) ∧
          P.proxTwo (x + d) (P.newtonDual μp x d) μp ≤
            P.norm2 (P.u x) (P.Gv d) ^ 2 / (1 - P.norm2 (P.u x) (P.Gv d)) ^ 2) ∧
      P.norm2 (P.u x) (P.Gv d) ≤ P.proxTwo x l μp := by
  have hx := h.1
  have hmax : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ P.maxNorm (P.u x) (P.Gv d) := fun k =>
    le_ciSup (f := fun k => wNorm (P.H (P.u x) k) (P.Gv d k)) (Set.finite_range _).bddAbove k
  refine ⟨fun hr => ?_, fun hr => ?_, newton_norm2_le hP h hμ hd⟩
  · obtain ⟨hsf, hπ⟩ := newton_nodes hP hx hμ hd hr hmax
    exact ⟨hsf, proxInf_le hP hπ⟩
  · exact ⟨(newton_nodes hP hx hμ hd hr fun k => localNorm_le_norm2 hP (P.u x) (P.Gv d) k).1,
      newton_proxTwo hP hx hμ hr⟩

/-- **Lemma 4.6: elementary properties.**  At `y ∈ int K`: (a) if `X ≠ 0`, `1 ≤ Λ_∞(y)`, and
`Λ_∞(y) ≤ θ_min^{-1/2}` (for every `X`); (b) `σ_∞(y) ≤ √ϑ_max Λ_∞(y)`, while
`‖Q_y y‖_{y,2} ≤ √ϑ̂`.  (For `X = 0`, `Q_y = 0` and `Λ_∞(y) = 0`.) -/
theorem stability_elementary (P : ConicProgram X) (hP : P.Standing) {y : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) :
    (Nontrivial X → ∀ L, P.StabBound y L → 1 ≤ L) ∧ P.StabBound y (1 / Real.sqrt P.θmin) ∧
      (∀ L, P.StabBound y L → P.SpeedBound y (Real.sqrt P.ϑmax * L)) ∧
      ∀ z, P.IsProj y y z → P.norm2 y (P.Gv z) ≤ Real.sqrt P.ϑhat := by
  have hW := hP.posDef hy
  have h1 : Nontrivial X → ∀ L, P.StabBound y L → 1 ≤ L := by
    intro hX L hL
    obtain ⟨x, hx⟩ := @exists_ne X hX 0
    obtain ⟨k, hk⟩ := hP.Gv_injective hx
    have hpos : 0 < P.wMax (P.H y) (P.Gv x) :=
      (wNorm_pos (hW k) hk).trans_le (wNorm_le_wMax (P.H y) (P.Gv x) k)
    have := hL (P.Gv x) x (isProjW_self hP.θ_pos hW x)
    nlinarith
  refine ⟨h1, stabBoundW_inv_sqrt hP hW, fun L hL z hz => ?_, fun z hz => ?_⟩
  · -- an admissible bound is nonnegative, since `‖y‖_{y,∞} > 0`
    have hL0 : 0 ≤ L := by
      have hb : P.maxNorm y (P.Gv z) ≤ L * P.wMax (P.H y) y := hL y z hz
      have hm : 0 ≤ P.maxNorm y (P.Gv z) := wMax_nonneg _ _
      by_contra hneg
      have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (wMax_H_self_pos hP hy)
      linarith
    calc P.maxNorm y (P.Gv z) ≤ L * P.wMax (P.H y) y := hL y z hz
      _ ≤ L * Real.sqrt P.ϑmax := mul_le_mul_of_nonneg_left (wMax_H_self_le hP hy) hL0
      _ = Real.sqrt P.ϑmax * L := mul_comm _ _
  · rw [norm2_eq_wTwo]
    calc P.wTwo (P.H y) (P.Gv z) ≤ P.wTwo (P.H y) y := wTwo_proj_le hP hW hz
      _ = Real.sqrt P.ϑhat := by
          rw [← wTwo_H_self_sq hP hy,
            Real.sqrt_sq (show 0 ≤ P.wTwo (P.H y) y from Real.sqrt_nonneg _)]

/-- **Lemma 4.6 (c).**  On the central path, `σ_∞(u(μ)) = ‖μ u̇(μ)‖_{u(μ),∞}`. -/
theorem speed_on_path (P : ConicProgram X) (hP : P.Standing) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) {μ : ℝ} (hμ : 0 < μ) :
    P.speed (P.u (xc μ)) = P.maxNorm (P.u (xc μ)) (P.Gv (μ • deriv xc μ)) := by
  have hproj := ((central_path P hP).2 xc hxc).2.2 μ hμ
  have hW := hP.posDef (hxc μ hμ).1
  have key : ∀ s, P.SpeedBound (P.u (xc μ)) s ↔
      P.maxNorm (P.u (xc μ)) (P.Gv (μ • deriv xc μ)) ≤ s := by
    intro s
    constructor
    · intro hs
      exact hs _ hproj
    · intro hs z hz
      rw [isProjW_unique hP.θ_pos hP.injective hW hz hproj]
      exact hs
  have hm : 0 ≤ P.maxNorm (P.u (xc μ)) (P.Gv (μ • deriv xc μ)) := wMax_nonneg _ _
  have e : {s | 0 ≤ s ∧ P.SpeedBound (P.u (xc μ)) s} =
      Set.Ici (P.maxNorm (P.u (xc μ)) (P.Gv (μ • deriv xc μ))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, key]
    exact ⟨fun h => h.2, fun h => ⟨hm.trans h, h⟩⟩
  unfold speed
  rw [e, csInf_Ici]

/-- **Corollary 4.7: the two sources of the Newton step.**  If `(x, λ) ∈ N_∞(β; μ)`,
`0 ≤ α < 1`, and `d` is the Newton step towards `(1 - α) μ`, then
`r_∞ ≤ (Λ_∞(u) β + α σ_∞(u)) / (1 - α)`; here `L` and `s` are any bounds for `Λ_∞(u)` and
`σ_∞(u)`. -/
theorem two_sources (P : ConicProgram X) (hP : P.Standing) {β μ α : ℝ} {x d : X} {l : P.Y}
    (h : P.InNbhd β μ x l) (hμ : 0 < μ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hd : P.IsNewtonStep ((1 - α) * μ) x d) {L s : ℝ} (hL : P.StabBound (P.u x) L)
    (hs : P.SpeedBound (P.u x) s) :
    P.maxNorm (P.u x) (P.Gv d) ≤ (L * β + α * s) / (1 - α) := by
  obtain ⟨⟨hx, -, hl⟩, hπ⟩ := h
  have hW := hP.posDef_u hx
  have h1α : 0 < 1 - α := by linarith
  have hμ' : (1 - α) * μ ≠ 0 := (mul_pos h1α hμ).ne'
  -- `p = H(u)⁻¹ ψ`, node by node
  choose p hp using fun k => (hW k).exists_inv (P.resid x l μ k)
  obtain ⟨w, hw⟩ : ∃ w : P.Y, w = (1 - α)⁻¹ • p + (α / (1 - α)) • P.u x := ⟨_, rfl⟩
  -- `H(u) w` is the residual at the reduced target, so `Gd = Q_u (-w)`
  have e : ∀ k, P.H (P.u x) k (P.G k d - (-w) k) =
      P.H (P.u x) k (P.G k d) + P.resid x l ((1 - α) * μ) k := by
    intro k
    have hu : P.H (P.u x) k (P.u x k) = -gradient (P.F k) (P.u x k) :=
      (barrier_homogeneity (hP.cone k) (hP.barrier k) (hx k)).1
    rw [resid_reduce x l hμ.ne' (by linarith) k (hP.θ_pos k).ne', ← hp k, hw]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, sub_neg_eq_add, map_add, map_smul, hu]
    module
  have hdproj : P.IsProjW (P.H (P.u x)) (-w) d := by
    rw [isProjW_iff' hP.θ_pos hW]
    intro x'
    have hN := (isNewtonStep_iff hP hx).1 hd x'
    have hsum : ∑ k, P.θ k * inner ℝ (P.H (P.u x) k (P.G k d - (-w) k)) (P.G k x') =
        P.mForm (P.u x) d x' + P.gradPhi ((1 - α) * μ) x x' := by
      rw [gradPhi_eq_resid hP hl hμ', mForm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e k, inner_add_left, mul_add]
      rfl
    rw [hsum, hN]
    ring
  -- `Q_u (-w) = (1 - α)⁻¹ Q_u (-p) - α / (1 - α) Q_u u`
  obtain ⟨z₁, hz₁⟩ := exists_isProjW hP.θ_pos hP.injective hW (-p)
  obtain ⟨z₂, hz₂⟩ := exists_isProjW hP.θ_pos hP.injective hW (P.u x)
  have hcomb : P.IsProjW (P.H (P.u x)) (-w) ((1 - α)⁻¹ • z₁ + (α / (1 - α)) • -z₂) := by
    have := isProjW_add hP.θ_pos hW (isProjW_smul hP.θ_pos hW hz₁ (1 - α)⁻¹)
      (isProjW_smul hP.θ_pos hW (isProjW_neg hP.θ_pos hW hz₂) (α / (1 - α)))
    convert this using 2
    rw [hw]
    module
  have hdeq := isProjW_unique hP.θ_pos hP.injective hW hdproj hcomb
  have hGd : P.Gv d = (1 - α)⁻¹ • P.Gv z₁ + (α / (1 - α)) • -P.Gv z₂ := by
    rw [hdeq]
    ext k : 1
    simp only [Gv, map_add, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
  have hL0 : 0 ≤ L := stabBound_nonneg hP hx hL
  have hpβ : P.wMax (P.H (P.u x)) p ≤ β := wMax_le hP fun k => by
    rw [← wDualNorm_apply (hW k) (p k), hp k]
    exact hπ k
  have h1 : P.wMax (P.H (P.u x)) (P.Gv z₁) ≤ L * β :=
    (hL (-p) z₁ hz₁).trans (by rw [wMax_neg]; exact mul_le_mul_of_nonneg_left hpβ hL0)
  have h2 : P.wMax (P.H (P.u x)) (P.Gv z₂) ≤ s := hs z₂ hz₂
  have ha : 0 ≤ (1 - α)⁻¹ := inv_nonneg.2 h1α.le
  have hb : 0 ≤ α / (1 - α) := div_nonneg hα h1α.le
  calc P.maxNorm (P.u x) (P.Gv d)
      = P.wMax (P.H (P.u x)) ((1 - α)⁻¹ • P.Gv z₁ + (α / (1 - α)) • -P.Gv z₂) := by
        unfold maxNorm; rw [hGd]
    _ ≤ P.wMax (P.H (P.u x)) ((1 - α)⁻¹ • P.Gv z₁) +
          P.wMax (P.H (P.u x)) ((α / (1 - α)) • -P.Gv z₂) := wMax_add_le hW _ _
    _ = (1 - α)⁻¹ * P.wMax (P.H (P.u x)) (P.Gv z₁) +
          α / (1 - α) * P.wMax (P.H (P.u x)) (P.Gv z₂) := by
        rw [wMax_smul, wMax_smul, wMax_neg, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (1 - α)⁻¹ * (L * β) + α / (1 - α) * s :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (L * β + α * s) / (1 - α) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-! ### Continuation (Section 4.2) -/

/-- The Hessian weights at `y` and `y'` compare within `(1 - ρ)^{±2}` for
`ρ = ‖y' - y‖_{y,∞} < 1` (Theorem 2.1(a) at each node). -/
lemma hess_cmp {P : ConicProgram X} (hP : P.Standing) {y y' : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) {ρ : ℝ} (hρdef : ρ = P.maxNorm y (y' - y))
    (hρ1 : ρ < 1) :
    ∀ k v, (1 - ρ) ^ 2 * inner ℝ (P.H y k v) v ≤ inner ℝ (P.H y' k v) v ∧
      inner ℝ (P.H y' k v) v ≤ inner ℝ (P.H y k v) v / (1 - ρ) ^ 2 := by
  intro k v
  have hrk : localNorm (P.F k) (y k) (y' k - y k) ≤ ρ := by
    rw [hρdef]; exact wNorm_le_wMax (P.H y) (y' - y) k
  have hr0 : 0 ≤ localNorm (P.F k) (y k) (y' k - y k) := wNorm_nonneg _ _
  have hr1 : localNorm (P.F k) (y k) (y' k - y k) < 1 := by linarith
  obtain ⟨-, hH, -, -⟩ := barrier_dikin (hP.cone k) (hP.barrier k) (hy k) hr1
  obtain ⟨h1, h2⟩ := hH v
  rw [show y k + (y' k - y k) = y' k by abel] at h1 h2
  have hq : 0 ≤ hess (P.F k) (y k) v := barrier_hess_nonneg (hP.barrier k) (hy k) v
  have e1 : (1 - ρ) ^ 2 ≤ (1 - localNorm (P.F k) (y k) (y' k - y k)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact ⟨(mul_le_mul_of_nonneg_right e1 hq).trans h1,
    h2.trans (div_le_div_of_nonneg_left hq (pow_pos (by linarith) 2) e1)⟩

/-- **Lemma 4.8: continuation of `Λ_∞`.**  Let `W` and `W̃` be block diagonal symmetric positive
definite weights with `(1 - ρ)² W_k ⪯ W̃_k ⪯ (1 - ρ)⁻² W_k` for all `k`, where `0 ≤ ρ < 1`.  If
`ρ Λ_∞(W) ≤ 1/20`, then `Λ_∞(W̃) ≤ (3/2) Λ_∞(W)`.  The lemma uses nothing of `G` but its
injectivity; `L` is any bound for `Λ_∞(W)` with `ρ L ≤ 1/20`. -/
theorem continuation_stab (P : ConicProgram X) (hθ : ∀ k, 0 < P.θ k)
    (hinj : ∀ x, P.Gv x = 0 → x = 0) {W W' : P.Weight} (hW : ∀ k, IsPosDef (W k))
    (hW' : ∀ k, IsPosDef (W' k)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcmp : ∀ k v, (1 - ρ) ^ 2 * inner ℝ (W k v) v ≤ inner ℝ (W' k v) v ∧
      inner ℝ (W' k v) v ≤ inner ℝ (W k v) v / (1 - ρ) ^ 2)
    {L : ℝ} (hL : P.StabBoundW W L) (hρL : ρ * L ≤ 1 / 20) :
    P.StabBoundW W' (3 / 2 * L) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 - ρ)⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact (inv_pos.2 h1ρ).le
  have ham : a * (1 - ρ) = 1 := by rw [ha]; exact inv_mul_cancel₀ h1ρ.ne'
  have ha2 : a ^ 2 = ((1 - ρ) ^ 2)⁻¹ := by rw [ha, inv_pow]
  have ha1 : 1 ≤ a := by nlinarith
  -- the comparisons as `⟨W' v, v⟩ ≤ a² ⟨W v, v⟩` and `⟨W v, v⟩ ≤ a² ⟨W' v, v⟩`
  have hup : ∀ k v, inner ℝ (W' k v) v ≤ a ^ 2 * inner ℝ (W k v) v := fun k v => by
    rw [ha2, ← div_eq_inv_mul]; exact (hcmp k v).2
  have hlo : ∀ k v, inner ℝ (W k v) v ≤ a ^ 2 * inner ℝ (W' k v) v := fun k v => by
    rw [ha2, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact (hcmp k v).1
  have hmax_up : ∀ v, P.wMax W' v ≤ a * P.wMax W v := wMax_le_of_quad ha0 hup
  have hmax_lo : ∀ v, P.wMax W v ≤ a * P.wMax W' v := wMax_le_of_quad ha0 hlo
  -- the trivial case `X = 0`
  by_cases hX : ∀ x : X, x = 0
  · intro v z' hz'
    rw [hX z', Gv_zero, wMax_zero]
    obtain ⟨z, hz⟩ := exists_isProjW hθ hinj hW v
    have h0 := hL v z hz
    rw [hX z, Gv_zero, wMax_zero] at h0
    rcases (wMax_nonneg W' v).lt_or_eq with hpos | hzero
    · have hvW : 0 < P.wMax W v := by
        by_contra hle
        have hle' := le_of_not_gt hle
        have := hmax_up v
        nlinarith [wMax_nonneg W v]
      have hL0 : 0 ≤ L := by nlinarith
      exact mul_nonneg (by linarith) hpos.le
    · rw [← hzero, mul_zero]
  simp only [not_forall] at hX
  obtain ⟨x₀, hx₀⟩ := hX
  -- `L ≥ 1`
  have hL1 : 1 ≤ L := by
    obtain ⟨k, hk⟩ := Gv_injective_of hinj hx₀
    have hpos : 0 < P.wMax W (P.Gv x₀) :=
      (wNorm_pos (hW k) hk).trans_le (wNorm_le_wMax W (P.Gv x₀) k)
    have := hL (P.Gv x₀) x₀ (isProjW_self hθ hW x₀)
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  -- the least stability bound of `W'`
  obtain ⟨Λ', hΛ'def⟩ : ∃ Λ', Λ' = P.stabW W' := ⟨_, rfl⟩
  have hΛ' : P.StabBoundW W' Λ' := hΛ'def ▸ stabBoundW_stabW hθ hW'
  have hΛ'0 : 0 ≤ Λ' := hΛ'def ▸ stabW_nonneg hθ hW'
  have hζ : 0 ≤ a ^ 2 - 1 := by nlinarith
  have hcorr : ∀ k x, |inner ℝ (W' k x) x - inner ℝ (W k x) x| ≤
      (a ^ 2 - 1) * inner ℝ (W' k x) x := fun k x =>
    abs_sub_le_of_cmp ((hW' k).nonneg x) (by nlinarith) (hup k x) (hlo k x)
  -- `Λ' ≤ a² (L + Λ' ζ (1 + L))`
  have key : P.StabBoundW W' (a ^ 2 * (L + Λ' * (a ^ 2 - 1) * (1 + L))) := by
    intro v z' hz'
    obtain ⟨z, hz⟩ := exists_isProjW hθ hinj hW v
    choose b hb using fun k =>
      (hW' k).exists_inv (W' k (v k - P.G k z) - W k (v k - P.G k z))
    have hbproj := isProjW_corr hθ hW hW' hz hz' hb
    have hGz' : P.Gv z' = P.Gv z + P.Gv (z' - z) := by rw [Gv_sub]; abel
    have hb' : P.wMax W' b ≤ (a ^ 2 - 1) * P.wMax W' (v - P.Gv z) :=
      wMax_le' (mul_nonneg hζ (wMax_nonneg _ _)) fun k =>
        (wNorm_corr_le (hW k) (hW' k) hζ (hcorr k) (hb k)).trans
          (mul_le_mul_of_nonneg_left (wNorm_le_wMax W' (v - P.Gv z) k) hζ)
    have hz0 := hL v z hz
    have hrW : P.wMax W (v - P.Gv z) ≤ (1 + L) * P.wMax W v :=
      (wMax_sub_le hW v (P.Gv z)).trans (by linarith)
    have hM := wMax_nonneg W v
    have hb'' : P.wMax W' b ≤ (a ^ 2 - 1) * (a * ((1 + L) * P.wMax W v)) :=
      hb'.trans (mul_le_mul_of_nonneg_left
        ((hmax_up _).trans (mul_le_mul_of_nonneg_left hrW ha0)) hζ)
    have hc0 : 0 ≤ a * (L + Λ' * (a ^ 2 - 1) * (1 + L)) :=
      mul_nonneg ha0 (add_nonneg hL0 (mul_nonneg (mul_nonneg hΛ'0 hζ) (by linarith)))
    calc P.wMax W' (P.Gv z') = P.wMax W' (P.Gv z + P.Gv (z' - z)) := by rw [hGz']
      _ ≤ P.wMax W' (P.Gv z) + P.wMax W' (P.Gv (z' - z)) := wMax_add_le hW' _ _
      _ ≤ a * P.wMax W (P.Gv z) + Λ' * P.wMax W' b :=
          add_le_add (hmax_up _) (hΛ' b (z' - z) hbproj)
      _ ≤ a * (L * P.wMax W v) + Λ' * ((a ^ 2 - 1) * (a * ((1 + L) * P.wMax W v))) :=
          add_le_add (mul_le_mul_of_nonneg_left hz0 ha0) (mul_le_mul_of_nonneg_left hb'' hΛ'0)
      _ = a * (L + Λ' * (a ^ 2 - 1) * (1 + L)) * P.wMax W v := by ring
      _ ≤ a * (L + Λ' * (a ^ 2 - 1) * (1 + L)) * (a * P.wMax W' v) :=
          mul_le_mul_of_nonneg_left (hmax_lo v) hc0
      _ = a ^ 2 * (L + Λ' * (a ^ 2 - 1) * (1 + L)) * P.wMax W' v := by ring
  have hΛ'le : Λ' ≤ a ^ 2 * (L + Λ' * (a ^ 2 - 1) * (1 + L)) := by
    rw [hΛ'def] at key ⊢
    refine stabW_le ?_ key
    rw [← hΛ'def]
    exact mul_nonneg (sq_nonneg a)
      (add_nonneg hL0 (mul_nonneg (mul_nonneg hΛ'0 hζ) (by linarith)))
  exact hΛ'.mono (cont_numeric hρ hL1 hρL hΛ'0 ham hΛ'le)

/-- **Lemma 4.8, the particular case.**  If `y, ỹ ∈ int K` and `‖ỹ - y‖_{y,∞} Λ_∞(y) ≤ 1/20`, then
`Λ_∞(ỹ) ≤ (3/2) Λ_∞(y)`. -/
theorem continuation_stab_point (P : ConicProgram X) (hP : P.Standing) {y y' : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) (hy' : ∀ k, y' k ∈ interior (P.K k)) {L : ℝ}
    (hL : P.StabBound y L) (h : P.maxNorm y (y' - y) * L ≤ 1 / 20) :
    P.StabBound y' (3 / 2 * L) := by
  have hL0 : 0 ≤ L := stabBound_nonneg hP hy hL
  by_cases hX : ∀ x : X, x = 0
  · intro v z hz
    rw [hX z, Gv_zero, wMax_zero]
    exact mul_nonneg (by linarith) (wMax_nonneg _ _)
  simp only [not_forall] at hX
  obtain ⟨x₀, hx₀⟩ := hX
  have : Nontrivial X := ⟨⟨x₀, 0, hx₀⟩⟩
  have hL1 : 1 ≤ L := (stability_elementary P hP hy).1 this L hL
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = P.maxNorm y (y' - y) := ⟨_, rfl⟩
  rw [← hρdef] at h
  have hρ0 : 0 ≤ ρ := hρdef ▸ wMax_nonneg _ _
  have hρ20 : ρ ≤ 1 / 20 := by nlinarith
  exact continuation_stab P hP.θ_pos hP.injective (hP.posDef hy) (hP.posDef hy') hρ0
    (by linarith) (hess_cmp hP hy hρdef (by linarith)) hL h

/-- **Lemma 4.9: continuation of `σ_∞`.**  If `y, ỹ ∈ int K` and `ρ = ‖ỹ - y‖_{y,∞}` satisfies
`ρ Λ_∞(y) ≤ 1/20`, then `σ_∞(ỹ) ≤ (3/2) max(σ_∞(y), √ϑ_max)`. -/
theorem continuation_speed (P : ConicProgram X) (hP : P.Standing) {y y' : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) (hy' : ∀ k, y' k ∈ interior (P.K k)) {L s : ℝ}
    (hL : P.StabBound y L) (hs : P.SpeedBound y s) (h : P.maxNorm y (y' - y) * L ≤ 1 / 20) :
    P.SpeedBound y' (3 / 2 * max s (Real.sqrt P.ϑmax)) := by
  have hs0 : 0 ≤ s := speedBound_nonneg hP hy hs
  have hϑ1 : 1 ≤ Real.sqrt P.ϑmax := Real.one_le_sqrt.2 hP.ϑmax_ge_one
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = max s (Real.sqrt P.ϑmax) := ⟨_, rfl⟩
  rw [← hσdef]
  have hσ1 : 1 ≤ σ := hσdef ▸ le_max_of_le_right hϑ1
  have hsσ : s ≤ σ := hσdef ▸ le_max_left _ _
  have hϑσ : Real.sqrt P.ϑmax ≤ σ := hσdef ▸ le_max_right _ _
  by_cases hX : ∀ x : X, x = 0
  · intro z hz
    show P.wMax _ (P.Gv z) ≤ _
    rw [hX z, Gv_zero, wMax_zero]
    linarith
  simp only [not_forall] at hX
  obtain ⟨x₀, hx₀⟩ := hX
  have : Nontrivial X := ⟨⟨x₀, 0, hx₀⟩⟩
  have hL1 : 1 ≤ L := (stability_elementary P hP hy).1 this L hL
  have hL' : P.StabBound y' (3 / 2 * L) := continuation_stab_point P hP hy hy' hL h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = P.maxNorm y (y' - y) := ⟨_, rfl⟩
  rw [← hρdef] at h
  have hρ0 : 0 ≤ ρ := hρdef ▸ wMax_nonneg _ _
  have hρ20 : ρ ≤ 1 / 20 := by nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hW := hP.posDef hy
  have hW' := hP.posDef hy'
  obtain ⟨hmax_up, hmax_lo, hcorr⟩ :=
    cmp_consequences (P := P) hW' hρ0 (by linarith) (hess_cmp hP hy hρdef (by linarith))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 - ρ)⁻¹ := ⟨_, rfl⟩
  rw [← ha] at hmax_up hmax_lo hcorr
  have ha0 : 0 ≤ a := by rw [ha]; exact (inv_pos.2 h1ρ).le
  have ham : a * (1 - ρ) = 1 := by rw [ha]; exact inv_mul_cancel₀ h1ρ.ne'
  have hζ : 0 ≤ a ^ 2 - 1 := by nlinarith
  intro z' hz'
  -- `Q_{y'} y' = Q_{y'} (y' - y) + Q_y y + (Q_{y'} y - Q_y y)`
  obtain ⟨z, hz⟩ := exists_isProjW hP.θ_pos hP.injective hW y
  obtain ⟨z'', hz''⟩ := exists_isProjW hP.θ_pos hP.injective hW' y
  obtain ⟨z₁, hz₁⟩ := exists_isProjW hP.θ_pos hP.injective hW' (y' - y)
  choose b hb using fun k =>
    (hW' k).exists_inv (P.H y' k (y k - P.G k z) - P.H y k (y k - P.G k z))
  have hbproj := isProjW_corr hP.θ_pos hW hW' hz hz'' hb
  have hsum : P.IsProjW (P.H y') y' (z₁ + z'') := by
    have := isProjW_add hP.θ_pos hW' hz₁ hz''
    rwa [sub_add_cancel] at this
  have hz'eq : z' = z₁ + z'' := isProjW_unique hP.θ_pos hP.injective hW' hz' hsum
  have hGz' : P.Gv z' = P.Gv z₁ + P.Gv z + P.Gv (z'' - z) := by
    rw [hz'eq, Gv_add, Gv_sub]; abel
  -- the three terms
  have t1 : P.wMax (P.H y') (P.Gv z₁) ≤ 3 / 2 * L * (a * ρ) := by
    refine (hL' (y' - y) z₁ hz₁).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hρdef]; exact hmax_up _
  have t2 : P.wMax (P.H y') (P.Gv z) ≤ a * s :=
    (hmax_up _).trans (mul_le_mul_of_nonneg_left (hs z hz) ha0)
  have hyGz : P.wMax (P.H y) (y - P.Gv z) ≤ Real.sqrt P.ϑmax + s :=
    (wMax_sub_le hW y (P.Gv z)).trans (add_le_add (wMax_H_self_le hP hy) (hs z hz))
  have hb' : P.wMax (P.H y') b ≤ (a ^ 2 - 1) * (a * (Real.sqrt P.ϑmax + s)) :=
    (wMax_le' (mul_nonneg hζ (wMax_nonneg _ _)) fun k =>
      (wNorm_corr_le (hW k) (hW' k) hζ (hcorr k) (hb k)).trans
        (mul_le_mul_of_nonneg_left (wNorm_le_wMax (P.H y') (y - P.Gv z) k) hζ)).trans
      (mul_le_mul_of_nonneg_left ((hmax_up _).trans (mul_le_mul_of_nonneg_left hyGz ha0)) hζ)
  have t3 : P.wMax (P.H y') (P.Gv (z'' - z)) ≤
      3 / 2 * L * ((a ^ 2 - 1) * (a * (Real.sqrt P.ϑmax + s))) :=
    (hL' b (z'' - z) hbproj).trans (mul_le_mul_of_nonneg_left hb' (by linarith))
  calc P.maxNorm y' (P.Gv z') = P.wMax (P.H y') (P.Gv z₁ + P.Gv z + P.Gv (z'' - z)) := by
        unfold maxNorm; rw [hGz']
    _ ≤ P.wMax (P.H y') (P.Gv z₁ + P.Gv z) + P.wMax (P.H y') (P.Gv (z'' - z)) :=
        wMax_add_le hW' _ _
    _ ≤ P.wMax (P.H y') (P.Gv z₁) + P.wMax (P.H y') (P.Gv z) +
          P.wMax (P.H y') (P.Gv (z'' - z)) := by
        linarith [wMax_add_le hW' (P.Gv z₁) (P.Gv z)]
    _ ≤ 3 / 2 * L * (a * ρ) + a * s +
          3 / 2 * L * ((a ^ 2 - 1) * (a * (Real.sqrt P.ϑmax + s))) := by linarith
    _ ≤ 3 / 2 * σ :=
        speed_numeric hρ0 hL1 h ham hs0 hsσ (Real.sqrt_nonneg _) hϑσ hσ1

/-- **Lemma 4.10: distance from proximity.**  Let `μ > 0`, `u° = u(μ)` with
`Λ_∞(u°) ≤ Λ̄`, and `(x, λ)` strictly feasible with `Π_∞(x, λ; μ) ≤ β` and
`ρ = ‖u - u°‖_{u°,∞} ≤ 1/(20 Λ̄)`.  Then `ρ ≤ (7/4) Λ̄ β`. -/
theorem distance_from_proximity (P : ConicProgram X) (hP : P.Standing) {μ β Λbar : ℝ}
    (hμ : 0 < μ) (hΛ : 0 < Λbar) {xc x : X} {l : P.Y} (hxc : P.IsCentral μ xc)
    (hL : P.StabBound (P.u xc) Λbar) (h : P.StrictlyFeasible x l) (hπ : ∀ k, P.prox x l μ k ≤ β)
    (hρ : P.maxNorm (P.u xc) (P.u x - P.u xc) ≤ 1 / (20 * Λbar)) :
    P.maxNorm (P.u xc) (P.u x - P.u xc) ≤ 7 / 4 * Λbar * β := by
  obtain ⟨hx, hlK, hl⟩ := h
  have hxc_int := hxc.1
  have hβ0 : 0 ≤ β := (prox_nonneg hP hx l μ ⟨0, hP.pos⟩).trans (hπ _)
  -- the trivial case `X = 0`
  by_cases hX : ∀ x : X, x = 0
  · have e : P.u x - P.u xc = 0 := by rw [hX x, hX xc, sub_self]
    rw [e]
    show P.wMax _ 0 ≤ _
    rw [wMax_zero]
    positivity
  simp only [not_forall] at hX
  obtain ⟨x₀, hx₀⟩ := hX
  have : Nontrivial X := ⟨⟨x₀, 0, hx₀⟩⟩
  have hΛ1 : 1 ≤ Λbar := (stability_elementary P hP hxc_int).1 this Λbar hL
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = P.maxNorm (P.u xc) (P.u x - P.u xc) := ⟨_, rfl⟩
  rw [← hρdef] at hρ ⊢
  have hρ0 : 0 ≤ ρ := hρdef ▸ wMax_nonneg _ _
  have hρL : ρ * Λbar ≤ 1 / 20 := by
    rw [le_div_iff₀ (by positivity)] at hρ
    linarith
  have hρ20 : ρ ≤ 1 / 20 := by nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hr : ∀ k, localNorm (P.F k) (P.u xc k) (P.u x k - P.u xc k) ≤ ρ := fun k => by
    rw [hρdef]; exact wNorm_le_wMax (P.H (P.u xc)) (P.u x - P.u xc) k
  -- the averaged Hessian `W̄ = ∫₀¹ H(u° + τ (u - u°)) dτ`
  obtain ⟨Wb, hWbdef⟩ : ∃ Wb : P.Weight,
      Wb = fun k => avgHess (P.F k) (P.u xc k) (P.u x k - P.u xc k) := ⟨_, rfl⟩
  have hWb : ∀ k, gradient (P.F k) (P.u x k) - gradient (P.F k) (P.u xc k) =
      Wb k (P.u x k - P.u xc k) ∧
      ∀ v, (1 - ρ) ^ 2 * inner ℝ (P.H (P.u xc) k v) v ≤ inner ℝ (Wb k v) v ∧
        inner ℝ (Wb k v) v ≤ inner ℝ (P.H (P.u xc) k v) v / (1 - ρ) ^ 2 := fun k => by
    obtain ⟨h1, -, h3⟩ :=
      avgHess_props (hP.cone k) (hP.barrier k) (hxc_int k) (hr k) (by linarith)
    rw [show P.u xc k + (P.u x k - P.u xc k) = P.u x k by abel] at h1
    rw [hWbdef]
    exact ⟨h1, h3⟩
  have hWbpos : ∀ k, IsPosDef (Wb k) := fun k => by
    rw [hWbdef]
    exact avgHess_posDef (hP.cone k) (hP.barrier k) (hxc_int k) (hr k) (by linarith)
  have hcmp := fun k => (hWb k).2
  -- Lemma 4.8: `Λ_∞(W̄) ≤ (3/2) Λ̄`
  have hLb : P.StabBoundW Wb (3 / 2 * Λbar) :=
    continuation_stab P hP.θ_pos hP.injective (hP.posDef hxc_int) hWbpos hρ0 (by linarith)
      hcmp hL hρL
  -- `u - u° = Q_{W̄} W̄⁻¹ ψ`
  choose p hp using fun k => (hWbpos k).exists_inv (P.resid x l μ k)
  have hproj : P.IsProjW Wb p (x - xc) := by
    rw [isProjW_iff' hP.θ_pos hWbpos]
    intro d
    have e : ∀ k, Wb k (P.G k (x - xc) - p k) =
        gradient (P.F k) (P.u x k) - gradient (P.F k) (P.u xc k) - P.resid x l μ k := by
      intro k
      rw [map_sub, ← u_sub_u, hp k, ← (hWb k).1]
    have hc0 := hxc.gradPhi_eq_zero hP d
    have hψ := gradPhi_eq_resid hP hl hμ.ne' x d
    unfold gradPhi at hc0 hψ
    simp only [e, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    linarith
  -- `‖p‖_{W̄,∞} ≤ β / (1 - ρ)²`
  have hpβ : P.wMax Wb p ≤ β / (1 - ρ) ^ 2 := wMax_le' (by positivity) fun k => by
    rw [← wDualNorm_apply (hWbpos k) (p k), hp k]
    have h1 : wDualNorm (Wb k) (P.resid x l μ k) ≤
        wDualNorm (P.H (P.u xc) k) (P.resid x l μ k) / (1 - ρ) :=
      wDualNorm_le_of_le (hP.posDef hxc_int k) (hWbpos k) h1ρ (fun v => (hcmp k v).1) _
    have h2 : wDualNorm (P.H (P.u xc) k) (P.resid x l μ k) ≤ β / (1 - ρ) := by
      have hr1 : localNorm (P.F k) (P.u xc k) (P.u x k - P.u xc k) < 1 := by
        linarith [hr k]
      obtain ⟨-, -, -, hD⟩ := barrier_dikin (hP.cone k) (hP.barrier k) (hxc_int k) hr1
      have hd := (hD (P.resid x l μ k)).1
      rw [show P.u xc k + (P.u x k - P.u xc k) = P.u x k by abel] at hd
      have hπk : dualLocalNorm (P.F k) (P.u x k) (P.resid x l μ k) ≤ β := hπ k
      have hn : 0 ≤ wDualNorm (P.H (P.u xc) k) (P.resid x l μ k) :=
        wDualNorm_nonneg (hP.posDef hxc_int k) _
      rw [le_div_iff₀ h1ρ, mul_comm]
      calc (1 - ρ) * wDualNorm (P.H (P.u xc) k) (P.resid x l μ k)
          ≤ (1 - localNorm (P.F k) (P.u xc k) (P.u x k - P.u xc k)) *
              dualLocalNorm (P.F k) (P.u xc k) (P.resid x l μ k) :=
            mul_le_mul_of_nonneg_right (by linarith [hr k]) hn
        _ ≤ β := hd.trans hπk
    calc wDualNorm (Wb k) (P.resid x l μ k)
        ≤ wDualNorm (P.H (P.u xc) k) (P.resid x l μ k) / (1 - ρ) := h1
      _ ≤ β / (1 - ρ) / (1 - ρ) := div_le_div_of_nonneg_right h2 h1ρ.le
      _ = β / (1 - ρ) ^ 2 := by rw [div_div, sq]
  -- back to the norm of `u°`
  obtain ⟨-, hmax_lo, -⟩ := cmp_consequences (P := P) hWbpos hρ0 (by linarith) hcmp
  have hGv : P.Gv (x - xc) = P.u x - P.u xc := by
    ext k : 1
    rw [Pi.sub_apply, u_sub_u]
    rfl
  have hfin : ρ ≤ (1 - ρ)⁻¹ * (3 / 2 * Λbar * (β / (1 - ρ) ^ 2)) := by
    calc ρ = P.wMax (P.H (P.u xc)) (P.Gv (x - xc)) := by rw [hρdef, hGv]; rfl
      _ ≤ (1 - ρ)⁻¹ * P.wMax Wb (P.Gv (x - xc)) := hmax_lo _
      _ ≤ (1 - ρ)⁻¹ * (3 / 2 * Λbar * P.wMax Wb p) :=
          mul_le_mul_of_nonneg_left (hLb p (x - xc) hproj) (inv_nonneg.2 h1ρ.le)
      _ ≤ (1 - ρ)⁻¹ * (3 / 2 * Λbar * (β / (1 - ρ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpβ (by positivity))
            (inv_nonneg.2 h1ρ.le)
  have e3 : (1 - ρ)⁻¹ * (3 / 2 * Λbar * (β / (1 - ρ) ^ 2)) =
      3 / 2 * Λbar * β / (1 - ρ) ^ 3 := by
    field_simp
  rw [e3] at hfin
  have hc : (19 / 20 : ℝ) ^ 3 ≤ (1 - ρ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  calc ρ ≤ 3 / 2 * Λbar * β / (1 - ρ) ^ 3 := hfin
    _ ≤ 3 / 2 * Λbar * β / (19 / 20) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hc
    _ ≤ 7 / 4 * Λbar * β := by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Λbar) hβ0]

/-! ### Shared helpers -/

section SharedHelpers

variable {P : ConicProgram X}

/-- `π_k ≤ Π_2`. -/
lemma prox_le_proxTwo (hP : P.Standing) (x : X) (l : P.Y) (μ : ℝ) (k : Fin P.n) :
    P.prox x l μ k ≤ P.proxTwo x l μ := by
  have hb : 0 ≤ P.proxTwo x l μ := Real.sqrt_nonneg _
  apply le_of_sq_le_sq_of_nonneg hb
  rw [proxTwo_sq hP]
  have hw : ∀ j, 0 ≤ P.θ j / P.θmin * P.prox x l μ j ^ 2 := fun j =>
    mul_nonneg (div_nonneg (hP.θ_pos j).le hP.θmin_pos.le) (sq_nonneg _)
  have h1 : 1 ≤ P.θ k / P.θmin := by rw [one_le_div hP.θmin_pos]; exact hP.θmin_le k
  calc P.prox x l μ k ^ 2 ≤ P.θ k / P.θmin * P.prox x l μ k ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) h1
    _ ≤ ∑ j, P.θ j / P.θmin * P.prox x l μ j ^ 2 :=
        Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ k)

/-- The Newton pair is strictly feasible when every nodal step is below `1` and every nodal
proximity of the new pair is below `1`. -/
lemma newton_pair_feasible (hP : P.Standing) {x d : X} (hx : P.Interior x) {μ : ℝ} (hμ : 0 < μ)
    (hd : P.IsNewtonStep μ x d) (hk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) < 1)
    (hπ : ∀ k, P.prox (x + d) (P.newtonDual μ x d) μ k < 1) :
    P.StrictlyFeasible (x + d) (P.newtonDual μ x d) := by
  have hdual := newtonDual_dualEq hP hμ.ne' hx hd
  have hnode := fun k => newton_node hP hx hμ k (hk k)
  refine ⟨fun k => (hnode k).1, fun k => ?_, hdual⟩
  have hθμ : 0 < P.θ k * μ := mul_pos (hP.θ_pos k) hμ
  have hc := (barrier_dual_interior (hP.cone k) (hP.barrier k) (hnode k).1).2
    ((P.θ k * μ)⁻¹ • P.newtonDual μ x d k) (hπ k)
  have := smul_mem_interior_dualCone hc hθμ
  rwa [smul_smul, mul_inv_cancel₀ hθμ.ne', one_smul] at this

/-- `r̄ < 1/2` for `β < 1/4`. -/
lemma rbar_lt_half {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 4) : rbar β < 1 / 2 := by
  have hs : Real.sqrt β < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hβ0 hβ
  have hs0 := Real.sqrt_nonneg β
  unfold rbar
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma rbar_nonneg (β : ℝ) : 0 ≤ rbar β := by
  unfold rbar
  have := Real.sqrt_nonneg β
  positivity

/-- `r̄² / (1 - r̄)² = 4β`. -/
lemma rbar_sq {β : ℝ} (hβ0 : 0 ≤ β) : rbar β ^ 2 / (1 - rbar β) ^ 2 = 4 * β := by
  have hs0 := Real.sqrt_nonneg β
  have h1 : 0 < 1 + 2 * Real.sqrt β := by positivity
  have e : rbar β / (1 - rbar β) = 2 * Real.sqrt β := by
    have e2 : 1 - rbar β = 1 / (1 + 2 * Real.sqrt β) := by
      unfold rbar
      rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
      ring
    rw [e2, div_div_eq_mul_div, div_one]
    unfold rbar
    rw [div_mul_cancel₀ _ h1.ne']
  rw [← div_pow, e, mul_pow, Real.sq_sqrt hβ0]
  ring

/-- `b ↦ b² / (1 - b)²` is monotone on `[0, 1)`. -/
lemma sq_div_one_sub_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a ^ 2 / (1 - a) ^ 2 ≤ b ^ 2 / (1 - b) ^ 2 := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : a * (1 - b) ≤ b * (1 - a) := by nlinarith
  have h3 : 0 ≤ a * (1 - b) := mul_nonneg ha h1.le
  nlinarith [mul_le_mul this this h3 (by nlinarith)]

/-- `r̄ ≤ 1/2` for `β ≤ 1/4`. -/
lemma rbar_le_half {β : ℝ} (hβ : β ≤ 1 / 4) : rbar β ≤ 1 / 2 := by
  have hs : Real.sqrt β ≤ 1 / 2 := by
    calc Real.sqrt β ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hβ
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs0 := Real.sqrt_nonneg β
  unfold rbar
  rw [div_le_iff₀ (by positivity)]
  linarith

end SharedHelpers

end ConicProgram

end IPM
