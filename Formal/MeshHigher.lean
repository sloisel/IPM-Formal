module

public import Formal.Variational
public import Formal.PerNode
public import Formal.Green

/-!
# Theorem `t:mesh2d`: higher dimensions

The assembly of Lemma `l:green` (the stability constant from the Green's function), Theorem
`t:endpath` (the end of the path) and Theorem `t:main` (c) (radius refinement).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Metric

namespace IPM

variable {d : ℕ}

/-- `log n ≥ 1` for `n ≥ 3`. -/
lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) < 3 by norm_num]
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

namespace Discretization

variable {D : Discretization d}

/-- A bound on `Λ_{∞,𝒬}` is at least `1` when some nodal gradient field is not zero: such a
field is its own projection. -/
lemma one_le_of_gradStabBound (hθ : ∀ k, 0 < D.θ k)
    {W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hW : ∀ k, IsPosDef (W k)) {z : EuclideanSpace ℝ (Fin D.m)} {k₀ : Fin D.n}
    (hk₀ : D.grad k₀ z ≠ 0) {L : ℝ} (hL : D.GradStabBound (quadOf W) L) : 1 ≤ L := by
  have hpos : 0 < ⨆ k, Real.sqrt (quadOf W k (D.grad k z)) := by
    have h1 : 0 < Real.sqrt (quadOf W k₀ (D.grad k₀ z)) := Real.sqrt_pos.2 ((hW k₀).2 _ hk₀)
    exact lt_of_lt_of_le h1 (le_ciSup (f := fun k => Real.sqrt (quadOf W k (D.grad k z)))
      (Finite.bddAbove_range _) k₀)
  have hproj : D.IsGradProj (quadOf W) (fun k => D.grad k z) z := by
    intro z'
    simp only [sub_self, quadOf, map_zero, inner_zero_right, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hθ k).le ((hW k).nonneg _)
  have h := hL _ z hproj
  by_contra hlt
  have : L * (⨆ k, Real.sqrt (quadOf W k (D.grad k z))) <
      ⨆ k, Real.sqrt (quadOf W k (D.grad k z)) := by
    nlinarith
  linarith

/-- `ω_θ ≤ ∑_k ω_k = |Ω|`: `ω_θ` is a minimum of the `ω_k/θ_k`, whose `θ`-average is `∑_k ω_k`. -/
lemma ωθ_le_sum (hθ : ∀ k, 0 < D.θ k) (hθsum : ∑ k, D.θ k = 1) : D.ωθ ≤ ∑ k, D.ω k := by
  calc D.ωθ = ∑ k, D.θ k * D.ωθ := by rw [← Finset.sum_mul, hθsum, one_mul]
    _ ≤ ∑ k, D.θ k * (D.ω k / D.θ k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ωθ_le k) (hθ k).le
    _ = ∑ k, D.ω k := Finset.sum_congr rfl fun k _ => by field_simp [(hθ k).ne']

/-- `r_θ > 0`. -/
lemma rθ_pos (hn : 0 < D.n) (hθ : ∀ k, 0 < D.θ k) (hω : ∀ k, 0 < D.ω k) : 0 < D.rθ := by
  have h1 : D.ω ⟨0, hn⟩ / D.θ ⟨0, hn⟩ ≤ ⨆ k, D.ω k / D.θ k :=
    le_ciSup (f := fun k => D.ω k / D.θ k) (Finite.bddAbove_range _) ⟨0, hn⟩
  have h2 : 0 < D.ω ⟨0, hn⟩ / D.θ ⟨0, hn⟩ := div_pos (hω _) (hθ _)
  exact div_pos (lt_of_lt_of_le h2 h1) (ωθ_pos hn hθ hω)

end Discretization

variable {K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))} {F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}

/-- The Hessian of `ℰ` at a point of `R` is positive definite. -/
lemma hessOp_energy_posDef {R : Set (EuclideanSpace ℝ (Fin d))} {δ μbar L1 L2 lam L3 : ℝ}
    (hEC : EndConstants K0 F0 R δ μbar L1 L2 lam L3) (hE : EnergyHyp K0)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ R) : IsPosDef (hessOp (energy K0) q) := by
  obtain ⟨⟨hδ, hμbar, hlam⟩, hregδ, -, -, -, heig, -⟩ := hEC
  have hRδ : R ⊆ cthickening δ R := self_subset_cthickening R
  have hC2 : ContDiffAt ℝ 2 (energy K0) q :=
    (hE.contDiffAt_energy (F0 := F0) (hregδ _ (hRδ hq))).of_le (by norm_num)
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · rw [hessOp_symm_of_contDiffAt hC2 v w, real_inner_comm]
  · have h1 := heig _ (hRδ hq) v
    have h2 : 0 < lam * ‖v‖ ^ 2 := mul_pos hlam (pow_pos (norm_pos_iff.2 hv) 2)
    exact lt_of_lt_of_le h2 h1

/-- The Hessian of `ℰ` at a regular gradient is positive definite. -/
lemma hessOp_energy_posDef_of_regular (hE : EnergyHyp K0) {q : EuclideanSpace ℝ (Fin d)}
    (hq : IsRegularGradient K0 F0 q) : IsPosDef (hessOp (energy K0) q) := by
  have hC2 : ContDiffAt ℝ 2 (energy K0) q :=
    (hE.contDiffAt_energy (F0 := F0) hq).of_le (by norm_num)
  refine ⟨fun v w => ?_, fun v hv => hq.2 v hv⟩
  rw [hessOp_symm_of_contDiffAt hC2 v w, real_inner_comm]

/-- A positive multiple of a positive definite operator is positive definite. -/
lemma IsPosDef.smul_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : E →L[ℝ] E} (hW : IsPosDef W) {c : ℝ} (hc : 0 < c) : IsPosDef (c • W) := by
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      hW.1 v w]
  · simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    exact mul_pos hc (hW.2 v hv)

namespace ElemDisc

/-- The nodal gradients of the vertex rule are the elementwise gradients. -/
lemma nodalGrad_eq (ED : ElemDisc d) (hVR : ED.IsVertexRule) (x : ED.Var) (k : Fin ED.n) :
    ED.nodalGrad x k = ED.elemGrad x (ED.elem k) := by
  simp only [Discretization.nodalGrad, elemGrad, hVR.1 k, hVR.2.1 k]

/-- Every element carries a node. -/
lemma exists_node (ED : ElemDisc d) (hVR : ED.IsVertexRule) (τ : Fin ED.nel) :
    ∃ k, ED.elem k = τ := by
  have h := hVR.2.2.1 τ
  have hne : (Finset.univ.filter fun k => ED.elem k = τ).Nonempty := by
    rw [← Finset.card_pos, h]; omega
  obtain ⟨k, hk⟩ := hne
  exact ⟨k, (Finset.mem_filter.1 hk).2⟩

/-- The vertex rule puts `d + 1` nodes on an element, so there are at least `d + 1` nodes. -/
lemma succ_le_n (ED : ElemDisc d) (hVR : ED.IsVertexRule) (τ : Fin ED.nel) : d + 1 ≤ ED.n := by
  have h := hVR.2.2.1 τ
  have := Finset.card_le_univ (Finset.univ.filter fun k => ED.elem k = τ)
  rw [Fintype.card_fin] at this
  omega

set_option maxHeartbeats 800000 in
/-- **Theorem `t:mesh2d`: higher dimensions** (see `higher_dimensions`). -/
theorem higher_dimensions_main (hd : 2 ≤ d) (δ μbar L1 L2 lam L3 r CG ϑ0 : ℝ) :
    ∃ c₀ > 0, ∃ C : ℝ, ∀ (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
      (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact R → EndConstants K0 F0 R δ μbar L1 L2 lam L3 →
      ∀ ED : ElemDisc d, ED.IsVertexRule → (ED.toConic K0 F0 ϑ0).Standing → 0 < ED.m →
      (∀ k, 0 < ED.ω k) → ED.rθ ≤ r →
      ∀ xs, (ED.toConic K0 F0 ϑ0).IsSolution xs → (∀ k, ED.nodalGrad xs k ∈ R) →
      ED.GreenBound (fun τ => hessOp (energy K0) (ED.elemGrad xs τ)) CG →
      let Λs := ED.gradStab (ED.wStar K0 xs)
      let μ₁ := c₀ * ED.ωθ / (Λs * (1 + Λs))
      ED.GradStabBound (ED.wStar K0 xs) (Real.sqrt ED.rθ * CG * Real.log ED.n) ∧
      c₀ * ED.ωθ / (2 * ED.rθ * CG ^ 2 * Real.log ED.n ^ 2) ≤ μ₁ ∧
      ∀ (x₀ : ED.Var) (μ₀ βc ε : ℝ) (V : ℕ → Submodule ℝ ED.Var) (J : ℕ) (A : Set ℝ),
        (ED.toConic K0 F0 ϑ0).Interior x₀ → 0 < μ₀ → μ₀ ≤ μ₁ → IsHierarchy V J → 0 < βc →
        0 < ε → 4 * ε ≤ 5 * (ED.toConic K0 F0 ϑ0).ϑbar * μ₀ → A ⊆ Set.Ioo 0 1 →
        (∀ η > 0, {α ∈ A | η < α}.Finite) →
        let L := Real.log (5 * (ED.toConic K0 F0 ϑ0).ϑbar * μ₀ / (4 * ε))
        let Γ : ℕ := max 1 ⌈Real.logb 4 (150 * (1 + 3 / 2 * Λs) ^ 2)⌉₊
        (∀ c i r t, (ED.toConic K0 F0 ϑ0).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t →
          (i : ℝ) ≤ C * Real.log ED.n ^ 2 * L + Γ) ∧
        (∃ c i r t, (ED.toConic K0 F0 ϑ0).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t ∧
          (ED.toConic K0 F0 ϑ0).gap t.cur.x t.cur.l ≤ ε) ∧
        L ≤ Real.log (c₀ * ϑ0 * (∑ k, ED.ω k) / ε) := by
  obtain ⟨c₀, hc₀, hend⟩ := Discretization.end_of_path_main (d := d) δ μbar L1 L2 lam L3
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = 1 + 3 / 2 * Real.sqrt r * |CG| := ⟨_, rfl⟩
  refine ⟨c₀, hc₀, 800 * Real.sqrt ϑ0 * A1 ^ 2, ?_⟩
  intro K0 F0 R hR hEC ED hVR hP hm hω hrθ xs hxs hxR hGB
  dsimp only
  have hlam : 0 < lam := hEC.pos.2.2
  have hθ : ∀ k, 0 < ED.θ k := hP.θ_pos
  have hθsum : ∑ k, ED.θ k = 1 := hP.θ_sum
  have hn : 0 < ED.n := hP.pos
  have hn3 : 3 ≤ ED.n := by
    have := ED.succ_le_n hVR (ED.elem ⟨0, hn⟩); omega
  have hlog1 : 1 ≤ Real.log ED.n := one_le_log_of_three_le hn3
  have hE := (ED.slackHyp hP hω).energyHyp
  have hωθ : 0 < ED.ωθ := Discretization.ωθ_pos hn hθ hω
  have hrθ0 : 0 < ED.rθ := Discretization.rθ_pos hn hθ hω
  have hA1ge : 1 ≤ A1 := by
    rw [hA1]
    have : 0 ≤ 3 / 2 * Real.sqrt r * |CG| := by positivity
    linarith
  -- the limit weights and a nonzero nodal gradient field
  obtain ⟨Ws, hWsPD, hWsq⟩ := Discretization.wStar_quadOf hEC hP hω hxR
  obtain ⟨z, k₀, hk₀⟩ : ∃ (z : EuclideanSpace ℝ (Fin ED.m)) (k₀ : Fin ED.n), ED.grad k₀ z ≠ 0 := by
    have hz : ((EuclideanSpace.single (⟨0, hm⟩ : Fin ED.m) (1 : ℝ),
        (0 : Fin ED.n → ℝ)) : ED.Var) ≠ 0 := by
      intro h
      have := congrArg (fun p : ED.Var => p.1 ⟨0, hm⟩) h
      simp at this
    obtain ⟨k, hk⟩ := hP.Gv_injective hz
    refine ⟨EuclideanSpace.single (⟨0, hm⟩ : Fin ED.m) (1 : ℝ), k, fun h0 => hk ?_⟩
    simp [h0]
  obtain ⟨Λs, hΛsdef⟩ : ∃ Λs, Λs = ED.gradStab (ED.wStar K0 xs) := ⟨_, rfl⟩
  rw [← hΛsdef]
  have hΛ1 : 1 ≤ Λs := by
    rw [hΛsdef, ← hWsq]
    exact Discretization.one_le_of_gradStabBound hθ hWsPD hk₀
      (Discretization.gradStabBound_gradStab hθ hWsPD)
  -- (A): Lemma `l:green` with the bound (e:green)
  obtain ⟨Dτ, hDτ⟩ : ∃ Dτ : Fin ED.nel → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Dτ = fun τ => hessOp (energy K0) (ED.elemGrad xs τ) := ⟨_, rfl⟩
  rw [← hDτ] at hGB
  have hDPD : ∀ τ, IsPosDef (Dτ τ) := by
    intro τ
    obtain ⟨k, hk⟩ := ED.exists_node hVR τ
    rw [hDτ]
    dsimp only
    rw [← hk, ← ED.nodalGrad_eq hVR]
    exact hessOp_energy_posDef hEC hE (hxR k)
  obtain ⟨M, hM⟩ : ∃ M, M = ⨆ τ, ‖Dτ τ‖ := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    have hd0 : 0 < d := by omega
    have hv : (EuclideanSpace.single (⟨0, hd0⟩ : Fin d) (1 : ℝ)) ≠ 0 := by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd0⟩) h
      simp at this
    have h1 := (hDPD (ED.elem ⟨0, hn⟩)).2 _ hv
    have h2 : 0 < ‖Dτ (ED.elem ⟨0, hn⟩)‖ := by
      rw [norm_pos_iff]
      intro h0
      rw [h0] at h1
      simp at h1
    rw [hM]
    exact lt_of_lt_of_le h2 (le_ciSup (f := fun τ => ‖Dτ τ‖) (Finite.bddAbove_range _) _)
  have hG : ∀ τ₀ η, ‖η‖ = 1 → ∀ g, ED.IsGreen Dτ τ₀ η g →
      ED.gradL1 g ≤ CG * Real.log ED.n / M := by
    intro τ₀ η hη g hg
    have h := hGB τ₀ η hη g hg
    rw [← hM] at h
    rw [le_div_iff₀ hMpos]
    linarith [mul_comm M (ED.gradL1 g)]
  have hA := ED.green_stability_main hVR hθ Dτ hDPD hG
  have hwq : (fun k v => ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) v) v) = ED.wStar K0 xs := by
    funext k v
    rw [hDτ]
    simp only [Discretization.wStar, hess, ED.nodalGrad_eq hVR]
  rw [hwq, ← hM] at hA
  have hAeq : Real.sqrt ED.rθ * M * (CG * Real.log ED.n / M) =
      Real.sqrt ED.rθ * CG * Real.log ED.n := by
    field_simp
  rw [hAeq] at hA
  -- the bound on `Λ*`
  have hB1 : 1 ≤ Real.sqrt ED.rθ * CG * Real.log ED.n := by
    rw [← hWsq] at hA
    exact Discretization.one_le_of_gradStabBound hθ hWsPD hk₀ hA
  have hΛle : Λs ≤ Real.sqrt ED.rθ * CG * Real.log ED.n := by
    rw [hΛsdef]
    exact Discretization.gradStab_le (by linarith) hA
  have hΛA : 1 + 3 / 2 * Λs ≤ A1 * Real.log ED.n := by
    have hs : Real.sqrt ED.rθ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrθ
    have hl0 : 0 ≤ Real.log ED.n := by linarith
    have h1 : Real.sqrt ED.rθ * CG * Real.log ED.n ≤ Real.sqrt r * |CG| * Real.log ED.n := by
      calc Real.sqrt ED.rθ * CG * Real.log ED.n
          ≤ Real.sqrt ED.rθ * |CG| * Real.log ED.n := by
            gcongr
            exact le_abs_self CG
        _ ≤ Real.sqrt r * |CG| * Real.log ED.n := by gcongr
    have e : A1 * Real.log ED.n = Real.log ED.n + 3 / 2 * (Real.sqrt r * |CG| * Real.log ED.n) := by
      rw [hA1]; ring
    rw [e]
    linarith
  refine ⟨hA, ?_, ?_⟩
  · -- (B)
    have hpos : 0 < Λs * (1 + Λs) := by positivity
    have hle : Λs * (1 + Λs) ≤ 2 * ED.rθ * CG ^ 2 * Real.log ED.n ^ 2 := by
      have e : 2 * ED.rθ * CG ^ 2 * Real.log ED.n ^ 2 =
          2 * (Real.sqrt ED.rθ * CG * Real.log ED.n) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hrθ0.le]; ring
      rw [e]
      have h0 : 0 ≤ Λs := by linarith
      nlinarith [mul_le_mul hΛle hΛle h0 (by linarith)]
    exact div_le_div_of_nonneg_left (by positivity) hpos hle
  -- (C): Algorithm `alg:refine`
  intro x₀ μ₀ βc ε V J A hx₀ hμ₀ hμ₀₁ hV hβc hε hεμ hA01 hAfin
  choose! xc hxc using fun μ (hμ : 0 < μ) =>
    ((ConicProgram.central_path (ED.toConic K0 F0 ϑ0) hP).1 μ hμ).exists
  have hendT := hend K0 F0 ϑ0 R hR hEC ED.toDiscretization hP hω xs hxs hxR xc hxc
  dsimp only at hendT
  rw [← hΛsdef] at hendT
  obtain ⟨hend1, -⟩ := hendT
  have hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, (ED.toConic K0 F0 ϑ0).IsCentral μ x →
      (ED.toConic K0 F0 ϑ0).StabBound ((ED.toConic K0 F0 ϑ0).u x) (1 + 3 / 2 * Λs) := by
    intro μ hμ hμ0 x hx
    rw [ConicProgram.isCentral_unique hP hx (hxc μ hμ)]
    exact (hend1 μ hμ (hμ0.trans hμ₀₁)).2
  have hΛbar : 1 ≤ 1 + 3 / 2 * Λs := by linarith
  have := hP.nonempty
  have hϑmax : (ED.toConic K0 F0 ϑ0).ϑmax = ϑ0 := ciSup_const
  have hϑbar : (ED.toConic K0 F0 ϑ0).ϑbar = ϑ0 := by
    simp only [ConicProgram.ϑbar]
    rw [← Finset.sum_mul, hθsum, one_mul]
  have hϑ0 : 1 ≤ ϑ0 := hP.ϑ_ge_one ⟨0, hn⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (5 * (ED.toConic K0 F0 ϑ0).ϑbar * μ₀ / (4 * ε)) :=
    ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hΓ : (600 : ℝ) * (1 + 3 / 2 * Λs) ^ 2 * (1 / 4) = 150 * (1 + 3 / 2 * Λs) ^ 2 := by ring
  have hl0 : 0 ≤ Real.log ED.n := by linarith
  have hsr : Real.sqrt ED.rθ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrθ
  refine ⟨fun c i rc t ht => ?_, ?_, ?_⟩
  · have h := (ConicProgram.per_node_bound_c_counts _ hP hx₀ hμ₀ hΛbar hpath (β₀ := 1 / 4)
      (by norm_num) le_rfl hβc hε hεμ hV hA01 hAfin c i rc t ht).2.1
    rw [hΓ, hϑmax, ← hL] at h
    have h1 : (1 + 3 / 2 * Λs) ^ 2 ≤ A1 ^ 2 * Real.log ED.n ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hΛA 2
    have h2 : 800 * Real.sqrt ϑ0 * (1 + 3 / 2 * Λs) ^ 2 * L ≤
        800 * Real.sqrt ϑ0 * A1 ^ 2 * Real.log ED.n ^ 2 * L := by
      have hs0 : 0 ≤ 800 * Real.sqrt ϑ0 := by positivity
      calc 800 * Real.sqrt ϑ0 * (1 + 3 / 2 * Λs) ^ 2 * L
          ≤ 800 * Real.sqrt ϑ0 * (A1 ^ 2 * Real.log ED.n ^ 2) * L := by gcongr
        _ = 800 * Real.sqrt ϑ0 * A1 ^ 2 * Real.log ED.n ^ 2 * L := by ring
    linarith
  · obtain ⟨c, i, r, t, ht, hgap, -⟩ := ConicProgram.per_node_bound_c_output _ hP hx₀ hμ₀ hΛbar
      hpath (β₀ := 1 / 4) (by norm_num) le_rfl hβc hε hεμ hV hA01 hAfin
    exact ⟨c, i, r, t, ht, hgap⟩
  · rw [hL, hϑbar]
    have hμ₁2 : μ₀ ≤ c₀ * ED.ωθ / 2 := by
      refine hμ₀₁.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
      nlinarith
    have hωsum := Discretization.ωθ_le_sum (D := ED.toDiscretization) hθ hθsum
    have hsum0 : 0 < ∑ k, ED.ω k := lt_of_lt_of_le hωθ hωsum
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hε]
    have h1 : 5 * ϑ0 * μ₀ ≤ 4 * (c₀ * ϑ0 * ∑ k, ED.ω k) := by
      have h2 : μ₀ ≤ c₀ * (∑ k, ED.ω k) / 2 := hμ₁2.trans (by
        have := mul_le_mul_of_nonneg_left hωsum hc₀.le
        linarith)
      have h3 : 0 ≤ c₀ * ϑ0 * ∑ k, ED.ω k := by positivity
      nlinarith
    nlinarith

end ElemDisc

end IPM
