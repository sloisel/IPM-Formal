module

public import Formal.RegGrad
public import Formal.DualSolution
public import Formal.GeneralCones

/-!
# The limit at regular gradients (Lemma `l:limitreg`)

If every nodal gradient `q*_k` of the solution is a regular gradient, the conic program of the
discretization satisfies Assumption `a:nondeg` with all nodes active, the defining functions
`ρ_k = s - t ℰ(q / t)` and the multipliers `τ_k = ω_k`, and the tangential stability constant `Λ*`
is the stability constant `Λ_{∞,𝒬}(W*)` of the projection onto the nodal gradient fields for the
weights `W*_k = (ω_k / θ_k) ∇²ℰ(q*_k)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set

namespace IPM

variable {d : ℕ} {K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))}
  {F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {ϑ0 : ℝ}

lemma biSup_univ_fin {n : ℕ} (f : Fin n → ℝ) :
    (⨆ k ∈ (Finset.univ : Finset (Fin n)), f k) = ⨆ k, f k := by
  congr 1
  funext k
  exact ciSup_pos (Finset.mem_univ k)

lemma sum_smul_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ι → ℝ) (L : ι → X →L[ℝ] ℝ) (x : X) (i : ι)
    (hL : ∀ j, L j x = if j = i then 1 else 0) : (∑ j, g j • L j) x = g i := by
  rw [sum_apply]
  simp [hL]

/-- The derivative of `ρ_E` at a boundary point `(ℰ(q), 1, q)` in a direction `(s, 0, g)`. -/
lemma fderiv_rhoE_stq {q : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (rhoE K0) (stq (energy K0 q) 1 q))
    (hE : DifferentiableAt ℝ (energy K0) q) (s : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rhoE K0) (stq (energy K0 q) 1 q) (stq s 0 g) =
      s - inner ℝ (gradient (energy K0) q) g := by
  have h1 : (stq (energy K0 q) 1 q) 1 = 1 := stq_apply_one _ _ _
  have hq : ((stq (energy K0 q) 1 q) 1)⁻¹ • qOf (stq (energy K0 q) 1 q) = q := by
    rw [h1, inv_one, one_smul, qOf_stq]
  rw [fderiv_rhoE_apply (by rw [h1]; exact one_ne_zero) hd (by rw [hq]; exact hE), hq,
    stq_apply_zero, stq_apply_one, qOf_stq]
  simp

namespace Discretization

variable {D : Discretization d}

/-- At a solution, every slack is the integrand: `s*_k = ℰ(q*_k)`. -/
lemma solution_slack (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {xs : D.Var} (hxs : (D.toConic K0 F0 ϑ0).IsSolution xs) (k : Fin D.n) :
    xs.2 k = energy K0 (D.nodalGrad xs k) := by
  have hS := D.slackHyp hP hω
  have hmem : stq (xs.2 k) 1 (D.nodalGrad xs k) ∈ K0 := by rw [← u_toConic]; exact hxs.1 k
  have hle := hS.energyHyp.energy_le hmem
  by_contra hne
  have hlt : energy K0 (D.nodalGrad xs k) < xs.2 k := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨x', hx'⟩ : ∃ x' : D.Var,
      x' = (xs.1, Function.update xs.2 k (energy K0 (D.nodalGrad xs k))) := ⟨_, rfl⟩
  have hng : ∀ j, D.nodalGrad x' j = D.nodalGrad xs j := fun j => by rw [hx']; rfl
  have hfeas : (D.toConic K0 F0 ϑ0).Feasible x' := by
    intro j
    rw [u_toConic, hng]
    by_cases hj : j = k
    · subst hj
      have : x'.2 j = energy K0 (D.nodalGrad xs j) := by rw [hx']; simp
      rw [this]; exact hS.energyHyp.energy_mem hmem
    · have : x'.2 j = xs.2 j := by rw [hx']; simp [Function.update_of_ne hj]
      rw [this, ← u_toConic]; exact hxs.1 j
  have hopt := hxs.2 x' hfeas
  rw [c_toConic, c_toConic] at hopt
  have hsum : ∑ j, D.ω j * x'.2 j =
      ∑ j, D.ω j * xs.2 j + D.ω k * (energy K0 (D.nodalGrad xs k) - xs.2 k) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add (f := fun j => D.ω j * xs.2 j) _ (Finset.mem_univ k)]
    have he : ∑ j ∈ Finset.univ.erase k, D.ω j * x'.2 j =
        ∑ j ∈ Finset.univ.erase k, D.ω j * xs.2 j :=
      Finset.sum_congr rfl fun j hj => by
        rw [hx']; simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hk : x'.2 k = energy K0 (D.nodalGrad xs k) := by rw [hx']; simp
    rw [he, hk]
    ring
  have h1 : x'.1 = xs.1 := by rw [hx']
  rw [hsum, h1] at hopt
  have := mul_pos (hω k) (sub_pos.2 hlt)
  linarith

/-- **Lemma `l:limitreg`: the limit at regular gradients.** -/
theorem limit_regular_main (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {xs : D.Var} (hxs : (D.toConic K0 F0 ϑ0).IsSolution xs)
    (hreg : ∀ k, IsRegularGradient K0 F0 (D.nodalGrad xs k)) (xc : ℝ → D.Var)
    (hxc : ∀ μ, 0 < μ → (D.toConic K0 F0 ϑ0).IsCentral μ (xc μ)) :
    ∃ Dn : (D.toConic K0 F0 ϑ0).Nondeg, Dn.xs = xs ∧ Dn.act = Finset.univ ∧
      (∀ k, Dn.τ k = D.ω k) ∧
      (∀ k (v : EuclideanSpace ℝ (Fin (d + 2))),
        Dn.ρ k v = v 0 - v 1 * energy K0 ((v 1)⁻¹ • qOf v)) ∧
      (D.toConic K0 F0 ϑ0).IsNondeg Dn ∧ Dn.lamStar = D.gradStab (D.wStar K0 xs) ∧
      Tendsto (fun μ => (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) (𝓝[>] 0)
        (𝓝 Dn.lamZero) ∧
      max 1 Dn.lamStar ≤ Dn.lamZero ∧ Dn.lamZero ≤ Real.sqrt (1 + Dn.lamStar ^ 2) := by
  have hS := D.slackHyp hP hω
  have hu : ∀ k, (D.toConic K0 F0 ϑ0).u xs k =
      stq (energy K0 (D.nodalGrad xs k)) 1 (D.nodalGrad xs k) := fun k => by
    rw [u_toConic, solution_slack hP hω hxs k]
  -- the charts
  have hch : ∀ k, ∃ V : Set (EuclideanSpace ℝ (Fin (d + 2))), IsOpen V ∧ ∃ ν : ℝ,
      ∃ Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
        IsRegularChart K0 F0 (stq (energy K0 (D.nodalGrad xs k)) 1 (D.nodalGrad xs k)) V ν
          (rhoE K0) Ft ∧ ContDiffOn ℝ 3 (rhoE K0) V ∧
        ∀ v ∈ V, 0 < v 1 ∧ ContDiffAt ℝ 3 (energy K0) ((v 1)⁻¹ • qOf v) := by
    intro k
    obtain ⟨⟨U, ν, ρ, Ft, hc, hρ3, hF3, hs⟩, -⟩ := hreg k
    rw [stq_one_zero_zero] at hs
    obtain ⟨V, hV, Ft', h1, h2, h3⟩ := hS.energyHyp.chart_rhoE hc hρ3 hF3 hs
    exact ⟨V, hV, ν, Ft', h1, h2, h3⟩
  choose V hVo ν Ft hchart hρ3 hVE using hch
  have hchart' : ∀ k, IsRegularChart K0 F0 ((D.toConic K0 F0 ϑ0).u xs k) (V k) (ν k) (rhoE K0)
      (Ft k) := fun k => by rw [hu k]; exact hchart k
  have hdρ : ∀ k, DifferentiableAt ℝ (rhoE K0) ((D.toConic K0 F0 ϑ0).u xs k) := fun k =>
    ((hρ3 k).contDiffAt ((hVo k).mem_nhds (hchart' k).mem)).differentiableAt (by norm_num)
  have hE3 : ∀ k, ContDiffAt ℝ 3 (energy K0) (D.nodalGrad xs k) := fun k => by
    have := (hVE k _ (hchart k).mem).2
    rwa [stq_apply_one, inv_one, one_smul, qOf_stq] at this
  have hEd : ∀ k, DifferentiableAt ℝ (energy K0) (D.nodalGrad xs k) := fun k =>
    (hE3 k).differentiableAt (by norm_num)
  have hdρ' : ∀ k, DifferentiableAt ℝ (rhoE K0)
      (stq (energy K0 (D.nodalGrad xs k)) 1 (D.nodalGrad xs k)) := fun k => by
    rw [← hu k]; exact hdρ k
  -- the dual solution
  obtain ⟨ls, hls⟩ := ConicProgram.exists_dualSolution hP hxs
  have hgap := ConicProgram.solutions_gap hP hxs hls
  have hlsk : ∀ k, ls k = D.ω k • gradient (rhoE K0) ((D.toConic K0 F0 ϑ0).u xs k) := by
    intro k
    obtain ⟨τ', -, hτeq⟩ := (hchart' k).dual_eq (hls.1.2 k)
      (ConicProgram.complementarity hxs.1 hls.1 hgap k)
    have hs1 : inner ℝ (ls k) eS = D.ω k := by
      have h := hls.1.1 ((0 : EuclideanSpace ℝ (Fin D.m)), Pi.single k 1)
      rw [c_single, sum_single (f := fun j v => inner ℝ (ls j) v)
        (fun j => inner_zero_right _)] at h
      exact h
    have hs2 : inner ℝ (gradient (rhoE K0) ((D.toConic K0 F0 ϑ0).u xs k)) eS = 1 := by
      rw [inner_gradient, fderiv_rhoE_eS (hdρ k)]
    rw [hτeq, real_inner_smul_left, hs2, mul_one] at hs1
    rw [hτeq, hs1]
  -- the nondegeneracy data
  obtain ⟨Dn, hDn⟩ : ∃ Dn : (D.toConic K0 F0 ϑ0).Nondeg, Dn =
      { xs := xs, ls := ls, act := Finset.univ, U := V, ν := ν, ρ := fun _ => rhoE K0,
        Ft := Ft, τ := D.ω } := ⟨_, rfl⟩
  have hDxs : Dn.xs = xs := by rw [hDn]
  have hDls : Dn.ls = ls := by rw [hDn]
  have hDact : Dn.act = Finset.univ := by rw [hDn]
  have hDU : Dn.U = V := by rw [hDn]
  have hDν : Dn.ν = ν := by rw [hDn]
  have hDρ : ∀ k, Dn.ρ k = rhoE K0 := fun k => by rw [hDn]
  have hDFt : Dn.Ft = Ft := by rw [hDn]
  have hDτ : Dn.τ = D.ω := by rw [hDn]
  -- the curvature forms
  have hB : ∀ k (v : EuclideanSpace ℝ (Fin (d + 2))),
      Dn.B k v = D.θ k * D.wStar K0 xs k (qOf v - v 1 • D.nodalGrad xs k) := by
    intro k v
    have hθ := hP.θ_pos k
    unfold ConicProgram.Nondeg.B
    rw [hDτ, hDρ, hDxs, hu k, hess_rhoE (hVo k) ((hρ3 k).of_le (by norm_num))
      (fun w hw => ⟨(hVE k w hw).1, ((hVE k w hw).2).of_le (by norm_num)⟩) (hchart k).mem
      (stq_apply_one _ _ _) v, qOf_stq]
    unfold wStar
    field_simp
  have hGq : ∀ k (x : D.Var), qOf ((D.toConic K0 F0 ϑ0).G k x) -
      ((D.toConic K0 F0 ϑ0).G k x) 1 • D.nodalGrad xs k = D.grad k x.1 := fun k x => by
    rw [toConic_G, qOf_stq, stq_apply_one, zero_smul, sub_zero]
  have hX0 : ∀ x : D.Var, x ∈ Dn.X0 ↔
      ∀ k, x.2 k = inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (D.grad k x.1) := by
    intro x
    unfold ConicProgram.Nondeg.X0
    simp only [Set.mem_setOf_eq, hDact, Finset.mem_univ, true_implies, hDρ, hDxs]
    refine forall_congr' fun k => ?_
    rw [toConic_G, hu k, fderiv_rhoE_stq (hdρ' k) (hEd k), sub_eq_zero]
  have hBG : ∀ k (x : D.Var), Dn.B k ((D.toConic K0 F0 ϑ0).G k x) =
      D.ω k * hess (energy K0) (D.nodalGrad xs k) (D.grad k x.1) := by
    intro k x
    rw [hB, hGq]
    unfold wStar
    have := (hP.θ_pos k).ne'
    field_simp
  have hBGw : ∀ k (x : D.Var) (w : EuclideanSpace ℝ (Fin (d + 2))),
      Dn.B k ((D.toConic K0 F0 ϑ0).G k x - w) =
        D.θ k * D.wStar K0 xs k (D.grad k x.1 - (qOf w - w 1 • D.nodalGrad xs k)) := by
    intro k x w
    have h1 : qOf ((D.toConic K0 F0 ϑ0).G k x - w) = qOf ((D.toConic K0 F0 ϑ0).G k x) - qOf w := by
      rw [← qOfL_apply, map_sub]; rfl
    have h2 : (((D.toConic K0 F0 ϑ0).G k x - w : EuclideanSpace ℝ (Fin (d + 2)))) 1 =
        ((D.toConic K0 F0 ϑ0).G k x) 1 - w 1 := by simp
    rw [hB, h1, h2, ← hGq k x]
    congr 2
    rw [sub_smul]
    abel
  -- Assumption `a:nondeg`
  have hnd : (D.toConic K0 F0 ϑ0).IsNondeg Dn := by
    refine ⟨by rw [hDxs]; exact hxs, by rw [hDls]; exact hls, fun k hk => by
      rw [hDact] at hk; exact absurd (Finset.mem_univ k) hk, fun k _ => ?_, fun k _ => ?_, ?_, ?_⟩
    · rw [hDxs, hDU, hDν, hDρ, hDFt]; exact hchart' k
    · rw [hDls, hDτ, hDρ, hDxs]; exact ⟨hlsk k, hω k⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have key : ∀ j : Dn.act, ((fderiv ℝ (Dn.ρ j) ((D.toConic K0 F0 ϑ0).u Dn.xs j)).comp
          ((D.toConic K0 F0 ϑ0).G j)) ((0 : EuclideanSpace ℝ (Fin D.m)),
            (Pi.single i.1 1 : Fin D.n → ℝ)) = if j = i then 1 else 0 := by
        intro j
        rw [ContinuousLinearMap.comp_apply, toConic_G_single, hDρ, hDxs, map_smul,
          fderiv_rhoE_eS (hdρ j), smul_eq_mul, mul_one]
        by_cases hji : j = i
        · subst hji; simp
        · rw [Pi.single_eq_of_ne (fun h => hji (Subtype.ext h)), if_neg hji]
      have := sum_smul_apply_single g _ _ i key
      rw [hg, ContinuousLinearMap.zero_apply] at this
      exact this.symm
    · intro x hx hx0
      rw [hX0] at hx
      rw [hDact]
      simp only [hBG]
      by_cases hall : ∀ k, D.grad k x.1 = 0
      · exfalso
        apply hx0
        apply hP.injective
        funext k
        show (D.toConic K0 F0 ϑ0).G k x = 0
        rw [toConic_G, hx k, hall k, inner_zero_right]
        simp [stq]
      · obtain ⟨k₀, hk₀⟩ := not_forall.1 hall
        refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
        · rcases eq_or_ne (D.grad k x.1) 0 with h0 | h0
          · rw [h0]; simp [hess]
          · exact (mul_pos (hω k) ((hreg k).2 _ h0)).le
        · exact mul_pos (hω k₀) ((hreg k₀).2 _ hk₀)
  -- the norms of Section `s:apriorigen`
  have hbN : ∀ w : (D.toConic K0 F0 ϑ0).Y, Dn.bNorm w =
      ⨆ k, Real.sqrt (D.wStar K0 xs k (qOf (w k) - (w k) 1 • D.nodalGrad xs k)) := by
    intro w
    unfold ConicProgram.Nondeg.bNorm
    rw [hDact, biSup_univ_fin]
    congr 1
    funext k
    rw [hB, mul_div_cancel_left₀ _ (hP.θ_pos k).ne']
  have hbNG : ∀ x : D.Var, Dn.bNorm (fun k => (D.toConic K0 F0 ϑ0).G k x) =
      ⨆ k, Real.sqrt (D.wStar K0 xs k (D.grad k x.1)) := by
    intro x
    rw [hbN]
    congr 1
    funext k
    rw [hGq]
  -- `Λ* = Λ_{∞,𝒬}(W*)`
  have hstar : Dn.lamStar = D.gradStab (D.wStar K0 xs) := by
    unfold ConicProgram.Nondeg.lamStar gradStab
    congr 1
    ext L
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun hL => ⟨fun h => ?_, fun h => ?_⟩
    · intro q z hz
      obtain ⟨w, hw⟩ : ∃ w : (D.toConic K0 F0 ϑ0).Y, w = fun k =>
          stq (inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (q k)) 0 (q k) := ⟨_, rfl⟩
      obtain ⟨Z, hZ⟩ : ∃ Z : D.Var, Z =
          (z, fun k => inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (D.grad k z)) := ⟨_, rfl⟩
      have hq : ∀ k, qOf (w k) - (w k) 1 • D.nodalGrad xs k = q k := fun k => by
        rw [hw]; simp only [qOf_stq, stq_apply_one, zero_smul, sub_zero]
      have hwt : Dn.Tangent w := by
        intro k _
        rw [hDρ, hDxs, hu k, hw]
        show fderiv ℝ (rhoE K0) _ (stq _ 0 (q k)) = 0
        rw [fderiv_rhoE_stq (hdρ' k) (hEd k), sub_self]
      have hZX : Z ∈ Dn.X0 := (hX0 Z).2 fun k => by rw [hZ]
      have hproj : Dn.IsProjB w Z := by
        refine ⟨hZX, fun x hx => ?_⟩
        rw [hDact]
        simp only [hBGw, hq]
        rw [hZ]
        exact hz x.1
      have := h w Z hwt hproj
      rw [hbNG, hbN] at this
      simp only [hq] at this
      rw [hZ] at this
      exact this
    · intro w Z hw hZ
      rw [hbNG, hbN]
      apply h
      intro z'
      have hx' : ((z', fun k => inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (D.grad k z')) :
          D.Var) ∈ Dn.X0 := (hX0 _).2 fun k => rfl
      have := hZ.2 _ hx'
      rw [hDact] at this
      simp only [hBGw] at this
      exact this
  haveI : Nonempty (Fin D.n) := ⟨⟨0, hP.pos⟩⟩
  obtain ⟨hlim, hb1, hb2⟩ := ConicProgram.limit_of_stability (D.toConic K0 F0 ϑ0) hP Dn hnd xc hxc
  exact ⟨Dn, hDxs, hDact, fun k => by rw [hDτ], fun k v => by rw [hDρ]; rfl, hnd, hstar, hlim,
    hb1, hb2⟩

end Discretization

end IPM
