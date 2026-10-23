module

public import Formal.PerNodeLemmas
public import Formal.Classical

/-!
# The per-node bound: Theorem `t:main` (Section `s:theorem`)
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

/-! ### Helpers for Theorem `t:main` -/

section MainHelpers

variable {P : ConicProgram X}

/-- A speed bound from a stability bound, `σ_∞(y) ≤ √ϑ_max Λ_∞(y)` (the third conjunct of
`stability_elementary`), without the nontriviality of `X`. -/
lemma speedBound_of_stabBound (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k))
    {L : ℝ} (hL : P.StabBound y L) : P.SpeedBound y (Real.sqrt P.ϑmax * L) := fun z hz =>
  calc P.maxNorm y (P.Gv z) ≤ L * P.wMax (P.H y) y := hL y z hz
    _ ≤ L * Real.sqrt P.ϑmax :=
        mul_le_mul_of_nonneg_left (wMax_H_self_le hP hy) (stabBound_nonneg hP hy hL)
    _ = Real.sqrt P.ϑmax * L := mul_comm _ _

/-- The Newton step is affine in `1/μ`: `d(μ) = μ⁻¹ d₁ + d₂`. -/
lemma newtonStep_affine (hP : P.Standing) {x : X} (hx : P.Interior x) :
    ∃ d₁ d₂ : X, ∀ μ, μ ≠ 0 → P.IsNewtonStep μ x (μ⁻¹ • d₁ + d₂) := by
  obtain ⟨e₁, he₁⟩ := exists_newtonStep hP 1 hx
  obtain ⟨e₂, he₂⟩ := exists_newtonStep hP (1 / 2) hx
  have h₁ := (isNewtonStep_iff hP hx).1 he₁
  have h₂ := (isNewtonStep_iff hP hx).1 he₂
  refine ⟨e₂ - e₁, (2 : ℝ) • e₁ - e₂, fun μ hμ => (isNewtonStep_iff hP hx).2 fun d' => ?_⟩
  have a₁ := h₁ d'
  have a₂ := h₂ d'
  rw [mForm_eq_wBilin] at a₁ a₂ ⊢
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, a₁, a₂, gradPhi]
  field_simp
  ring

/-- The local norm of an affine function of `t` is at most the larger of its values at the ends
of an interval containing `t`. -/
lemma wNorm_affine_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : E →L[ℝ] E} (hW : IsPosDef W) (a b : E) {t ta tb : ℝ} (hab : ta ≤ tb)
    (ht : t ∈ Set.Icc ta tb) :
    wNorm W (t • a + b) ≤ max (wNorm W (ta • a + b)) (wNorm W (tb • a + b)) := by
  rcases hab.lt_or_eq with hlt | heq
  · obtain ⟨θ, hθ⟩ : ∃ θ, θ = (t - ta) / (tb - ta) := ⟨_, rfl⟩
    have hd : 0 < tb - ta := by linarith
    have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith [ht.1]) hd.le
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hd]; linarith [ht.2]
    have htθ : t = ta + θ * (tb - ta) := by rw [hθ]; field_simp; ring
    have e : t • a + b = (1 - θ) • (ta • a + b) + θ • (tb • a + b) := by
      rw [htθ]; module
    rw [e]
    calc wNorm W ((1 - θ) • (ta • a + b) + θ • (tb • a + b))
        ≤ wNorm W ((1 - θ) • (ta • a + b)) + wNorm W (θ • (tb • a + b)) := wNorm_add_le hW _ _
      _ = (1 - θ) * wNorm W (ta • a + b) + θ * wNorm W (tb • a + b) := by
          rw [wNorm_smul, wNorm_smul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * max (wNorm W (ta • a + b)) (wNorm W (tb • a + b)) +
            θ * max (wNorm W (ta • a + b)) (wNorm W (tb • a + b)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max (wNorm W (ta • a + b)) (wNorm W (tb • a + b)) := by ring
  · have : t = ta := le_antisymm (heq ▸ ht.2) ht.1
    rw [this]
    exact le_max_left _ _

/-- The per-node maximum norm along continuous families is continuous. -/
lemma continuousOn_maxNorm (hP : P.Standing) {S : Set ℝ} {y v : ℝ → P.Y}
    (hy : ∀ k, ContinuousOn (fun t => y t k) S)
    (hyint : ∀ t ∈ S, ∀ k, y t k ∈ interior (P.K k))
    (hv : ∀ k, ContinuousOn (fun t => v t k) S) :
    ContinuousOn (fun t => P.maxNorm (y t) (v t)) S := by
  have : Nonempty (Fin P.n) := hP.nonempty
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin P.n)),
      ContinuousOn (fun t => wNorm (P.H (y t) k) (v t k)) S := by
    intro k _
    have hH : ContinuousOn (fun t => hessOp (P.F k) (y t k)) S :=
      (continuousOn_hessOp isOpen_interior (hP.barrier k).contDiff).comp (hy k)
        fun t ht => hyint t ht k
    exact ((hH.clm_apply (hv k)).inner (hv k)).sqrt
  refine (ContinuousOn.finset_sup'_apply Finset.univ_nonempty hk).congr fun t _ => ?_
  exact (Finset.sup'_univ_eq_ciSup (fun k => wNorm (P.H (y t) k) (v t k))).symm

/-- The numerical step of the search: a step of size at most `3 Λ̄ β (150/149)` passes. -/
lemma accept_numeric {β Λ r : ℝ} (hβ : 0 < β) (hΛ : 1 ≤ Λ) (hβΛ : β ≤ 1 / (150 * Λ ^ 2))
    (hr0 : 0 ≤ r) (hr : r ≤ 3 * Λ * β * (150 / 149)) :
    r ≤ rbar β ∧ r < 1 / 2 ∧ r ^ 2 / (1 - r) ^ 2 ≤ β := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt β := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg β
  have hsβ : s ^ 2 = β := by rw [hs, Real.sq_sqrt hβ.le]
  have hΛ2 : Λ ^ 2 * β ≤ 1 / 150 := by
    rw [le_div_iff₀ (by positivity)] at hβΛ
    nlinarith
  have hΛs : Λ * s ≤ 1 / 12 := by
    nlinarith [sq_nonneg (Λ * s - 1 / 12), mul_nonneg (by linarith : (0 : ℝ) ≤ Λ) hs0]
  have hs12 : s ≤ 1 / 12 := by nlinarith
  have hrs : r ≤ s / 3 := by
    have : r ≤ 3 * (150 / 149) * (Λ * s) * s := by rw [← hsβ] at hr; nlinarith
    nlinarith
  have hrbar : rbar β = 2 * s / (1 + 2 * s) := by rw [rbar, hs]
  refine ⟨?_, by nlinarith, ?_⟩
  · rw [hrbar, le_div_iff₀ (by positivity)]
    nlinarith
  · have h1r : 0 < 1 - r := by nlinarith
    rw [div_le_iff₀ (by positivity), ← hsβ]
    have : r ≤ s * (1 - r) := by nlinarith
    nlinarith [mul_le_mul this this hr0 (by nlinarith)]

/-- A step of Algorithm `alg:main` with the radius `β ≤ 1/4` leads to a pair in `N_∞(β; (1 - α) μ)`.
-/
lemma step_inNbhd (hP : P.Standing) {β : ℝ} (hβ4 : β ≤ 1 / 4) {A : Set ℝ}
    (hA01 : A ⊆ Set.Ioo 0 1) {s s' : P.State} (hμ : 0 < s.μ) (hx : P.Interior s.x)
    (hs : P.Step β A s s') :
    ∃ α ∈ A, s'.μ = (1 - α) * s.μ ∧ P.InNbhd β s'.μ s'.x s'.l := by
  obtain ⟨α, hαA, d, ⟨hdN, hdk⟩, -, rfl⟩ := hs
  obtain ⟨hα0, hα1⟩ := hA01 hαA
  have hμ' : 0 < (1 - α) * s.μ := mul_pos (by linarith) hμ
  have hr := rbar_le_half hβ4
  exact ⟨α, hαA, rfl, newton_pair_feasible hP hx hμ' hdN (fun k => by linarith [(hdk k).1])
    (fun k => by linarith [(hdk k).2]), fun k => (hdk k).2⟩

/-- The count of Theorem `t:main` (b): if `ε < (1 + β) ϑ̄ μ₀ (1 - a)^j` with `1 + β ≤ 5/4` and
`0 < a < 1`, then `j a < log(5 ϑ̄ μ₀ / (4 ε))`. -/
lemma count_numeric {ε β ϑ μ₀ a : ℝ} (j : ℕ) (hε : 0 < ε) (hβ4 : β ≤ 1 / 4) (hϑ : 0 < ϑ)
    (hμ₀ : 0 < μ₀) (ha : 0 < a) (ha1 : a < 1)
    (h : ε < (1 + β) * ϑ * μ₀ * (1 - a) ^ j) :
    (j : ℝ) * a < Real.log (5 * ϑ * μ₀ / (4 * ε)) := by
  have h1a : 0 < 1 - a := by linarith
  have hpow : 0 < (1 - a) ^ j := pow_pos h1a j
  have h' : ε < 5 / 4 * ϑ * μ₀ * (1 - a) ^ j := by
    refine h.trans_le ?_
    gcongr
    linarith
  have hlog := Real.log_lt_log hε h'
  rw [Real.log_mul (by positivity) hpow.ne', Real.log_pow] at hlog
  have hla : Real.log (1 - a) ≤ -a := by
    have := Real.log_le_sub_one_of_pos h1a
    linarith
  have e : Real.log (5 * ϑ * μ₀ / (4 * ε)) = Real.log (5 / 4 * ϑ * μ₀) - Real.log ε := by
    rw [← Real.log_div (by positivity) hε.ne']
    congr 1
    field_simp
  rw [e]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left hla hj]

/-- **One iteration of Algorithm `alg:main` under the hypotheses of Theorem `t:main` (a).** If the
state lies in `N_∞(β; μ)` within `1/(20 Λ̄)` of the central point `u(μ)` and `μ ≤ μ₀`, then `Λ_∞(u)
≤ (3/2) Λ̄`, every reduction `α ∈ A` with `α ≤ β/√ϑ_max` passes the test, a step exists, and every
step leads to a state with the same properties. The speed at the iterate is bounded through
`Λ_∞(u)` (`speedBound_of_stabBound`), and the last part is the continuity argument over the targets
`μ' ∈ [(1 - α)μ, μ]`. -/
lemma main_step (hP : P.Standing) {μ₀ Λbar β : ℝ} (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ : 0 < β) (hβΛ : β ≤ 1 / (150 * Λbar ^ 2))
    {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1)
    (hAsmall : ∃ α ∈ A, α ≤ β / Real.sqrt P.ϑmax) {s : P.State} (hμ : 0 < s.μ) (hμ₀ : s.μ ≤ μ₀)
    (hN : P.InNbhd β s.μ s.x s.l)
    (hD : ∀ xbar, P.IsCentral s.μ xbar →
      P.maxNorm (P.u xbar) (P.u s.x - P.u xbar) ≤ 1 / (20 * Λbar)) :
    P.StabBound (P.u s.x) (3 / 2 * Λbar) ∧
    (∀ α ∈ A, α ≤ Λbar * β / (Real.sqrt P.ϑmax * Λbar) → ∃ d, P.Passes β s.μ α s.x d) ∧
    (∃ s', P.Step β A s s') ∧
    ∀ s', P.Step β A s s' → 0 < s'.μ ∧ s'.μ ≤ μ₀ ∧ P.InNbhd β s'.μ s'.x s'.l ∧
      ∀ xbar, P.IsCentral s'.μ xbar →
        P.maxNorm (P.u xbar) (P.u s'.x - P.u xbar) ≤ 1 / (20 * Λbar) := by
  obtain ⟨⟨hx, hlK, hl⟩, hπ⟩ := hN
  have hsf : P.StrictlyFeasible s.x s.l := ⟨hx, hlK, hl⟩
  have hΛ0 : 0 < Λbar := by linarith
  have hϑ1 : 1 ≤ Real.sqrt P.ϑmax := Real.one_le_sqrt.2 hP.ϑmax_ge_one
  have hΛ2 : Λbar ^ 2 * β ≤ 1 / 150 := by
    rw [le_div_iff₀ (by positivity)] at hβΛ
    nlinarith
  have hΛβ : Λbar * β ≤ 1 / 150 := by nlinarith
  have hβ150 : β ≤ 1 / 150 := by nlinarith
  have hΛβc : 7 * Λbar * β < 1 / (20 * Λbar) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  -- the central path
  have hCP := central_path P hP
  obtain ⟨xc, hxc⟩ : ∃ xc : ℝ → X, ∀ μ', 0 < μ' → P.IsCentral μ' (xc μ') := by
    classical
    refine ⟨fun μ' => if h : 0 < μ' then (hCP.1 μ' h).exists.choose else 0, fun μ' h => ?_⟩
    simp only [h, ↓reduceDIte]
    exact (hCP.1 μ' h).exists.choose_spec
  have huniq : ∀ μ', 0 < μ' → ∀ xb, P.IsCentral μ' xb → xb = xc μ' := fun μ' h xb hxb =>
    (hCP.1 μ' h).unique hxb (hxc μ' h)
  have hcont : ContinuousOn xc (Set.Ioi 0) := (hCP.2 xc hxc).2.1.continuousOn
  -- the constants at the iterate
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = s.μ := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = s.x := ⟨_, rfl⟩
  rw [← hμdef] at hμ hμ₀ hπ ⊢
  rw [← hxdef] at hx hsf hπ hD ⊢
  rw [← hμdef] at hD
  have hxcμ := hxc μ hμ
  have hρj := hD (xc μ) hxcμ
  have hLc := hpath μ hμ hμ₀ (xc μ) hxcμ
  have hρjL : P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)) * Λbar ≤ 1 / 20 := by
    calc P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)) * Λbar ≤ 1 / (20 * Λbar) * Λbar :=
          mul_le_mul_of_nonneg_right hρj hΛ0.le
      _ = 1 / 20 := by field_simp
  have hLj : P.StabBound (P.u x) (3 / 2 * Λbar) :=
    continuation_stab_point P hP hxcμ.1 hx hLc hρjL
  have hdist : P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)) ≤ 7 / 4 * Λbar * β :=
    distance_from_proximity P hP hμ hΛ0 hxcμ hLc hsf hπ hρj
  -- the Newton steps, affine in `1/μ'`
  obtain ⟨d₁, d₂, hd⟩ := newtonStep_affine hP hx
  have hDstep : ∀ μ', 0 < μ' → P.IsNewtonStep μ' x (μ'⁻¹ • d₁ + d₂) := fun μ' h => hd μ' h.ne'
  -- every small reduction passes
  have hpass : ∀ α ∈ A, α ≤ Λbar * β / (Real.sqrt P.ϑmax * Λbar) → ∃ d, P.Passes β μ α x d := by
    intro α hαA hαs
    obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = Real.sqrt P.ϑmax * Λbar := ⟨_, rfl⟩
    rw [← hσ'] at hαs
    obtain ⟨hα0, hα1⟩ := hA01 hαA
    have hσ'1 : Real.sqrt P.ϑmax ≤ σ' := by
      rw [hσ']; exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hΛ
    have hσ'0 : 0 < σ' := by linarith
    -- the speed at the iterate, through its stability constant (`speedBound_of_stabBound`)
    have hsj : P.SpeedBound (P.u x) (3 / 2 * σ') := by
      have := speedBound_of_stabBound hP hx hLj
      rwa [show Real.sqrt P.ϑmax * (3 / 2 * Λbar) = 3 / 2 * σ' by rw [hσ']; ring] at this
    have hμα : 0 < (1 - α) * μ := mul_pos (by linarith) hμ
    have hrα := two_sources P hP ⟨hsf, hπ⟩ hμ hα0.le hα1 (hDstep _ hμα) hLj hsj
    have hασ : α * σ' ≤ Λbar * β := by rwa [le_div_iff₀ hσ'0] at hαs
    have hαsmall : α ≤ 1 / 150 := by nlinarith
    have hbound : (3 / 2 * Λbar * β + α * (3 / 2 * σ')) / (1 - α) ≤
        3 * Λbar * β * (150 / 149) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    obtain ⟨hrb, hr12, hrβ⟩ :=
      accept_numeric hβ hΛ hβΛ (wMax_nonneg _ _) (hrα.trans hbound)
    have hk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k (((1 - α) * μ)⁻¹ • d₁ + d₂)) ≤
        P.maxNorm (P.u x) (P.Gv (((1 - α) * μ)⁻¹ • d₁ + d₂)) := fun k =>
      wNorm_le_wMax (P.H (P.u x)) (P.Gv (((1 - α) * μ)⁻¹ • d₁ + d₂)) k
    obtain ⟨-, hπ'⟩ := newton_nodes hP hx hμα (hDstep _ hμα) hr12 hk
    exact ⟨_, hDstep _ hμα, fun k => ⟨(hk k).trans hrb, (hπ' k).trans hrβ⟩⟩
  obtain ⟨α₁, hα₁A, hα₁⟩ := hAsmall
  have hpassmin : ∃ d, P.Passes β μ α₁ x d := by
    refine hpass _ hα₁A (hα₁.trans (le_of_eq ?_))
    have : Real.sqrt P.ϑmax ≠ 0 := by positivity
    field_simp
  refine ⟨hLj, hpass, ?_, ?_⟩
  · -- a step exists: the largest passing reduction
    obtain ⟨d0, hd0⟩ := hpassmin
    obtain ⟨α, ⟨hαA, d, hdpass⟩, hαmax⟩ := Set.exists_max_image
      {α ∈ A | ∃ d, P.Passes β μ α x d} id (hA.subset fun α h => h.1) ⟨_, hα₁A, d0, hd0⟩
    refine ⟨_, α, hαA, d, ?_, fun α' hα' d' hd' => hαmax α' ⟨hα', d', by
      rw [hμdef, hxdef]; exact hd'⟩, rfl⟩
    rw [hμdef, hxdef] at hdpass
    exact hdpass
  -- every step keeps the invariant
  intro s' hs'
  obtain ⟨α, hαA, d, ⟨hdN, hdk⟩, -, rfl⟩ := hs'
  rw [← hμdef, ← hxdef] at hdN hdk ⊢
  obtain ⟨hα0, hα1⟩ := hA01 hαA
  obtain ⟨μp, hμpdef⟩ : ∃ μp, μp = (1 - α) * μ := ⟨_, rfl⟩
  rw [← hμpdef] at hdN hdk ⊢
  have hμp : 0 < μp := by rw [hμpdef]; exact mul_pos (by linarith) hμ
  have hμpμ : μp ≤ μ := by rw [hμpdef]; nlinarith
  have hdeq : d = μp⁻¹ • d₁ + d₂ := newtonStep_unique hP hx hdN (hDstep _ hμp)
  have hrb : rbar β < 1 / 2 := rbar_lt_half hβ.le (by linarith)
  have hk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ rbar β := fun k => (hdk k).1
  obtain ⟨hsf', -⟩ := newton_nodes hP hx hμp hdN hrb hk
  refine ⟨hμp, hμpμ.trans hμ₀, ⟨hsf', fun k => (hdk k).2⟩, ?_⟩
  intro xbar hxbar
  rw [huniq _ hμp xbar hxbar, hdeq]
  -- (Dist) after the step, by continuity over the targets `t ∈ [μp, μ]`
  have hS : Set.Icc μp μ ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le hμp ht.1
  have hgcont : ContinuousOn
      (fun t => P.maxNorm (P.u (xc t)) (P.u (x + (t⁻¹ • d₁ + d₂)) - P.u (xc t)))
      (Set.Icc μp μ) := by
    have hD' : ContinuousOn (fun t : ℝ => x + (t⁻¹ • d₁ + d₂)) (Set.Icc μp μ) :=
      continuousOn_const.add (((continuousOn_inv₀.mono fun t ht => (hS ht).ne').smul
        continuousOn_const).add continuousOn_const)
    refine continuousOn_maxNorm (y := fun t => P.u (xc t))
      (v := fun t => P.u (x + (t⁻¹ • d₁ + d₂)) - P.u (xc t)) hP (fun k => ?_)
      (fun t ht k => (hxc t (hS ht)).1 k) (fun k => ?_)
    · exact (continuous_u k).comp_continuousOn (hcont.mono hS)
    · exact ((continuous_u k).comp_continuousOn hD').sub
        ((continuous_u k).comp_continuousOn (hcont.mono hS))
  -- the step towards `μ` is small
  have hr0 : P.maxNorm (P.u x) (P.Gv (μ⁻¹ • d₁ + d₂)) ≤ 3 / 2 * Λbar * β := by
    have hsj := speedBound_of_stabBound hP hx hLj
    have := two_sources P hP ⟨hsf, hπ⟩ hμ (α := 0) le_rfl one_pos
      (by rw [sub_zero, one_mul]; exact hDstep μ hμ) hLj hsj
    simpa using this
  have h32 : 3 / 2 * Λbar * β ≤ rbar β :=
    (accept_numeric hβ hΛ hβΛ (by positivity) (by nlinarith)).1
  -- the per-node sizes along the targets
  have hnode_t : ∀ t ∈ Set.Icc μp μ, ∀ k,
      localNorm (P.F k) (P.u x k) (P.G k (t⁻¹ • d₁ + d₂)) ≤ rbar β := by
    intro t ht k
    have hW := hP.posDef_u hx k
    have e : ∀ τ : ℝ, P.G k (τ • d₁ + d₂) = τ • P.G k d₁ + P.G k d₂ := fun τ => by
      rw [map_add, map_smul]
    have hti : t⁻¹ ∈ Set.Icc μ⁻¹ μp⁻¹ := ⟨inv_anti₀ (hS ht) ht.2, inv_anti₀ hμp ht.1⟩
    have hconv := wNorm_affine_le hW (P.G k d₁) (P.G k d₂) (inv_anti₀ hμp hμpμ) hti
    show wNorm (P.H (P.u x) k) (P.G k (t⁻¹ • d₁ + d₂)) ≤ rbar β
    rw [e]
    refine hconv.trans (max_le ?_ ?_)
    · have := (wNorm_le_wMax (P.H (P.u x)) (P.Gv (μ⁻¹ • d₁ + d₂)) k).trans (hr0.trans h32)
      rw [← e]
      exact this
    · have := hk k
      rw [hdeq, e] at this
      exact this
  -- the Newton pairs along the targets lie in `N_∞(4β; t)`
  have hpair : ∀ t ∈ Set.Icc μp μ,
      P.StrictlyFeasible (x + (t⁻¹ • d₁ + d₂)) (P.newtonDual t x (t⁻¹ • d₁ + d₂)) ∧
      ∀ k, P.prox (x + (t⁻¹ • d₁ + d₂)) (P.newtonDual t x (t⁻¹ • d₁ + d₂)) t k ≤ 4 * β := by
    intro t ht
    obtain ⟨h1, h2⟩ := newton_nodes hP hx (hS ht) (hDstep t (hS ht)) hrb (hnode_t t ht)
    exact ⟨h1, fun k => (h2 k).trans (rbar_sq hβ.le).le⟩
  -- the self-improvement of Lemma `l:distance` along the targets
  have himp : ∀ t ∈ Set.Icc μp μ,
      P.maxNorm (P.u (xc t)) (P.u (x + (t⁻¹ • d₁ + d₂)) - P.u (xc t)) ≤ 1 / (20 * Λbar) →
      P.maxNorm (P.u (xc t)) (P.u (x + (t⁻¹ • d₁ + d₂)) - P.u (xc t)) < 1 / (20 * Λbar) := by
    intro t ht hgt
    have htpos := hS ht
    obtain ⟨hsf_t, hπ_t⟩ := hpair t ht
    have := distance_from_proximity P hP htpos hΛ0 (hxc t htpos)
      (hpath t htpos (ht.2.trans hμ₀) (xc t) (hxc t htpos)) hsf_t hπ_t hgt
    calc _ ≤ 7 / 4 * Λbar * (4 * β) := this
      _ = 7 * Λbar * β := by ring
      _ < 1 / (20 * Λbar) := hΛβc
  -- the distance at the start of the step
  have hρj1 : P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)) ≤ 1 / 20 := by
    refine hρj.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hρj1' : P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)) < 1 :=
    lt_of_le_of_lt hρj1 (by norm_num)
  have hcmpj := hess_cmp hP hxcμ.1 (y' := P.u x) rfl hρj1'
  obtain ⟨-, hlo, -⟩ := cmp_consequences (P := P) (hP.posDef hx)
    (wMax_nonneg (P.H (P.u (xc μ))) (P.u x - P.u (xc μ))) hρj1' hcmpj
  have hinv : (1 - P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)))⁻¹ ≤ 20 / 19 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have e1 : P.u (x + (μ⁻¹ • d₁ + d₂)) - P.u (xc μ) =
      (P.u x - P.u (xc μ)) + P.Gv (μ⁻¹ • d₁ + d₂) := by
    ext k : 1
    simp only [Pi.add_apply, Pi.sub_apply, u, Gv, map_add]
    abel
  have hgμ : P.maxNorm (P.u (xc μ)) (P.u (x + (μ⁻¹ • d₁ + d₂)) - P.u (xc μ)) <
      1 / (20 * Λbar) := by
    have hΛβ0 : 0 ≤ Λbar * β := by positivity
    calc P.maxNorm (P.u (xc μ)) (P.u (x + (μ⁻¹ • d₁ + d₂)) - P.u (xc μ))
        = P.maxNorm (P.u (xc μ)) ((P.u x - P.u (xc μ)) + P.Gv (μ⁻¹ • d₁ + d₂)) := by rw [e1]
      _ ≤ P.maxNorm (P.u (xc μ)) (P.u x - P.u (xc μ)) +
            P.maxNorm (P.u (xc μ)) (P.Gv (μ⁻¹ • d₁ + d₂)) :=
          wMax_add_le (hP.posDef hxcμ.1) _ _
      _ ≤ 7 / 4 * Λbar * β + 20 / 19 * (3 / 2 * Λbar * β) := by
          refine add_le_add hdist ((hlo _).trans ?_)
          exact mul_le_mul hinv hr0 (wMax_nonneg _ _) (by norm_num)
      _ ≤ 7 * Λbar * β := by nlinarith
      _ < 1 / (20 * Λbar) := hΛβc
  -- the intermediate value theorem
  by_contra hcon
  have hgt := lt_of_not_ge hcon
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hμpμ hgcont ⟨hgμ.le, hgt.le⟩
  exact absurd hteq (ne_of_lt (himp t ht (le_of_eq hteq)))

/-- **The starting pair of Theorem `t:main`, from Proposition `p:output`.** The output of
Algorithm `alg:start` with the radius `β ≤ 1/4`, along any stages that end at `(J, μ₀)`, has `μ =
μ₀` and lies in `N_∞(β; μ₀)`, and, if `β ≤ 1/(150 Λ̄²)` with `Λ̄ ≥ 1`, it lies within `1/(20 Λ̄)` of
every central point at `μ₀` in the local maximum norm: these are the hypotheses of Theorem `t:main`
(a) and (b) on the starting pair. -/
lemma alg2_start_pair (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀) {μ₀ β βc : ℝ}
    (hμ₀ : 0 < μ₀) (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ4 : β ≤ 1 / 4) {V : ℕ → Submodule ℝ X}
    {J : ℕ} (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State}
    (hs₀ : P.Alg2AnyOut V J βc β μ₀ x₀ m s₀) :
    s₀.μ = μ₀ ∧ P.InNbhd β μ₀ s₀.x s₀.l ∧
      ∀ Λbar : ℝ, 1 ≤ Λbar → β ≤ 1 / (150 * Λbar ^ 2) → ∀ xbar, P.IsCentral μ₀ xbar →
        P.maxNorm (P.u xbar) (P.u s₀.x - P.u xbar) ≤ 1 / (20 * Λbar) := by
  obtain ⟨xc0, hxc0⟩ := ((central_path P hP).1 μ₀ hμ₀).exists
  obtain ⟨hsf, hπ2, -, -⟩ :=
    (initial_phase_output_n P hP hV hβc hβcβ hβ4 hμ₀ hx₀ hxc0).2.2 m s₀ hs₀
  refine ⟨hs₀.mu_eq, ⟨hsf, fun k => (prox_le_proxTwo hP _ _ _ k).trans hπ2⟩, ?_⟩
  intro Λbar hΛ hβΛ xbar hxbar
  obtain ⟨-, -, -, h4⟩ :=
    (initial_phase_output P hP hV hβc hβcβ hβ4 hμ₀ hx₀ hxbar).2.2 m s₀ hs₀
  obtain ⟨-, h5, h6⟩ := h4 Λbar hΛ hβΛ
  exact h5.trans h6

end MainHelpers

/-! ### The per-node bound (Theorem `t:main`) -/

/-- **Theorem `t:main` (a): the per-node bound.** Suppose `Λ_∞(u(μ)) ≤ Λ̄` for `0 < μ ≤ μ₀` (e:hyp),
`Λ̄ ≥ 1`, and run Algorithm `alg:main` with a radius `β ≤ 1/(150 Λ̄²)` and a finite set `A ⊆ (0, 1)`
of reductions containing an element at most `β/√ϑ_max`, from a pair `(x₀, λ₀) ∈ N_∞(β; μ₀)` within
`1/(20 Λ̄)` of the central point `u(μ₀)` in the local maximum norm. Then Algorithm `alg:main` never
fails, and every pair `(x_j, λ_j)` it produces lies in `N_∞(β; μ_j)`, within `1/(20 Λ̄)` of the
central point `u(μ_j)` in the local maximum norm, and has `Λ_∞(u_j) ≤ (3/2) Λ̄`. The output of
Algorithm `alg:start` with the radius `β` is such a pair (`per_node_bound_a_alg2`). -/
theorem per_node_bound_a (P : ConicProgram X) (hP : P.Standing)
    {μ₀ Λbar β ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ : 0 < β) (hβΛ : β ≤ 1 / (150 * Λbar ^ 2)) {s₀ : P.State} (hs₀μ : s₀.μ = μ₀)
    (hs₀N : P.InNbhd β μ₀ s₀.x s₀.l)
    (hs₀D : ∀ xbar, P.IsCentral μ₀ xbar →
      P.maxNorm (P.u xbar) (P.u s₀.x - P.u xbar) ≤ 1 / (20 * Λbar))
    {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1)
    (hAsmall : ∃ α ∈ A, α ≤ β / Real.sqrt P.ϑmax) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step β A s s') ∧ P.InNbhd β s.μ s.x s.l ∧
      (∀ xbar, P.IsCentral s.μ xbar →
        P.maxNorm (P.u xbar) (P.u s.x - P.u xbar) ≤ 1 / (20 * Λbar)) ∧
      P.StabBound (P.u s.x) (3 / 2 * Λbar) := by
  have inv : ∀ j s, P.Reach β ε A s₀ j s → 0 < s.μ ∧ s.μ ≤ μ₀ ∧ P.InNbhd β s.μ s.x s.l ∧
      ∀ xbar, P.IsCentral s.μ xbar →
        P.maxNorm (P.u xbar) (P.u s.x - P.u xbar) ≤ 1 / (20 * Λbar) := by
    intro j s hs
    induction hs with
    | start =>
      refine ⟨by rw [hs₀μ]; exact hμ₀, by rw [hs₀μ], by rw [hs₀μ]; exact hs₀N,
        fun xbar hxbar => ?_⟩
      rw [hs₀μ] at hxbar
      exact hs₀D xbar hxbar
    | step _ _ hstep ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      exact (main_step hP hΛ hpath hβ hβΛ hA hA01 hAsmall h1 h2 h3 h4).2.2.2 _ hstep
  intro j s hs
  obtain ⟨h1, h2, h3, h4⟩ := inv j s hs
  have hm := main_step hP hΛ hpath hβ hβΛ hA hA01 hAsmall h1 h2 h3 h4
  exact ⟨fun _ => hm.2.2.1, h3, h4, hm.1⟩

/-- Theorem `t:main` (a) from the output of Algorithm `alg:start` run from `x₀` with the radius
`β`, any levels and any `β_c ≤ β`, which satisfies the hypotheses of `per_node_bound_a` on the
starting pair by Proposition `p:output` (`alg2_start_pair`). -/
theorem per_node_bound_a_alg2 (P : ConicProgram X) (hP : P.Standing) {x₀ : X}
    (hx₀ : P.Interior x₀) {μ₀ Λbar β βc ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ : 0 < β) (hβΛ : β ≤ 1 / (150 * Λbar ^ 2)) (hβc : 0 < βc) (hβcβ : βc ≤ β) (hε : 0 < ε)
    {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State}
    (hs₀ : P.Alg2AnyOut V J βc β μ₀ x₀ m s₀) {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1)
    (hAsmall : ∃ α ∈ A, α ≤ β / Real.sqrt P.ϑmax) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step β A s s') ∧ P.InNbhd β s.μ s.x s.l ∧
      (∀ xbar, P.IsCentral s.μ xbar →
        P.maxNorm (P.u xbar) (P.u s.x - P.u xbar) ≤ 1 / (20 * Λbar)) ∧
      P.StabBound (P.u s.x) (3 / 2 * Λbar) := by
  have hβ4 : β ≤ 1 / 4 := by
    have : 1 / (150 * Λbar ^ 2) ≤ 1 / 150 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  obtain ⟨hμs, hN, hD⟩ := alg2_start_pair hP hx₀ hμ₀ hβc hβcβ hβ4 hV hs₀
  exact per_node_bound_a P hP hμ₀ hΛ hpath hβ hβΛ hμs hN (hD Λbar hΛ hβΛ) hA hA01 hAsmall

/-- **Theorem `t:main` (b): the per-node bound.** Run Algorithm `alg:main` with a radius `0 < β ≤
1/4` and a finite set `A ⊆ (0, 1)` of reductions that are all at least `α₀ ∈ (0, 1)`, from a pair
`(x₀, λ₀) ∈ N_∞(β; μ₀)`, such as the output of Algorithm `alg:start` with the radius `β`
(`per_node_bound_b_alg2`). Then `cᵀx_j - c_opt ≤ cᵀx_j + ⟨a, λ_j⟩ = ⟨λ_j,
u_j⟩ ≤ (1 + β) ϑ̄ μ₀ (1 - α₀)^j` for every `j`, and Algorithm `alg:main` returns or fails after at
most `L/α₀ + 1` iterations, a failed search included, where `L = log(5 ϑ̄ μ₀ / (4 ε))`: a state
reached after `j` iterations from which another iteration starts has `j + 1` below the bound. (The
hypothesis `4ε ≤ 5 ϑ̄ μ₀`, that is `L ≥ 0`, excludes the case in which the algorithm returns at
once.) For `α₀ = β/√ϑ_max` the bound is `√ϑ_max β⁻¹ L + 1` (`per_node_bound_b_min`). -/
theorem per_node_bound_b (P : ConicProgram X) (hP : P.Standing)
    {μ₀ β ε : ℝ} (hμ₀ : 0 < μ₀) (hβ : 0 < β) (hβ4 : β ≤ 1 / 4)
    (hε : 0 < ε) (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {s₀ : P.State} (hs₀μ : s₀.μ = μ₀)
    (hs₀N : P.InNbhd β μ₀ s₀.x s₀.l)
    {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1) {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ < 1)
    (hAlb : ∀ α ∈ A, a₀ ≤ α) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + β) * P.ϑbar * μ₀ * (1 - a₀) ^ j ∧
      (j : ℝ) ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / a₀ + 1 ∧
      (ε < P.gap s.x s.l → (j : ℝ) + 1 ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / a₀ + 1) := by
  have hϑbar := hP.ϑbar_pos
  have hβ1 : β < 1 := by linarith
  have hL0 : 0 ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  -- from `j α₀ < L` to `j < L/α₀`
  have key : ∀ j : ℕ, (j : ℝ) * a₀ < Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) →
      (j : ℝ) < Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / a₀ := fun j hj => by
    rw [lt_div_iff₀ ha0]; exact hj
  -- the invariant
  have inv : ∀ j s, P.Reach β ε A s₀ j s → 0 < s.μ ∧
      s.μ ≤ (1 - a₀) ^ j * μ₀ ∧ P.InNbhd β s.μ s.x s.l ∧
      (j : ℝ) ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / a₀ + 1 := by
    intro j s hs
    induction hs with
    | start =>
      refine ⟨by rw [hs₀μ]; exact hμ₀, by rw [hs₀μ, pow_zero, one_mul],
        by rw [hs₀μ]; exact hs₀N, ?_⟩
      simp only [Nat.cast_zero]
      have := div_nonneg hL0 ha0.le
      linarith
    | @step j s s' _ hgap hstep ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      obtain ⟨α, hαA, hμ', hN'⟩ := step_inNbhd hP hβ4 hA01 h1 h3.1.1 hstep
      have hαa := hAlb α hαA
      obtain ⟨hα0, hα1⟩ := hA01 hαA
      have hgap' := (duality_gap P hP hβ hβ1 h1 h3).2.1
      have hcount := count_numeric j hε hβ4 hϑbar hμ₀ ha0 ha1 (hgap.trans_le (hgap'.trans
        (by
          calc (1 + β) * P.ϑbar * s.μ
              ≤ (1 + β) * P.ϑbar * ((1 - a₀) ^ j * μ₀) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (1 + β) * P.ϑbar * μ₀ * (1 - a₀) ^ j := by ring)))
      refine ⟨by rw [hμ']; exact mul_pos (by linarith) h1, ?_, hN', ?_⟩
      · rw [hμ', pow_succ]
        calc (1 - α) * s.μ ≤ (1 - a₀) * s.μ :=
              mul_le_mul_of_nonneg_right (by linarith) h1.le
          _ ≤ (1 - a₀) * ((1 - a₀) ^ j * μ₀) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = _ := by ring
      · push_cast
        linarith [key j hcount]
  intro j s hs
  obtain ⟨h1, h2, h3, h4⟩ := inv j s hs
  obtain ⟨-, hup, hfeas, heq⟩ := duality_gap P hP hβ hβ1 h1 h3
  have hgapj : P.gap s.x s.l ≤ (1 + β) * P.ϑbar * μ₀ * (1 - a₀) ^ j := by
    calc P.gap s.x s.l ≤ (1 + β) * P.ϑbar * s.μ := hup
      _ ≤ (1 + β) * P.ϑbar * ((1 - a₀) ^ j * μ₀) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  refine ⟨hfeas, heq, hgapj, h4, fun hgap => ?_⟩
  have hcount := count_numeric j hε hβ4 hϑbar hμ₀ ha0 ha1 (hgap.trans_le hgapj)
  linarith [key j hcount]

/-- Theorem `t:main` (b) from the output of Algorithm `alg:start` with the radius `β`, which lies
in `N_∞(β; μ₀)` by Proposition `p:output` (`alg2_start_pair`). -/
theorem per_node_bound_b_alg2 (P : ConicProgram X) (hP : P.Standing) {x₀ : X}
    (hx₀ : P.Interior x₀) {μ₀ β βc ε : ℝ} (hμ₀ : 0 < μ₀) (hβ : 0 < β) (hβ4 : β ≤ 1 / 4)
    (hβc : 0 < βc) (hβcβ : βc ≤ β) (hε : 0 < ε) (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀)
    {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State}
    (hs₀ : P.Alg2AnyOut V J βc β μ₀ x₀ m s₀) {A : Set ℝ} (hA : A.Finite)
    (hA01 : A ⊆ Set.Ioo 0 1) {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ < 1) (hAlb : ∀ α ∈ A, a₀ ≤ α) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + β) * P.ϑbar * μ₀ * (1 - a₀) ^ j ∧
      (j : ℝ) ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / a₀ + 1 ∧
      (ε < P.gap s.x s.l → (j : ℝ) + 1 ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / a₀ + 1) := by
  obtain ⟨hμs, hN, -⟩ := alg2_start_pair hP hx₀ hμ₀ hβc hβcβ hβ4 hV hs₀
  exact per_node_bound_b P hP hμ₀ hβ hβ4 hε hεμ hμs hN hA hA01 ha0 ha1 hAlb

/-- Theorem `t:main` (b) for `α₀ = β/√ϑ_max`, the smallest element of the sets `A_β` of Algorithm
`alg:refine`: the count `√ϑ_max β⁻¹ L + 1`. -/
lemma per_node_bound_b_min (P : ConicProgram X) (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀)
    {μ₀ β βc ε : ℝ} (hμ₀ : 0 < μ₀) (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) (hβc : 0 < βc) (hβcβ : βc ≤ β)
    (hε : 0 < ε) (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ}
    (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State} (hs₀ : P.Alg2AnyOut V J βc β μ₀ x₀ m s₀)
    {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1)
    (hAlb : ∀ α ∈ A, β / Real.sqrt P.ϑmax ≤ α) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + β) * P.ϑbar * μ₀ * (1 - β / Real.sqrt P.ϑmax) ^ j ∧
      (j : ℝ) ≤ Real.sqrt P.ϑmax / β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) + 1 ∧
      (ε < P.gap s.x s.l →
        (j : ℝ) + 1 ≤ Real.sqrt P.ϑmax / β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) + 1) := by
  have hϑ1 : 1 ≤ Real.sqrt P.ϑmax := Real.one_le_sqrt.2 hP.ϑmax_ge_one
  have ha0 : 0 < β / Real.sqrt P.ϑmax := div_pos hβ (by linarith)
  have ha1 : β / Real.sqrt P.ϑmax < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have e : Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / (β / Real.sqrt P.ϑmax) =
      Real.sqrt P.ϑmax / β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) := by
    field_simp
  intro j s hs
  have h := per_node_bound_b_alg2 P hP hx₀ hμ₀ hβ hβ4 hβc hβcβ hε hεμ hV hs₀ hA hA01 ha0 ha1 hAlb
    j s hs
  rw [e] at h
  exact h

/-! ### Helpers for Theorem `t:main` (c) -/

section RefineHelpers

variable {P : ConicProgram X}

/-- Every pair of a run of Algorithm `alg:main` with a radius `β ≤ 1/4`, from the output of
Algorithm `alg:start` with the same radius, lies in `N_∞(β; μ_j)`, with `μ_j > 0`. -/
lemma reach_inNbhd (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀) {μ₀ β βc ε : ℝ}
    (hμ₀ : 0 < μ₀) (hβ4 : β ≤ 1 / 4) (hβc : 0 < βc) (hβcβ : βc ≤ β) {V : ℕ → Submodule ℝ X}
    {J : ℕ} (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State} (hs₀ : P.Alg2AnyOut V J βc β μ₀ x₀ m s₀)
    {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1) :
    ∀ j s, P.Reach β ε A s₀ j s → 0 < s.μ ∧ P.InNbhd β s.μ s.x s.l := by
  intro j s hs
  induction hs with
  | start =>
    have hμs := hs₀.mu_eq
    obtain ⟨xc0, hxc0⟩ := ((central_path P hP).1 μ₀ hμ₀).exists
    obtain ⟨hsf, hπ2, -, -⟩ :=
      (initial_phase_output_n P hP hV hβc hβcβ hβ4 hμ₀ hx₀ hxc0).2.2 m s₀
          hs₀
    refine ⟨by rw [hμs]; exact hμ₀, hsf, fun k => ?_⟩
    rw [hμs]; exact (prox_le_proxTwo hP _ _ _ k).trans hπ2
  | step _ _ hstep ih =>
    obtain ⟨h1, h3⟩ := ih
    obtain ⟨α, hαA, hμ', hN'⟩ := step_inNbhd hP hβ4 hA01 h1 h3.1.1 hstep
    obtain ⟨hα0, hα1⟩ := hA01 hαA
    exact ⟨by rw [hμ']; exact mul_pos (by linarith) h1, hN'⟩

/-- The reductions `A_β` of line 3 of Algorithm `alg:refine` satisfy the hypotheses of Theorem
`t:main` (a) and
(b): a finite subset of `(0, 1)` whose smallest element is `β/√ϑ_max`. -/
lemma truncA_props (hP : P.Standing) {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1)
    (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) {β : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) :
    (P.truncA A β).Finite ∧ P.truncA A β ⊆ Set.Ioo 0 1 ∧ β / Real.sqrt P.ϑmax ∈ P.truncA A β ∧
      ∀ α ∈ P.truncA A β, β / Real.sqrt P.ϑmax ≤ α := by
  have hϑ1 : 1 ≤ Real.sqrt P.ϑmax := Real.one_le_sqrt.2 hP.ϑmax_ge_one
  have ha0 : 0 < β / Real.sqrt P.ϑmax := div_pos hβ (by linarith)
  have ha1 : β / Real.sqrt P.ϑmax < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  refine ⟨(hAfin _ ha0).union (Set.finite_singleton _), ?_,
    Set.mem_union_right _ (Set.mem_singleton _), ?_⟩
  · rintro α (⟨hαA, -⟩ | hα)
    · exact hA01 hαA
    · rw [Set.mem_singleton_iff.1 hα]; exact ⟨ha0, ha1⟩
  · rintro α (⟨-, hα⟩ | hα)
    · exact hα.le
    · rw [Set.mem_singleton_iff.1 hα]

/-- The single level `X` is a hierarchy. -/
lemma isHierarchy_top : IsHierarchy (fun _ => (⊤ : Submodule ℝ X)) 1 :=
  ⟨le_rfl, fun i h1 h2 => absurd h2 (by omega), rfl⟩

/-- On the single level `W`, Algorithm `alg:start` is the loop on `W` with the radius `β`. -/
lemma alg2_single {W : Submodule ℝ X} {βc β μ₀ : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2Reach (fun _ => W) 1 βc β μ₀ x₀ m t →
      t.1 = 1 ∧ m = t.2.1 ∧ P.LevelRun W μ₀ β x₀ t.2.1 t.2.2 := by
  intro m t ht
  induction ht with
  | start => exact ⟨rfl, rfl, LevelRun.start⟩
  | @step m i mi x x' _ hstep ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only at h1 h2 h3 ⊢
    subst h1
    refine ⟨rfl, by omega, LevelRun.step h3 ?_⟩
    simpa [levelRad] using hstep
  | @next m i mi x _ _ hiJ ih =>
    obtain ⟨h1, -, -⟩ := ih
    dsimp only at h1
    omega

/-- **The re-centering of line 7 of Algorithm `alg:refine`.** From a point whose Newton decrement
for `φ(·; μ)` is at most `β ≤ 1/4` in the normalized units, the loop on the level `X` with the
radius `β/4` takes at most two Newton steps, and at most one if `β ≤ 9/64`: the full steps are
accepted, and the decrement after a full step from the decrement `δ` is at most `(δ/(1 - δ))² ≤
(16/9) δ²`. -/
lemma recenter_count (hP : P.Standing) {μ β : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) {xs ds : X}
    (hxs : P.Interior xs) (hds : P.IsNewtonStepOn ⊤ μ xs ds) (hδs : P.decrementn μ xs ds ≤ β) :
    ∀ m x, P.LevelRunn ⊤ μ (β / 4) xs m x → m ≤ 2 ∧ (β ≤ 9 / 64 → m ≤ 1) := by
  have hb1 : 16 / 9 * β ^ 2 ≤ β := by nlinarith
  have hb2 : 16 / 9 * (16 / 9 * β ^ 2) ^ 2 ≤ β / 4 := by
    have h3 : β ^ 3 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ hβ.le hβ4 3
      linarith [this.trans_eq (by norm_num : (1 / 4 : ℝ) ^ 3 = 1 / 64)]
    have h4 : β ^ 3 * β ≤ 1 / 64 * β := mul_le_mul_of_nonneg_right h3 hβ.le
    have e : 16 / 9 * (16 / 9 * β ^ 2) ^ 2 = 4096 / 729 * (β ^ 3 * β) := by ring
    rw [e]
    linarith
  have inv : ∀ m x, P.LevelRunn ⊤ μ (β / 4) xs m x → P.Interior x ∧
      (∀ d, P.IsNewtonStepOn ⊤ μ x d → P.decrementn μ x d ≤ β ∧
        (1 ≤ m → P.decrementn μ x d ≤ 16 / 9 * β ^ 2) ∧
        (2 ≤ m → P.decrementn μ x d ≤ 16 / 9 * (16 / 9 * β ^ 2) ^ 2)) ∧
      m ≤ 2 ∧ (β ≤ 9 / 64 → m ≤ 1) := by
    intro m x hr
    induction hr with
    | start =>
      refine ⟨hxs, fun d hd => ?_, by norm_num, fun _ => by norm_num⟩
      have e := newtonStep_unique hP hxs (isNewtonStepOn_top_iff.1 hd)
        (isNewtonStepOn_top_iff.1 hds)
      rw [e]
      exact ⟨hδs, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
    | @step m x x' _ hstep ih =>
      obtain ⟨hx, hdec, hm2, hm1⟩ := ih
      obtain ⟨d, hd, hrad, m', hArm, hmin, rfl⟩ := hstep
      obtain ⟨hδβ, hδ1, hδ2⟩ := hdec d hd
      set δ := P.decrementn μ x d with hδdef
      have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
      have hδ4 : δ ≤ 1 / 4 := hδβ.trans hβ4
      have hm0 : m' = 0 := by
        by_contra hm'
        exact hmin 0 (Nat.pos_of_ne_zero hm') (by simpa using armijo_one hP hx hd hδ4)
      subst hm0
      simp only [pow_zero, one_smul] at hArm ⊢
      refine ⟨by have h := hArm.1; simpa only [one_smul] using h, fun d' hd' => ?_, ?_,
        fun h => ?_⟩
      · have hq := quadratic_on hP hx hd (by linarith) hd'
        set δ' := P.decrementn μ (x + d) d'
        have h1δ : 0 < 1 - δ := by linarith
        have hq' : δ' ≤ 16 / 9 * δ ^ 2 := by
          refine hq.trans ?_
          rw [div_pow, div_le_iff₀ (by positivity)]
          have : 9 / 16 ≤ (1 - δ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg δ]
        refine ⟨?_, fun _ => ?_, fun h => ?_⟩
        · nlinarith
        · nlinarith
        · have h5 := hδ1 (by omega)
          have h3 : δ ^ 2 ≤ (16 / 9 * β ^ 2) ^ 2 := pow_le_pow_left₀ hδ0 h5 2
          nlinarith
      · by_contra h
        have h2 : m = 2 := by omega
        have := hδ2 (by omega)
        linarith
      · by_contra h'
        have h5 := hδ1 (by omega)
        have : 16 / 9 * β ^ 2 ≤ β / 4 := by nlinarith
        linarith
  exact fun m x hr => (inv m x hr).2.2

/-- The radius of the call `c` of Algorithm `alg:main` in Algorithm `alg:refine`: `β_c = 4^{1-c}
β₀`. -/
lemma radius_bounds {β β₀ : ℝ} {c : ℕ} (hβ₀ : 0 < β₀) (hc : 1 ≤ c)
    (h : β * 4 ^ c = 4 * β₀) : 0 < β ∧ β ≤ β₀ ∧ (2 ≤ c → β ≤ β₀ / 4) := by
  have h4 : (0 : ℝ) < 4 ^ c := by positivity
  have hpos : 0 < β := by
    by_contra hneg
    have : β * 4 ^ c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) h4.le
    linarith
  have hc1 : (4 : ℝ) ^ 1 ≤ 4 ^ c := pow_le_pow_right₀ (by norm_num) hc
  refine ⟨hpos, ?_, fun hc2 => ?_⟩
  · have : β * 4 ≤ β * 4 ^ c := mul_le_mul_of_nonneg_left (by simpa using hc1) hpos.le
    linarith
  · have hc2' : (4 : ℝ) ^ 2 ≤ 4 ^ c := pow_le_pow_right₀ (by norm_num) hc2
    have : β * 16 ≤ β * 4 ^ c := mul_le_mul_of_nonneg_left (by norm_num at hc2'; linarith) hpos.le
    linarith

/-- **The invariant of Algorithm `alg:refine`** behind Theorem `t:main` (c), at a state reached
after `c` calls of Algorithm `alg:main`, `i` iterations of Algorithm `alg:main` in all and `r`
Newton steps in the re-centerings: the current radius is `β_c = 4^{1-c} β₀`; the current call starts
from an output of Algorithm `alg:start` with this radius at `μ₀`; the current pair is reached by
that call after `j` iterations, where `i - j` is at most `√ϑ_max β₀⁻¹ L (4^{c-1} - 1)/3 + c - 1`,
the bound of Theorem `t:main` (b) summed over the previous calls; the previous call, if any, failed,
so that `4 β_c > 1/(150 Λ̄²)` by Theorem `t:main` (a); and `r ≤ c`, with `r = 0` before the first
re-centering. -/
lemma alg3_inv (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀) {μ₀ Λbar β₀ βc ε : ℝ}
    (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ₀ : 0 < β₀) (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) (hε : 0 < ε)
    (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J)
    {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1) (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) :
    ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      1 ≤ c ∧ t.β * 4 ^ c = 4 * β₀ ∧
      (∃ (x' : X) (V' : ℕ → Submodule ℝ X) (J' : ℕ) (βc' : ℝ) (m' : ℕ), P.Interior x' ∧
        IsHierarchy V' J' ∧ 0 < βc' ∧ βc' ≤ t.β ∧ P.Alg2AnyOut V' J' βc' t.β μ₀ x' m' t.start) ∧
      (∃ j, P.Reach t.β ε (P.truncA A t.β) t.start j t.cur ∧
        (i : ℝ) ≤ Real.sqrt P.ϑmax * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) / β₀ *
          (((4 : ℝ) ^ c / 4 - 1) / 3) + ((c : ℝ) - 1) + j) ∧
      (2 ≤ c → 1 / (150 * Λbar ^ 2) < 4 * t.β) ∧
      r ≤ c ∧ (c = 1 → r = 0) := by
  obtain ⟨xc, hxc⟩ := ((central_path P hP).1 μ₀ hμ₀).exists
  intro c i r t ht
  induction ht with
  | @start m s hs =>
    refine ⟨le_rfl, by ring, ⟨x₀, V, J, min βc β₀, m, hx₀, hV, lt_min hβc hβ₀,
      min_le_right _ _, hs⟩, ⟨0, Reach.start, by norm_num⟩, fun h => absurd h (by norm_num),
      by norm_num, fun _ => rfl⟩
  | @iter c i r t s' _ hgap hstep ih =>
    obtain ⟨hc1, hβeq, hstart, ⟨j, hj, hi⟩, hfail, hr, hr1⟩ := ih
    refine ⟨hc1, hβeq, hstart, ⟨j + 1, Reach.step hj hgap hstep, ?_⟩, hfail, hr, hr1⟩
    push_cast
    linarith
  | @refine c i r m t s _ hfails hout ih =>
    obtain ⟨hc1, hβeq, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, ⟨j, hj, hi⟩, -,
      hr, hr1⟩ := ih
    obtain ⟨hβpos, hβle, hβle2⟩ := radius_bounds hβ₀ hc1 hβeq
    have hβ4 : t.β ≤ 1 / 4 := hβle.trans hβ₀4
    obtain ⟨hAfin', hA01', hAmin', hAlb'⟩ := truncA_props hP hA01 hAfin hβpos hβ4
    -- the starting pair of the failed call
    obtain ⟨d', hd', hδ', -, hμstart⟩ := hout'.final
    obtain ⟨hsf, -, -, -⟩ :=
      (initial_phase_output P hP hV' hβc' hβc'β hβ4 hμ₀ hx' hxc).2.2 _ _ hout'
    rw [hV'.2.2] at hd'
    -- the failed call has a radius above `1/(150 Λ̄²)`
    have hfailrad : 1 / (150 * Λbar ^ 2) < t.β := by
      by_contra hcon
      obtain ⟨s', hs'⟩ := (per_node_bound_a_alg2 P hP hx' hμ₀ hΛ hpath hβpos (not_lt.1 hcon) hβc'
        hβc'β hε hV' hout' hAfin' hA01' ⟨_, hAmin', le_rfl⟩ j t.cur hj).1 hfails.1
      exact hfails.2 ⟨s', hs'⟩
    -- the iterations of the failed call
    have hcount := (per_node_bound_b_min P hP hx' hμ₀ hβpos hβ4 hβc' hβc'β hε hεμ hV' hout' hAfin'
      hA01' hAlb' j t.cur hj).2.2.2.2 hfails.1
    -- the re-centering
    obtain ⟨mi, d, hreach, -, -, -, -⟩ := id hout
    obtain ⟨-, hmi, hlr⟩ := alg2_single _ _ hreach
    dsimp only at hmi hlr
    rw [hμstart] at hlr hout
    have hrc := recenter_count hP hβpos hβ4 hsf.1 hd'
      ((sqrt_θmin_mul_le_iff hP).1 (by rw [← decrement_eq hP]; exact hδ')) mi _
      ((levelRun_iff hP).1 hlr)
    refine ⟨by omega, ?_, ⟨t.start.x, fun _ => ⊤, 1, t.β / 4, m, hsf.1, isHierarchy_top,
      by positivity, le_rfl, hout.anyOut isHierarchy_top hμ₀⟩, ⟨0, Reach.start, ?_⟩,
      fun _ => by linarith, ?_, fun h => by omega⟩
    · calc t.β / 4 * 4 ^ (c + 1) = t.β * 4 ^ c := by ring
        _ = 4 * β₀ := hβeq
    · have ht' : t.β = 4 * β₀ / 4 ^ c := by
        rw [eq_div_iff (by positivity)]; exact hβeq
      obtain ⟨X0, hX0⟩ : ∃ X0, X0 = Real.sqrt P.ϑmax * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) /
          β₀ := ⟨_, rfl⟩
      have hw : Real.sqrt P.ϑmax / t.β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) =
          X0 * ((4 : ℝ) ^ c / 4) := by
        rw [ht', hX0]; field_simp
      have e : X0 * (((4 : ℝ) ^ (c + 1) / 4 - 1) / 3) =
          X0 * (((4 : ℝ) ^ c / 4 - 1) / 3) + X0 * ((4 : ℝ) ^ c / 4) := by
        rw [pow_succ]; ring
      rw [← hX0] at hi ⊢
      rw [hw] at hcount
      push_cast
      rw [e]
      linarith
    · subst hmi
      rcases (show c = 1 ∨ 2 ≤ c by omega) with h1 | h2
      · rw [hr1 h1, h1]; have := hrc.1; omega
      · have := hrc.2 (by linarith [hβle2 h2]); omega

end RefineHelpers

/-! ### Radius refinement (Theorem `t:main` (c)) -/

/-- **Theorem `t:main` (c), the counts.** Under (e:hyp) with `Λ̄ ≥ 1`, Algorithm `alg:refine`, run
from `x₀` with a starting radius `1/600 ≤ β ≤ 1/4`, calls Algorithm `alg:main` at most `Γ` times,
makes at most `800 √ϑ_max Λ̄² L + Γ` iterations of Algorithm `alg:main` in all, failed searches
included, and at most `Γ` Newton steps in the re-centerings. -/
theorem per_node_bound_c_counts (P : ConicProgram X) (hP : P.Standing) {x₀ : X}
    (hx₀ : P.Interior x₀) {μ₀ Λbar β₀ βc ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ₀ : 1 / 600 ≤ β₀) (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) (hε : 0 < ε)
    (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J)
    {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1) (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) :
    ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      c ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ ∧
      (i : ℝ) ≤ 800 * Real.sqrt P.ϑmax * Λbar ^ 2 * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) +
        (max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ : ℕ) ∧
      r ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ := by
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le (by norm_num) hβ₀
  have hϑbar := hP.ϑbar_pos
  have hL0 : 0 ≤ Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hq0 : 0 ≤ Real.sqrt P.ϑmax * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) :=
    mul_nonneg (Real.sqrt_nonneg _) hL0
  intro c i r t ht
  obtain ⟨hc1, hβeq, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, ⟨j, hj, hi⟩, hfail,
    hr, -⟩ := alg3_inv hP hx₀ hμ₀ hΛ hpath hβ₀pos hβ₀4 hβc hε hεμ hV hA01 hAfin c i r t ht
  obtain ⟨hβpos, hβle, -⟩ := radius_bounds hβ₀pos hc1 hβeq
  have hβ4 : t.β ≤ 1 / 4 := hβle.trans hβ₀4
  obtain ⟨hAfin', hA01', hAmin', hAlb'⟩ := truncA_props hP hA01 hAfin hβpos hβ4
  -- `1 ≤ 600 Λ̄² β_c`: by `β₀ ≥ 1/600` for the first call, by the failure of the previous one
  -- for the others
  have h600 : 1 ≤ 600 * Λbar ^ 2 * t.β := by
    rcases (show c = 1 ∨ 2 ≤ c by omega) with h1 | h2
    · subst h1
      have : t.β = β₀ := by linarith
      rw [this]
      nlinarith
    · have h := hfail h2
      rw [div_lt_iff₀ (by positivity)] at h
      linarith
  have hcΓ : c ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ := by
    rcases (show c = 1 ∨ 2 ≤ c by omega) with h1 | h2
    · rw [h1]; exact le_max_left _ _
    · have h := hfail h2
      rw [div_lt_iff₀ (by positivity)] at h
      have e : (4 : ℝ) ^ c = 4 * 4 ^ (c - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h4 : (4 : ℝ) ^ ((c - 1 : ℕ) : ℝ) < 600 * Λbar ^ 2 * β₀ := by
        rw [Real.rpow_natCast]
        have hp : (0 : ℝ) < 4 ^ (c - 1) := by positivity
        have h5 : t.β * 4 ^ (c - 1) = β₀ := by rw [e] at hβeq; linarith
        calc (4 : ℝ) ^ (c - 1) = 1 * 4 ^ (c - 1) := by ring
          _ < 4 * t.β * (150 * Λbar ^ 2) * 4 ^ (c - 1) := mul_lt_mul_of_pos_right h hp
          _ = 600 * Λbar ^ 2 * (t.β * 4 ^ (c - 1)) := by ring
          _ = 600 * Λbar ^ 2 * β₀ := by rw [h5]
      have hlog := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).2 h4
      have := Nat.lt_ceil.2 hlog
      exact le_max_of_le_right (by omega)
  refine ⟨hcΓ, ?_, hr.trans hcΓ⟩
  have hj' := (per_node_bound_b_min P hP hx' hμ₀ hβpos hβ4 hβc' hβc'β hε hεμ hV' hout' hAfin'
    hA01' hAlb' j t.cur hj).2.2.2.1
  have ht' : t.β = 4 * β₀ / 4 ^ c := by
    rw [eq_div_iff (by positivity)]; exact hβeq
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt P.ϑmax * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt P.ϑmax / t.β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) :=
    ⟨_, rfl⟩
  have hwX : w = q / β₀ * ((4 : ℝ) ^ c / 4) := by
    rw [hw, hq, ht']; field_simp
  have hwq : w * t.β = q := by rw [hw, hq]; field_simp
  have hw0 : 0 ≤ w := by rw [hw]; exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hβpos.le) hL0
  have hw600 : w ≤ 600 * Λbar ^ 2 * q := by
    rw [← hwq]; nlinarith
  have hX0 : 0 ≤ q / β₀ := div_nonneg (hq ▸ hq0) hβ₀pos.le
  rw [← hq] at hi
  rw [← hw] at hj'
  have e : q / β₀ * (((4 : ℝ) ^ c / 4 - 1) / 3) = w / 3 - q / β₀ / 3 := by rw [hwX]; ring
  rw [e] at hi
  have hcΓ' : (c : ℝ) ≤ (max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ : ℕ) := by exact_mod_cast hcΓ
  have e2 : 800 * Real.sqrt P.ϑmax * Λbar ^ 2 * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) =
      4 / 3 * (600 * Λbar ^ 2 * q) := by rw [hq]; ring
  rw [e2]
  linarith

/-- **Theorem `t:main` (c), the output.** Algorithm `alg:refine` returns: some run reaches a pair
whose duality gap is at most `ε`; the pair is strictly feasible, and its duality gap bounds the
suboptimality of its primal point. -/
theorem per_node_bound_c_output (P : ConicProgram X) (hP : P.Standing) {x₀ : X}
    (hx₀ : P.Interior x₀) {μ₀ Λbar β₀ βc ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ₀ : 1 / 600 ≤ β₀) (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) (hε : 0 < ε)
    (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J)
    {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1) (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) :
    ∃ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t ∧ P.gap t.cur.x t.cur.l ≤ ε ∧
      P.StrictlyFeasible t.cur.x t.cur.l ∧
      ∀ x', P.Feasible x' → P.c t.cur.x - P.c x' ≤ P.gap t.cur.x t.cur.l := by
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le (by norm_num) hβ₀
  obtain ⟨xc, hxc⟩ := ((central_path P hP).1 μ₀ hμ₀).exists
  have hinv := alg3_inv hP hx₀ hμ₀ hΛ hpath hβ₀pos hβ₀4 hβc hε hεμ hV hA01 hAfin
  have hcount := per_node_bound_c_counts P hP hx₀ hμ₀ hΛ hpath hβ₀ hβ₀4 hβc hε hεμ hV hA01 hAfin
  -- some run reaches a pair with a duality gap of at most `ε`
  have hex : ∃ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t ∧ P.gap t.cur.x t.cur.l ≤ ε := by
    by_contra hno
    have hno' : ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
        ε < P.gap t.cur.x t.cur.l := fun c i r t ht =>
      lt_of_not_ge fun h => hno ⟨c, i, r, t, ht, h⟩
    have hall : ∀ n : ℕ, ∃ c r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c n r t := by
      intro n
      induction n with
      | zero =>
        obtain ⟨m, s, hs⟩ := (initial_phase_output P hP hV (lt_min hβc hβ₀pos)
          (min_le_right _ _) hβ₀4 hμ₀ hx₀ hxc).2.1
        exact ⟨1, 0, _, Alg3Reach.start (hs.anyOut hV hμ₀)⟩
      | succ n ih =>
        obtain ⟨c, r, t, ht⟩ := ih
        have hgap := hno' c n r t ht
        by_cases hstep : ∃ s', P.Step t.β (P.truncA A t.β) t.cur s'
        · obtain ⟨s', hs'⟩ := hstep
          exact ⟨c, r, _, Alg3Reach.iter ht hgap hs'⟩
        · obtain ⟨hc1, hβeq, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, -⟩ :=
            hinv c n r t ht
          obtain ⟨hβpos, hβle, -⟩ := radius_bounds hβ₀pos hc1 hβeq
          have hβ4 : t.β ≤ 1 / 4 := hβle.trans hβ₀4
          have hμstart := hout'.mu_eq
          obtain ⟨hsf, -, -, -⟩ :=
            (initial_phase_output P hP hV' hβc' hβc'β hβ4 hμ₀ hx' hxc).2.2 _ _ hout'
          obtain ⟨m, s, hs⟩ := (initial_phase_output P hP isHierarchy_top
            (βc := t.β / 4) (β := t.β / 4) (μ₀ := t.start.μ) (by positivity) le_rfl (by linarith)
            (by rw [hμstart]; exact hμ₀) hsf.1 (by rw [hμstart]; exact hxc)).2.1
          exact ⟨c + 1, r + m, _, Alg3Reach.refine ht ⟨hgap, hstep⟩ hs⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 800 * Real.sqrt P.ϑmax * Λbar ^ 2 *
        Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) +
        (max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ : ℕ) := ⟨_, rfl⟩
    obtain ⟨c, r, t, ht⟩ := hall (⌈B⌉₊ + 1)
    have h1 := (hcount c _ r t ht).2.1
    rw [← hB] at h1
    have h2 := Nat.le_ceil B
    push_cast at h1
    linarith
  obtain ⟨c, i, r, t, ht, hgap⟩ := hex
  obtain ⟨hc1, hβeq, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, ⟨j, hj, -⟩, -⟩ :=
    hinv c i r t ht
  obtain ⟨hβpos, hβle, -⟩ := radius_bounds hβ₀pos hc1 hβeq
  have hβ4 : t.β ≤ 1 / 4 := hβle.trans hβ₀4
  obtain ⟨-, hA01', -, -⟩ := truncA_props hP hA01 hAfin hβpos hβ4
  obtain ⟨hμpos, hN⟩ := reach_inNbhd hP hx' hμ₀ hβ4 hβc' hβc'β hV' hout' hA01' j t.cur hj
  obtain ⟨-, -, hsub, heq⟩ := duality_gap P hP hβpos (by linarith) hμpos hN
  exact ⟨c, i, r, t, ht, hgap, hN.1, fun x'' hx'' => (hsub x'' hx'').trans_eq heq⟩

/-- **Theorem `t:main` (c): radius refinement.** Under (e:hyp) with `Λ̄ ≥ 1`, Algorithm
`alg:refine`, run from `x₀` with a starting radius `1/600 ≤ β ≤ 1/4` and any levels, `β_c` and `A`,
calls Algorithm `alg:main` at most `Γ = max(1, ⌈log₄(600 Λ̄² β)⌉)` times, makes at most `800 √ϑ_max
Λ̄² L + Γ` iterations of Algorithm `alg:main` in all (e:count), failed searches included, and at
most `Γ` Newton steps in the re-centerings of line 7, and returns a pair whose duality gap, an upper
bound for the suboptimality of `x`, is at most `ε`. -/
theorem per_node_bound_c (P : ConicProgram X) (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀)
    {μ₀ Λbar β₀ βc ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ₀ : 1 / 600 ≤ β₀) (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) (hε : 0 < ε)
    (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J)
    {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1) (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) :
    (∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      c ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ ∧
      (i : ℝ) ≤ 800 * Real.sqrt P.ϑmax * Λbar ^ 2 * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) +
        (max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ : ℕ) ∧
      r ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊) ∧
    ∃ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t ∧ P.gap t.cur.x t.cur.l ≤ ε ∧
      P.StrictlyFeasible t.cur.x t.cur.l ∧
      ∀ x', P.Feasible x' → P.c t.cur.x - P.c x' ≤ P.gap t.cur.x t.cur.l :=
  ⟨per_node_bound_c_counts P hP hx₀ hμ₀ hΛ hpath hβ₀ hβ₀4 hβc hε hεμ hV hA01 hAfin,
    per_node_bound_c_output P hP hx₀ hμ₀ hΛ hpath hβ₀ hβ₀4 hβc hε hεμ hV hA01 hAfin⟩

end ConicProgram

end IPM
