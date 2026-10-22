module

public import Formal.Defs.PredictorCorrector
public import Formal.Classical

/-!
# The certificate of Algorithm `alg:pc` (Section `s:pc`)

The analysis does not cover the iteration of Algorithm `alg:pc`, but the paper states that it stops
with a certificate.  The statements below are the bound (e:support) on the support function and the
validity of the returned pair.  The coordinate `t` of each node is held at `1` by the offset and
does not enter `G`, and, as Section `s:pc` requires for its dual-cone criterion, the cones lie in
the half-space `t ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-! ### The slice Newton step -/

section Slice

variable {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {F : EuclideanSpace ℝ (Fin N) → ℝ}
  {ϑ : ℝ}

/-- The first-order condition of the slice Newton step: `⟨g + H v, h⟩ = 0` for `h_t = 0`. -/
lemma sliceNewton_normal (hF : IsLHSCBarrier K F ϑ) {t : Fin N} {w : EuclideanSpace ℝ (Fin N)}
    {μ : ℝ} {y v : EuclideanSpace ℝ (Fin N)} (hy : y ∈ interior K) (hv : SliceNewton F t w μ y v)
    {h : EuclideanSpace ℝ (Fin N)} (hh : h t = 0) :
    inner ℝ (μ⁻¹ • w + gradient F y) h + inner ℝ (hessOp F y v) h = 0 := by
  have hW := barrier_hessOp_posDef hF hy
  have key : ∀ τ : ℝ, 0 ≤ τ * (inner ℝ (μ⁻¹ • w + gradient F y) h + inner ℝ (hessOp F y v) h) +
      τ ^ 2 * (hess F y h / 2) := by
    intro τ
    have h1 := hv.2 (v + τ • h) (by simp [hv.1, hh])
    unfold hess at h1 ⊢
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at h1 ⊢
    rw [hW.symm h v] at h1
    nlinarith
  exact Classical.byContradiction fun hne => by
    have hb : 0 ≤ hess F y h / 2 := by have := hW.nonneg h; unfold hess; linarith
    exact hne (quad_nonneg_zero' hb key)
where
  quad_nonneg_zero' {a b : ℝ} (hb : 0 ≤ b) (h : ∀ τ : ℝ, 0 ≤ τ * a + τ ^ 2 * b) : a = 0 :=
    ConicProgram.quad_nonneg_zero hb h

/-- The decrement of the slice Newton step is its local norm. -/
lemma sliceDec_eq (hF : IsLHSCBarrier K F ϑ) {t : Fin N} {w : EuclideanSpace ℝ (Fin N)}
    {μ : ℝ} {y v : EuclideanSpace ℝ (Fin N)} (hy : y ∈ interior K)
    (hv : SliceNewton F t w μ y v) : sliceDec F w μ y v = localNorm F y v := by
  have := sliceNewton_normal hF hy hv hv.1
  unfold sliceDec localNorm wNorm
  congr 1
  linarith

/-- **The support bound, in the sharper form `σ ≤ -⟨w, ȳ⟩ + μ(ϑ + δ√ϑ)`.** -/
lemma support_bound_sharp (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) (t : Fin N)
    (w : EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ) {y v : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ interior K) (hyt : y t = 1) (hv : SliceNewton F t w μ y v)
    (hδ : sliceDec F w μ y v < 1) :
    ∀ z ∈ K, z t = 1 →
      -inner ℝ w z ≤ -inner ℝ w y + μ * (ϑ + sliceDec F w μ y v * Real.sqrt ϑ) := by
  intro z hz hzt
  have hW := barrier_hessOp_posDef hF hy
  rw [sliceDec_eq hF hy hv] at hδ ⊢
  -- the dual point `s = -(∇F(ȳ) + H v)` lies in `K*`
  set s := -(gradient F y + hessOp F y v) with hs
  have hsK : s ∈ dualCone K := by
    refine interior_subset ((barrier_dual_interior hK hF hy).2 s ?_)
    rw [hs, neg_add, neg_add_cancel_comm]
    unfold dualLocalNorm
    rw [wDualNorm_neg hW, wDualNorm_apply hW]
    exact hδ
  -- `w/μ = s` along the slice
  have hslice : inner ℝ w (z - y) = μ * inner ℝ s (z - y) := by
    have hzy : (z - y) t = 0 := by simp [hzt, hyt]
    have h1 := sliceNewton_normal hF hy hv hzy
    rw [inner_add_left, real_inner_smul_left] at h1
    rw [hs, inner_neg_left, inner_add_left]
    have e : inner ℝ w (z - y) = μ * (μ⁻¹ * inner ℝ w (z - y)) := by field_simp
    rw [e]
    linear_combination μ * h1
  have h2 : 0 ≤ inner ℝ s z := hsK z hz
  obtain ⟨-, hgy, -, hny⟩ := barrier_homogeneity hK hF hy
  have h3 : inner ℝ s y = ϑ - inner ℝ (hessOp F y v) y := by
    rw [hs, inner_neg_left, inner_add_left, hgy]; ring
  have h4 : -(localNorm F y v * Real.sqrt ϑ) ≤ inner ℝ (hessOp F y v) y := by
    have := abs_inner_le_wNorm hW v y
    unfold localNorm at hny
    rw [hny] at this
    have := neg_abs_le (inner ℝ (hessOp F y v) y)
    unfold localNorm
    linarith
  rw [inner_sub_right, inner_sub_right] at hslice
  nlinarith

end Slice

/-- **The support bound (e:support).** Let `F` be a `ϑ`-logarithmically homogeneous self-concordant
barrier for the cone `K`, `t` a coordinate, `C = {z ∈ K : z_t = 1}` the slice, and `μ > 0` a
parameter, which Algorithm `alg:pc` takes to be `θ_k μ` at the node `k`. If `ȳ ∈ int K` with `ȳ_t =
1` has the Newton decrement `δ < 1` for `ȳ ↦ ⟨λ̄, ȳ⟩/μ + F(ȳ)` on the slice, then `sup_{z ∈ C} -⟨λ̄,
z⟩ ≤ -⟨λ̄, ȳ⟩ + μ (ϑ + (δ + √ϑ) δ / (1 - δ))`. -/
theorem support_bound {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {ϑ : ℝ} (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ)
    (t : Fin N) (w : EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    {y v : EuclideanSpace ℝ (Fin N)} (hy : y ∈ interior K) (hyt : y t = 1)
    (hv : SliceNewton F t w μ y v) (hδ : sliceDec F w μ y v < 1) :
    ∀ z ∈ K, z t = 1 →
      -inner ℝ w z ≤ -inner ℝ w y + μ * (ϑ + (sliceDec F w μ y v + Real.sqrt ϑ) *
        sliceDec F w μ y v / (1 - sliceDec F w μ y v)) := by
  intro z hz hzt
  refine (support_bound_sharp hK hF t w hμ hy hyt hv hδ z hz hzt).trans ?_
  have hδ0 : 0 ≤ sliceDec F w μ y v := Real.sqrt_nonneg _
  have h1δ : 0 < 1 - sliceDec F w μ y v := by linarith
  have hs := Real.sqrt_nonneg ϑ
  have : sliceDec F w μ y v * Real.sqrt ϑ ≤
      (sliceDec F w μ y v + Real.sqrt ϑ) * sliceDec F w μ y v / (1 - sliceDec F w μ y v) := by
    rw [le_div_iff₀ h1δ]
    nlinarith [mul_nonneg hδ0 hδ0, mul_nonneg (mul_nonneg hδ0 hδ0) hs]
  nlinarith

/-- The support iteration stays interior on the slice `t = 1`. -/
lemma supportRun_inv {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {t : Fin N} {w : EuclideanSpace ℝ (Fin N)} {μ : ℝ}
    {y₀ : EuclideanSpace ℝ (Fin N)} (h0 : y₀ ∈ interior K) (h0t : y₀ t = 1) :
    ∀ s y, SupportRun K F t w μ y₀ s y → y ∈ interior K ∧ y t = 1 := by
  intro s y hs
  induction hs with
  | start => exact ⟨h0, h0t⟩
  | step _ hstep ih =>
    obtain ⟨v, hnewt, -, m, hint, -, rfl⟩ := hstep
    refine ⟨hint, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, ih.2, hnewt.1, smul_zero, add_zero]

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma dualResid_apply {P : ConicProgram X} (l : P.Y) (d : X) :
    P.dualResid l d = P.c d - ∑ k, inner ℝ (l k) (P.G k d) := by
  simp [dualResid]

/-- The duality gap of a strictly feasible pair is positive. -/
lemma gap_pos {P : ConicProgram X} (hP : P.Standing) {x : X} {l : P.Y} (hx : P.Interior x)
    (hl : ∀ k, l k ∈ interior (dualCone (P.K k))) : 0 < P.gap x l := by
  unfold gap
  refine Finset.sum_pos (fun k _ => ?_) ⟨⟨0, hP.pos⟩, Finset.mem_univ _⟩
  obtain ⟨γ, hγ, hγK⟩ := dual_interior_coercive (hl k)
  have hu0 : 0 < ‖P.u x k‖ :=
    norm_pos_iff.2 (barrier_ne_zero (hP.barrier k) (hP.ϑ_pos k).ne' (hx k))
  exact lt_of_lt_of_le (mul_pos hγ hu0) (hγK _ (interior_subset (hx k)))

/-- **The certificate of Algorithm `alg:pc`.**  When the cones lie in the half-space `t ≥ 0`, if the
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
  obtain ⟨-, z, hz, hnodes, hgap'⟩ := hcert
  have hμ : 0 < P.pcMu x l := div_pos (gap_pos hP hx hl) hP.ϑbar_pos
  choose b hb using hnodes
  have hsingle : ∀ k (v : EuclideanSpace ℝ (Fin (P.N k))),
      inner ℝ (EuclideanSpace.single (tc k) (1 : ℝ)) v = v (tc k) := fun k v => by
    simp [EuclideanSpace.inner_single_left]
  -- `Gᵀλ̂ = c`
  have hdual : P.DualEq lhat := by
    intro d
    have hnode : ∀ k, inner ℝ (lhat k) (P.G k d) = inner ℝ (l k) (P.G k d) +
        P.θ k * inner ℝ (hessOp (P.F k) (P.u x k) (P.G k z)) (P.G k d) := by
      intro k
      obtain ⟨-, hlk⟩ := hb k
      dsimp only at hlk
      rw [hlk]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hsingle, hG, mul_zero,
        sub_zero, add_zero]
    have hz' := hz d
    rw [dualResid_apply] at hz'
    unfold mForm at hz'
    simp only [hnode, Finset.sum_add_distrib]
    linarith
  -- `λ̂_k ∈ K_k*`
  have hK : ∀ k, lhat k ∈ dualCone (P.K k) := by
    intro k v hv
    obtain ⟨hSB, hlk⟩ := hb k
    dsimp only at hSB hlk
    obtain ⟨st, y, vv, -, hrun, hnewt, hdec, hbeq⟩ := hSB
    have hut : P.u x k (tc k) = 1 := by simp [u, hG, ha]
    obtain ⟨hyint, hyt⟩ := supportRun_inv (hx k) hut st y hrun
    have hsup := support_bound (hP.cone k) (hP.barrier k) (tc k) _
      (mul_pos (hP.θ_pos k) hμ) hyint hyt hnewt (by linarith)
    rw [← hbeq] at hsup
    rw [hlk, inner_add_left, real_inner_smul_left, hsingle]
    set lbar := (l k + P.θ k • hessOp (P.F k) (P.u x k) (P.G k z)) -
      (l k + P.θ k • hessOp (P.F k) (P.u x k) (P.G k z)) (tc k) •
        EuclideanSpace.single (tc k) (1 : ℝ) with hlbar
    rcases (hKt k v hv).lt_or_eq with hpos | hzero
    · have hzK : (v (tc k))⁻¹ • v ∈ P.K k := (hP.cone k).smul_mem hv (inv_pos.2 hpos)
      have hzt : ((v (tc k))⁻¹ • v) (tc k) = 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hpos.ne'
      have h1 := hsup _ hzK hzt
      rw [real_inner_smul_right] at h1
      have h2 : -inner ℝ lbar v ≤ b k * v (tc k) := by
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [show v (tc k) * -((v (tc k))⁻¹ * inner ℝ lbar v) = -inner ℝ lbar v by
          field_simp] at this
        linarith
      linarith
    · rw [← hzero, mul_zero, add_zero]
      by_contra hneg
      have hneg' : inner ℝ lbar v < 0 := lt_of_not_ge hneg
      have hy0 := hsup y (interior_subset hyint) hyt
      set sv := (b k + inner ℝ lbar y + 1) / (-inner ℝ lbar v) with hsv
      have hsv0 : 0 < sv := div_pos (by linarith) (by linarith)
      have hzK : y + sv • v ∈ P.K k :=
        (hP.cone k).add_mem (interior_subset hyint) ((hP.cone k).smul_mem hv hsv0)
      have hzt : (y + sv • v) (tc k) = 1 := by simp [hyt, ← hzero]
      have h1 := hsup _ hzK hzt
      rw [inner_add_right, real_inner_smul_right] at h1
      have : sv * -inner ℝ lbar v = b k + inner ℝ lbar y + 1 := by
        rw [hsv, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < -inner ℝ lbar v).ne']
      nlinarith
  refine ⟨⟨hdual, hK⟩, hgap', fun x' hx' => ?_⟩
  have h1 := weak_duality hdual hK hx'
  have h2 := gap_eq_of_dualEq hdual x
  linarith

/-- The entry found by `firstAdm` is admissible. -/
lemma firstAdm_spec {P : ConicProgram X} {C : ℝ → X × P.Y} {i j : ℕ}
    (h : P.firstAdm C i = some j) : P.PCAdmissible (C (pcAlpha j)) := by
  classical
  unfold firstAdm at h
  split_ifs at h with hex
  cases h
  exact (Nat.find_spec hex).2.2

/-- The point returned by a search is admissible. -/
lemma pcSearch_adm {P : ConicProgram X} {C C' : ℝ → X × P.Y} {i : ℕ} {p : X × P.Y} {j : ℕ}
    (h : P.pcSearch C C' i = some (p, j)) : P.PCAdmissible p := by
  unfold pcSearch at h
  rcases hC : P.firstAdm C i with _ | j₁ <;> rcases hC' : P.firstAdm C' i with _ | j₂ <;>
    simp only [hC, hC'] at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact firstAdm_spec hC'
  · split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
      (rw [← h.1]; exact firstAdm_spec hC)
  · split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
      first
      | (rw [← h.1]; exact firstAdm_spec hC)
      | (rw [← h.1]; exact firstAdm_spec hC')

/-- **Algorithm `alg:pc` stops with a certificate.** Every pair `(x, λ̂)` that Algorithm `alg:pc`
returns is a strictly feasible `x` with a dual feasible `λ̂`, and their duality gap, an upper bound
for the suboptimality of `x`, is at most `ε`. -/
theorem pc_sound (P : ConicProgram X) (hP : P.Standing) (tc : (k : Fin P.n) → Fin (P.N k))
    (hG : ∀ k x, P.G k x (tc k) = 0) (ha : ∀ k, P.a k (tc k) = 1)
    (hKt : ∀ k, ∀ v ∈ P.K k, 0 ≤ v (tc k)) {V : ℕ → Submodule ℝ X} {J : ℕ}
    (hV : IsHierarchy V J) {ε : ℝ} (hε : 0 < ε) {x₀ : X} (hx₀ : P.Interior x₀) :
    ∀ j s, P.PCReach V J ε tc x₀ j s → ∀ lhat, P.PCCertificate ε tc s.x s.l lhat →
      P.Interior s.x ∧ P.DualFeasible lhat ∧ P.gap s.x lhat ≤ ε ∧
        ∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.gap s.x lhat := by
  have inv : ∀ j s, P.PCReach V J ε tc x₀ j s →
      P.Interior s.x ∧ ∀ k, s.l k ∈ interior (dualCone (P.K k)) := by
    intro j s hs
    induction hs with
    | @start m μ₀ s hμ hout =>
      obtain ⟨mi, d, hr, -, -, -, -⟩ := hout
      have hx := (alg2_inv hP hV (by norm_num) le_rfl (by norm_num) hx₀ _ _
        ((alg2Reach_iff hP).1 hr)).1
      simp only at hx
      have hμ₀ : 0 < μ₀ := by
        obtain ⟨z, -, hμeq⟩ := hμ
        rw [hμeq]
        dsimp only
        split_ifs with h
        exacts [h, one_pos]
      refine ⟨hx, fun k => ?_⟩
      have h1 := (barrier_dual_interior (hP.cone k) (hP.barrier k) (hx k)).1
      have := smul_mem_interior_dualCone h1 (mul_pos hμ₀ (hP.θ_pos k))
      simpa [centralDual, smul_neg, neg_smul] using this
    | step _ hstep ih =>
      obtain ⟨-, dc, dc', dp, dp', -, hm⟩ := hstep
      dsimp only at hm
      split at hm
      · rename_i p j heq
        subst hm
        exact ⟨(pcSearch_adm heq).1, (pcSearch_adm heq).2.1⟩
      · split at hm
        · rename_i p j _ heq
          subst hm
          exact ⟨(pcSearch_adm heq).1, (pcSearch_adm heq).2.1⟩
        · exact hm.elim
  intro j s hs lhat hcert
  obtain ⟨hx, hl⟩ := inv j s hs
  exact ⟨hx, pc_certificate P hP tc hG ha hKt hx hl hcert⟩

end ConicProgram

end IPM
