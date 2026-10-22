module

public import Formal.Lib.Argmin
public import Formal.MeshLine

/-!
# Lemma `l:grad1d`: the discrete gradients of a regular one-dimensional problem

The proof follows the plan in `formalization.tex`: the argmin map `m` of `ℰ` (`Lib/Argmin`), the
flux `σ* = C* + ∫ f` of the continuous solution, the discrete flux `C_h + P_e` of the discrete
solution, and the convergence of the discrete fluxes.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set MeasureTheory intervalIntegral

namespace IPM

/-- A nonnegative continuous function on `[a, b]` with a nonpositive integral vanishes there. -/
lemma eq_zero_of_integral_nonpos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (h0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hint : ∫ t in a..b, g t ≤ 0) : ∀ t ∈ Icc a b, g t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < g t₀ := lt_of_le_of_ne (h0 t₀ ht₀) (Ne.symm hne)
  have hev : ∀ᶠ t in 𝓝[Icc a b] t₀, g t₀ / 2 < g t :=
    (hg t₀ ht₀).eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨α, hα⟩ : ∃ α, α = max a (t₀ - δ / 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = min b (t₀ + δ / 2) := ⟨_, rfl⟩
  have haα : a ≤ α := hα ▸ le_max_left _ _
  have hβb : β ≤ b := hβ ▸ min_le_left _ _
  have hαβ : α < β := by
    rw [hα, hβ, max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht₀.1]⟩, ⟨by linarith [ht₀.2], by linarith⟩⟩
  have hsub : ∀ t ∈ Ioo α β, 0 < g t := fun t ht => by
    have h1 : t₀ - δ / 2 < t := lt_of_le_of_lt (hα ▸ le_max_right _ _) ht.1
    have h2 : t < t₀ + δ / 2 := lt_of_lt_of_le ht.2 (hβ ▸ min_le_right _ _)
    have hmem : t ∈ Metric.ball t₀ δ ∩ Icc a b := by
      refine ⟨?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h3 : g t₀ / 2 < g t := hball hmem
    linarith
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have h1 : 0 < ∫ t in α..β, g t :=
    intervalIntegral_pos_of_pos_on
      ((hg.mono (Icc_subset_Icc haα hβb)).intervalIntegrable_of_Icc hαβ.le) hsub hαβ
  have h2 : ∫ t in α..β, g t ≤ ∫ t in a..b, g t :=
    integral_mono_interval haα hαβ.le hβb
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht => h0 t (Ioc_subset_Icc_self ht))) hgi
  linarith

section Continuous

variable {E f : ℝ → ℝ} (h : Argmin.Hyp E) (hf : Continuous f) {ξl ξr yl yr : ℝ}
  (hξ : ξl < ξr)

include h hf hξ in
/-- The splitting `J(y) = ∫ (ℰ(y') - σ y') + [σ y]` for a flux `σ` with `σ' = f`. -/
lemma J_split {σ : ℝ → ℝ} (hσ : ∀ t, HasDerivAt σ (f t) t) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc ξl ξr)) :
    ∫ t in ξl..ξr, (E (derivWithin y (Icc ξl ξr) t) + f t * y t) =
      (∫ t in ξl..ξr, (E (derivWithin y (Icc ξl ξr) t) - σ t * derivWithin y (Icc ξl ξr) t)) +
        (σ ξr * y ξr - σ ξl * y ξl) := by
  have hud : UniqueDiffOn ℝ (Icc ξl ξr) := uniqueDiffOn_Icc hξ
  have hy' : ContinuousOn (derivWithin y (Icc ξl ξr)) (Icc ξl ξr) :=
    hy.continuousOn_derivWithin hud le_rfl
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  have hyc : ContinuousOn y (Icc ξl ξr) := hy.continuousOn
  have hEc := h.continuous
  have i1 : IntervalIntegrable (fun t => E (derivWithin y (Icc ξl ξr) t) -
      σ t * derivWithin y (Icc ξl ξr) t) volume ξl ξr :=
    ((hEc.comp_continuousOn hy').sub (hσc.continuousOn.mul hy')).intervalIntegrable_of_Icc hξ.le
  have i2 : IntervalIntegrable (fun t => f t * y t + σ t * derivWithin y (Icc ξl ξr) t)
      volume ξl ξr :=
    ((hf.continuousOn.mul hyc).add (hσc.continuousOn.mul hy')).intervalIntegrable_of_Icc hξ.le
  have hftc : ∫ t in ξl..ξr, (f t * y t + σ t * derivWithin y (Icc ξl ξr) t) =
      σ ξr * y ξr - σ ξl * y ξl := by
    refine integral_eq_sub_of_hasDerivAt_of_le hξ.le (hσc.continuousOn.mul hyc) (fun t ht => ?_) i2
    have hIcc : Icc ξl ξr ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdy : HasDerivAt y (derivWithin y (Icc ξl ξr) t) t := by
      have hd : DifferentiableWithinAt ℝ y (Icc ξl ξr) t :=
        (hy.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)
      exact (hd.hasDerivWithinAt).hasDerivAt hIcc
    have := (hσ t).mul hdy
    convert this using 1
  calc ∫ t in ξl..ξr, (E (derivWithin y (Icc ξl ξr) t) + f t * y t)
      = ∫ t in ξl..ξr, ((E (derivWithin y (Icc ξl ξr) t) - σ t * derivWithin y (Icc ξl ξr) t) +
          (f t * y t + σ t * derivWithin y (Icc ξl ξr) t)) :=
        integral_congr fun t _ => by ring
    _ = _ := integral_add i1 i2
    _ = _ := by rw [hftc]

include h hf hξ in
/-- **The flux of the continuous solution.**  The derivative of the solution of a regular problem is
`m(C* + ∫_{ξ₋}^t f)` for some `C*`. -/
theorem flux_identify {R : Set ℝ} (hreg : IsRegular1 E f ξl ξr yl yr R) :
    ∃ ys : ℝ → ℝ, ∃ Cs : ℝ, (∀ t ∈ Icc ξl ξr, derivWithin ys (Icc ξl ξr) t ∈ interior R) ∧
      (∀ t ∈ Icc ξl ξr, derivWithin ys (Icc ξl ξr) t = h.m (Cs + ∫ s in ξl..t, f s)) ∧
      ∫ t in ξl..ξr, h.m (Cs + ∫ s in ξl..t, f s) = yr - yl := by
  obtain ⟨ys, hys1, hysl, hysr, hmin, hysR⟩ := hreg
  set F : ℝ → ℝ := fun t => ∫ s in ξl..t, f s with hFdef
  have hF : ∀ t, HasDerivAt F (f t) t := fun t => (hf.integral_hasStrictDerivAt ξl t).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hmc := h.continuous_m
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFc.continuousOn (s := Icc ξl ξr))
  have hΨc : Continuous fun C => ∫ t in ξl..ξr, h.m (C + F t) := by
    have hu : Continuous (Function.uncurry fun C t => h.m (C + F t)) :=
      hmc.comp (continuous_fst.add (hFc.comp continuous_snd))
    exact continuous_parametric_intervalIntegral_of_continuous' hu ξl ξr
  have hlen : 0 < ξr - ξl := by linarith
  -- values of `Ψ` on both sides of `y₊ - y₋`
  obtain ⟨σ₂, hσ₂⟩ := h.m_ge ((yr - yl) / (ξr - ξl))
  obtain ⟨σ₁, hσ₁⟩ := h.m_le ((yr - yl) / (ξr - ξl))
  have hint : ∀ C, IntervalIntegrable (fun t => h.m (C + F t)) volume ξl ξr := fun C =>
    (hmc.comp (continuous_const.add hFc)).intervalIntegrable _ _
  have hΨ₂ : yr - yl ≤ ∫ t in ξl..ξr, h.m ((σ₂ + K) + F t) := by
    have := integral_mono_on hξ.le intervalIntegrable_const (hint (σ₂ + K))
      (fun t ht => hσ₂ _ (by
        have := hK t ht
        rw [Real.norm_eq_abs] at this
        linarith [neg_abs_le (F t)]))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hlen.ne'] at this
    exact this
  have hΨ₁ : ∫ t in ξl..ξr, h.m ((σ₁ - K) + F t) ≤ yr - yl := by
    have := integral_mono_on hξ.le (hint (σ₁ - K)) intervalIntegrable_const
      (fun t ht => hσ₁ _ (by
        have := hK t ht
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (F t)]))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hlen.ne'] at this
    exact this
  obtain ⟨Cs, -, hCs⟩ := intermediate_value_uIcc (hΨc.continuousOn (s := uIcc (σ₁ - K) (σ₂ + K)))
    (mem_uIcc.2 (Or.inl ⟨hΨ₁, hΨ₂⟩))
  have hCs' : ∫ t in ξl..ξr, h.m (Cs + F t) = yr - yl := hCs
  -- the competitor `y†`
  set g : ℝ → ℝ := fun t => h.m (Cs + F t) with hgdef
  have hgc : Continuous g := hmc.comp (continuous_const.add hFc)
  set yd : ℝ → ℝ := fun t => yl + ∫ s in ξl..t, g s with hyddef
  have hyd : ∀ t, HasDerivAt yd (g t) t := fun t =>
    ((hgc.integral_hasStrictDerivAt ξl t).hasDerivAt).const_add yl
  have hyd1 : ContDiffOn ℝ 1 yd (Icc ξl ξr) := by
    have : ContDiff ℝ 1 yd := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hyd t).differentiableAt, ?_⟩
      have : deriv yd = g := funext fun t => (hyd t).deriv
      rw [this]; exact hgc
    exact this.contDiffOn
  have hydl : yd ξl = yl := by simp [hyddef]
  have hydr : yd ξr = yr := by
    change yl + ∫ t in ξl..ξr, h.m (Cs + F t) = yr
    rw [hCs']; ring
  have hud : UniqueDiffOn ℝ (Icc ξl ξr) := uniqueDiffOn_Icc hξ
  have hydw : ∀ t ∈ Icc ξl ξr, derivWithin yd (Icc ξl ξr) t = g t := fun t ht =>
    (hyd t).hasDerivWithinAt.derivWithin (hud t ht)
  -- the comparison
  have hσ : ∀ t, HasDerivAt (fun t => Cs + F t) (f t) t := fun t => (hF t).const_add Cs
  have hJ := hmin yd hyd1 hydl hydr
  rw [J_split h hf hξ hσ hys1, J_split h hf hξ hσ hyd1, hysl, hysr, hydl, hydr] at hJ
  have hys' : ContinuousOn (derivWithin ys (Icc ξl ξr)) (Icc ξl ξr) :=
    hys1.continuousOn_derivWithin hud le_rfl
  have i1 : IntervalIntegrable (fun t => E (derivWithin ys (Icc ξl ξr) t) -
      (Cs + F t) * derivWithin ys (Icc ξl ξr) t) volume ξl ξr :=
    ((h.continuous.comp_continuousOn hys').sub
      ((continuous_const.add hFc).continuousOn.mul hys')).intervalIntegrable_of_Icc hξ.le
  have i2 : IntervalIntegrable (fun t => E (g t) - (Cs + F t) * g t) volume ξl ξr :=
    ((h.continuous.comp hgc).sub ((continuous_const.add hFc).mul hgc)).intervalIntegrable _ _
  have e : ∫ t in ξl..ξr, (E (derivWithin yd (Icc ξl ξr) t) -
      (Cs + F t) * derivWithin yd (Icc ξl ξr) t) =
      ∫ t in ξl..ξr, (E (g t) - (Cs + F t) * g t) := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hξ.le] at ht
    simp only [hydw t ht]
  rw [e] at hJ
  have hgapint : ∫ t in ξl..ξr, ((E (derivWithin ys (Icc ξl ξr) t) -
      (Cs + F t) * derivWithin ys (Icc ξl ξr) t) - (E (g t) - (Cs + F t) * g t)) ≤ 0 := by
    rw [integral_sub i1 i2]
    linarith
  have hgapc : ContinuousOn (fun t => (E (derivWithin ys (Icc ξl ξr) t) -
      (Cs + F t) * derivWithin ys (Icc ξl ξr) t) - (E (g t) - (Cs + F t) * g t)) (Icc ξl ξr) :=
    ((h.continuous.comp_continuousOn hys').sub
      ((continuous_const.add hFc).continuousOn.mul hys')).sub
      ((h.continuous.comp hgc).sub ((continuous_const.add hFc).mul hgc)).continuousOn
  have hgap0 : ∀ t ∈ Icc ξl ξr, 0 ≤ (E (derivWithin ys (Icc ξl ξr) t) -
      (Cs + F t) * derivWithin ys (Icc ξl ξr) t) - (E (g t) - (Cs + F t) * g t) := fun t _ => by
    have := h.m_spec (Cs + F t) (derivWithin ys (Icc ξl ξr) t)
    change 0 ≤ (E (derivWithin ys (Icc ξl ξr) t) - (Cs + F t) * derivWithin ys (Icc ξl ξr) t) -
      (E (h.m (Cs + F t)) - (Cs + F t) * h.m (Cs + F t))
    linarith
  have hzero := eq_zero_of_integral_nonpos hξ hgapc hgap0 hgapint
  refine ⟨ys, Cs, hysR, fun t ht => ?_, hCs'⟩
  change derivWithin ys (Icc ξl ξr) t = h.m (Cs + F t)
  refine (h.m_eq fun ζ' => ?_).symm
  have h1 := hzero t ht
  have h2 := h.m_spec (Cs + F t) ζ'
  change (E (derivWithin ys (Icc ξl ξr) t) - (Cs + F t) * derivWithin ys (Icc ξl ξr) t) -
      (E (h.m (Cs + F t)) - (Cs + F t) * h.m (Cs + F t)) = 0 at h1
  linarith

end Continuous

namespace Mesh1

variable (T : Mesh1)

/-- The weight `a_j = (|e_j| + |e_{j+1}|) f(ξ_{j+1}) / 2` of the interior vertex `j + 1`. -/
def vw (f : ℝ → ℝ) (j : Fin T.K) : ℝ :=
  (T.len j.castSucc + T.len j.succ) / 2 * f (T.v j.succ.castSucc)

/-- The prefix sums `P_e = ∑_{j < e} a_j` of the vertex weights. -/
def Pf (f : ℝ → ℝ) (e : Fin (T.K + 1)) : ℝ :=
  ∑ j : Fin T.K, if (j : ℕ) < (e : ℕ) then T.vw f j else 0

lemma Pf_succ_sub (f : ℝ → ℝ) (j : Fin T.K) : T.Pf f j.succ - T.Pf f j.castSucc = T.vw f j := by
  simp only [Pf, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have : (j' : ℕ) ≠ j := fun h => hj' (Fin.ext h)
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp

/-- Regrouping a sum over the elements of terms at their two ends as a sum over the interior
vertices, for vertex values vanishing at both ends. -/
lemma regroup (H₁ H₂ : Fin (T.K + 1) → ℝ) (Y : Fin (T.K + 2) → ℝ) (hY0 : Y 0 = 0)
    (hYl : Y (Fin.last _) = 0) :
    ∑ e, (H₁ e * Y e.castSucc + H₂ e * Y e.succ) =
      ∑ j : Fin T.K, (H₁ j.succ + H₂ j.castSucc) * Y j.succ.castSucc := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun e => H₂ e * Y e.succ)]
  simp only [Fin.castSucc_zero, hY0, mul_zero, zero_add, Fin.succ_last, hYl, add_zero,
    Fin.succ_castSucc]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A sum over the nodes, two per element. -/
lemma sum_nodes (F : Fin (2 * (T.K + 1)) → ℝ) :
    ∑ k, F k = ∑ e : Fin (T.K + 1), (F ⟨2 * e, by omega⟩ + F ⟨2 * e + 1, by omega⟩) := by
  rw [← Finset.sum_fiberwise Finset.univ T.elemOf F]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hset : (Finset.univ.filter fun k => T.elemOf k = e) =
      {(⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1))), ⟨2 * e + 1, by omega⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, elemOf, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_pair (by simp [Fin.ext_iff])]

lemma vert_even (e : Fin (T.K + 1)) : T.vert ⟨2 * e, by omega⟩ = e.castSucc := by
  simp only [vert, elemOf]
  rw [ite_eq_left (by omega)]
  ext; simp

lemma vert_odd (e : Fin (T.K + 1)) : T.vert ⟨2 * e + 1, by omega⟩ = e.succ := by
  simp only [vert, elemOf]
  rw [ite_eq_right (by omega)]
  ext; simp; omega

lemma elemOf_odd (e : Fin (T.K + 1)) : T.elemOf ⟨2 * e + 1, by omega⟩ = e := by
  ext; simp [elemOf]; omega

/-- The load as a sum over the interior vertices. -/
lemma load_eq {f : ℝ → ℝ} {yl yr : ℝ} {θe : Fin (T.K + 1) → ℝ} (w : EuclideanSpace ℝ (Fin T.K)) :
    (T.disc f yl yr θe).load w = ∑ j : Fin T.K, T.vw f j * T.vval j.succ.castSucc w := by
  have h1 : (T.disc f yl yr θe).load w = ∑ k : Fin (2 * (T.K + 1)),
      T.len (T.elemOf k) / 2 * f (T.v (T.vert k)) * T.vval (T.vert k) w := by
    simp [disc]
  rw [h1, sum_nodes]
  simp only [vert_even, vert_odd, elemOf_two_mul, elemOf_odd]
  have := T.regroup (fun e => T.len e / 2 * f (T.v e.castSucc))
    (fun e => T.len e / 2 * f (T.v e.succ)) (fun i => T.vval i w)
    (by simp [vval_zero]) (by simp [vval_last])
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vw, Fin.succ_castSucc]
  ring

/-- **Summation by parts:** `load(w) = -∑_e |e| P_e ζ_e(w)`. -/
lemma load_eq_flux {f : ℝ → ℝ} {yl yr : ℝ} {θe : Fin (T.K + 1) → ℝ}
    (w : EuclideanSpace ℝ (Fin T.K)) :
    (T.disc f yl yr θe).load w = -∑ e, T.len e * T.Pf f e * T.slope e w := by
  rw [load_eq]
  have h2 : ∀ e, T.len e * T.Pf f e * T.slope e w =
      -(T.Pf f e * T.vval e.castSucc w) + T.Pf f e * T.vval e.succ w := fun e => by
    rw [slope_apply]
    field_simp [(T.len_pos e).ne']
    ring
  simp only [h2]
  have := T.regroup (fun e => -T.Pf f e) (fun e => T.Pf f e) (fun i => T.vval i w)
    (by simp [vval_zero]) (by simp [vval_last])
  simp only [neg_mul] at this
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Pf_succ_sub]
  ring

/-- The slopes of the boundary data add up to `y₊ - y₋`. -/
lemma sum_len_bslope (yl yr : ℝ) : ∑ e, T.len e * T.bslope yl yr e = yr - yl := by
  have h : ∀ e, T.len e * T.bslope yl yr e = T.bval yl yr e.succ - T.bval yl yr e.castSucc :=
    fun e => by
      rw [bslope]
      field_simp [(T.len_pos e).ne']
  simp only [h]
  rw [fin_telescope (T.bval yl yr)]
  simp [bval]

end Mesh1

section Discrete

variable {K0 : Set (EuclideanSpace ℝ (Fin (1 + 2)))} {F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ}
  {ϑ0 : ℝ}

/-- All the slices of `K₀` are nonempty when `ℰ` is strictly convex: outside the (convex) set of
`r` with a nonempty slice, `ℰ = inf ∅ = 0`. -/
lemma slices_nonempty (hE : EnergyHyp K0) (hconv : StrictConvexOn ℝ univ (energy1 K0))
    {r₁ s₁ : ℝ} (h₁ : stq s₁ 1 (EuclideanSpace.single 0 r₁) ∈ K0) (r : ℝ) :
    ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) r) ∈ K0 := by
  set N : Set ℝ := {r | ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) r) ∈ K0} with hN
  have hNc : Convex ℝ N := by
    intro a ⟨sa, ha⟩ b ⟨sb, hb⟩ α β hα hβ hαβ
    obtain rfl : β = 1 - α := by linarith
    refine ⟨α * sa + (1 - α) * sb, ?_⟩
    have := hE.cone.2.1 ha hb hα hβ hαβ
    rw [stq_comb] at this
    convert this using 2
    ext i
    fin_cases i
    simp
  have hzero : ∀ r ∉ N, energy1 K0 r = 0 := fun r hr => by
    have : {s : ℝ | stq s 1 (EuclideanSpace.single (0 : Fin 1) r) ∈ K0} = ∅ := by
      ext s
      exact ⟨fun hs => (hr ⟨s, hs⟩).elim, fun hs => hs.elim⟩
    simp only [energy1, energy, this, Real.sInf_empty]
  by_contra hr
  have hr' : r ∉ N := hr
  have hr₁ : r₁ ∈ N := ⟨s₁, h₁⟩
  -- two points outside `N` around a third one outside `N`
  have key : ∀ a b, a ∉ N → b ∉ N → (a + b) / 2 ∉ N → a ≠ b → False := by
    intro a b ha hb hab hne
    have := hconv.2 (mem_univ a) (mem_univ b) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring, hzero _ ha, hzero _ hb,
      hzero _ hab] at this
    linarith
  rcases lt_or_gt_of_ne (show r₁ ≠ r from fun h => hr' (h ▸ hr₁)) with hlt | hgt
  · -- `N` lies below `r`
    have hout : ∀ t, r ≤ t → t ∉ N := fun t ht htN =>
      hr' (hNc.ordConnected.out hr₁ htN ⟨hlt.le, ht⟩)
    exact key r (r + 2) hr' (hout _ (by linarith)) (hout _ (by linarith)) (by linarith)
  · have hout : ∀ t, t ≤ r → t ∉ N := fun t ht htN =>
      hr' (hNc.ordConnected.out htN hr₁ ⟨ht, hgt.le⟩)
    exact key (r - 2) r (hout _ (by linarith)) hr' (hout _ (by linarith)) (by linarith)

/-- **The flux of the discrete solution:** its slopes are `m(C_h + P_e)` for some `C_h`. -/
theorem disc_flux (h : Argmin.Hyp (energy1 K0)) (T : Mesh1) (f : ℝ → ℝ) (yl yr : ℝ)
    (θe : Fin (T.K + 1) → ℝ) (hP : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing)
    {xs : (T.disc f yl yr θe).Var}
    (hxs : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs) :
    ∃ C, ∀ e, T.bslope yl yr e + T.slope e xs.1 = h.m (C + T.Pf f e) := by
  have hω : ∀ k, 0 < (T.disc f yl yr θe).ω k := fun k => by
    change 0 < T.len (T.elemOf k) / 2
    exact half_pos (T.len_pos _)
  have hE := ((T.disc f yl yr θe).slackHyp hP hω).energyHyp
  have hEc := h.continuous
  have hmc := h.continuous_m
  -- feasibility of the solution, and the slices
  have hfeas : ∀ k, stq (xs.2 k) 1 (EuclideanSpace.single 0
      (T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) xs.1)) ∈ K0 := fun k => by
    have := hxs.1 k
    rw [Discretization.u_toConic, Mesh1.disc_nodalGrad] at this
    exact this
  have hslice := slices_nonempty hE h.conv (hfeas 0)
  -- the reduced objective
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin T.K) → ℝ, Φ = fun z =>
      ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e z) +
        (T.disc f yl yr θe).load z := ⟨_, rfl⟩
  have hΦmin : ∀ z, Φ xs.1 ≤ Φ z := by
    intro z
    let x' : (T.disc f yl yr θe).Var :=
      (z, fun k => energy1 K0 (T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) z))
    have hx' : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Feasible x' := fun k => by
      rw [Discretization.u_toConic, Mesh1.disc_nodalGrad]
      obtain ⟨s, hs⟩ := hslice (T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) z)
      exact hE.energy_mem hs
    have hc := hxs.2 x' hx'
    rw [Discretization.c_toConic, Discretization.c_toConic] at hc
    have h1 : ∑ k, (T.disc f yl yr θe).ω k * x'.2 k =
        ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e z) := by
      change ∑ k, T.len (T.elemOf k) / 2 * energy1 K0 (T.bslope yl yr (T.elemOf k) +
        T.slope (T.elemOf k) z) = _
      rw [T.sum_elemOf (fun e => T.len e / 2 * energy1 K0 (T.bslope yl yr e + T.slope e z)),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    have h2 : ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e xs.1) ≤
        ∑ k, (T.disc f yl yr θe).ω k * xs.2 k := by
      have : ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e xs.1) =
          ∑ k, (T.disc f yl yr θe).ω k *
            energy1 K0 (T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) xs.1) := by
        change _ = ∑ k, T.len (T.elemOf k) / 2 * energy1 K0 (T.bslope yl yr (T.elemOf k) +
          T.slope (T.elemOf k) xs.1)
        rw [T.sum_elemOf (fun e => T.len e / 2 * energy1 K0 (T.bslope yl yr e + T.slope e xs.1)),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [this]
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hE.energy_le (hfeas k)) (hω k).le
    rw [hΦ]
    change ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e xs.1) +
        (T.disc f yl yr θe).load xs.1 ≤
      ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e z) + (T.disc f yl yr θe).load z
    rw [← h1]
    linarith
  -- the multiplier, by the intermediate value theorem
  have hlen0 : 0 < ∑ e, T.len e := Finset.sum_pos (fun e _ => T.len_pos e) Finset.univ_nonempty
  obtain ⟨B, hB⟩ : ∃ B, ∀ e, |T.Pf f e| ≤ B :=
    ⟨∑ e, |T.Pf f e|, fun e => Finset.single_le_sum (f := fun e => |T.Pf f e|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e)⟩
  have hΞc : Continuous fun C => ∑ e, T.len e * h.m (C + T.Pf f e) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul (hmc.comp (continuous_id.add
      continuous_const))
  obtain ⟨σ₂, hσ₂⟩ := h.m_ge ((yr - yl) / ∑ e, T.len e)
  obtain ⟨σ₁, hσ₁⟩ := h.m_le ((yr - yl) / ∑ e, T.len e)
  have hΞ₂ : yr - yl ≤ ∑ e, T.len e * h.m ((σ₂ + B) + T.Pf f e) := by
    calc yr - yl = ∑ e, T.len e * ((yr - yl) / ∑ e, T.len e) := by
          rw [← Finset.sum_mul]; field_simp
      _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (hσ₂ _ (by linarith [neg_abs_le (T.Pf f e), hB e])) (T.len_pos e).le
  have hΞ₁ : ∑ e, T.len e * h.m ((σ₁ - B) + T.Pf f e) ≤ yr - yl := by
    calc _ ≤ ∑ e, T.len e * ((yr - yl) / ∑ e, T.len e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            (hσ₁ _ (by linarith [le_abs_self (T.Pf f e), hB e])) (T.len_pos e).le
      _ = yr - yl := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨Ch, -, hCh⟩ := intermediate_value_uIcc
    (hΞc.continuousOn (s := uIcc (σ₁ - B) (σ₂ + B))) (mem_uIcc.2 (Or.inl ⟨hΞ₁, hΞ₂⟩))
  have hCh' : ∑ e, T.len e * h.m (Ch + T.Pf f e) = yr - yl := hCh
  -- the competitor with the slopes `m(C_h + P_e)`
  obtain ⟨zh, hzh⟩ := T.exists_slope (fun e => h.m (Ch + T.Pf f e) - T.bslope yl yr e) (by
    simp only [mul_sub, Finset.sum_sub_distrib, hCh', T.sum_len_bslope, sub_self])
  have hzh' : ∀ e, T.bslope yl yr e + T.slope e zh = h.m (Ch + T.Pf f e) := fun e => by
    rw [hzh]; ring
  -- the Lagrangian form of the objective
  have hlag : ∀ z, Φ z = ∑ e, T.len e * (energy1 K0 (T.bslope yl yr e + T.slope e z) -
      (Ch + T.Pf f e) * (T.bslope yl yr e + T.slope e z)) + Ch * (yr - yl) +
      ∑ e, T.len e * T.Pf f e * T.bslope yl yr e := by
    intro z
    rw [hΦ]
    simp only
    rw [Mesh1.load_eq_flux]
    have hsum : ∑ e, T.len e * (T.bslope yl yr e + T.slope e z) = yr - yl := by
      simp only [mul_add, Finset.sum_add_distrib, T.sum_len_bslope, T.sum_len_slope, add_zero]
    have e1 : ∑ e, T.len e * (energy1 K0 (T.bslope yl yr e + T.slope e z) -
        (Ch + T.Pf f e) * (T.bslope yl yr e + T.slope e z)) =
        ∑ e, T.len e * energy1 K0 (T.bslope yl yr e + T.slope e z) -
          Ch * ∑ e, T.len e * (T.bslope yl yr e + T.slope e z) -
          ∑ e, T.len e * T.Pf f e * T.bslope yl yr e -
          ∑ e, T.len e * T.Pf f e * T.slope e z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, hsum]
    ring
  -- every term of the difference vanishes
  have hdiff := hΦmin zh
  rw [hlag, hlag] at hdiff
  have hterm : ∀ e, 0 ≤ T.len e * ((energy1 K0 (T.bslope yl yr e + T.slope e xs.1) -
      (Ch + T.Pf f e) * (T.bslope yl yr e + T.slope e xs.1)) -
      (energy1 K0 (T.bslope yl yr e + T.slope e zh) -
      (Ch + T.Pf f e) * (T.bslope yl yr e + T.slope e zh))) := fun e => by
    refine mul_nonneg (T.len_pos e).le ?_
    rw [hzh']
    have := h.m_spec (Ch + T.Pf f e) (T.bslope yl yr e + T.slope e xs.1)
    linarith
  have hsum0 : ∑ e, T.len e * ((energy1 K0 (T.bslope yl yr e + T.slope e xs.1) -
      (Ch + T.Pf f e) * (T.bslope yl yr e + T.slope e xs.1)) -
      (energy1 K0 (T.bslope yl yr e + T.slope e zh) -
      (Ch + T.Pf f e) * (T.bslope yl yr e + T.slope e zh))) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun e _ => hterm e)
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith
  refine ⟨Ch, fun e => (h.m_eq fun ζ' => ?_).symm⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hterm e).1 hsum0 e (Finset.mem_univ e)
  rcases mul_eq_zero.1 h0 with hl | hz
  · exact absurd hl (T.len_pos e).ne'
  · rw [hzh'] at hz
    have := h.m_spec (Ch + T.Pf f e) ζ'
    linarith

end Discrete

section Convergence

/-- Telescoping over `Fin n`. -/
lemma fin_telescope' {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (g j.succ - g j.castSucc) = g (Fin.last _) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => g i.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at h ⊢
    rw [h, Fin.succ_last]
    ring

/-- Partial telescoping: `∑_{j < e} (G_{j+1} - G_j) = G_e - G_0`. -/
lemma partial_telescope {n : ℕ} (G : Fin (n + 1) → ℝ) (e : Fin (n + 1)) :
    ∑ j : Fin n, (if (j : ℕ) < (e : ℕ) then G j.succ - G j.castSucc else 0) = G e - G 0 := by
  have h := fin_telescope' (fun i : Fin (n + 1) => if (i : ℕ) ≤ (e : ℕ) then G i else G e)
  have hl : (if ((Fin.last n : Fin (n + 1)) : ℕ) ≤ (e : ℕ) then G (Fin.last n) else G e) = G e := by
    split_ifs with h'
    · congr 1; ext; simp only [Fin.val_last] at h' ⊢; omega
    · rfl
  simp only [Fin.val_zero, zero_le, ite_true, hl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hj : (j : ℕ) < (e : ℕ)
  · rw [ite_eq_left hj, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right hj]
    by_cases hje : (j : ℕ) = (e : ℕ)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have : (j.castSucc : Fin (n + 1)) = e := Fin.ext (by simp [hje])
      rw [this]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring

namespace Mesh1

variable (T : Mesh1)

/-- The midpoint of the element `e`. -/
def mid (e : Fin (T.K + 1)) : ℝ := (T.v e.castSucc + T.v e.succ) / 2

lemma mid_succ_sub (j : Fin T.K) :
    T.mid j.succ - T.mid j.castSucc = (T.len j.castSucc + T.len j.succ) / 2 := by
  simp only [mid, len, Fin.succ_castSucc]
  ring

lemma mid_mem (e : Fin (T.K + 1)) : T.mid e ∈ Icc (T.v 0) (T.v (Fin.last _)) := by
  have h1 : T.v 0 ≤ T.v e.castSucc := T.mono.monotone (Fin.zero_le _)
  have h2 : T.v e.succ ≤ T.v (Fin.last _) := T.mono.monotone (Fin.le_last _)
  have h3 : T.v e.castSucc < T.v e.succ := T.mono Fin.castSucc_lt_succ
  constructor <;> simp only [mid] <;> linarith

/-- Splitting an integral over the elements of the mesh. -/
lemma integral_split (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ t in T.v 0..T.v (Fin.last _), g t =
      ∑ e : Fin (T.K + 1), ∫ t in T.v e.castSucc..T.v e.succ, g t := by
  let a : ℕ → ℝ := fun k => T.v ⟨min k (T.K + 1), by omega⟩
  have hsum := sum_integral_adjacent_intervals (μ := volume) (f := g) (a := a) (n := T.K + 1)
    (fun k _ => hg.intervalIntegrable _ _)
  have ha0 : a 0 = T.v 0 := by simp [a]
  have haK : a (T.K + 1) = T.v (Fin.last _) := by simp [a]; rfl
  rw [ha0, haK] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k => ∫ x in a k..a (k + 1), g x)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : a e = T.v e.castSucc := by
    simp only [a]; congr 1; ext; simp only [Fin.val_castSucc]; omega
  have h2 : a (e + 1) = T.v e.succ := by
    simp only [a]; congr 1; ext; simp only [Fin.val_succ]; omega
  rw [h1, h2]

/-- **The Riemann sums of the vertex weights.**  If `f` oscillates by at most `εf` over distances
`< δf` in `[v₀, v_{K+1}]` and every element is shorter than `δf`, then
`|P_e - (𝓕(ξ̄_e) - 𝓕(ξ̄_0))| ≤ |Ω| εf`, with `𝓕(t) = ∫_{v₀}^t f`. -/
lemma riemann {f : ℝ → ℝ} (hf : Continuous f) {εf δf : ℝ} (hεf : 0 ≤ εf)
    (hosc : ∀ s ∈ Icc (T.v 0) (T.v (Fin.last _)), ∀ t ∈ Icc (T.v 0) (T.v (Fin.last _)),
      |s - t| < δf → |f s - f t| ≤ εf)
    (hlen : ∀ e, T.len e < δf) (e : Fin (T.K + 1)) :
    |T.Pf f e - ((∫ s in T.v 0..T.mid e, f s) - ∫ s in T.v 0..T.mid 0, f s)| ≤
      (T.v (Fin.last _) - T.v 0) * εf := by
  have hfi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  set G : Fin (T.K + 1) → ℝ := fun i => ∫ s in T.v 0..T.mid i, f s with hG
  have hD : ∀ j : Fin T.K, |T.vw f j - (G j.succ - G j.castSucc)| ≤
      (T.mid j.succ - T.mid j.castSucc) * εf := by
    intro j
    have h1 : G j.succ - G j.castSucc = ∫ s in T.mid j.castSucc..T.mid j.succ, f s :=
      integral_interval_sub_left (hfi _ _) (hfi _ _)
    have hm : T.mid j.castSucc ≤ T.mid j.succ := by
      rw [← sub_nonneg, mid_succ_sub]
      have := T.len_pos j.castSucc; have := T.len_pos j.succ
      positivity
    have h2 : T.vw f j = ∫ _ in T.mid j.castSucc..T.mid j.succ, f (T.v j.succ.castSucc) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mid_succ_sub, vw]
    rw [h1, h2, ← intervalIntegral.integral_sub intervalIntegrable_const (hfi _ _)]
    have hb : ∀ s ∈ Set.uIoc (T.mid j.castSucc) (T.mid j.succ),
        ‖f (T.v j.succ.castSucc) - f s‖ ≤ εf := by
      intro s hs
      rw [uIoc_of_le hm] at hs
      have hm1 := T.mid_mem j.castSucc
      have hm2 := T.mid_mem j.succ
      have hv : T.v j.succ.castSucc ∈ Icc (T.v 0) (T.v (Fin.last _)) :=
        ⟨T.mono.monotone (Fin.zero_le _), T.mono.monotone (Fin.le_last _)⟩
      rw [Real.norm_eq_abs]
      refine hosc _ hv s ⟨by linarith [hm1.1, hs.1], by linarith [hm2.2, hs.2]⟩ ?_
      have l1 := hlen j.castSucc
      have l2 := hlen j.succ
      simp only [mid, len, Fin.succ_castSucc] at hs l1 l2 ⊢
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonneg (sub_nonneg.2 hm), Real.norm_eq_abs] at this
    linarith
  have hdiff : T.Pf f e - (G e - G 0) =
      ∑ j : Fin T.K, (if (j : ℕ) < (e : ℕ) then T.vw f j - (G j.succ - G j.castSucc) else 0) := by
    rw [← partial_telescope G e, Pf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  change |T.Pf f e - (G e - G 0)| ≤ _
  rw [hdiff]
  have hmid : T.mid (Fin.last _) - T.mid 0 ≤ T.v (Fin.last _) - T.v 0 := by
    have h1 := T.mid_mem (Fin.last _)
    have h2 := T.mid_mem 0
    linarith [h1.2, h2.1]
  calc |∑ j : Fin T.K, (if (j : ℕ) < (e : ℕ) then T.vw f j - (G j.succ - G j.castSucc) else 0)|
      ≤ ∑ j : Fin T.K, |if (j : ℕ) < (e : ℕ) then T.vw f j - (G j.succ - G j.castSucc) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin T.K, (T.mid j.succ - T.mid j.castSucc) * εf := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact hD j
        · rw [abs_zero]
          have := T.len_pos j.castSucc; have := T.len_pos j.succ
          rw [mid_succ_sub]
          positivity
    _ = (T.mid (Fin.last _) - T.mid 0) * εf := by
        rw [← Finset.sum_mul, fin_telescope']
    _ ≤ (T.v (Fin.last _) - T.v 0) * εf := mul_le_mul_of_nonneg_right hmid hεf

end Mesh1

end Convergence

set_option maxHeartbeats 1600000 in
/-- **Lemma `l:grad1d`: discrete gradients** (see `discrete_gradients_1d`). -/
theorem discrete_gradients_main (K0 : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ) (ϑ0 : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    {ξl ξr yl yr : ℝ} (hξ : ξl < ξr) {R : Set ℝ}
    (hRreg : ∀ r ∈ R, IsRegularGradient K0 F0 (EuclideanSpace.single 0 r))
    (hconv : StrictConvexOn ℝ Set.univ (energy1 K0))
    (hsuper : Tendsto (fun r => energy1 K0 r / |r|) (cocompact ℝ) atTop)
    (hreg : IsRegular1 (energy1 K0) f ξl ξr yl yr R) :
    ∃ h₀ > 0, ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        ∀ k, (T.disc f yl yr θe).nodalGrad xs k 0 ∈ R := by
  by_cases hex : ∃ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ),
      ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing
  swap
  · exact ⟨1, one_pos, fun T θe _ _ _ hP => absurd ⟨T, θe, hP⟩ hex⟩
  obtain ⟨T₀, θe₀, hP₀⟩ := hex
  have hω₀ : ∀ k, 0 < (T₀.disc f yl yr θe₀).ω k := fun k => by
    change 0 < T₀.len (T₀.elemOf k) / 2
    exact half_pos (T₀.len_pos _)
  have hE : EnergyHyp K0 := ((T₀.disc f yl yr θe₀).slackHyp hP₀ hω₀).energyHyp
  have h : Argmin.Hyp (energy1 K0) := ⟨hconv, hsuper⟩
  have hdiff : ∀ r ∈ R, ∃ d, HasDerivAt (energy1 K0) d r := fun r hr => by
    have h3 := hE.contDiffAt_energy (F0 := F0) (hRreg r hr)
    have hd : DifferentiableAt ℝ (energy K0) (EuclideanSpace.single 0 r) :=
      h3.differentiableAt (by norm_num)
    have hs : DifferentiableAt ℝ (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) r := by
      have : (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) =
          fun r => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        funext r; ext i; fin_cases i; simp
      rw [this]
      exact differentiableAt_id.smul_const _
    exact ⟨_, (hd.comp r hs).hasDerivAt⟩
  obtain ⟨ys, Cs, hysR, hys0, hΨ0⟩ := flux_identify h hf hξ hreg
  set F : ℝ → ℝ := fun t => ∫ s in ξl..t, f s with hFdef
  have hys : ∀ t ∈ Icc ξl ξr, derivWithin ys (Icc ξl ξr) t = h.m (Cs + F t) := hys0
  have hΨ : ∫ t in ξl..ξr, h.m (Cs + F t) = yr - yl := hΨ0
  have hF : ∀ t, HasDerivAt F (f t) t := fun t => (hf.integral_hasStrictDerivAt ξl t).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hmc := h.continuous_m
  have hlenΩ : 0 < ξr - ξl := by linarith
  -- the compact set `y*'([ξ₋, ξ₊])` inside the interior of `R`
  have hσc : Continuous fun t => Cs + F t := continuous_const.add hFc
  have hKc : IsCompact ((fun t => h.m (Cs + F t)) '' Icc ξl ξr) :=
    isCompact_Icc.image (hmc.comp hσc)
  have hKR : (fun t => h.m (Cs + F t)) '' Icc ξl ξr ⊆ interior R := by
    rintro _ ⟨t, ht, rfl⟩
    change h.m (Cs + F t) ∈ interior R
    rw [← hys t ht]
    exact hysR t ht
  obtain ⟨ρ, hρ, hρR⟩ := hKc.exists_cthickening_subset_open isOpen_interior hKR
  obtain ⟨Bσ, hBσ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hσc.continuousOn (s := Icc ξl ξr))
  have huc := (isCompact_Icc (a := -Bσ - 2) (b := Bσ + 2)).uniformContinuousOn_of_continuous
    hmc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δm, hδm, hδmρ⟩ := huc ρ hρ
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min (δm / 2) (1 / 2) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁δ : ε₁ ≤ δm / 2 := hε₁ ▸ min_le_left _ _
  have hε₁h : ε₁ ≤ 1 / 2 := hε₁ ▸ min_le_right _ _
  -- strictness of `Ψ` at `C*`
  have hint : ∀ C, IntervalIntegrable (fun t => h.m (C + F t)) volume ξl ξr := fun C =>
    (hmc.comp (continuous_const.add hFc)).intervalIntegrable _ _
  have hR' : ∀ t ∈ Icc ξl ξr, h.m (Cs + F t) ∈ R := fun t ht =>
    interior_subset (hKR ⟨t, ht, rfl⟩)
  have hintg : ∀ C a b, IntervalIntegrable (fun t => h.m (C + F t)) volume a b :=
    fun C a b => (hmc.comp (continuous_const.add hFc)).intervalIntegrable _ _
  have hγp : yr - yl < ∫ t in ξl..ξr, h.m ((Cs + ε₁) + F t) := by
    rw [← hΨ]
    have hpos : ∀ t ∈ Ioo ξl ξr, 0 < h.m ((Cs + ε₁) + F t) - h.m (Cs + F t) := fun t ht => by
      obtain ⟨d, hd⟩ := hdiff _ (hR' t (Ioo_subset_Icc_self ht))
      have := h.m_lt (show Cs + F t < (Cs + ε₁) + F t by linarith) hd
      linarith
    have := intervalIntegral_pos_of_pos_on
      (f := fun t => h.m ((Cs + ε₁) + F t) - h.m (Cs + F t))
      ((hintg _ _ _).sub (hintg Cs _ _)) hpos hξ
    rw [intervalIntegral.integral_sub (hintg _ _ _) (hintg Cs _ _)] at this
    linarith
  have hγm : ∫ t in ξl..ξr, h.m ((Cs - ε₁) + F t) < yr - yl := by
    rw [← hΨ]
    have hpos : ∀ t ∈ Ioo ξl ξr, 0 < h.m (Cs + F t) - h.m ((Cs - ε₁) + F t) := fun t ht => by
      obtain ⟨d, hd⟩ := hdiff _ (hR' t (Ioo_subset_Icc_self ht))
      have := h.m_lt' (show (Cs - ε₁) + F t < Cs + F t by linarith) hd
      linarith
    have := intervalIntegral_pos_of_pos_on
      (f := fun t => h.m (Cs + F t) - h.m ((Cs - ε₁) + F t))
      ((hintg Cs _ _).sub (hintg _ _ _)) hpos hξ
    rw [intervalIntegral.integral_sub (hintg Cs _ _) (hintg _ _ _)] at this
    linarith
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = min ((∫ t in ξl..ξr, h.m ((Cs + ε₁) + F t)) - (yr - yl))
      ((yr - yl) - ∫ t in ξl..ξr, h.m ((Cs - ε₁) + F t)) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; exact lt_min (by linarith) (by linarith)
  have hγ1 : γ ≤ (∫ t in ξl..ξr, h.m ((Cs + ε₁) + F t)) - (yr - yl) := hγdef ▸ min_le_left _ _
  have hγ2 : γ ≤ (yr - yl) - ∫ t in ξl..ξr, h.m ((Cs - ε₁) + F t) := hγdef ▸ min_le_right _ _
  obtain ⟨δ₂, hδ₂, hδ₂γ⟩ := huc (γ / (2 * (ξr - ξl))) (by positivity)
  obtain ⟨η, hηdef⟩ : ∃ η, η = min δ₂ (min (δm / 2) 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hηδ₂ : η ≤ δ₂ := hηdef ▸ min_le_left _ _
  have hηδm : η ≤ δm / 2 := hηdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := hηdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- `f`: a bound and its uniform continuity
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc ξl ξr))
  have hucf := (isCompact_Icc (a := ξl) (b := ξr)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hucf
  obtain ⟨εf, hεfdef⟩ : ∃ εf, εf = η / (4 * (ξr - ξl)) := ⟨_, rfl⟩
  have hεf0 : 0 < εf := by rw [hεfdef]; positivity
  have hεfΩ : (ξr - ξl) * εf = η / 4 := by rw [hεfdef]; field_simp
  obtain ⟨δf, hδf, hδfε⟩ := hucf εf hεf0
  refine ⟨min (δf / 2) (η / (4 * (|Mf| + 1))), by positivity, ?_⟩
  intro T θe hl hr hlenh hP xs hxs k
  have hlen : ∀ e, T.len e < δf := fun e =>
    lt_of_le_of_lt ((hlenh e).trans (min_le_left _ _)) (by linarith)
  have hlenM : ∀ e, T.len e * (|Mf| + 1) ≤ η / 4 := fun e => by
    have h1 := (hlenh e).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨Ch, hCh⟩ := disc_flux h T f yl yr θe hP hxs
  -- the Riemann sums
  have hosc : ∀ s ∈ Icc (T.v 0) (T.v (Fin.last _)), ∀ t ∈ Icc (T.v 0) (T.v (Fin.last _)),
      |s - t| < δf → |f s - f t| ≤ εf := by
    rw [hl, hr]
    intro s hs t ht hst
    exact (hδfε s hs t ht (by rwa [Real.dist_eq])).le
  have hRie := T.riemann hf hεf0.le hosc hlen
  rw [hl, hr] at hRie
  obtain ⟨r, hrdef⟩ : ∃ r : Fin (T.K + 1) → ℝ, r = fun e => T.Pf f e - (F (T.mid e) - F (T.mid 0)) :=
    ⟨_, rfl⟩
  have hr_le : ∀ e, |r e| ≤ η / 4 := fun e => by
    rw [hrdef, ← hεfΩ]
    exact hRie e
  have hmidI : ∀ e, T.mid e ∈ Icc ξl ξr := fun e => by
    have := T.mid_mem e; rwa [hl, hr] at this
  have hζ : ∀ e, T.bslope yl yr e + T.slope e xs.1 =
      h.m ((Ch - F (T.mid 0)) + F (T.mid e) + r e) := fun e => by
    have hre : r e = T.Pf f e - (F (T.mid e) - F (T.mid 0)) := by rw [hrdef]
    rw [hCh e, hre]
    congr 1
    ring
  -- `Ξ_h` and its comparison with `Ψ`
  have hΞ : ∑ e, T.len e * h.m ((Ch - F (T.mid 0)) + F (T.mid e) + r e) = yr - yl := by
    simp only [← hζ, mul_add, Finset.sum_add_distrib, T.sum_len_bslope, T.sum_len_slope, add_zero]
  have hΞmono : ∀ C C', C ≤ C' → ∑ e, T.len e * h.m (C + F (T.mid e) + r e) ≤
      ∑ e, T.len e * h.m (C' + F (T.mid e) + r e) := fun C C' hCC' =>
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h.m_mono (by linarith))
      (T.len_pos e).le
  have hcmp : ∀ C, |C - Cs| ≤ ε₁ → |∑ e, T.len e * h.m (C + F (T.mid e) + r e) -
      ∫ t in ξl..ξr, h.m (C + F t)| ≤ γ / 2 := by
    intro C hC
    have hsplit := T.integral_split (fun t => h.m (C + F t)) (hmc.comp (continuous_const.add hFc))
    rw [hl, hr] at hsplit
    rw [hsplit, ← Finset.sum_sub_distrib]
    have hterm : ∀ e : Fin (T.K + 1), |T.len e * h.m (C + F (T.mid e) + r e) -
        ∫ t in T.v e.castSucc..T.v e.succ, h.m (C + F t)| ≤
        T.len e * (γ / (2 * (ξr - ξl))) := by
      intro e
      have hle : T.v e.castSucc ≤ T.v e.succ := (T.len_pos e).le.trans_eq' rfl |> fun _ =>
        (T.mono Fin.castSucc_lt_succ).le
      have hconst : T.len e * h.m (C + F (T.mid e) + r e) =
          ∫ _ in T.v e.castSucc..T.v e.succ, h.m (C + F (T.mid e) + r e) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        rfl
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hintg C _ _)]
      have hb : ∀ t ∈ Set.uIoc (T.v e.castSucc) (T.v e.succ),
          ‖h.m (C + F (T.mid e) + r e) - h.m (C + F t)‖ ≤ γ / (2 * (ξr - ξl)) := by
        intro t ht
        rw [uIoc_of_le hle] at ht
        have htI : t ∈ Icc ξl ξr := by
          have h1 : ξl ≤ T.v e.castSucc := by rw [← hl]; exact T.mono.monotone (Fin.zero_le _)
          have h2 : T.v e.succ ≤ ξr := by rw [← hr]; exact T.mono.monotone (Fin.le_last _)
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        -- `|𝓕(ξ̄_e) - 𝓕(t)| ≤ M_f |e|/2`
        have hFdiff : |F (T.mid e) - F t| ≤ (|Mf| + 1) * T.len e := by
          have hsub : F (T.mid e) - F t = ∫ s in t..T.mid e, f s :=
            integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
          rw [hsub, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |Mf| + 1)
            fun s hs => ?_).trans ?_
          · have hsI : s ∈ Icc ξl ξr := by
              have hm := hmidI e
              rcases le_total t (T.mid e) with h' | h'
              · rw [uIoc_of_le h'] at hs
                exact ⟨by linarith [hs.1, htI.1], by linarith [hs.2, hm.2]⟩
              · rw [uIoc_of_ge h'] at hs
                exact ⟨by linarith [hs.1, hm.1], by linarith [hs.2, htI.2]⟩
            exact (hMf s hsI).trans (by linarith [le_abs_self Mf])
          · have : |T.mid e - t| ≤ T.len e := by
              simp only [Mesh1.mid, Mesh1.len] at ht ⊢
              rw [abs_le]
              constructor <;> linarith [ht.1, ht.2]
            nlinarith [abs_nonneg Mf]
        have hFt := hBσ t htI
        rw [Real.norm_eq_abs] at hFt
        have hxy0 : |C + F (T.mid e) + r e - (C + F t)| ≤ η / 2 := by
          have : C + F (T.mid e) + r e - (C + F t) = (F (T.mid e) - F t) + r e := by ring
          rw [this]
          have h1 : |F (T.mid e) - F t| ≤ η / 4 := by
            have := hlenM e
            nlinarith [hFdiff]
          calc |(F (T.mid e) - F t) + r e| ≤ |F (T.mid e) - F t| + |r e| := abs_add_le _ _
            _ ≤ η / 4 + η / 4 := add_le_add h1 (hr_le e)
            _ = η / 2 := by ring
        have hxy : |C + F (T.mid e) + r e - (C + F t)| < δ₂ := by linarith
        have hCt : |C + F t| ≤ Bσ + 1 := by
          have := abs_le.1 hC
          rw [abs_le] at hFt ⊢
          constructor <;> linarith [hFt.1, hFt.2, this.1, this.2]
        have hI1 : C + F t ∈ Icc (-Bσ - 2) (Bσ + 2) := by
          rw [abs_le] at hCt; exact ⟨by linarith [hCt.1], by linarith [hCt.2]⟩
        have hI2 : C + F (T.mid e) + r e ∈ Icc (-Bσ - 2) (Bσ + 2) := by
          rw [abs_le] at hxy0 hCt
          exact ⟨by linarith [hxy0.1, hCt.1], by linarith [hxy0.2, hCt.2]⟩
        have := hδ₂γ _ hI2 _ hI1 (by rwa [Real.dist_eq])
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]
        exact this.le
      have := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [abs_of_nonneg (sub_nonneg.2 hle), Real.norm_eq_abs] at this
      calc _ ≤ γ / (2 * (ξr - ξl)) * (T.v e.succ - T.v e.castSucc) := this
        _ = T.len e * (γ / (2 * (ξr - ξl))) := by rw [Mesh1.len]; ring
    calc |∑ e, (T.len e * h.m (C + F (T.mid e) + r e) -
          ∫ t in T.v e.castSucc..T.v e.succ, h.m (C + F t))|
        ≤ ∑ e, |T.len e * h.m (C + F (T.mid e) + r e) -
          ∫ t in T.v e.castSucc..T.v e.succ, h.m (C + F t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, T.len e * (γ / (2 * (ξr - ξl))) := Finset.sum_le_sum fun e _ => hterm e
      _ = γ / 2 := by
          rw [← Finset.sum_mul, T.sum_len, hl, hr]
          field_simp
  -- `C'_h` is within `ε₁` of `C*`
  have hlt : Ch - F (T.mid 0) < Cs + ε₁ := by
    by_contra hge
    have h1 := hΞmono _ _ (not_lt.1 hge)
    have h2 := hcmp (Cs + ε₁) (by rw [add_sub_cancel_left, abs_of_pos hε₁0])
    rw [hΞ] at h1
    have := (abs_le.1 h2).1
    linarith
  have hgt : Cs - ε₁ < Ch - F (T.mid 0) := by
    by_contra hge
    have h1 := hΞmono _ _ (not_lt.1 hge)
    have h2 := hcmp (Cs - ε₁) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε₁0])
    rw [hΞ] at h1
    have := (abs_le.1 h2).2
    linarith
  -- conclusion at the node `k`
  have hk : (T.disc f yl yr θe).nodalGrad xs k 0 =
      T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) xs.1 := by
    rw [Mesh1.disc_nodalGrad]; simp
  rw [hk, hζ]
  set e := T.elemOf k
  apply interior_subset
  apply hρR
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨T.mid e, hmidI e, rfl⟩ ?_
  have hFm := hBσ _ (hmidI e)
  rw [Real.norm_eq_abs, abs_le] at hFm
  have hre := abs_le.1 (hr_le e)
  have hI1 : Cs + F (T.mid e) ∈ Icc (-Bσ - 2) (Bσ + 2) :=
    ⟨by linarith [hFm.1], by linarith [hFm.2]⟩
  have hI2 : (Ch - F (T.mid 0)) + F (T.mid e) + r e ∈ Icc (-Bσ - 2) (Bσ + 2) :=
    ⟨by linarith [hFm.1, hre.1], by linarith [hFm.2, hre.2]⟩
  have hd : dist ((Ch - F (T.mid 0)) + F (T.mid e) + r e) (Cs + F (T.mid e)) < δm := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hre.1, hre.2]
  exact (hδmρ _ hI2 _ hI1 hd).le

end IPM
