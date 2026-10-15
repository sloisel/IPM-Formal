module

public import Mathlib

/-!
# The argmin map of a strictly convex superlinear function on `ℝ`

For a strictly convex `E : ℝ → ℝ` with `E(r)/|r| → ∞`, the function `ζ ↦ E(ζ) - σζ` has a unique
minimizer `m(σ)` for every `σ`; `m` is nondecreasing, continuous and unbounded in both
directions, and strictly larger at `σ₂ > σ₁` when `E` is differentiable at `m(σ₁)`.  (`m` is the
derivative of the convex conjugate; no subdifferentials are used.)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set

namespace IPM

namespace Argmin

/-- The hypotheses on `E`: strictly convex and superlinear. -/
structure Hyp (E : ℝ → ℝ) : Prop where
  conv : StrictConvexOn ℝ univ E
  super : Tendsto (fun r => E r / |r|) (cocompact ℝ) atTop

variable {E : ℝ → ℝ} (h : Hyp E)

include h

lemma Hyp.continuous : Continuous E := by
  have := h.conv.convexOn.continuousOn_interior
  rw [interior_univ] at this
  exact continuousOn_univ.1 this

/-- `E(ζ) - σζ → ∞` as `|ζ| → ∞`. -/
lemma Hyp.coercive (σ B : ℝ) : ∃ R₀, ∀ ζ, R₀ ≤ |ζ| → B ≤ E ζ - σ * ζ := by
  have h1 := h.super.eventually (eventually_ge_atTop (|σ| + 1))
  rw [Filter.Eventually, Filter.mem_cocompact] at h1
  obtain ⟨t, ht, hts⟩ := h1
  obtain ⟨R₁, hR₁⟩ := ht.isBounded.subset_closedBall 0
  refine ⟨max (R₁ + 1) (|B| + 1), fun ζ hζ => ?_⟩
  have hζt : ζ ∈ tᶜ := fun hmem => by
    have := hR₁ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_max_left (R₁ + 1) (|B| + 1)]
  have h2 : |σ| + 1 ≤ E ζ / |ζ| := hts hζt
  have hζ0 : 0 < |ζ| := by linarith [le_max_right (R₁ + 1) (|B| + 1), abs_nonneg B]
  rw [le_div_iff₀ hζ0] at h2
  have h3 : σ * ζ ≤ |σ| * |ζ| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith [le_abs_self B, le_max_right (R₁ + 1) (|B| + 1)]

/-- `E(ζ) - σζ` has a minimizer. -/
lemma Hyp.exists_min (σ : ℝ) : ∃ ζ, ∀ ζ', E ζ - σ * ζ ≤ E ζ' - σ * ζ' := by
  obtain ⟨R₀, hR₀⟩ := h.coercive σ (E 0 - σ * 0 + 1)
  have hcont : Continuous fun ζ => E ζ - σ * ζ :=
    h.continuous.sub (continuous_const.mul continuous_id)
  have h0 : (0 : ℝ) ∈ Icc (-|R₀|) |R₀| := ⟨by linarith [abs_nonneg R₀], abs_nonneg R₀⟩
  obtain ⟨ζ, -, hmin⟩ := (isCompact_Icc (a := -|R₀|) (b := |R₀|)).exists_isMinOn ⟨0, h0⟩
    hcont.continuousOn
  refine ⟨ζ, fun ζ' => ?_⟩
  by_cases h' : ζ' ∈ Icc (-|R₀|) |R₀|
  · exact isMinOn_iff.1 hmin _ h'
  · have hR : R₀ ≤ |ζ'| := by
      simp only [mem_Icc, not_and_or, not_le] at h'
      rcases h' with h' | h'
      · rw [abs_of_neg (by linarith [abs_nonneg R₀])]
        linarith [le_abs_self R₀]
      · rw [abs_of_pos (by linarith [abs_nonneg R₀])]
        linarith [le_abs_self R₀]
    have := hR₀ ζ' hR
    have h0' := isMinOn_iff.1 hmin _ h0
    linarith

/-- The minimizer is unique. -/
lemma Hyp.min_unique {σ ζ₁ ζ₂ : ℝ} (h₁ : ∀ ζ', E ζ₁ - σ * ζ₁ ≤ E ζ' - σ * ζ')
    (h₂ : ∀ ζ', E ζ₂ - σ * ζ₂ ≤ E ζ' - σ * ζ') : ζ₁ = ζ₂ := by
  by_contra hne
  have := h.conv.2 (mem_univ ζ₁) (mem_univ ζ₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have a := h₁ (1 / 2 * ζ₁ + 1 / 2 * ζ₂)
  have b := h₁ ζ₂
  have c := h₂ ζ₁
  nlinarith

omit h in
/-- The minimizer `m(σ)` of `E(ζ) - σζ`. -/
def Hyp.m (h : Hyp E) (σ : ℝ) : ℝ := Classical.choose (h.exists_min σ)

lemma Hyp.m_spec (σ : ℝ) : ∀ ζ', E (h.m σ) - σ * h.m σ ≤ E ζ' - σ * ζ' :=
  Classical.choose_spec (h.exists_min σ)

lemma Hyp.m_eq {σ ζ : ℝ} (hζ : ∀ ζ', E ζ - σ * ζ ≤ E ζ' - σ * ζ') : h.m σ = ζ :=
  h.min_unique (h.m_spec σ) hζ

/-- `m` is nondecreasing. -/
lemma Hyp.m_mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) : h.m σ₁ ≤ h.m σ₂ := by
  have a := h.m_spec σ₁ (h.m σ₂)
  have b := h.m_spec σ₂ (h.m σ₁)
  by_contra hcon
  have hcon' : h.m σ₂ < h.m σ₁ := lt_of_not_ge hcon
  rcases eq_or_lt_of_le hσ with heq | hlt
  · subst heq
    exact hcon (le_of_eq (h.min_unique (h.m_spec σ₁) (h.m_spec σ₁)))
  · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hcon')]

lemma Hyp.monotone_m : Monotone h.m := fun _ _ hσ => h.m_mono hσ

/-- `E` is bounded below. -/
lemma Hyp.le_E (ζ : ℝ) : E (h.m 0) ≤ E ζ := by
  have := h.m_spec 0 ζ
  simpa using this

/-- `m` is continuous: every limit of a subsequence of `m(σₙ)` minimizes `E - σ ·`. -/
lemma Hyp.continuous_m : Continuous h.m := by
  rw [continuous_iff_seqContinuous]
  intro σs σ hσs
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hev : ∀ᶠ k in atTop, h.m (σs (ns k)) ∈ Icc (h.m (σ - 1)) (h.m (σ + 1)) := by
    have := (hσs.comp hns).eventually (Icc_mem_nhds (show σ - 1 < σ by linarith)
      (show σ < σ + 1 by linarith))
    filter_upwards [this] with k hk
    exact ⟨h.m_mono hk.1, h.m_mono hk.2⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
    (isCompact_Icc.isBounded) hev.frequently
  refine ⟨φ, ?_⟩
  have ha : ∀ ζ', E a - σ * a ≤ E ζ' - σ * ζ' := by
    intro ζ'
    have hσφ : Tendsto (fun k => σs (ns (φ k))) atTop (𝓝 σ) :=
      (hσs.comp hns).comp hφ.tendsto_atTop
    have h1 : Tendsto (fun k => E (h.m (σs (ns (φ k)))) - σs (ns (φ k)) * h.m (σs (ns (φ k))))
        atTop (𝓝 (E a - σ * a)) :=
      ((h.continuous.tendsto a).comp hlim).sub (hσφ.mul hlim)
    have h2 : Tendsto (fun k => E ζ' - σs (ns (φ k)) * ζ') atTop (𝓝 (E ζ' - σ * ζ')) :=
      tendsto_const_nhds.sub (hσφ.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => h.m_spec _ ζ'
  rw [h.m_eq ha]
  exact hlim

/-- `m(σ) → ∞` as `σ → ∞`. -/
lemma Hyp.m_ge (M : ℝ) : ∃ σ₀, ∀ σ, σ₀ ≤ σ → M ≤ h.m σ := by
  refine ⟨max 1 (E (M + 1) - E (h.m 0) + 1), fun σ hσ => ?_⟩
  by_contra hlt
  have h1 := h.m_spec σ (M + 1)
  have h2 := h.le_E (h.m σ)
  have hσ1 : 1 ≤ σ := (le_max_left _ _).trans hσ
  have hσ2 : E (M + 1) - E (h.m 0) + 1 ≤ σ := (le_max_right _ _).trans hσ
  have h3 : 1 ≤ M + 1 - h.m σ := by linarith [lt_of_not_ge hlt]
  nlinarith

/-- `m(σ) → -∞` as `σ → -∞`. -/
lemma Hyp.m_le (M : ℝ) : ∃ σ₀, ∀ σ, σ ≤ σ₀ → h.m σ ≤ M := by
  refine ⟨min (-1) (-(E (M - 1) - E (h.m 0) + 1)), fun σ hσ => ?_⟩
  by_contra hlt
  have h1 := h.m_spec σ (M - 1)
  have h2 := h.le_E (h.m σ)
  have hσ1 : σ ≤ -1 := hσ.trans (min_le_left _ _)
  have hσ2 : σ ≤ -(E (M - 1) - E (h.m 0) + 1) := hσ.trans (min_le_right _ _)
  have h3 : 1 ≤ h.m σ - (M - 1) := by linarith [lt_of_not_ge hlt]
  nlinarith

/-- At a point of differentiability, the derivative of `E` at `m(σ)` is `σ`. -/
lemma Hyp.deriv_eq {σ d : ℝ} (hd : HasDerivAt E d (h.m σ)) : d = σ := by
  have hmin : IsLocalMin (fun ζ => E ζ - σ * ζ) (h.m σ) :=
    Filter.Eventually.of_forall (h.m_spec σ)
  have hder : HasDerivAt (fun ζ => E ζ - σ * ζ) (d - σ * 1) (h.m σ) :=
    hd.fun_sub ((hasDerivAt_id' (h.m σ)).const_mul σ)
  have := hmin.hasDerivAt_eq_zero hder
  linarith

/-- `m` increases strictly at `σ₁` if `E` is differentiable at `m(σ₁)`. -/
lemma Hyp.m_lt {σ₁ σ₂ d : ℝ} (hσ : σ₁ < σ₂) (hd : HasDerivAt E d (h.m σ₁)) :
    h.m σ₁ < h.m σ₂ := by
  rcases eq_or_lt_of_le (h.m_mono hσ.le) with heq | hlt
  · exfalso
    have h1 := h.deriv_eq hd
    rw [heq] at hd
    have h2 := h.deriv_eq hd
    linarith
  · exact hlt

/-- `m` increases strictly at `σ₂` if `E` is differentiable at `m(σ₂)`. -/
lemma Hyp.m_lt' {σ₁ σ₂ d : ℝ} (hσ : σ₁ < σ₂) (hd : HasDerivAt E d (h.m σ₂)) :
    h.m σ₁ < h.m σ₂ := by
  rcases eq_or_lt_of_le (h.m_mono hσ.le) with heq | hlt
  · exfalso
    have h2 := h.deriv_eq hd
    rw [← heq] at hd
    have h1 := h.deriv_eq hd
    linarith
  · exact hlt

end Argmin

end IPM
