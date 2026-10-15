module

public import Mathlib

/-!
# The implicit function theorem for one scalar equation

If `G : E × ℝ → ℝ` is `Cⁿ` near `p₀ = (q₀, s₀)`, `n ≠ 0`, with `∂ₛG(p₀) ≠ 0`, the equation
`G(q, s) = G(p₀)` has, near `p₀`, exactly the solutions `s = σ(q)` with `σ` of class `Cⁿ` near `q₀`
and `σ(q₀) = s₀`.  This is the inverse function theorem for `(q, s) ↦ (q, G(q, s))`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The implicit function theorem for a scalar equation.** -/
theorem implicit_scalar {G : E × ℝ → ℝ} {p₀ : E × ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hG : ContDiffAt ℝ n G p₀) (hGs : fderiv ℝ G p₀ ((0 : E), (1 : ℝ)) ≠ 0) :
    ∃ σ : E → ℝ, ContDiffAt ℝ n σ p₀.1 ∧ σ p₀.1 = p₀.2 ∧
      (∀ᶠ q in 𝓝 p₀.1, G (q, σ q) = G p₀) ∧
      ∀ᶠ p in 𝓝 p₀, G p = G p₀ → σ p.1 = p.2 := by
  obtain ⟨q₀, s₀⟩ := p₀
  obtain ⟨c, hc⟩ : ∃ c, c = G (q₀, s₀) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E × ℝ → E × ℝ, Φ = fun p => (p.1, G p) := ⟨_, rfl⟩
  have hsmooth : ContDiffAt ℝ n Φ (q₀, s₀) := by
    rw [hΦ]; exact contDiffAt_fst.prodMk hG
  have hGd : HasFDerivAt G (fderiv ℝ G (q₀, s₀)) (q₀, s₀) :=
    (hG.differentiableAt hn).hasFDerivAt
  obtain ⟨Dm, hDm⟩ : ∃ Dm : (E × ℝ) →L[ℝ] (E × ℝ),
      Dm = (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ G (q₀, s₀)) := ⟨_, rfl⟩
  have hΦd : HasFDerivAt Φ Dm (q₀, s₀) := by
    rw [hΦ, hDm]; exact hasFDerivAt_fst.prodMk hGd
  have hinj : Function.Injective Dm := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : w.1 = 0 := by
      have := congrArg Prod.fst hw; rw [hDm] at this; simpa using this
    have h2 : fderiv ℝ G (q₀, s₀) w = 0 := by
      have := congrArg Prod.snd hw; rw [hDm] at this; simpa using this
    have hw' : w = w.2 • ((0 : E), (1 : ℝ)) := by
      ext
      · simp [h1]
      · simp
    rw [hw', map_smul, smul_eq_mul] at h2
    have h3 : w.2 = 0 := (mul_eq_zero.1 h2).resolve_right hGs
    exact Prod.ext h1 h3
  have hsurj : Function.Surjective Dm :=
    LinearMap.injective_iff_surjective (f := Dm.toLinearMap) |>.1 hinj
  obtain ⟨Eq, hEq⟩ : ∃ Eq : (E × ℝ) ≃L[ℝ] (E × ℝ), (Eq : (E × ℝ) →L[ℝ] (E × ℝ)) = Dm :=
    ⟨(LinearEquiv.ofBijective Dm.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by
      ext v <;> rfl⟩
  have hΦE : HasFDerivAt Φ (Eq : (E × ℝ) →L[ℝ] (E × ℝ)) (q₀, s₀) := by rw [hEq]; exact hΦd
  have hstrict := hsmooth.hasStrictFDerivAt' hΦE hn
  have hψ := hsmooth.to_localInverse hΦE hn
  have hψ₀ := hsmooth.localInverse_apply_image hΦE hn
  have hleft := hstrict.eventually_left_inverse
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = hsmooth.localInverse hΦE hn := ⟨_, rfl⟩
  rw [← hψdef] at hψ hψ₀
  have hΦp₀ : Φ (q₀, s₀) = (q₀, c) := by rw [hΦ, hc]
  rw [hΦp₀] at hψ hψ₀
  have hpath : Tendsto (fun q => (q, c)) (𝓝 q₀) (𝓝 (Φ (q₀, s₀))) := by
    rw [hΦp₀]; exact (continuous_id.prodMk continuous_const).tendsto q₀
  have ev1 : ∀ᶠ q in 𝓝 q₀, Φ (ψ (q, c)) = (q, c) := by
    rw [hψdef]; exact hpath.eventually hstrict.eventually_right_inverse
  refine ⟨fun q => (ψ (q, c)).2, ?_, ?_, ?_, ?_⟩
  · exact (hψ.comp q₀ (contDiffAt_id.prodMk contDiffAt_const)).snd
  · show (ψ (q₀, c)).2 = s₀
    rw [hψ₀]
  · filter_upwards [ev1] with q hq
    have e1 : (ψ (q, c)).1 = q := by
      have := congrArg Prod.fst hq; rw [hΦ] at this; exact this
    have e2 : G (ψ (q, c)) = c := by
      have := congrArg Prod.snd hq; rw [hΦ] at this; exact this
    have e3 : G ((ψ (q, c)).1, (ψ (q, c)).2) = c := e2
    rw [e1] at e3
    exact e3
  · filter_upwards [hleft] with p hp hGp
    have h1 : Φ p = (p.1, c) := by
      rw [hΦ]; show (p.1, G p) = (p.1, c); rw [hGp]
    have h2 : ψ (Φ p) = p := by rw [hψdef]; exact hp
    show (ψ (p.1, c)).2 = p.2
    rw [← h1, h2]

end IPM
