module

public import Formal.RegGrad
public import Formal.Defs.Mesh
public import Formal.Lib.BarrierCalculus

/-!
# The cone `K₂` and its barrier (Section `s:problem` at `p = 2`)

The cone `K₂ = {(s, t, q) ∈ ℝ³ : s, t ≥ 0, st ≥ q²}` with the barrier `F₀(s, t, q) = -log(st - q²) -
½ log s - ½ log t` of Section `s:problem` at `p = 2`, used in Section `s:sharp` and defined in
`Formal.Defs.Mesh`. We prove that `F₀` is a `3`-logarithmically homogeneous self-concordant barrier
for `K₂`.

Along a line `u + τv`, with `P(τ) = (u₀ + τv₀)(u₁ + τv₁) - (u₂ + τv₂)²`, the second and third
derivatives of `F₀` are `x² - 2c + (α² + β²)/2` and `6cx - 2x³ - α³ - β³` at `τ = 0`, where
`x = P'/P`, `c = C/P` with `P'' = 2C`, `α = v₀/u₀` and `β = v₁/u₁`.  Three sums of squares give
`4c ≤ x²`, `α² ≤ x² - 2c` and `β² ≤ x² - 2c`, from which the self-concordance inequality follows.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set

namespace IPM

namespace Sharp

/-- The node space `ℝ × ℝ × ℝ¹` of Section `s:varprob` in one dimension. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin (1 + 2))

/-- The interior of `K₂`. -/
def U2 : Set E3 := {v | 0 < v 0 ∧ 0 < v 1 ∧ v 2 ^ 2 < v 0 * v 1}

/-! ### Coordinates -/

lemma line_apply (u v : E3) (τ : ℝ) (i : Fin (1 + 2)) : (u + τ • v) i = u i + τ * v i := by
  simp

lemma smul_apply3 (τ : ℝ) (u : E3) (i : Fin (1 + 2)) : (τ • u) i = τ * u i := by
  simp

lemma continuous_coord (i : Fin (1 + 2)) : Continuous fun v : E3 => v i :=
  (EuclideanSpace.proj i).continuous

lemma contDiff_coord (i : Fin (1 + 2)) : ContDiff ℝ 3 fun v : E3 => v i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

/-- The point `(1, 1, 0)`. -/
def e11 : E3 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

lemma e11_apply_zero : e11 0 = 1 := by simp [e11]
lemma e11_apply_one : e11 1 = 1 := by simp [e11]
lemma e11_apply_two : e11 2 = 0 := by simp [e11]

lemma stq_apply_two (s t : ℝ) (q : EuclideanSpace ℝ (Fin 1)) : stq s t q 2 = q 0 := by
  have h := shiftQ_apply_addNat q 0
  have e : ((0 : Fin 1).addNat 2 : Fin (1 + 2)) = 2 := rfl
  rw [e] at h
  simp [stq, h]

/-! ### The interior and the cone -/

lemma isOpen_U2 : IsOpen U2 :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter
    ((isOpen_lt continuous_const (continuous_coord 1)).inter
      (isOpen_lt ((continuous_coord 2).pow 2) ((continuous_coord 0).mul (continuous_coord 1))))

lemma U2_subset_K2 : U2 ⊆ K2 := fun _ hv => ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩

lemma interior_K2 : interior K2 = U2 := by
  apply Subset.antisymm
  · intro v hv
    have hc : Tendsto (fun δ : ℝ => v - δ • e11) (𝓝 0) (𝓝 v) := by
      have := (tendsto_const_nhds (x := v)).sub ((tendsto_id (x := (𝓝 (0 : ℝ)))).smul_const e11)
      simpa using this
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), v - δ • e11 ∈ K2 :=
      hc.eventually (mem_interior_iff_mem_nhds.1 hv)
    obtain ⟨δ, hδK, hδ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have h0 : (v - δ • e11) 0 = v 0 - δ := by simp [e11]
    have h1 : (v - δ • e11) 1 = v 1 - δ := by simp [e11]
    have h2 : (v - δ • e11) 2 = v 2 := by simp [e11]
    obtain ⟨a, b, c⟩ := hδK
    rw [h0] at a
    rw [h1] at b
    rw [h0, h1, h2] at c
    have hδ0 : 0 < δ := hδ
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith
  · exact interior_maximal U2_subset_K2 isOpen_U2

lemma isClosed_K2 : IsClosed K2 :=
  (isClosed_le continuous_const (continuous_coord 0)).inter
    ((isClosed_le continuous_const (continuous_coord 1)).inter
      (isClosed_le ((continuous_coord 2).pow 2) ((continuous_coord 0).mul (continuous_coord 1))))

lemma convex_K2 : Convex ℝ K2 := by
  intro v hv w hw a b ha hb hab
  obtain ⟨hv0, hv1, hv2⟩ := hv
  obtain ⟨hw0, hw1, hw2⟩ := hw
  have e0 : (a • v + b • w) 0 = a * v 0 + b * w 0 := by simp
  have e1 : (a • v + b • w) 1 = a * v 1 + b * w 1 := by simp
  have e2 : (a • v + b • w) 2 = a * v 2 + b * w 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; positivity
  · rw [e1]; positivity
  · rw [e0, e1, e2]
    -- `2 |v₂ w₂| ≤ v₀ w₁ + w₀ v₁`
    have hx : 0 ≤ v 0 * w 1 + w 0 * v 1 := by positivity
    have hsq : (2 * (v 2 * w 2)) ^ 2 ≤ (v 0 * w 1 + w 0 * v 1) ^ 2 := by
      nlinarith [sq_nonneg (v 0 * w 1 - w 0 * v 1), mul_le_mul hv2 hw2 (sq_nonneg _)
        (mul_nonneg hv0 hv1)]
    have hcross : 2 * (v 2 * w 2) ≤ v 0 * w 1 + w 0 * v 1 := abs_le_of_sq_le_sq' hsq hx |>.2
    nlinarith [mul_nonneg ha hb, mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left hv2 (mul_nonneg ha ha), mul_le_mul_of_nonneg_left hw2 (mul_nonneg hb hb)]

lemma isRegularCone_K2 : IsRegularCone K2 := by
  refine ⟨isClosed_K2, convex_K2, fun u hu τ hτ => ?_, ⟨e11, ?_⟩, fun v hv hnv => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hu
    show 0 ≤ (τ • u) 0 ∧ 0 ≤ (τ • u) 1 ∧ (τ • u) 2 ^ 2 ≤ (τ • u) 0 * (τ • u) 1
    simp only [smul_apply3]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)]
  · rw [interior_K2]
    refine ⟨?_, ?_, ?_⟩ <;> simp [e11_apply_zero, e11_apply_one, e11_apply_two]
  · obtain ⟨h0, h1, h2⟩ := hv
    obtain ⟨h0', h1', h2'⟩ := hnv
    have n0 : (-v) 0 = -v 0 := by simp
    have n1 : (-v) 1 = -v 1 := by simp
    rw [n0] at h0'
    rw [n1] at h1'
    have z0 : v 0 = 0 := by linarith
    have z1 : v 1 = 0 := by linarith
    have z2 : v 2 = 0 := by
      rw [z0, zero_mul] at h2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h2 (sq_nonneg _))
    ext i
    fin_cases i
    · simpa using z0
    · simpa using z1
    · simpa using z2

/-- The boundary points of `K₂` are the points of `K₂` with `st - q² = 0`. -/
lemma frontier_K2 {u : E3} (hu : u ∈ frontier K2) : u ∈ K2 ∧ u 0 * u 1 - u 2 ^ 2 = 0 := by
  rw [isClosed_K2.frontier_eq, interior_K2] at hu
  obtain ⟨⟨h0, h1, h2⟩, hn⟩ := hu
  refine ⟨⟨h0, h1, h2⟩, ?_⟩
  by_contra hne
  have hpos : 0 < u 0 * u 1 - u 2 ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hne)
  have hprod : 0 < u 0 * u 1 := by nlinarith [sq_nonneg (u 2)]
  have hu0 : 0 < u 0 := lt_of_le_of_ne h0 (by rintro h; rw [← h, zero_mul] at hprod; exact lt_irrefl _ hprod)
  have hu1 : 0 < u 1 := lt_of_le_of_ne h1 (by rintro h; rw [← h, mul_zero] at hprod; exact lt_irrefl _ hprod)
  exact hn ⟨hu0, hu1, by linarith⟩

/-! ### Homogeneity -/

lemma F2_homogeneous {u : E3} (hu : u ∈ U2) {τ : ℝ} (hτ : 0 < τ) :
    F2 (τ • u) = F2 u - 3 * Real.log τ := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hA : 0 < u 0 * u 1 - u 2 ^ 2 := by linarith
  unfold F2
  simp only [smul_apply3]
  have e : τ * u 0 * (τ * u 1) - (τ * u 2) ^ 2 = τ ^ 2 * (u 0 * u 1 - u 2 ^ 2) := by ring
  rw [e, Real.log_mul (by positivity) hA.ne', Real.log_pow, Real.log_mul hτ.ne' h0.ne',
    Real.log_mul hτ.ne' h1.ne']
  push_cast
  ring

/-! ### Smoothness -/

lemma contDiffOn_F2 : ContDiffOn ℝ 3 F2 U2 := by
  have hP : ContDiff ℝ 3 fun v : E3 => v 0 * v 1 - v 2 ^ 2 :=
    ((contDiff_coord 0).mul (contDiff_coord 1)).sub ((contDiff_coord 2).pow 2)
  have h1 : ContDiffOn ℝ 3 (fun v : E3 => Real.log (v 0 * v 1 - v 2 ^ 2)) U2 :=
    hP.contDiffOn.log fun v hv => by have := hv.2.2; linarith
  have h2 : ContDiffOn ℝ 3 (fun v : E3 => Real.log (v 0)) U2 :=
    (contDiff_coord 0).contDiffOn.log fun v hv => hv.1.ne'
  have h3 : ContDiffOn ℝ 3 (fun v : E3 => Real.log (v 1)) U2 :=
    (contDiff_coord 1).contDiffOn.log fun v hv => hv.2.1.ne'
  exact ((h1.neg.sub (h2.div_const 2)).sub (h3.div_const 2))

/-! ### Derivatives along lines -/

section Line

variable (u v : E3)

/-- `s`, `t`, `q` along the line. -/
def lS (τ : ℝ) : ℝ := u 0 + τ * v 0
def lT (τ : ℝ) : ℝ := u 1 + τ * v 1
def lQ (τ : ℝ) : ℝ := u 2 + τ * v 2
/-- `P(τ) = st - q²` along the line, and its derivative. -/
def lP (τ : ℝ) : ℝ := lS u v τ * lT u v τ - lQ u v τ ^ 2
def lP' (τ : ℝ) : ℝ := v 0 * lT u v τ + lS u v τ * v 1 - 2 * lQ u v τ * v 2
/-- `P'' = 2C`. -/
def lC : ℝ := v 0 * v 1 - v 2 ^ 2

/-- The first three derivatives of `τ ↦ F₂(u + τv)`. -/
def D1 (τ : ℝ) : ℝ := -(lP' u v τ / lP u v τ) - v 0 / (2 * lS u v τ) - v 1 / (2 * lT u v τ)
def D2 (τ : ℝ) : ℝ :=
  (lP' u v τ ^ 2 - 2 * lC v * lP u v τ) / lP u v τ ^ 2 + v 0 ^ 2 / (2 * lS u v τ ^ 2) +
    v 1 ^ 2 / (2 * lT u v τ ^ 2)
def D3 (τ : ℝ) : ℝ :=
  6 * lC v * lP' u v τ / lP u v τ ^ 2 - 2 * lP' u v τ ^ 3 / lP u v τ ^ 3 -
    v 0 ^ 3 / lS u v τ ^ 3 - v 1 ^ 3 / lT u v τ ^ 3

variable {u v}

lemma line_mem {τ : ℝ} (h : u + τ • v ∈ U2) : 0 < lS u v τ ∧ 0 < lT u v τ ∧ 0 < lP u v τ := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [line_apply] at h0 h1 h2
  refine ⟨h0, h1, ?_⟩
  unfold lP lS lT lQ
  linarith

lemma F2_line (τ : ℝ) :
    F2 (u + τ • v) = -Real.log (lP u v τ) - Real.log (lS u v τ) / 2 - Real.log (lT u v τ) / 2 := by
  simp only [F2, line_apply, lP, lS, lT, lQ]

lemma hasDerivAt_lS (τ : ℝ) : HasDerivAt (lS u v) (v 0) τ := by
  have h := ((hasDerivAt_id τ).mul_const (v 0)).const_add (u 0)
  rw [one_mul] at h
  exact h

lemma hasDerivAt_lT (τ : ℝ) : HasDerivAt (lT u v) (v 1) τ := by
  have h := ((hasDerivAt_id τ).mul_const (v 1)).const_add (u 1)
  rw [one_mul] at h
  exact h

lemma hasDerivAt_lQ (τ : ℝ) : HasDerivAt (lQ u v) (v 2) τ := by
  have h := ((hasDerivAt_id τ).mul_const (v 2)).const_add (u 2)
  rw [one_mul] at h
  exact h

lemma hasDerivAt_lP (τ : ℝ) : HasDerivAt (lP u v) (lP' u v τ) τ := by
  have h := ((hasDerivAt_lS (u := u) (v := v) τ).fun_mul (hasDerivAt_lT (u := u) (v := v) τ)).fun_sub
    ((hasDerivAt_lQ (u := u) (v := v) τ).fun_pow 2)
  show HasDerivAt (fun s => lS u v s * lT u v s - lQ u v s ^ 2) _ τ
  convert h using 1
  simp only [lP', Nat.cast_ofNat]
  ring

lemma hasDerivAt_lP' (τ : ℝ) : HasDerivAt (lP' u v) (2 * lC v) τ := by
  have h := (((hasDerivAt_lT (u := u) (v := v) τ).const_mul (v 0)).fun_add
    ((hasDerivAt_lS (u := u) (v := v) τ).mul_const (v 1))).fun_sub
    (((hasDerivAt_lQ (u := u) (v := v) τ).const_mul 2).mul_const (v 2))
  show HasDerivAt (fun s => v 0 * lT u v s + lS u v s * v 1 - 2 * lQ u v s * v 2) _ τ
  convert h using 1
  simp only [lC]
  ring

lemma hasDerivAt_F2_line {τ : ℝ} (h : u + τ • v ∈ U2) :
    HasDerivAt (fun s => F2 (u + s • v)) (D1 u v τ) τ := by
  obtain ⟨hS, hT, hP⟩ := line_mem h
  have e : (fun s => F2 (u + s • v)) =
      fun s => -Real.log (lP u v s) - Real.log (lS u v s) / 2 - Real.log (lT u v s) / 2 :=
    funext F2_line
  rw [e]
  have h1 := ((hasDerivAt_lP (u := u) (v := v) τ).log hP.ne').fun_neg
  have h2 := ((hasDerivAt_lS (u := u) (v := v) τ).log hS.ne').div_const 2
  have h3 := ((hasDerivAt_lT (u := u) (v := v) τ).log hT.ne').div_const 2
  convert (h1.fun_sub h2).fun_sub h3 using 1
  simp only [D1]
  field_simp

lemma hasDerivAt_D1 {τ : ℝ} (h : u + τ • v ∈ U2) : HasDerivAt (D1 u v) (D2 u v τ) τ := by
  obtain ⟨hS, hT, hP⟩ := line_mem h
  have h1 := ((hasDerivAt_lP' (u := u) (v := v) τ).fun_div (hasDerivAt_lP (u := u) (v := v) τ)
    hP.ne').fun_neg
  have h2 := (hasDerivAt_const τ (v 0)).fun_div
    ((hasDerivAt_lS (u := u) (v := v) τ).const_mul 2) (by positivity)
  have h3 := (hasDerivAt_const τ (v 1)).fun_div
    ((hasDerivAt_lT (u := u) (v := v) τ).const_mul 2) (by positivity)
  show HasDerivAt (fun s => -(lP' u v s / lP u v s) - v 0 / (2 * lS u v s) -
      v 1 / (2 * lT u v s)) _ τ
  convert (h1.fun_sub h2).fun_sub h3 using 1
  simp only [D2]
  field_simp
  ring

lemma hasDerivAt_D2 {τ : ℝ} (h : u + τ • v ∈ U2) : HasDerivAt (D2 u v) (D3 u v τ) τ := by
  obtain ⟨hS, hT, hP⟩ := line_mem h
  have hN := ((hasDerivAt_lP' (u := u) (v := v) τ).fun_pow 2).fun_sub
      ((hasDerivAt_lP (u := u) (v := v) τ).const_mul (2 * lC v))
  have h1 := hN.fun_div ((hasDerivAt_lP (u := u) (v := v) τ).fun_pow 2) (by positivity)
  have h2 := (hasDerivAt_const τ (v 0 ^ 2)).fun_div
    (((hasDerivAt_lS (u := u) (v := v) τ).fun_pow 2).const_mul 2) (by positivity)
  have h3 := (hasDerivAt_const τ (v 1 ^ 2)).fun_div
    (((hasDerivAt_lT (u := u) (v := v) τ).fun_pow 2).const_mul 2) (by positivity)
  show HasDerivAt (fun s => (lP' u v s ^ 2 - 2 * lC v * lP u v s) / lP u v s ^ 2 +
      v 0 ^ 2 / (2 * lS u v s ^ 2) + v 1 ^ 2 / (2 * lT u v s ^ 2)) _ τ
  convert (h1.fun_add h2).fun_add h3 using 1
  simp only [D3, Nat.cast_ofNat]
  field_simp
  ring

end Line

/-! ### The gradient, the Hessian and the third derivative -/

section Ident

variable {u v : E3}

lemma line_eventually {τ : ℝ} (h : u + τ • v ∈ U2) : ∀ᶠ s in 𝓝 τ, u + s • v ∈ U2 := by
  have hc : Continuous fun s : ℝ => u + s • v := continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt.preimage_mem_nhds (isOpen_U2.mem_nhds h)

lemma inner_gradient_F2_line {τ : ℝ} (h : u + τ • v ∈ U2) :
    inner ℝ (gradient F2 (u + τ • v)) v = D1 u v τ :=
  (hasDerivAt_line_F isOpen_U2 contDiffOn_F2 h).unique (hasDerivAt_F2_line h)

lemma inner_hessOp_F2_line {τ : ℝ} (h : u + τ • v ∈ U2) :
    inner ℝ (hessOp F2 (u + τ • v) v) v = D2 u v τ := by
  have h1 := hasDerivAt_line_grad isOpen_U2 contDiffOn_F2 v h
  have heq : (fun s => inner ℝ (gradient F2 (u + s • v)) v) =ᶠ[𝓝 τ] D1 u v :=
    (line_eventually h).mono fun s hs => inner_gradient_F2_line hs
  exact (h1.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_D1 h)

lemma inner_third_F2_line {τ : ℝ} (h : u + τ • v ∈ U2) :
    inner ℝ (third F2 (u + τ • v) v v) v = D3 u v τ := by
  have h1 := hasDerivAt_line_hess isOpen_U2 contDiffOn_F2 v v h
  have heq : (fun s => inner ℝ (hessOp F2 (u + s • v) v) v) =ᶠ[𝓝 τ] D2 u v :=
    (line_eventually h).mono fun s hs => inner_hessOp_F2_line hs
  exact (h1.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_D2 h)

lemma add_zero_smul (u v : E3) : u + (0 : ℝ) • v = u := by simp

lemma inner_gradient_F2 (hu : u ∈ U2) (v : E3) : inner ℝ (gradient F2 u) v = D1 u v 0 := by
  have h := inner_gradient_F2_line (u := u) (v := v) (τ := 0) (by rwa [add_zero_smul])
  rwa [add_zero_smul] at h

lemma hess_F2 (hu : u ∈ U2) (v : E3) : hess F2 u v = D2 u v 0 := by
  have h := inner_hessOp_F2_line (u := u) (v := v) (τ := 0) (by rwa [add_zero_smul])
  rwa [add_zero_smul] at h

lemma third_F2 (hu : u ∈ U2) (v : E3) : inner ℝ (third F2 u v v) v = D3 u v 0 := by
  have h := inner_third_F2_line (u := u) (v := v) (τ := 0) (by rwa [add_zero_smul])
  rwa [add_zero_smul] at h

end Ident

/-! ### Self-concordance -/

/-- `z^{3/2} = z √z`. -/
lemma rpow_three_halves {z : ℝ} (hz : 0 ≤ z) : z ^ (3 / 2 : ℝ) = z * Real.sqrt z := by
  rcases hz.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- The scalar inequality behind the self-concordance of `F₂`. -/
lemma sc_ineq {x c α β : ℝ} (h1 : 4 * c ≤ x ^ 2) (hα : α ^ 2 ≤ x ^ 2 - 2 * c)
    (hβ : β ^ 2 ≤ x ^ 2 - 2 * c) :
    |6 * c * x - 2 * x ^ 3 - α ^ 3 - β ^ 3| ≤
      2 * (x ^ 2 - 2 * c + α ^ 2 / 2 + β ^ 2 / 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨X, hX⟩ : ∃ X, X = x ^ 2 - 2 * c := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = α ^ 2 / 2 + β ^ 2 / 2 := ⟨_, rfl⟩
  rw [← hX] at hα hβ
  have hX0 : 0 ≤ X := le_trans (sq_nonneg α) hα
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have e : x ^ 2 - 2 * c + α ^ 2 / 2 + β ^ 2 / 2 = X + Y := by rw [hX, hY]; ring
  rw [e, rpow_three_halves (by linarith)]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt X := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : r ^ 2 = X := by rw [hr, Real.sq_sqrt hX0]
  -- `|x³ - 3cx| ≤ X r`
  have hcub : (x ^ 3 - 3 * c * x) ^ 2 ≤ (X * r) ^ 2 := by
    have e1 : (X * r) ^ 2 - (x ^ 3 - 3 * c * x) ^ 2 = c ^ 2 * (3 * x ^ 2 - 8 * c) := by
      rw [mul_pow, hr2, hX]; ring
    have : 0 ≤ c ^ 2 * (3 * x ^ 2 - 8 * c) :=
      mul_nonneg (sq_nonneg c) (by nlinarith [sq_nonneg x])
    linarith
  have hcub' : |x ^ 3 - 3 * c * x| ≤ X * r :=
    abs_le.2 (abs_le_of_sq_le_sq' hcub (mul_nonneg hX0 hr0))
  have hαr : |α| ≤ r := hr ▸ Real.abs_le_sqrt hα
  have hβr : |β| ≤ r := hr ▸ Real.abs_le_sqrt hβ
  have hα3 : |α ^ 3| ≤ α ^ 2 * r := by
    rw [abs_pow, show |α| ^ 3 = |α| ^ 2 * |α| by ring, sq_abs]
    exact mul_le_mul_of_nonneg_left hαr (sq_nonneg α)
  have hβ3 : |β ^ 3| ≤ β ^ 2 * r := by
    rw [abs_pow, show |β| ^ 3 = |β| ^ 2 * |β| by ring, sq_abs]
    exact mul_le_mul_of_nonneg_left hβr (sq_nonneg β)
  have hsum : |6 * c * x - 2 * x ^ 3 - α ^ 3 - β ^ 3| ≤ 2 * (X + Y) * r := by
    have e2 : 6 * c * x - 2 * x ^ 3 - α ^ 3 - β ^ 3 = -(2 * (x ^ 3 - 3 * c * x)) - α ^ 3 - β ^ 3 := by
      ring
    rw [e2]
    calc |-(2 * (x ^ 3 - 3 * c * x)) - α ^ 3 - β ^ 3|
        ≤ |-(2 * (x ^ 3 - 3 * c * x))| + |α ^ 3| + |β ^ 3| := by
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = 2 * |x ^ 3 - 3 * c * x| + |α ^ 3| + |β ^ 3| := by
          rw [abs_neg, abs_mul, abs_two]
      _ ≤ 2 * (X * r) + α ^ 2 * r + β ^ 2 * r := by linarith
      _ = 2 * (X + Y) * r := by rw [hY]; ring
  have hrle : r ≤ Real.sqrt (X + Y) := hr ▸ Real.sqrt_le_sqrt (by linarith)
  calc |6 * c * x - 2 * x ^ 3 - α ^ 3 - β ^ 3| ≤ 2 * (X + Y) * r := hsum
    _ ≤ 2 * (X + Y) * Real.sqrt (X + Y) :=
        mul_le_mul_of_nonneg_left hrle (by positivity)
    _ = 2 * ((X + Y) * Real.sqrt (X + Y)) := by ring

section Point

variable {u : E3}

/-- The three sums of squares at a point of `U₂`, in the notation of the module docstring. -/
lemma sos_facts (hu : u ∈ U2) (v : E3) :
    let A := u 0 * u 1 - u 2 ^ 2
    let B := v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2
    let C := v 0 * v 1 - v 2 ^ 2
    4 * (C / A) ≤ (B / A) ^ 2 ∧ (v 0 / u 0) ^ 2 ≤ (B / A) ^ 2 - 2 * (C / A) ∧
      (v 1 / u 1) ^ 2 ≤ (B / A) ^ 2 - 2 * (C / A) := by
  intro A B C
  obtain ⟨h0, h1, h2⟩ := hu
  have hA : 0 < A := by simp only [A]; linarith
  have i1 : u 0 ^ 2 * (B ^ 2 - 4 * A * C) =
      (v 0 * u 0 * u 1 - 2 * u 2 ^ 2 * v 0 + 2 * u 0 * u 2 * v 2 - u 0 ^ 2 * v 1) ^ 2 +
        4 * A * (u 0 * v 2 - u 2 * v 0) ^ 2 := by simp only [A, B, C]; ring
  have i2 : u 0 ^ 2 * (B ^ 2 - 2 * A * C) - A ^ 2 * v 0 ^ 2 =
      (u 2 ^ 2 * v 0 - 2 * u 0 * u 2 * v 2 + u 0 ^ 2 * v 1) ^ 2 +
        2 * A * (u 0 * v 2 - u 2 * v 0) ^ 2 := by simp only [A, B, C]; ring
  have i3 : u 1 ^ 2 * (B ^ 2 - 2 * A * C) - A ^ 2 * v 1 ^ 2 =
      (u 2 ^ 2 * v 1 - 2 * u 1 * u 2 * v 2 + u 1 ^ 2 * v 0) ^ 2 +
        2 * A * (u 1 * v 2 - u 2 * v 1) ^ 2 := by simp only [A, B, C]; ring
  have p1 : 0 ≤ B ^ 2 - 4 * A * C := by
    have : 0 ≤ u 0 ^ 2 * (B ^ 2 - 4 * A * C) := by rw [i1]; positivity
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < u 0 ^ 2)
  have p2 : A ^ 2 * v 0 ^ 2 ≤ u 0 ^ 2 * (B ^ 2 - 2 * A * C) := by
    have : 0 ≤ u 0 ^ 2 * (B ^ 2 - 2 * A * C) - A ^ 2 * v 0 ^ 2 := by rw [i2]; positivity
    linarith
  have p3 : A ^ 2 * v 1 ^ 2 ≤ u 1 ^ 2 * (B ^ 2 - 2 * A * C) := by
    have : 0 ≤ u 1 ^ 2 * (B ^ 2 - 2 * A * C) - A ^ 2 * v 1 ^ 2 := by rw [i3]; positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, le_div_iff₀ (by positivity)]
    have : 4 * (C / A) * A ^ 2 = 4 * A * C := by field_simp
    nlinarith
  · have e : (B / A) ^ 2 - 2 * (C / A) = (B ^ 2 - 2 * A * C) / A ^ 2 := by field_simp
    rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have e : (B / A) ^ 2 - 2 * (C / A) = (B ^ 2 - 2 * A * C) / A ^ 2 := by field_simp
    rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

lemma lS_zero (u v : E3) : lS u v 0 = u 0 := by simp [lS]
lemma lT_zero (u v : E3) : lT u v 0 = u 1 := by simp [lT]
lemma lQ_zero (u v : E3) : lQ u v 0 = u 2 := by simp [lQ]
lemma lP_zero (u v : E3) : lP u v 0 = u 0 * u 1 - u 2 ^ 2 := by simp [lP, lS, lT, lQ]
lemma lP'_zero (u v : E3) : lP' u v 0 = v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2 := by
  simp [lP', lS, lT, lQ]

lemma D2_zero (u v : E3) :
    D2 u v 0 = ((v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2) / (u 0 * u 1 - u 2 ^ 2)) ^ 2 -
      2 * ((v 0 * v 1 - v 2 ^ 2) / (u 0 * u 1 - u 2 ^ 2)) + (v 0 / u 0) ^ 2 / 2 +
      (v 1 / u 1) ^ 2 / 2 := by
  simp only [D2, lP_zero, lP'_zero, lS_zero, lT_zero, lC]
  generalize u 0 * u 1 - u 2 ^ 2 = A
  generalize v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2 = B
  generalize v 0 * v 1 - v 2 ^ 2 = C
  have e1 : (B ^ 2 - 2 * C * A) / A ^ 2 = (B / A) ^ 2 - 2 * (C / A) := by
    rcases eq_or_ne A 0 with h | h
    · rw [h]; simp
    · field_simp
  rw [e1, div_pow, div_pow]
  ring

lemma D3_zero (u v : E3) :
    D3 u v 0 = 6 * ((v 0 * v 1 - v 2 ^ 2) / (u 0 * u 1 - u 2 ^ 2)) *
        ((v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2) / (u 0 * u 1 - u 2 ^ 2)) -
      2 * ((v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2) / (u 0 * u 1 - u 2 ^ 2)) ^ 3 -
      (v 0 / u 0) ^ 3 - (v 1 / u 1) ^ 3 := by
  simp only [D3, lP_zero, lP'_zero, lS_zero, lT_zero, lC]
  generalize u 0 * u 1 - u 2 ^ 2 = A
  generalize v 0 * u 1 + u 0 * v 1 - 2 * u 2 * v 2 = B
  generalize v 0 * v 1 - v 2 ^ 2 = C
  rw [div_pow, div_pow, div_pow]
  ring

lemma selfConcordant_F2 (hu : u ∈ U2) (v : E3) :
    |inner ℝ (third F2 u v v) v| ≤ 2 * hess F2 u v ^ (3 / 2 : ℝ) := by
  rw [third_F2 hu, hess_F2 hu, D3_zero, D2_zero]
  obtain ⟨f1, f2, f3⟩ := sos_facts hu v
  exact sc_ineq f1 f2 f3

lemma D2_zero_pos (hu : u ∈ U2) {v : E3} (hv : v ≠ 0) : 0 < D2 u v 0 := by
  rw [D2_zero]
  obtain ⟨f1, f2, f3⟩ := sos_facts hu v
  obtain ⟨h0, h1, h2⟩ := hu
  have hA : 0 < u 0 * u 1 - u 2 ^ 2 := by linarith
  by_cases hv0 : v 0 = 0
  · by_cases hv1 : v 1 = 0
    · have hv2 : v 2 ≠ 0 := by
        intro hv2
        apply hv
        ext i
        fin_cases i
        · simpa using hv0
        · simpa using hv1
        · simpa using hv2
      rw [hv0, hv1]
      have hpos : 0 < ((0 * u 1 + u 0 * 0 - 2 * u 2 * v 2) / (u 0 * u 1 - u 2 ^ 2)) ^ 2 -
          2 * ((0 * 0 - v 2 ^ 2) / (u 0 * u 1 - u 2 ^ 2)) := by
        have : 0 < v 2 ^ 2 / (u 0 * u 1 - u 2 ^ 2) := div_pos (by positivity) hA
        have e : ((0 * u 1 + u 0 * 0 - 2 * u 2 * v 2) / (u 0 * u 1 - u 2 ^ 2)) ^ 2 -
            2 * ((0 * 0 - v 2 ^ 2) / (u 0 * u 1 - u 2 ^ 2)) =
            ((2 * u 2 * v 2) / (u 0 * u 1 - u 2 ^ 2)) ^ 2 + 2 * (v 2 ^ 2 / (u 0 * u 1 - u 2 ^ 2)) := by
          ring
        rw [e]
        positivity
      have : (0 / u 0) ^ 2 / 2 + (0 / u 1) ^ 2 / 2 = 0 := by simp
      linarith
    · have : 0 < (v 1 / u 1) ^ 2 / 2 := by
        have : v 1 / u 1 ≠ 0 := div_ne_zero hv1 h1.ne'
        positivity
      nlinarith [sq_nonneg (v 0 / u 0), sq_nonneg (v 1 / u 1)]
  · have : 0 < (v 0 / u 0) ^ 2 / 2 := by
      have : v 0 / u 0 ≠ 0 := div_ne_zero hv0 h0.ne'
      positivity
    nlinarith [sq_nonneg (v 0 / u 0), sq_nonneg (v 1 / u 1)]

end Point

lemma D2_shift (u v : E3) (τ : ℝ) : D2 u v τ = D2 (u + τ • v) v 0 := by
  simp only [D2, lP, lP', lS, lT, lQ, lC, line_apply]
  ring_nf

/-! ### Strict convexity -/

lemma convex_U2 : Convex ℝ U2 := interior_K2 ▸ convex_K2.interior

lemma strictConvexOn_F2 : StrictConvexOn ℝ U2 F2 := by
  refine ⟨convex_U2, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = y - x := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by rw [hw]; exact sub_ne_zero.2 (Ne.symm hxy)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ U2 := fun t ht => by
    have := convex_U2.add_smul_sub_mem hx hy ht
    rwa [hw]
  let g : ℝ → ℝ := fun t => F2 (x + t • w)
  -- `g` is strictly convex on `[0, 1]`
  have hopen : IsOpen {t : ℝ | x + t • w ∈ U2} :=
    isOpen_U2.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hg1 : ∀ t, x + t • w ∈ U2 → HasDerivAt g (D1 x w t) t := fun t ht =>
    hasDerivAt_F2_line ht
  have hcont : ContinuousOn g (Icc 0 1) := fun t ht =>
    (hg1 t (hseg t ht)).continuousAt.continuousWithinAt
  have hd2 : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 < (deriv^[2] g) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hts : x + t • w ∈ U2 := hseg t (Ioo_subset_Icc_self ht)
    have hev : deriv g =ᶠ[𝓝 t] D1 x w :=
      Filter.eventually_of_mem (hopen.mem_nhds hts) fun s hs => (hg1 s hs).deriv
    have : (deriv^[2] g) t = D2 x w t := by
      rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq]
      exact (hasDerivAt_D1 hts).deriv
    rw [this, D2_shift]
    exact D2_zero_pos hts hw0
  have hsc := strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hcont hd2
  have h01 := hsc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_ne_one ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, g, zero_smul, add_zero, one_smul] at h01
  have e : x + b • w = a • x + b • y := by
    rw [hw, show a = 1 - b by linarith]
    module
  rw [e] at h01
  have e2 : x + w = y := by rw [hw]; abel
  rw [e2] at h01
  exact h01

/-! ### The barrier tends to `+∞` at the boundary -/

lemma tendsto_F2_frontier {u : E3} (hu : u ∈ frontier K2) :
    Tendsto F2 (𝓝[interior K2] u) atTop := by
  rw [interior_K2]
  obtain ⟨⟨hu0, hu1, -⟩, hA⟩ := frontier_K2 hu
  let P : E3 → ℝ := fun w => w 0 * w 1 - w 2 ^ 2
  have hPc : Continuous P := ((continuous_coord 0).mul (continuous_coord 1)).sub
    ((continuous_coord 2).pow 2)
  have hP : Tendsto P (𝓝[U2] u) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hPc.tendsto u
      rw [show P u = 0 from hA] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact show 0 < P w from by have := hw.2.2; simp only [P]; linarith
  have hlog : Tendsto (fun w => -Real.log (P w)) (𝓝[U2] u) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hP)
  have hb0 : ∀ᶠ w in 𝓝[U2] u, w 0 ≤ u 0 + 1 := by
    have := ((continuous_coord 0).tendsto u).eventually (gt_mem_nhds (lt_add_one (u 0)))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun w hw => hw.le
  have hb1 : ∀ᶠ w in 𝓝[U2] u, w 1 ≤ u 1 + 1 := by
    have := ((continuous_coord 1).tendsto u).eventually (gt_mem_nhds (lt_add_one (u 1)))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun w hw => hw.le
  have hmono : ∀ᶠ w in 𝓝[U2] u,
      -Real.log (P w) - Real.log (u 0 + 1) / 2 - Real.log (u 1 + 1) / 2 ≤ F2 w := by
    filter_upwards [hb0, hb1, self_mem_nhdsWithin] with w hw0 hw1 hw
    have l0 : Real.log (w 0) ≤ Real.log (u 0 + 1) := Real.log_le_log hw.1 hw0
    have l1 : Real.log (w 1) ≤ Real.log (u 1 + 1) := Real.log_le_log hw.2.1 hw1
    simp only [F2, P]
    linarith
  have hK : Tendsto (fun w => -Real.log (P w) +
      (-(Real.log (u 0 + 1) / 2) - Real.log (u 1 + 1) / 2)) (𝓝[U2] u) atTop :=
    hlog.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hK
  filter_upwards [hmono] with w hw
  linarith

/-! ### `F₂` is a `3`-logarithmically homogeneous self-concordant barrier -/

theorem isLHSCBarrier_K2 : IsLHSCBarrier K2 F2 3 := by
  refine ⟨?_, ?_, fun u hu => tendsto_F2_frontier hu, fun u hu v => ?_, fun u hu τ hτ => ?_⟩
  · rw [interior_K2]; exact contDiffOn_F2
  · rw [interior_K2]; exact strictConvexOn_F2
  · rw [interior_K2] at hu; exact selfConcordant_F2 hu v
  · rw [interior_K2] at hu; exact F2_homogeneous hu hτ



/-! ### The points `(s, 1, q)` -/

section Slice

variable {s a : ℝ} {z b : EuclideanSpace ℝ (Fin 1)}

lemma stq_mem_U2 : stq s 1 z ∈ U2 ↔ z 0 ^ 2 < s := by
  simp only [U2, Set.mem_ofPred_eq, stq_apply_zero, stq_apply_one, stq_apply_two, mul_one]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h; exact ⟨lt_of_le_of_lt (sq_nonneg _) h, one_pos, h⟩

lemma stq_mem_K2 : stq s 1 z ∈ K2 ↔ z 0 ^ 2 ≤ s := by
  simp only [K2, Set.mem_ofPred_eq, stq_apply_zero, stq_apply_one, stq_apply_two, mul_one]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h; exact ⟨le_trans (sq_nonneg _) h, zero_le_one, h⟩

/-- The integrand of `K₂` is `ℰ(q) = q²`. -/
lemma energy_K2 (z : EuclideanSpace ℝ (Fin 1)) : energy K2 z = z 0 ^ 2 := by
  have e : {s | stq s 1 z ∈ K2} = Ici (z 0 ^ 2) := by
    ext s; simp only [Set.mem_ofPred_eq, mem_Ici, stq_mem_K2]
  rw [energy, e, csInf_Ici]

lemma energy_K2_eq : energy K2 = fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2 :=
  funext energy_K2

/-- `∇²ℰ = 2`. -/
lemma hess_energy_K2 (z b : EuclideanSpace ℝ (Fin 1)) : hess (energy K2) z b = 2 * b 0 ^ 2 := by
  rw [energy_K2_eq]
  have hC : ContDiffOn ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2) univ :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2).contDiffOn
  have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ => (z + r • b) 0 ^ 2) (2 * (z 0 + t * b 0) * b 0) t := by
    intro t
    have h := (((hasDerivAt_id t).mul_const (b 0)).const_add (z 0)).fun_pow 2
    convert h using 1
    · funext r; simp
    · simp
  have hg : ∀ t : ℝ, inner ℝ (gradient (fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2) (z + t • b)) b =
      2 * (z 0 + t * b 0) * b 0 := fun t =>
    (hasDerivAt_line_F isOpen_univ hC (mem_univ (z + t • b))).unique (hline t)
  have h2 := hasDerivAt_line_grad isOpen_univ hC (y := z) (v := b) b (t := 0) (mem_univ _)
  have hD : HasDerivAt (fun t : ℝ => 2 * (z 0 + t * b 0) * b 0) (2 * b 0 ^ 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (b 0)).const_add (z 0)).const_mul 2).mul_const (b 0)
    convert this using 1; simp; ring
  have := (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hg t).symm)).unique hD
  simpa [hess] using this

/-- The Hessian of `F₂` at `(s, 1, z)` in the direction `(a, 0, b)`, with `ρ = s - z²`. -/
lemma hess_F2_stq (h : z 0 ^ 2 < s) (a : ℝ) (b : EuclideanSpace ℝ (Fin 1)) :
    hess F2 (stq s 1 z) (stq a 0 b) =
      (a - 2 * z 0 * b 0) ^ 2 / (s - z 0 ^ 2) ^ 2 + 2 * b 0 ^ 2 / (s - z 0 ^ 2) +
        a ^ 2 / (2 * s ^ 2) := by
  rw [hess_F2 (stq_mem_U2.2 h), D2_zero]
  simp only [stq_apply_zero, stq_apply_one, stq_apply_two]
  have hρ : 0 < s - z 0 ^ 2 := by linarith
  field_simp
  ring

/-- The derivative of `F₂` at `(s, 1, z)` in the direction `(a, 0, b)`. -/
lemma inner_gradient_F2_stq (h : z 0 ^ 2 < s) (a : ℝ) (b : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (gradient F2 (stq s 1 z)) (stq a 0 b) =
      -((a - 2 * z 0 * b 0) / (s - z 0 ^ 2)) - a / (2 * s) := by
  rw [inner_gradient_F2 (stq_mem_U2.2 h)]
  simp only [D1, lP', lP, lS, lT, lQ, stq_apply_zero, stq_apply_one, stq_apply_two, zero_mul,
    add_zero, mul_zero, zero_div, sub_zero, mul_one]

/-- The Schur complement of `∇²F₂` onto `q` at `(s, 1, z)`, with `ρ = s - z²`:
`S = 2/ρ + 4z²/(ρ² + 2s²)`. -/
lemma schur_F2_stq (h : z 0 ^ 2 < s) (b : EuclideanSpace ℝ (Fin 1)) :
    schur F2 (stq s 1 z) b =
      (2 / (s - z 0 ^ 2) + 4 * z 0 ^ 2 / ((s - z 0 ^ 2) ^ 2 + 2 * s ^ 2)) * b 0 ^ 2 := by
  have hρ : 0 < s - z 0 ^ 2 := by linarith
  have hs : 0 < s := lt_of_le_of_lt (sq_nonneg _) h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = s - z 0 ^ 2 := ⟨_, rfl⟩
  rw [← hρdef] at hρ ⊢
  have hD : 0 < ρ ^ 2 + 2 * s ^ 2 := by positivity
  have hval : ∀ a : ℝ, hess F2 (stq s 1 z) (stq a 0 b) =
      (a - 2 * z 0 * b 0) ^ 2 / ρ ^ 2 + 2 * b 0 ^ 2 / ρ + a ^ 2 / (2 * s ^ 2) := fun a => by
    rw [hess_F2_stq h, ← hρdef]
  unfold schur
  apply IsLeast.csInf_eq
  refine ⟨⟨2 * s ^ 2 * (2 * z 0 * b 0) / (ρ ^ 2 + 2 * s ^ 2), ?_⟩, ?_⟩
  · simp only
    rw [hval]
    field_simp
    ring
  · rintro _ ⟨a, rfl⟩
    simp only
    rw [hval]
    -- completing the square
    have key : (a - 2 * z 0 * b 0) ^ 2 / ρ ^ 2 + a ^ 2 / (2 * s ^ 2) -
        4 * z 0 ^ 2 * b 0 ^ 2 / (ρ ^ 2 + 2 * s ^ 2) =
        (a * (ρ ^ 2 + 2 * s ^ 2) - 2 * s ^ 2 * (2 * z 0 * b 0)) ^ 2 /
          (2 * s ^ 2 * ρ ^ 2 * (ρ ^ 2 + 2 * s ^ 2)) := by
      field_simp
      ring
    have : 0 ≤ (a * (ρ ^ 2 + 2 * s ^ 2) - 2 * s ^ 2 * (2 * z 0 * b 0)) ^ 2 /
        (2 * s ^ 2 * ρ ^ 2 * (ρ ^ 2 + 2 * s ^ 2)) := by positivity
    have e : (2 / ρ + 4 * z 0 ^ 2 / (ρ ^ 2 + 2 * s ^ 2)) * b 0 ^ 2 =
        2 * b 0 ^ 2 / ρ + 4 * z 0 ^ 2 * b 0 ^ 2 / (ρ ^ 2 + 2 * s ^ 2) := by ring
    rw [e]
    linarith

end Slice

/-! ### The dual cone -/

/-- `(a, b, c)` with `a, b > 0` and `c² < 4ab` is interior to `K₂*`. -/
lemma mem_interior_dualCone_K2 {w : E3} (h0 : 0 < w 0) (h1 : 0 < w 1)
    (h2 : w 2 ^ 2 < 4 * (w 0 * w 1)) : w ∈ interior (dualCone K2) := by
  let O : Set E3 := {w | 0 < w 0 ∧ 0 < w 1 ∧ w 2 ^ 2 < 4 * (w 0 * w 1)}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_coord 0)).inter
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt ((continuous_coord 2).pow 2)
          (continuous_const.mul ((continuous_coord 0).mul (continuous_coord 1)))))
  refine interior_maximal (fun w' hw' v hv => ?_) hO ⟨h0, h1, h2⟩
  obtain ⟨a0, a1, a2⟩ := hw'
  obtain ⟨v0, v1, v2⟩ := hv
  have hin : inner ℝ w' v = w' 0 * v 0 + w' 1 * v 1 + w' 2 * v 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [hin]
  have hx : 0 ≤ w' 0 * v 0 + w' 1 * v 1 := by positivity
  have hsq : (w' 2 * v 2) ^ 2 ≤ (w' 0 * v 0 + w' 1 * v 1) ^ 2 := by
    nlinarith [sq_nonneg (w' 0 * v 0 - w' 1 * v 1), mul_le_mul a2.le v2 (sq_nonneg _)
      (by positivity : (0 : ℝ) ≤ 4 * (w' 0 * w' 1)), mul_nonneg a0.le v0, mul_nonneg a1.le v1]
  have := abs_le_of_sq_le_sq' hsq hx
  linarith [this.1]

end Sharp

end IPM
