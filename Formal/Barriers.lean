module

public import Formal.Defs.Barriers
public import Formal.Lib.Trilinear
public import Formal.Lib.PosDef
public import Formal.Lib.BarrierCalculus
public import Formal.Lib.OneDim

/-!
# Facts on barriers (Theorem `t:facts`)

The standard facts on logarithmically homogeneous self-concordant barriers that the paper uses,
from Nesterov and Nemirovskii and from Nesterov's lectures.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology

namespace IPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → ℝ} {ϑ : ℝ}

/-! ### Accessors and cone facts -/

lemma IsLHSCBarrier.contDiff (hF : IsLHSCBarrier K F ϑ) : ContDiffOn ℝ 3 F (interior K) := hF.1

lemma IsLHSCBarrier.strictConvex (hF : IsLHSCBarrier K F ϑ) :
    StrictConvexOn ℝ (interior K) F := hF.2.1

lemma IsLHSCBarrier.tendsto (hF : IsLHSCBarrier K F ϑ) :
    ∀ u ∈ frontier K, Tendsto F (𝓝[interior K] u) atTop := hF.2.2.1

lemma IsLHSCBarrier.sc (hF : IsLHSCBarrier K F ϑ) :
    ∀ u ∈ interior K, ∀ v : E, |inner ℝ (third F u v v) v| ≤ 2 * hess F u v ^ (3 / 2 : ℝ) :=
  hF.2.2.2.1

lemma IsLHSCBarrier.homog (hF : IsLHSCBarrier K F ϑ) :
    ∀ u ∈ interior K, ∀ τ : ℝ, 0 < τ → F (τ • u) = F u - ϑ * Real.log τ := hF.2.2.2.2

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

lemma IsRegularCone.add_mem (hK : IsRegularCone K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    x + y ∈ K := by
  have h := hK.2.1 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h2 := hK.2.2.1 _ h 2 (by norm_num)
  convert h2 using 1
  rw [smul_add, smul_smul, smul_smul]; norm_num

lemma IsRegularCone.smul_mem {x : E} (hK : IsRegularCone K) (hx : x ∈ K) {τ : ℝ} (hτ : 0 < τ) :
    τ • x ∈ K := hK.2.2.1 x hx τ hτ

lemma IsRegularCone.add_mem_interior (hK : IsRegularCone K) {x y : E} (hx : x ∈ interior K)
    (hy : y ∈ K) : x + y ∈ interior K := by
  have hopen : IsOpen ((fun z => z + y) '' interior K) :=
    (Homeomorph.addRight y).isOpenMap _ isOpen_interior
  have hsub : (fun z => z + y) '' interior K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact hK.add_mem (interior_subset hz) hy
  exact interior_maximal hsub hopen ⟨x, hx, rfl⟩

lemma IsRegularCone.smul_mem_interior (hK : IsRegularCone K) {x : E} (hx : x ∈ interior K)
    {τ : ℝ} (hτ : 0 < τ) : τ • x ∈ interior K := by
  have hopen : IsOpen ((fun z => τ • z) '' interior K) :=
    (Homeomorph.smulOfNeZero τ hτ.ne').isOpenMap _ isOpen_interior
  have hsub : (fun z => τ • z) '' interior K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact hK.smul_mem (interior_subset hz) hτ
  exact interior_maximal hsub hopen ⟨x, hx, rfl⟩

lemma IsRegularCone.line_mem_interior (hK : IsRegularCone K) {x y : E} (hx : x ∈ interior K)
    (hy : y ∈ K) {t : ℝ} (ht : 0 ≤ t) : x + t • y ∈ interior K := by
  rcases ht.lt_or_eq with ht | rfl
  · exact hK.add_mem_interior hx (hK.smul_mem hy ht)
  · simpa using hx

/-- Points of an open set near a point, along a line. -/
lemma exists_line_mem {U : Set E} (hU : IsOpen U) {y : E} (hy : y ∈ U) (v : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (-δ) δ, y + t • v ∈ U := by
  have hcont : Continuous fun t : ℝ => y + t • v := by fun_prop
  have hmem : (fun t : ℝ => y + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ε / 2, by positivity, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-! ### The Hessian -/

/-- The Hessian of a convex `C³` function is positive semidefinite. -/
lemma barrier_hess_nonneg (hF : IsLHSCBarrier K F ϑ) {y : E} (hy : y ∈ interior K) (v : E) :
    0 ≤ hess F y v := by
  set U := interior K
  have hU : IsOpen U := isOpen_interior
  set I := {t : ℝ | y + t • v ∈ U} with hI
  have hIo : IsOpen I := hU.preimage (by fun_prop)
  have hI0 : (0 : ℝ) ∈ I := by simpa [hI] using hy
  have hconvU : Convex ℝ U := hF.strictConvex.convexOn.1
  have hcomb : ∀ t₁ t₂ a b : ℝ, a + b = 1 →
      a • (y + t₁ • v) + b • (y + t₂ • v) = y + (a • t₁ + b • t₂) • v := by
    intro t₁ t₂ a b hab
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    module
  have hIc : Convex ℝ I := by
    intro t₁ h₁ t₂ h₂ a b ha hb hab
    have := hconvU h₁ h₂ ha hb hab
    rw [hcomb t₁ t₂ a b hab] at this
    exact this
  have hg : ConvexOn ℝ I (fun t => F (y + t • v)) := by
    refine ⟨hIc, fun t₁ h₁ t₂ h₂ a b ha hb hab => ?_⟩
    have := hF.strictConvex.convexOn.2 h₁ h₂ ha hb hab
    rw [hcomb t₁ t₂ a b hab] at this
    exact this
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (fun t => F (y + t • v)) t :=
    fun t ht => (hasDerivAt_line_F hU hF.contDiff ht).differentiableAt
  have hmono := hg.monotoneOn_deriv hdiff
  -- the derivative is `t ↦ ⟨∇F(y + t v), v⟩`
  have hmono' : MonotoneOn (fun t => inner ℝ (gradient F (y + t • v)) v) I := by
    refine hmono.congr fun t ht => ?_
    exact (hasDerivAt_line_F hU hF.contDiff ht).deriv
  have hd := hasDerivAt_line_grad hU hF.contDiff (v := v) v (t := 0) (by simpa using hy)
  have := hmono'.derivWithin_nonneg (x := 0)
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds (hIo.mem_nhds hI0))]
    at this
  simpa [hess] using this

/-- The one-dimensional self-concordance inequality along a line. -/
lemma barrier_sc_line (hF : IsLHSCBarrier K F ϑ) {p : E} (hp : p ∈ interior K) (v : E) :
    |inner ℝ (third F p v v) v| ≤ 2 * hess F p v * Real.sqrt (hess F p v) := by
  have := hF.sc p hp v
  rwa [rpow_three_halves (barrier_hess_nonneg hF hp v), ← mul_assoc] at this

/-- The Hessian of a self-concordant barrier is positive definite. -/
lemma barrier_hess_pos (hF : IsLHSCBarrier K F ϑ) {y : E} (hy : y ∈ interior K) {v : E}
    (hv : v ≠ 0) : 0 < hess F y v := by
  set U := interior K
  have hU : IsOpen U := isOpen_interior
  rcases (barrier_hess_nonneg hF hy v).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨δ, hδ, hseg⟩ := exists_line_mem hU hy v
  have hseg' : ∀ t ∈ Set.Icc 0 δ, y + t • v ∈ U := fun t ht => hseg t ⟨by linarith [ht.1], ht.2⟩
  -- the Hessian in the direction `v` vanishes along the segment
  have hzero : ∀ t ∈ Set.Icc 0 δ, hess F (y + t • v) v = 0 :=
    sc_zero (φ := fun t => hess F (y + t • v) v) (φ' := fun t => inner ℝ (third F (y + t • v) v v) v)
      (fun t ht => hasDerivAt_line_hess hU hF.contDiff v v (hseg' t ht))
      (fun t ht => barrier_hess_nonneg hF (hseg' t ht) v)
      (fun t ht => barrier_sc_line hF (hseg' t ht) v)
      (by simpa using h.symm)
  -- hence `F` is affine on the segment
  set G : ℝ → ℝ := fun t => inner ℝ (gradient F (y + t • v)) v
  have hGd : ∀ t ∈ Set.Icc 0 δ, HasDerivAt G 0 t := by
    intro t ht
    have := hasDerivAt_line_grad hU hF.contDiff (v := v) v (hseg' t ht)
    rwa [show inner ℝ (hessOp F (y + t • v) v) v = 0 from hzero t ht] at this
  have hGc : ∀ t ∈ Set.Icc 0 δ, G t = G 0 :=
    constant_of_has_deriv_right_zero (continuousOn_of_hasDerivAt hGd)
      (fun t ht => (hGd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
  set Φ : ℝ → ℝ := fun t => F (y + t • v) - t * G 0
  have hΦd : ∀ t ∈ Set.Icc 0 δ, HasDerivAt Φ 0 t := by
    intro t ht
    have h1 := hasDerivAt_line_F hU hF.contDiff (hseg' t ht)
    have h2 := (hasDerivAt_id t).mul_const (G 0)
    have := h1.sub h2
    simp only [id, one_mul] at this
    convert this using 1
    have := hGc t ht
    simp only [G] at this ⊢
    linarith
  have hΦc := constant_of_has_deriv_right_zero (continuousOn_of_hasDerivAt hΦd)
    (fun t ht => (hΦd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have hmid := hΦc (δ / 2) ⟨by linarith, by linarith⟩
  have hend := hΦc δ ⟨hδ.le, le_rfl⟩
  simp only [Φ, zero_smul, add_zero, zero_mul, sub_zero] at hmid hend
  -- strict convexity at the midpoint
  have hne : y ≠ y + δ • v := by
    intro heq
    have : δ • v = 0 := by
      have := congrArg (fun z => z - y) heq
      simpa using this.symm
    rcases smul_eq_zero.1 this with h' | h'
    · exact hδ.ne' h'
    · exact hv h'
  have hsc := hF.strictConvex.2 hy (hseg' δ ⟨hδ.le, le_rfl⟩) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (y + δ • v) = y + (δ / 2) • v := by
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; norm_num; ring_nf
  rw [hpt] at hsc
  simp only [smul_eq_mul] at hsc
  linarith

/-- The Hessian of a self-concordant barrier is symmetric positive definite. -/
lemma barrier_hessOp_posDef (hF : IsLHSCBarrier K F ϑ) {y : E} (hy : y ∈ interior K) :
    IsPosDef (hessOp F y) :=
  ⟨hessOp_symm isOpen_interior hF.contDiff hy, fun _ hv => barrier_hess_pos hF hy hv⟩

/-- The polarized third-derivative bound `|D³F(y)[v, z, z]| ≤ 2 ‖v‖_y ‖z‖²_y`. -/
lemma barrier_third_bound (hF : IsLHSCBarrier K F ϑ) {y : E} (hy : y ∈ interior K) (v z : E) :
    |inner ℝ (third F y v z) z| ≤ 2 * localNorm F y v * hess F y z :=
  polarization (hessOp F y) (hessOp_symm isOpen_interior hF.contDiff hy)
    (fun _ hv => barrier_hess_pos hF hy hv) (fderiv ℝ (hessOp F) y)
    (third_symm12 isOpen_interior hF.contDiff hy) (third_symm23 isOpen_interior hF.contDiff hy)
    (hF.sc y hy) v z

/-! ### One-variable functions along a segment -/

lemma hasDerivAt_varpiStar_line {r t : ℝ} (h : t * r < 1) :
    HasDerivAt (fun s => varpiStar (s * r)) (-r + r / (1 - t * r)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
  have h2 : HasDerivAt (fun s : ℝ => 1 - s * r) (-r) t := by simpa using h1.const_sub 1
  have h3 := h2.log (by linarith)
  have := h1.neg.sub h3
  convert this using 1
  · ext s; simp [varpiStar]
  · field_simp
    try ring

lemma hasDerivAt_r_div_line {r t : ℝ} (h : t * r < 1) :
    HasDerivAt (fun s => r / (1 - s * r)) (r ^ 2 / (1 - t * r) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s * r) (-r) t := by
    simpa using ((hasDerivAt_id t).mul_const r).const_sub 1
  have := (hasDerivAt_const t r).div h1 (by linarith)
  convert this using 1
  field_simp
  try ring

lemma hasDerivAt_varpi_line {r t : ℝ} (h : 0 < 1 + t * r) :
    HasDerivAt (fun s => varpi (s * r)) (r - r / (1 + t * r)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
  have h2 : HasDerivAt (fun s : ℝ => 1 + s * r) r t := by simpa using h1.const_add 1
  have h3 := h2.log h.ne'
  have := h1.sub h3
  convert this using 1
  ext s; simp [varpi]

lemma hasDerivAt_r_div_line' {r t : ℝ} (h : 0 < 1 + t * r) :
    HasDerivAt (fun s => r - r / (1 + s * r)) (r ^ 2 / (1 + t * r) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s * r) r t := by
    simpa using ((hasDerivAt_id t).mul_const r).const_add 1
  have := (hasDerivAt_const t r).sub ((hasDerivAt_const t r).div h1 h.ne')
  convert this using 1
  field_simp
  try ring

lemma varpiStar_zero : varpiStar 0 = 0 := by simp [varpiStar]

lemma varpi_zero : varpi 0 = 0 := by simp [varpi]

/-- `ϖ_*` is nondecreasing on `[0, 1)`. -/
lemma varpiStar_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    varpiStar a ≤ varpiStar b := by
  have hc := comparison (f := fun _ => varpiStar a) (g := fun s => varpiStar (s * 1))
    (f' := fun _ => 0) (g' := fun s => -1 + 1 / (1 - s * 1)) (a := a) (b := b)
    continuousOn_const
    (fun s hs => (hasDerivAt_varpiStar_line (r := 1) (t := s) (by
      nlinarith [hs.2, hs.1])).continuousAt.continuousWithinAt)
    (fun s _ => hasDerivAt_const s _)
    (fun s hs => hasDerivAt_varpiStar_line (by nlinarith [hs.2, hs.1]))
    (fun s hs => by
      have h1 : 0 < 1 - s * 1 := by nlinarith [hs.2]
      have h2 : 1 ≤ 1 / (1 - s * 1) := by
        rw [le_div_iff₀ h1]; nlinarith [hs.1]
      linarith)
    (by simp)
    b ⟨hab, le_rfl⟩
  simpa using hc

lemma localNorm_eq_sqrt_hess (F : E → ℝ) (u v : E) :
    localNorm F u v = Real.sqrt (hess F u v) := rfl

lemma localNorm_sq (hF : IsLHSCBarrier K F ϑ) {u : E} (hu : u ∈ interior K) (v : E) :
    localNorm F u v ^ 2 = hess F u v :=
  Real.sq_sqrt (barrier_hess_nonneg hF hu v)

lemma localNorm_pos (hF : IsLHSCBarrier K F ϑ) {u : E} (hu : u ∈ interior K) {v : E}
    (hv : v ≠ 0) : 0 < localNorm F u v :=
  Real.sqrt_pos.2 (barrier_hess_pos hF hu hv)

lemma hess_zero_right (F : E → ℝ) (u : E) : hess F u 0 = 0 := by simp [hess]

lemma localNorm_zero_right (F : E → ℝ) (u : E) : localNorm F u 0 = 0 := by
  simp [localNorm, wNorm]

/-- Upper bound for the Hessian along a segment. -/
lemma barrier_line_upper (hF : IsLHSCBarrier K F ϑ) {u v : E} {T : ℝ} (hv : v ≠ 0)
    (hseg : ∀ t ∈ Set.Icc 0 T, u + t • v ∈ interior K) (hrT : localNorm F u v * T < 1) :
    ∀ t ∈ Set.Icc 0 T, hess F (u + t • v) v ≤ hess F u v / (1 - t * localNorm F u v) ^ 2 := by
  have h := sc_upper (φ := fun t => hess F (u + t • v) v)
    (φ' := fun t => inner ℝ (third F (u + t • v) v v) v) (T := T)
    (fun t ht => hasDerivAt_line_hess isOpen_interior hF.contDiff v v (hseg t ht))
    (fun t ht => barrier_hess_pos hF (hseg t ht) hv)
    (fun t ht => barrier_sc_line hF (hseg t ht) v)
    (by simpa [localNorm_eq_sqrt_hess] using hrT)
  intro t ht
  simpa [localNorm_eq_sqrt_hess] using h t ht

/-- Lower bound for the Hessian along a segment. -/
lemma barrier_line_lower (hF : IsLHSCBarrier K F ϑ) {u v : E} {T : ℝ} (hv : v ≠ 0)
    (hseg : ∀ t ∈ Set.Icc 0 T, u + t • v ∈ interior K) :
    ∀ t ∈ Set.Icc 0 T, hess F u v / (1 + t * localNorm F u v) ^ 2 ≤ hess F (u + t • v) v := by
  have h := sc_lower (φ := fun t => hess F (u + t • v) v)
    (φ' := fun t => inner ℝ (third F (u + t • v) v v) v) (T := T)
    (fun t ht => hasDerivAt_line_hess isOpen_interior hF.contDiff v v (hseg t ht))
    (fun t ht => barrier_hess_pos hF (hseg t ht) hv)
    (fun t ht => barrier_sc_line hF (hseg t ht) v)
  intro t ht
  simpa [localNorm_eq_sqrt_hess] using h t ht

/-- The upper bound of Theorem `t:facts` (e) along a segment inside `int K`. -/
lemma barrier_F_line_upper (hF : IsLHSCBarrier K F ϑ) {u v : E} {T : ℝ}
    (hseg : ∀ t ∈ Set.Icc 0 T, u + t • v ∈ interior K) (hrT : localNorm F u v * T < 1) :
    ∀ t ∈ Set.Icc 0 T, F (u + t • v) ≤
      F u + t * inner ℝ (gradient F u) v + varpiStar (t * localNorm F u v) := by
  intro t₀ ht₀
  rcases eq_or_ne v 0 with rfl | hv
  · simp [localNorm_zero_right, varpiStar_zero]
  have hT0 : 0 ≤ T := ht₀.1.trans ht₀.2
  have hu : u ∈ interior K := by simpa using hseg 0 ⟨le_rfl, hT0⟩
  set r := localNorm F u v with hr
  set c := inner ℝ (gradient F u) v with hc
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hT : ∀ t ∈ Set.Icc 0 T, t * r < 1 := fun t ht => by nlinarith [ht.2, ht.1]
  have hr2 : r ^ 2 = hess F u v := localNorm_sq hF hu v
  have hg' : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => F u + s * c + varpiStar (s * r))
      (c + (-r + r / (1 - t * r))) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => F u + s * c) c t := by
      simpa using ((hasDerivAt_id t).mul_const c).const_add (F u)
    exact h1.add (hasDerivAt_varpiStar_line (hT t ht))
  have hg'' : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => c + (-r + r / (1 - s * r)))
      (r ^ 2 / (1 - t * r) ^ 2) t := by
    intro t ht
    have := (hasDerivAt_r_div_line (hT t ht)).const_add (c - r)
    convert this using 1
    ext s; ring
  exact comparison2 (f := fun s => F (u + s • v)) (g := fun s => F u + s * c + varpiStar (s * r))
    (f' := fun s => inner ℝ (gradient F (u + s • v)) v)
    (g' := fun s => c + (-r + r / (1 - s * r)))
    (f'' := fun s => hess F (u + s • v) v) (g'' := fun s => r ^ 2 / (1 - s * r) ^ 2)
    (fun t ht => hasDerivAt_line_F isOpen_interior hF.contDiff (hseg t ht)) hg'
    (fun t ht => hasDerivAt_line_grad isOpen_interior hF.contDiff v (hseg t ht)) hg''
    (fun t ht => by
      have := barrier_line_upper hF hv hseg hrT t (Set.Ico_subset_Icc_self ht)
      rwa [← hr2] at this)
    (by simp [varpiStar_zero])
    (by simp only [zero_smul, add_zero, zero_mul, sub_zero, div_one, neg_add_cancel]; exact le_rfl)
    t₀ ht₀

/-- The segment `[u, u + v]` stays in `int K` when `‖v‖_u < 1`. -/
lemma dikin_segment (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (hv : localNorm F u v < 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • v ∈ interior K := by
  by_contra hcon
  simp only [not_forall] at hcon
  set S := {t ∈ Set.Icc (0 : ℝ) 1 | u + t • v ∉ interior K} with hS
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hn⟩ := hcon; exact ⟨t, ht, hn⟩
  have hScl : IsClosed S := by
    have : S = Set.Icc (0 : ℝ) 1 ∩ (fun t : ℝ => u + t • v) ⁻¹' (interior K)ᶜ := rfl
    rw [this]
    exact isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage (by fun_prop))
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set ts := sInf S with hts
  have htsS : ts ∈ S := hScl.csInf_mem hSne hSbdd
  have hbefore : ∀ t ∈ Set.Ico 0 ts, u + t • v ∈ interior K := by
    intro t ht
    by_contra hn
    have : t ∈ S := ⟨⟨ht.1, (ht.2.le.trans htsS.1.2)⟩, hn⟩
    exact absurd (csInf_le hSbdd this) (not_le.2 ht.2)
  have hts0 : 0 < ts := by
    rcases htsS.1.1.lt_or_eq with h | h
    · exact h
    · exfalso; have := htsS.2; rw [← h] at this; simp at this; exact this hu
  -- the end point is on the frontier
  set p := u + ts • v with hp
  have hlim : Tendsto (fun t : ℝ => u + t • v) (𝓝[<] ts) (𝓝 p) :=
    ((by fun_prop : Continuous fun t : ℝ => u + t • v).tendsto ts).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] ts, t ∈ Set.Ioo 0 ts := Ioo_mem_nhdsLT hts0
  have hev' : ∀ᶠ t in 𝓝[<] ts, u + t • v ∈ interior K :=
    hev.mono fun t ht => hbefore t ⟨ht.1.le, ht.2⟩
  have hpK : p ∈ K := hK.1.mem_of_tendsto hlim (hev'.mono fun _ h => interior_subset h)
  have hpF : p ∈ frontier K := ⟨subset_closure hpK, htsS.2⟩
  have htend : Tendsto (fun t : ℝ => F (u + t • v)) (𝓝[<] ts) atTop :=
    (hF.tendsto p hpF).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hev'⟩)
  -- but `F` stays bounded along the segment
  set M := F u + |inner ℝ (gradient F u) v| + varpiStar (localNorm F u v)
  have hbound : ∀ t ∈ Set.Ioo 0 ts, F (u + t • v) ≤ M := by
    intro t ht
    have hseg : ∀ s ∈ Set.Icc 0 t, u + s • v ∈ interior K :=
      fun s hs => hbefore s ⟨hs.1, hs.2.trans_lt ht.2⟩
    have ht1 : t ≤ 1 := (ht.2.le.trans htsS.1.2)
    have hr0 : 0 ≤ localNorm F u v := Real.sqrt_nonneg _
    have h := barrier_F_line_upper hF hseg (by nlinarith) t ⟨ht.1.le, le_rfl⟩
    have h1 : t * inner ℝ (gradient F u) v ≤ |inner ℝ (gradient F u) v| := by
      calc t * inner ℝ (gradient F u) v ≤ |t * inner ℝ (gradient F u) v| := le_abs_self _
        _ = t * |inner ℝ (gradient F u) v| := by rw [abs_mul, abs_of_pos ht.1]
        _ ≤ 1 * |inner ℝ (gradient F u) v| := by gcongr
        _ = _ := one_mul _
    have h2 : varpiStar (t * localNorm F u v) ≤ varpiStar (localNorm F u v) :=
      varpiStar_mono (mul_nonneg ht.1.le hr0) (by nlinarith) hv
    linarith
  obtain ⟨t, ht1, ht2⟩ := ((htend.eventually_gt_atTop M).and hev).exists
  exact absurd (hbound t ht2) (not_le.2 ht1)

/-- The two-sided Hessian comparison of the Dikin ellipsoid. -/
lemma dikin_hess (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (hv : localNorm F u v < 1) (z : E) :
    (1 - localNorm F u v) ^ 2 * hess F u z ≤ hess F (u + v) z ∧
      hess F (u + v) z ≤ hess F u z / (1 - localNorm F u v) ^ 2 := by
  have hseg := dikin_segment hK hF hu hv
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hess_zero_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [localNorm_zero_right]
  set r := localNorm F u v with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hT : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * r < 1 := fun t ht => by nlinarith [ht.2, ht.1]
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * r := fun t ht => by linarith [hT t ht]
  set ψ : ℝ → ℝ := fun t => hess F (u + t • v) z with hψ
  have hψpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ψ t := fun t ht => barrier_hess_pos hF (hseg t ht) hz
  have hψd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (inner ℝ (third F (u + t • v) v z) z) t :=
    fun t ht => hasDerivAt_line_hess isOpen_interior hF.contDiff z z (hseg t ht)
  have hupper := barrier_line_upper hF hv0 (T := 1) hseg (by rw [mul_one]; exact hv)
  have hr2 : hess F u v = r ^ 2 := (localNorm_sq hF hu v).symm
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |inner ℝ (third F (u + t • v) v z) z| ≤ 2 * (r / (1 - t * r)) * ψ t := by
    intro t ht
    have h1 := barrier_third_bound hF (hseg t ht) v z
    have h2 : localNorm F (u + t • v) v ≤ r / (1 - t * r) := by
      rw [localNorm_eq_sqrt_hess]
      have h3 := hupper t ht
      rw [hr2, ← div_pow] at h3
      calc Real.sqrt (hess F (u + t • v) v) ≤ Real.sqrt ((r / (1 - t * r)) ^ 2) :=
            Real.sqrt_le_sqrt h3
        _ = r / (1 - t * r) := Real.sqrt_sq (div_nonneg hr0 (hden t ht).le)
    calc |inner ℝ (third F (u + t • v) v z) z|
        ≤ 2 * localNorm F (u + t • v) v * hess F (u + t • v) z := h1
      _ ≤ 2 * (r / (1 - t * r)) * ψ t := by
          have := barrier_hess_nonneg hF (hseg t ht) z
          gcongr
  -- logarithmic comparison
  have hLd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => Real.log (ψ s))
      (inner ℝ (third F (u + t • v) v z) z / ψ t) t :=
    fun t ht => (hψd t ht).log (hψpos t ht).ne'
  have hld : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => Real.log (1 - s * r))
      (-r / (1 - t * r)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 - s * r) (-r) t := by
      simpa using ((hasDerivAt_id t).mul_const r).const_sub 1
    exact h1.log (hden t ht).ne'
  have hratio : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |inner ℝ (third F (u + t • v) v z) z / ψ t| ≤ 2 * (r / (1 - t * r)) := by
    intro t ht
    rw [abs_div, abs_of_pos (hψpos t ht), div_le_iff₀ (hψpos t ht)]
    exact hbd t ht
  have hlow := comparison (f := fun s => Real.log (ψ 0) + 2 * Real.log (1 - s * r))
    (g := fun s => Real.log (ψ s)) (f' := fun t => 2 * (-r / (1 - t * r)))
    (g' := fun t => inner ℝ (third F (u + t • v) v z) z / ψ t) (a := 0) (b := 1)
    (continuousOn_of_hasDerivAt fun t ht => ((hld t ht).const_mul 2).const_add _)
    (continuousOn_of_hasDerivAt hLd)
    (fun t ht => ((hld t (Set.Ico_subset_Icc_self ht)).const_mul 2).const_add _)
    (fun t ht => hLd t (Set.Ico_subset_Icc_self ht))
    (fun t ht => by
      have := (abs_le.1 (hratio t (Set.Ico_subset_Icc_self ht))).1
      linarith [show 2 * (-r / (1 - t * r)) = -(2 * (r / (1 - t * r))) by ring])
    (by simp) 1 ⟨zero_le_one, le_rfl⟩
  have hup := comparison (f := fun s => Real.log (ψ s))
    (g := fun s => Real.log (ψ 0) - 2 * Real.log (1 - s * r))
    (f' := fun t => inner ℝ (third F (u + t • v) v z) z / ψ t)
    (g' := fun t => -(2 * (-r / (1 - t * r)))) (a := 0) (b := 1)
    (continuousOn_of_hasDerivAt hLd)
    (continuousOn_of_hasDerivAt fun t ht => ((hld t ht).const_mul 2).const_sub _)
    (fun t ht => hLd t (Set.Ico_subset_Icc_self ht))
    (fun t ht => ((hld t (Set.Ico_subset_Icc_self ht)).const_mul 2).const_sub _)
    (fun t ht => by
      have := (abs_le.1 (hratio t (Set.Ico_subset_Icc_self ht))).2
      linarith [show -(2 * (-r / (1 - t * r))) = 2 * (r / (1 - t * r)) by ring])
    (by simp) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at hlow hup
  have hψ0 : ψ 0 = hess F u z := by simp [hψ]
  have hψ1 : ψ 1 = hess F (u + v) z := by simp [hψ]
  have h1r : 0 < 1 - r := by linarith [hT 1 ⟨zero_le_one, le_rfl⟩]
  have hp0 := hψpos 0 ⟨le_rfl, zero_le_one⟩
  have hp1 := hψpos 1 ⟨zero_le_one, le_rfl⟩
  simp only [hψ0, hψ1] at hp0 hp1 hlow hup
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hp1, Real.log_mul (by positivity) hp0.ne',
      Real.log_pow]
    push_cast
    linarith
  · rw [← Real.log_le_log_iff hp1 (by positivity), Real.log_div hp0.ne' (by positivity),
      Real.log_pow]
    push_cast
    linarith

/-- **Theorem `t:facts` (a): the Dikin ellipsoid.**  If `‖v‖_u = r < 1`, then `u + v ∈ int K` and
`(1 - r)² ∇²F(u) ⪯ ∇²F(u + v) ⪯ (1 - r)⁻² ∇²F(u)`; consequently the local norms and the dual
local norms at `u + v` are within the factors `1 - r` and `(1 - r)⁻¹` of those at `u`. -/
theorem barrier_dikin (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (hv : localNorm F u v < 1) :
    u + v ∈ interior K ∧
      (∀ z, (1 - localNorm F u v) ^ 2 * hess F u z ≤ hess F (u + v) z ∧
        hess F (u + v) z ≤ hess F u z / (1 - localNorm F u v) ^ 2) ∧
      (∀ z, (1 - localNorm F u v) * localNorm F u z ≤ localNorm F (u + v) z ∧
        localNorm F (u + v) z ≤ localNorm F u z / (1 - localNorm F u v)) ∧
      ∀ w, (1 - localNorm F u v) * dualLocalNorm F u w ≤ dualLocalNorm F (u + v) w ∧
        dualLocalNorm F (u + v) w ≤ dualLocalNorm F u w / (1 - localNorm F u v) := by
  have huv : u + v ∈ interior K := by simpa using dikin_segment hK hF hu hv 1 ⟨zero_le_one, le_rfl⟩
  have hH := dikin_hess hK hF hu hv
  set r := localNorm F u v with hr
  have h1r : 0 < 1 - r := by linarith
  refine ⟨huv, hH, fun z => ⟨?_, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · rw [localNorm_eq_sqrt_hess, localNorm_eq_sqrt_hess, ← Real.sqrt_sq h1r.le,
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hH z).1
  · rw [localNorm_eq_sqrt_hess, localNorm_eq_sqrt_hess]
    calc Real.sqrt (hess F (u + v) z) ≤ Real.sqrt (hess F u z / (1 - r) ^ 2) :=
          Real.sqrt_le_sqrt (hH z).2
      _ = Real.sqrt (hess F u z) / (1 - r) := by
          rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h1r.le]
  · have := wDualNorm_le_of_le (barrier_hessOp_posDef hF huv) (barrier_hessOp_posDef hF hu) h1r
      (fun z => by
        have := (hH z).2
        rw [le_div_iff₀ (by positivity)] at this
        show (1 - r) ^ 2 * hess F (u + v) z ≤ hess F u z
        linarith [mul_comm (hess F (u + v) z) ((1 - r) ^ 2)]) w
    unfold dualLocalNorm
    rw [le_div_iff₀ h1r] at this
    linarith [mul_comm (wDualNorm (hessOp F u) w) (1 - r)]
  · exact wDualNorm_le_of_le (barrier_hessOp_posDef hF hu) (barrier_hessOp_posDef hF huv) h1r
      (fun z => (hH z).1) w

/-- `τ ∇F(τ u) = ∇F(u)` for `τ > 0`. -/
lemma barrier_grad_homog (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u : E}
    (hu : u ∈ interior K) {τ : ℝ} (hτ : 0 < τ) (w : E) :
    τ * inner ℝ (gradient F (τ • u)) w = inner ℝ (gradient F u) w := by
  have hU : IsOpen (interior K) := isOpen_interior
  have hτu : τ • u + (0 : ℝ) • (τ • w) ∈ interior K := by
    simpa using hK.smul_mem_interior hu hτ
  have hA := hasDerivAt_line_F hU hF.contDiff hτu
  have hB := (hasDerivAt_line_F hU hF.contDiff (y := u) (v := w) (t := 0)
    (by simpa using hu)).sub_const (ϑ * Real.log τ)
  have hev : (fun s : ℝ => F (τ • u + s • (τ • w))) =ᶠ[𝓝 0]
      fun s => F (u + s • w) - ϑ * Real.log τ := by
    obtain ⟨δ, hδ, hseg⟩ := exists_line_mem hU hu w
    have : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
    filter_upwards [this] with s hs
    have hmem := hseg s ⟨hs.1.le, hs.2.le⟩
    rw [← hF.homog _ hmem τ hτ, smul_add, smul_comm τ s w]
  have := hA.unique (hB.congr_of_eventuallyEq hev)
  simp only [zero_smul, add_zero, real_inner_smul_right] at this
  exact this

/-- **Theorem `t:facts` (b): logarithmic homogeneity.**  `∇²F(u) u = -∇F(u)` and `⟨∇F(u), u⟩ = -ϑ`;
consequently `‖∇F(u)‖*_u = ‖u‖_u = √ϑ`. -/
theorem barrier_homogeneity (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u : E}
    (hu : u ∈ interior K) :
    hessOp F u u = -gradient F u ∧ inner ℝ (gradient F u) u = -ϑ ∧
      dualLocalNorm F u (gradient F u) = Real.sqrt ϑ ∧ localNorm F u u = Real.sqrt ϑ := by
  have hU : IsOpen (interior K) := isOpen_interior
  have hu1 : (0 : E) + (1 : ℝ) • u ∈ interior K := by simpa using hu
  have hpos : ∀ᶠ τ in 𝓝 (1 : ℝ), 0 < τ := lt_mem_nhds one_pos
  -- `⟨∇F(u), u⟩ = -ϑ`
  have h2 : inner ℝ (gradient F u) u = -ϑ := by
    have hA := hasDerivAt_line_F hU hF.contDiff hu1
    have hB : HasDerivAt (fun τ : ℝ => F u - ϑ * Real.log τ) (-(ϑ * 1⁻¹)) 1 := by
      simpa using ((Real.hasDerivAt_log one_ne_zero).const_mul ϑ).const_sub (F u)
    have hev : (fun τ : ℝ => F ((0 : E) + τ • u)) =ᶠ[𝓝 1] fun τ => F u - ϑ * Real.log τ := by
      filter_upwards [hpos] with τ hτ
      rw [zero_add, hF.homog u hu τ hτ]
    have := hA.unique (hB.congr_of_eventuallyEq hev)
    simpa using this
  -- `∇²F(u) u = -∇F(u)`
  have h1 : hessOp F u u = -gradient F u := by
    apply ext_inner_right ℝ
    intro w
    have hA := hasDerivAt_line_grad hU hF.contDiff (y := 0) (v := u) w hu1
    have hB : HasDerivAt (fun τ : ℝ => τ⁻¹ * inner ℝ (gradient F u) w)
        (-(1 ^ 2)⁻¹ * inner ℝ (gradient F u) w) 1 :=
      (hasDerivAt_inv one_ne_zero).mul_const _
    have hev : (fun τ : ℝ => inner ℝ (gradient F ((0 : E) + τ • u)) w) =ᶠ[𝓝 1]
        fun τ => τ⁻¹ * inner ℝ (gradient F u) w := by
      filter_upwards [hpos] with τ hτ
      rw [zero_add, ← barrier_grad_homog hK hF hu hτ w, ← mul_assoc, inv_mul_cancel₀ hτ.ne',
        one_mul]
    have := hA.unique (hB.congr_of_eventuallyEq hev)
    simp only [zero_add, one_smul] at this
    rw [this, inner_neg_left]
    ring
  have h4 : localNorm F u u = Real.sqrt ϑ := by
    rw [localNorm_eq_sqrt_hess]
    unfold hess
    rw [h1, inner_neg_left, h2, neg_neg]
  refine ⟨h1, h2, ?_, h4⟩
  have hW := barrier_hessOp_posDef hF hu
  have : gradient F u = hessOp F u (-u) := by rw [map_neg, h1, neg_neg]
  unfold dualLocalNorm
  rw [this, wDualNorm_apply hW, wNorm_neg]
  exact h4

lemma localNorm_smul (F : E → ℝ) (u : E) (t : ℝ) (v : E) :
    localNorm F u (t • v) = |t| * localNorm F u v := wNorm_smul _ t v

/-- The tangent inequality `F(x + d) ≥ F(x) + ⟨∇F(x), d⟩` along a segment in `int K`. -/
lemma barrier_tangent (hF : IsLHSCBarrier K F ϑ) {x d : E}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ interior K) :
    F x + inner ℝ (gradient F x) d ≤ F (x + d) := by
  have := comparison2 (f := fun t => F x + t * inner ℝ (gradient F x) d)
    (g := fun t => F (x + t • d)) (f' := fun _ => inner ℝ (gradient F x) d)
    (g' := fun t => inner ℝ (gradient F (x + t • d)) d) (f'' := fun _ => 0)
    (g'' := fun t => hess F (x + t • d) d) (a := 0) (b := 1)
    (fun t _ => by simpa using ((hasDerivAt_id t).mul_const (inner ℝ (gradient F x) d)).const_add (F x))
    (fun t ht => hasDerivAt_line_F isOpen_interior hF.contDiff (hseg t ht))
    (fun t _ => hasDerivAt_const t _)
    (fun t ht => hasDerivAt_line_grad isOpen_interior hF.contDiff d (hseg t ht))
    (fun t ht => barrier_hess_nonneg hF (hseg t (Set.Ico_subset_Icc_self ht)) d)
    (by simp) (by simp) 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

/-- `ϑ ≥ 0`. -/
lemma barrier_param_nonneg (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {x : E}
    (hx : x ∈ interior K) : 0 ≤ ϑ := by
  obtain ⟨h1, h2, -, -⟩ := barrier_homogeneity hK hF hx
  have := barrier_hess_nonneg hF hx x
  unfold hess at this
  rw [h1, inner_neg_left, h2] at this
  linarith

/-- `⟨∇F(x), y⟩ ≤ 0` for `x ∈ int K` and `y ∈ K`. -/
lemma barrier_grad_nonpos (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {x y : E}
    (hx : x ∈ interior K) (hy : y ∈ K) : inner ℝ (gradient F x) y ≤ 0 := by
  have hϑ := barrier_param_nonneg hK hF hx
  have key : ∀ y ∈ interior K, inner ℝ (gradient F x) y ≤ 0 := by
    intro y hy
    by_contra hcon
    have hc : 0 < inner ℝ (gradient F x) y := lt_of_not_ge hcon
    set c := inner ℝ (gradient F x) y
    -- `F` is bounded above on the segment `[y, y + x]`
    have hsegy : ∀ s ∈ Set.Icc (0 : ℝ) 1, y + s • x ∈ interior K :=
      fun s hs => hK.line_mem_interior hy (interior_subset hx) hs.1
    have hcont : ContinuousOn (fun s : ℝ => F (y + s • x)) (Set.Icc 0 1) :=
      hF.contDiff.continuousOn.comp (by fun_prop) hsegy
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    -- for `t ≥ 1`, `F(x + t y) = F(t⁻¹ x + y) - ϑ log t ≤ M`
    have hup : ∀ t : ℝ, 1 ≤ t → F (x + t • y) ≤ M := by
      intro t ht
      have ht0 : 0 < t := by linarith
      have hmem : t⁻¹ • x + y ∈ interior K := by
        rw [add_comm]; exact hsegy t⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ ht⟩
      have heq : x + t • y = t • (t⁻¹ • x + y) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      rw [heq, hF.homog _ hmem t ht0]
      have h1 : F (t⁻¹ • x + y) ≤ M := by
        have := hM t⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ ht⟩
        rw [Real.norm_eq_abs] at this
        rw [add_comm]; exact (le_abs_self _).trans this
      have h2 : 0 ≤ ϑ * Real.log t := mul_nonneg hϑ (Real.log_nonneg ht)
      linarith
    -- the tangent inequality forces linear growth
    set t := max 1 ((M - F x) / c + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htan := barrier_tangent hF (x := x) (d := t • y)
      (fun s hs => by
        rw [smul_smul]
        exact hK.line_mem_interior hx (interior_subset hy) (mul_nonneg hs.1 (by linarith)))
    rw [real_inner_smul_right] at htan
    have hbig : M < F x + t * c := by
      have : (M - F x) / c + 1 ≤ t := le_max_right _ _
      have h3 : (M - F x) / c * c = M - F x := div_mul_cancel₀ _ hc.ne'
      nlinarith
    linarith [hup t ht1]
  -- extend from the interior to the cone
  have hcl : K ⊆ closure (interior K) := by
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2.2.1, hK.1.closure_eq]
  have hclosed : IsClosed {z : E | inner ℝ (gradient F x) z ≤ 0} :=
    isClosed_le (by fun_prop) continuous_const
  exact closure_minimal key hclosed (hcl hy)

/-- `‖y‖_x ≤ -⟨∇F(x), y⟩` for `x ∈ int K` and `y ∈ K`. -/
lemma barrier_localNorm_le (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {x y : E}
    (hx : x ∈ interior K) (hy : y ∈ K) : localNorm F x y ≤ -inner ℝ (gradient F x) y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [localNorm_zero_right]
  set r := localNorm F x y with hr
  set a := -inner ℝ (gradient F x) y with ha
  have hr0 : 0 < r := localNorm_pos hF hx hy0
  have ha0 : 0 ≤ a := by rw [ha]; linarith [barrier_grad_nonpos hK hF hx hy]
  by_contra hcon
  have har : a < r := lt_of_not_ge hcon
  set T := a / (r * (r - a)) + 1 with hT
  have hT0 : 0 < T := by have : 0 ≤ a / (r * (r - a)) := by
                            apply div_nonneg ha0; nlinarith
                         linarith
  have hseg : ∀ t ∈ Set.Icc 0 T, x + t • y ∈ interior K :=
    fun t ht => hK.line_mem_interior hx hy ht.1
  have hpos : ∀ t ∈ Set.Icc 0 T, 0 < 1 + t * r := fun t ht => by nlinarith [ht.1]
  have hr2 : hess F x y = r ^ 2 := (localNorm_sq hF hx y).symm
  have hcomp := comparison (f := fun t => -a + (r - r / (1 + t * r)))
    (g := fun t => inner ℝ (gradient F (x + t • y)) y) (f' := fun t => r ^ 2 / (1 + t * r) ^ 2)
    (g' := fun t => hess F (x + t • y) y) (a := 0) (b := T)
    (continuousOn_of_hasDerivAt fun t ht => (hasDerivAt_r_div_line' (hpos t ht)).const_add (-a))
    (continuousOn_of_hasDerivAt fun t ht =>
      hasDerivAt_line_grad isOpen_interior hF.contDiff y (hseg t ht))
    (fun t ht => (hasDerivAt_r_div_line' (hpos t (Set.Ico_subset_Icc_self ht))).const_add (-a))
    (fun t ht => hasDerivAt_line_grad isOpen_interior hF.contDiff y
      (hseg t (Set.Ico_subset_Icc_self ht)))
    (fun t ht => by
      have := barrier_line_lower hF hy0 hseg t (Set.Ico_subset_Icc_self ht)
      rwa [hr2] at this)
    (by simp [ha]) T ⟨hT0.le, le_rfl⟩
  have hnp := barrier_grad_nonpos hK hF (hseg T ⟨hT0.le, le_rfl⟩) hy
  -- `a ≥ r T r / (1 + T r)`, which contradicts the choice of `T`
  have h1 : r - r / (1 + T * r) ≤ a := by linarith
  have h2 : r - r / (1 + T * r) = T * r ^ 2 / (1 + T * r) := by
    field_simp; ring
  rw [h2, div_le_iff₀ (hpos T ⟨hT0.le, le_rfl⟩)] at h1
  have h3 : a / (r * (r - a)) * (r * (r - a)) = a := div_mul_cancel₀ _ (by nlinarith)
  nlinarith

/-- **Theorem `t:facts` (c): the dual cone.**  `-∇F(u) ∈ int K*`, and every `w` with
`‖w + ∇F(u)‖*_u < 1` lies in `int K*`. -/
theorem barrier_dual_interior (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u : E}
    (hu : u ∈ interior K) :
    -gradient F u ∈ interior (dualCone K) ∧
      ∀ w, dualLocalNorm F u (w + gradient F u) < 1 → w ∈ interior (dualCone K) := by
  have hW := barrier_hessOp_posDef hF hu
  have main : ∀ w, dualLocalNorm F u (w + gradient F u) < 1 → w ∈ interior (dualCone K) := by
    intro w hw
    set δ := dualLocalNorm F u (w + gradient F u)
    have hδ0 : 0 ≤ δ := wDualNorm_nonneg hW _
    obtain ⟨C, hC, hCn⟩ := hW.norm_le_wNorm
    have hlow : ∀ y ∈ K, (1 - δ) / C * ‖y‖ ≤ inner ℝ w y := by
      intro y hy
      have h1 := abs_inner_le_wDualNorm_mul hW (w + gradient F u) y
      have h2 := barrier_localNorm_le hK hF hu hy
      have h3 := hCn y
      rw [inner_add_left] at h1
      have h4 : (1 - δ) * localNorm F u y ≤ inner ℝ w y := by
        have := (abs_le.1 h1).1
        change -(δ * localNorm F u y) ≤ _ at this
        nlinarith
      have h5 : (1 - δ) / C * ‖y‖ ≤ (1 - δ) * localNorm F u y := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC]
        have : 0 ≤ 1 - δ := by linarith
        have h3' : ‖y‖ ≤ C * localNorm F u y := h3
        nlinarith [mul_le_mul_of_nonneg_left h3' this]
      linarith
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨(1 - δ) / C, div_pos (by linarith) hC, fun w' hw' => ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    have h1 := hlow y hy
    have h2 : |inner ℝ (w' - w) y| ≤ ‖w' - w‖ * ‖y‖ := abs_real_inner_le_norm _ _
    have h3 : inner ℝ w' y = inner ℝ w y + inner ℝ (w' - w) y := by
      rw [inner_sub_left]; ring
    have h4 : ‖w' - w‖ * ‖y‖ ≤ (1 - δ) / C * ‖y‖ :=
      mul_le_mul_of_nonneg_right hw'.le (norm_nonneg y)
    rw [h3]
    linarith [(abs_le.1 h2).1]
  refine ⟨main _ ?_, main⟩
  rw [neg_add_cancel]
  unfold dualLocalNorm
  rw [wDualNorm_zero hW]
  exact one_pos

/-- **Theorem `t:facts` (d): the gradient remainder.**  If `‖v‖_u = r < 1`, then
`‖∇F(u + v) - ∇F(u) - ∇²F(u) v‖*_u ≤ r² / (1 - r)`. -/
theorem barrier_gradient_remainder (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (hv : localNorm F u v < 1) :
    dualLocalNorm F u (gradient F (u + v) - gradient F u - hessOp F u v) ≤
      localNorm F u v ^ 2 / (1 - localNorm F u v) := by
  set r := localNorm F u v with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1r : 0 < 1 - r := by linarith
  have hseg := dikin_segment hK hF hu hv
  have hW := barrier_hessOp_posDef hF hu
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * r := fun t ht => by nlinarith [ht.2, ht.1]
  refine wDualNorm_le hW (div_nonneg (sq_nonneg r) h1r.le) fun w => ?_
  set c := wNorm (hessOp F u) w with hc
  have hc0 : 0 ≤ c := wNorm_nonneg _ _
  -- the bound on the derivative of the remainder
  have hS : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |inner ℝ (hessOp F (u + t • v) v - hessOp F u v) w| ≤ (1 / (1 - t * r) ^ 2 - 1) * r * c := by
    intro t ht
    have hloc : localNorm F u (t • v) = t * r := by rw [localNorm_smul, abs_of_nonneg ht.1]
    have hd := dikin_hess hK hF hu (v := t • v) (by rw [hloc]; nlinarith [ht.2, ht.1])
    rw [hloc] at hd
    have hp := hden t ht
    have hseg' : u + t • v ∈ interior K := hseg t ht
    have hsymm : ∀ x y : E, inner ℝ ((hessOp F (u + t • v) - hessOp F u) x) y =
        inner ℝ ((hessOp F (u + t • v) - hessOp F u) y) x := by
      intro x y
      simp only [sub_apply, inner_sub_left]
      rw [hessOp_symm' isOpen_interior hF.contDiff hseg' x y,
        hessOp_symm' isOpen_interior hF.contDiff hu x y]
    have hquad : ∀ x : E, |inner ℝ ((hessOp F (u + t • v) - hessOp F u) x) x| ≤
        (1 / (1 - t * r) ^ 2 - 1) * inner ℝ (hessOp F u x) x := by
      intro x
      have hx := hd x
      have hq0 : 0 ≤ hess F u x := barrier_hess_nonneg hF hu x
      simp only [sub_apply, inner_sub_left]
      change |hess F (u + t • v) x - hess F u x| ≤ (1 / (1 - t * r) ^ 2 - 1) * hess F u x
      have hx2 : hess F (u + t • v) x ≤ 1 / (1 - t * r) ^ 2 * hess F u x := by
        rw [one_div, inv_mul_eq_div]; exact hx.2
      have hkey : 1 - (1 - t * r) ^ 2 ≤ 1 / (1 - t * r) ^ 2 - 1 := by
        have hq : 0 < (1 - t * r) ^ 2 := by positivity
        have hq1 : (1 - t * r) ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 hr0, hp]
        rw [div_sub_one hq.ne', le_div_iff₀ hq]
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx2, mul_le_mul_of_nonneg_right hkey hq0]
    have := abs_inner_le_of_quad_le hW hsymm hquad v w
    simp only [sub_apply] at this
    have hrv : wNorm (hessOp F u) v = r := rfl
    rw [hrv] at this
    linarith
  -- comparison of the remainder with `c (t r)² / (1 - t r)`
  set e : ℝ → ℝ := fun t => inner ℝ (gradient F (u + t • v)) w - inner ℝ (gradient F u) w
    - t * inner ℝ (hessOp F u v) w
  have he : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e
      (inner ℝ (hessOp F (u + t • v) v - hessOp F u v) w) t := by
    intro t ht
    have h1 := (hasDerivAt_line_grad isOpen_interior hF.contDiff w (hseg t ht)).sub_const
      (inner ℝ (gradient F u) w)
    have h2 := h1.sub ((hasDerivAt_id t).mul_const (inner ℝ (hessOp F u v) w))
    convert h2 using 1
    · funext s; simp [e]
    · rw [inner_sub_left]; simp
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => c * ((s * r) ^ 2 / (1 - s * r)))
      ((1 / (1 - t * r) ^ 2 - 1) * r * c) t := by
    intro t ht
    have hp := hden t ht
    have h1 : HasDerivAt (fun s : ℝ => s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
    have h2 : HasDerivAt (fun s : ℝ => 1 - s * r) (-r) t := by simpa using h1.const_sub 1
    have h4 : HasDerivAt (fun s : ℝ => (s * r) ^ 2) (2 * (t * r) * r) t := by
      simpa using h1.fun_pow 2
    have h5 := (h4.div h2 hp.ne').const_mul c
    convert h5 using 1
    field_simp
    ring
  have hup := comparison (f := e) (g := fun s => c * ((s * r) ^ 2 / (1 - s * r)))
    (f' := fun t => inner ℝ (hessOp F (u + t • v) v - hessOp F u v) w)
    (g' := fun t => (1 / (1 - t * r) ^ 2 - 1) * r * c) (a := 0) (b := 1)
    (continuousOn_of_hasDerivAt he) (continuousOn_of_hasDerivAt hB)
    (fun t ht => he t (Set.Ico_subset_Icc_self ht)) (fun t ht => hB t (Set.Ico_subset_Icc_self ht))
    (fun t ht => (le_abs_self _).trans (hS t (Set.Ico_subset_Icc_self ht)))
    (by simp [e]) 1 ⟨zero_le_one, le_rfl⟩
  simp only [e, one_smul, one_mul] at hup
  rw [inner_sub_left, inner_sub_left]
  calc inner ℝ (gradient F (u + v)) w - inner ℝ (gradient F u) w - inner ℝ (hessOp F u v) w
      ≤ c * (r ^ 2 / (1 - r)) := hup
    _ = r ^ 2 / (1 - r) * wNorm (hessOp F u) w := by rw [hc]; ring

/-- **Theorem `t:facts` (e): the values.**  If `‖v‖_u = r < 1`, then
`F(u + v) ≤ F(u) + ⟨∇F(u), v⟩ + ϖ_*(r)`; and if `u + v ∈ int K`, with `r = ‖v‖_u` of any size, then
`F(u + v) ≥ F(u) + ⟨∇F(u), v⟩ + ϖ(r)`. -/
theorem barrier_value_bounds (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) :
    (localNorm F u v < 1 →
      F (u + v) ≤ F u + inner ℝ (gradient F u) v + varpiStar (localNorm F u v)) ∧
      (u + v ∈ interior K →
        F u + inner ℝ (gradient F u) v + varpi (localNorm F u v) ≤ F (u + v)) := by
  constructor
  · intro hv
    have := barrier_F_line_upper hF (T := 1) (dikin_segment hK hF hu hv)
      (by rw [mul_one]; exact hv) 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  · intro huv
    have hconv : Convex ℝ (interior K) := hK.2.1.interior
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • v ∈ interior K := by
      intro t ht
      have := hconv hu huv (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)
      convert this using 1
      module
    rcases eq_or_ne v 0 with rfl | hv
    · simp [localNorm_zero_right, varpi_zero]
    set r := localNorm F u v with hr
    set c := inner ℝ (gradient F u) v with hc
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + t * r := fun t ht => by nlinarith [ht.1]
    have hr2 : hess F u v = r ^ 2 := (localNorm_sq hF hu v).symm
    have hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => F u + s * c + varpi (s * r))
        (c + (r - r / (1 + t * r))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => F u + s * c) c t := by
        simpa using ((hasDerivAt_id t).mul_const c).const_add (F u)
      exact h1.add (hasDerivAt_varpi_line (hpos t ht))
    have hg'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => c + (r - r / (1 + s * r)))
        (r ^ 2 / (1 + t * r) ^ 2) t :=
      fun t ht => (hasDerivAt_r_div_line' (hpos t ht)).const_add c
    have := comparison2 (f := fun s => F u + s * c + varpi (s * r))
      (g := fun s => F (u + s • v)) (f' := fun s => c + (r - r / (1 + s * r)))
      (g' := fun s => inner ℝ (gradient F (u + s • v)) v)
      (f'' := fun s => r ^ 2 / (1 + s * r) ^ 2) (g'' := fun s => hess F (u + s • v) v)
      hg' (fun t ht => hasDerivAt_line_F isOpen_interior hF.contDiff (hseg t ht)) hg''
      (fun t ht => hasDerivAt_line_grad isOpen_interior hF.contDiff v (hseg t ht))
      (fun t ht => by
        have := barrier_line_lower hF hv (T := 1) hseg t (Set.Ico_subset_Icc_self ht)
        rwa [hr2] at this)
      (by simp [varpi_zero])
      (by simp only [zero_smul, add_zero, zero_mul, div_one, sub_self]; exact le_rfl)
      1 ⟨zero_le_one, le_rfl⟩
    simpa using this

/-- **Theorem `t:facts` (e), the bound on `ϖ_*`:** `ϖ_*(r) ≤ r²/2 + r³/(3(1 - r))` for `0 ≤ r < 1`.
-/
theorem varpiStar_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    varpiStar r ≤ r ^ 2 / 2 + r ^ 3 / (3 * (1 - r)) := by
  have hden : ∀ s ∈ Set.Icc 0 r, 0 < 1 - s := fun s hs => by linarith [hs.2]
  have hg : ∀ s ∈ Set.Icc 0 r, HasDerivAt (fun x => x ^ 2 / 2 + x ^ 3 / (3 * (1 - x)))
      (s + s ^ 2 * (3 - 2 * s) / (3 * (1 - s) ^ 2)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => 3 * (1 - x)) (-3) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).const_mul 3
    have h2 := ((hasDerivAt_pow 2 s).div_const 2).add
      ((hasDerivAt_pow 3 s).div h1 (by linarith [hden s hs]))
    convert h2 using 1
    have := hden s hs
    field_simp
    ring
  have hc := comparison (f := fun x => varpiStar (x * 1))
    (g := fun x => x ^ 2 / 2 + x ^ 3 / (3 * (1 - x)))
    (f' := fun s => -1 + 1 / (1 - s * 1))
    (g' := fun s => s + s ^ 2 * (3 - 2 * s) / (3 * (1 - s) ^ 2)) (a := 0) (b := r)
    (continuousOn_of_hasDerivAt fun s hs =>
      hasDerivAt_varpiStar_line (by nlinarith [hden s hs]))
    (continuousOn_of_hasDerivAt hg)
    (fun s hs => hasDerivAt_varpiStar_line (by nlinarith [hden s (Set.Ico_subset_Icc_self hs)]))
    (fun s hs => hg s (Set.Ico_subset_Icc_self hs))
    (fun s hs => by
      have h1 := hden s (Set.Ico_subset_Icc_self hs)
      have h0 := hs.1
      rw [mul_one]
      have key : s + s ^ 2 * (3 - 2 * s) / (3 * (1 - s) ^ 2) - (-1 + 1 / (1 - s)) =
          s ^ 3 / (3 * (1 - s) ^ 2) := by
        field_simp
        ring
      have : 0 ≤ s ^ 3 / (3 * (1 - s) ^ 2) := by positivity
      linarith)
    (by simp [varpiStar_zero]) r ⟨hr, le_rfl⟩
  simpa using hc

end IPM
