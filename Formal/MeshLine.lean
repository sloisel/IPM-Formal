module

public import Formal.MeshHigher
public import Formal.MeshOneDim

/-!
# Theorem `t:mesh1d`: one dimension

Parts (a) and (b): the limit `Λ*` of a regular one-dimensional problem is bounded independently
of the mesh, through Proposition `p:1d` and the Cauchy–Schwarz bound on `RH_θ(b)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

/-- Telescoping over `Fin (n + 1)`. -/
lemma fin_telescope {n : ℕ} (g : Fin (n + 2) → ℝ) :
    ∑ e : Fin (n + 1), (g e.succ - g e.castSucc) = g (Fin.last _) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => g i.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at h ⊢
    rw [h, Fin.succ_last]
    ring

/-- The `(v 0) e₀` form of a vector of `ℝ¹`. -/
lemma eq_smul_single_one (v : EuclideanSpace ℝ (Fin 1)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  fin_cases i
  simp

/-- In one dimension the quadratic form of the Hessian is `v₀² ∇²F(q)[e₀, e₀]`. -/
lemma hess_one_dim (F : EuclideanSpace ℝ (Fin 1) → ℝ) (q v : EuclideanSpace ℝ (Fin 1)) :
    hess F q v = v 0 ^ 2 * hess F q (EuclideanSpace.single 0 1) := by
  conv_lhs => rw [eq_smul_single_one v]
  simp only [hess, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

namespace Mesh1

variable (T : Mesh1)

lemma len_pos (e : Fin (T.K + 1)) : 0 < T.len e :=
  sub_pos.2 (T.mono Fin.castSucc_lt_succ)

lemma sum_len : ∑ e, T.len e = T.v (Fin.last _) - T.v 0 :=
  fin_telescope T.v

lemma vval_zero : T.vval 0 = 0 := by
  unfold vval
  simp

lemma vval_last : T.vval (Fin.last _) = 0 := by
  unfold vval
  simp

lemma slope_apply (e : Fin (T.K + 1)) (z : EuclideanSpace ℝ (Fin T.K)) :
    T.slope e z = (T.vval e.succ z - T.vval e.castSucc z) / T.len e := by
  simp [slope, div_eq_inv_mul]

/-- The gradients of the functions of `V_h⁰` have mean zero: `∑_e |e| ζ_e = 0`. -/
lemma sum_len_slope (z : EuclideanSpace ℝ (Fin T.K)) : ∑ e, T.len e * T.slope e z = 0 := by
  have h : ∀ e, T.len e * T.slope e z = T.vval e.succ z - T.vval e.castSucc z := fun e => by
    rw [slope_apply]
    field_simp [(T.len_pos e).ne']
  simp only [h]
  rw [fin_telescope (fun i => T.vval i z)]
  simp [vval_zero, vval_last]

/-- Every family `ζ` with `∑_e |e| ζ_e = 0` is the family of the gradients of a function of
`V_h⁰`. -/
lemma exists_slope (ζ : Fin (T.K + 1) → ℝ) (hζ : ∑ e, T.len e * ζ e = 0) :
    ∃ z : EuclideanSpace ℝ (Fin T.K), ∀ e, T.slope e z = ζ e := by
  let Y : Fin (T.K + 2) → ℝ := fun i =>
    ∑ e : Fin (T.K + 1), if (e : ℕ) < (i : ℕ) then T.len e * ζ e else 0
  refine ⟨WithLp.toLp 2 (fun j : Fin T.K => Y ⟨j + 1, by omega⟩), fun e => ?_⟩
  have hv : ∀ i, T.vval i (WithLp.toLp 2 (fun j : Fin T.K => Y ⟨j + 1, by omega⟩)) = Y i := by
    intro i
    unfold vval
    split_ifs with h
    · have hi : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (T.K + 2)) = i := Fin.ext (by simp; omega)
      simp only [EuclideanSpace.proj, PiLp.proj_apply, hi]
    · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · simp only [zero_apply, Y, h0, Nat.not_lt_zero, ite_false, Finset.sum_const_zero]
      · have hi : (i : ℕ) = T.K + 1 := by omega
        simp only [zero_apply, Y, hi]
        rw [← hζ]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [ite_eq_left (by omega)]
  rw [slope_apply, hv, hv]
  have hdiff : Y e.succ - Y e.castSucc = T.len e * ζ e := by
    simp only [Y, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      have : (e' : ℕ) ≠ e := fun h => he' (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | (exfalso; omega) | ring
    · simp
  rw [hdiff]
  field_simp [(T.len_pos e).ne']

/-- Every element carries the two nodes `2e` and `2e + 1`. -/
lemma card_elemOf (e : Fin (T.K + 1)) :
    (Finset.univ.filter fun k => T.elemOf k = e).card = 2 := by
  rw [Finset.card_eq_two]
  refine ⟨⟨2 * e, by omega⟩, ⟨2 * e + 1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, elemOf, Fin.ext_iff]
  omega

lemma elemOf_two_mul (e : Fin (T.K + 1)) : T.elemOf ⟨2 * e, by omega⟩ = e := by
  ext
  simp [elemOf]

/-- A sum over the nodes of a function of the element is twice the sum over the elements. -/
lemma sum_elemOf (g : Fin (T.K + 1) → ℝ) : ∑ k, g (T.elemOf k) = 2 * ∑ e, g e := by
  rw [← Finset.sum_fiberwise Finset.univ T.elemOf (fun k => g (T.elemOf k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2], Finset.sum_const,
    card_elemOf, nsmul_eq_mul]
  norm_num

variable {T}

lemma disc_grad {f : ℝ → ℝ} {yl yr : ℝ} {θe : Fin (T.K + 1) → ℝ}
    (k : Fin (2 * (T.K + 1))) (z : EuclideanSpace ℝ (Fin T.K)) :
    (T.disc f yl yr θe).grad k z = T.slope (T.elemOf k) z • EuclideanSpace.single 0 1 :=
  rfl

/-- The nodal gradient of the discretization. -/
lemma disc_nodalGrad {f : ℝ → ℝ} {yl yr : ℝ} {θe : Fin (T.K + 1) → ℝ}
    (x : (T.disc f yl yr θe).Var) (k : Fin (2 * (T.K + 1))) :
    (T.disc f yl yr θe).nodalGrad x k =
      EuclideanSpace.single 0 (T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) x.1) := by
  have h : (T.disc f yl yr θe).nodalGrad x k = EuclideanSpace.single 0 (T.bslope yl yr (T.elemOf k)) +
      T.slope (T.elemOf k) x.1 • EuclideanSpace.single 0 1 := rfl
  rw [h]
  ext i
  fin_cases i
  simp

end Mesh1

namespace OneDimProj

variable {m n : ℕ} {len : Fin m → ℝ} {elem : Fin n → Fin m} {θ : Fin m → ℝ} {S : Fin n → ℝ}

/-- **The reverse Hölder bound** of the proof of Theorem `t:mesh1d` (a): if `A_e = |e| E_e / θ_e`
with `m₋ ≤ E_e ≤ m₊`, then `RH_θ(b) ≤ (m₊/m₋) ((max_e |e|/θ_e) ∑_e θ_e / ∑_e |e|)^{1/2}`. -/
lemma RH_le (hm : 0 < m) (hlen : ∀ e, 0 < len e) (hθ : ∀ e, 0 < θ e) (hS : ∀ k, 0 < S k)
    (hne : ∀ e, (nodes elem e).Nonempty) {E : Fin m → ℝ} {m₁ m₂ : ℝ} (hm₁ : 0 < m₁)
    (hE : ∀ e, m₁ ≤ E e ∧ E e ≤ m₂) (hA : ∀ e, A elem S e = len e * E e / θ e) :
    (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) / Sb len elem θ S ≤
      m₂ / m₁ * Real.sqrt ((⨆ e, len e / θ e) * (∑ e, θ e) / ∑ e, len e) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hEpos : ∀ e, 0 < E e := fun e => lt_of_lt_of_le hm₁ (hE e).1
  have hm₂ : 0 < m₂ := lt_of_lt_of_le (hEpos ⟨0, hm⟩) (hE ⟨0, hm⟩).2
  obtain ⟨X, hX⟩ : ∃ X, X = ⨆ e, len e / θ e := ⟨_, rfl⟩
  have hXe : ∀ e, len e / θ e ≤ X := fun e =>
    hX ▸ le_ciSup (f := fun e => len e / θ e) (Finite.bddAbove_range _) e
  have hX0 : 0 < X := lt_of_lt_of_le (div_pos (hlen ⟨0, hm⟩) (hθ _)) (hXe _)
  obtain ⟨Λl, hΛl⟩ : ∃ Λl, Λl = ∑ e, len e := ⟨_, rfl⟩
  obtain ⟨Θs, hΘs⟩ : ∃ Θs, Θs = ∑ e, θ e := ⟨_, rfl⟩
  have hΛl0 : 0 < Λl := hΛl ▸ Finset.sum_pos (fun e _ => hlen e) Finset.univ_nonempty
  have hΘs0 : 0 < Θs := hΘs ▸ Finset.sum_pos (fun e _ => hθ e) Finset.univ_nonempty
  -- the pieces
  have hb2 : ∀ e, b len elem S e ^ 2 = len e * θ e / E e := fun e => by
    rw [b_sq hlen hS hne, hA]
    have := hlen e; have := hθ e; have := hEpos e
    field_simp
  have hb : ∀ e, b len elem S e = Real.sqrt (len e * θ e / E e) := fun e => by
    rw [← hb2, Real.sqrt_sq (b_pos hlen hS hne e).le]
  have hbθ : ∀ e, b len elem S e / θ e ≤ Real.sqrt X / Real.sqrt m₁ := fun e => by
    rw [← Real.sqrt_div' _ hm₁.le]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, hb2]
    have := hlen e; have := hθ e; have := hEpos e
    calc len e * θ e / E e / θ e ^ 2 = len e / θ e / E e := by field_simp
      _ ≤ len e / θ e / m₁ := div_le_div_of_nonneg_left (by positivity) hm₁ (hE e).1
      _ ≤ X / m₁ := div_le_div_of_nonneg_right (hXe e) hm₁.le
  have hsupb : (⨆ e, b len elem S e / θ e) ≤ Real.sqrt X / Real.sqrt m₁ :=
    ciSup_le hbθ
  have hsupb0 : 0 ≤ ⨆ e, b len elem S e / θ e :=
    le_trans (div_nonneg (b_pos hlen hS hne ⟨0, hm⟩).le (hθ _).le)
      (le_ciSup (f := fun e => b len elem S e / θ e) (Finite.bddAbove_range _) ⟨0, hm⟩)
  have hsumb : ∑ e, b len elem S e ≤ Real.sqrt Λl * Real.sqrt Θs / Real.sqrt m₁ := by
    have h1 : ∀ e, b len elem S e ≤ Real.sqrt (len e) * Real.sqrt (θ e) / Real.sqrt m₁ :=
      fun e => by
        rw [hb, ← Real.sqrt_mul (hlen e).le, ← Real.sqrt_div' _ hm₁.le]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
          (mul_pos (hlen e) (hθ e)).le hm₁ (hE e).1)
    have h2 : ∑ e, Real.sqrt (len e) * Real.sqrt (θ e) ≤ Real.sqrt Λl * Real.sqrt Θs := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => Real.sqrt (len e))
        (fun e => Real.sqrt (θ e))
      simp only [Real.sq_sqrt (hlen _).le, Real.sq_sqrt (hθ _).le] at this
      rw [← hΛl, ← hΘs] at this
      have h0 : 0 ≤ ∑ e, Real.sqrt (len e) * Real.sqrt (θ e) :=
        Finset.sum_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_mul hΛl0.le]
      exact Real.le_sqrt_of_sq_le this
    calc ∑ e, b len elem S e ≤ ∑ e, Real.sqrt (len e) * Real.sqrt (θ e) / Real.sqrt m₁ :=
          Finset.sum_le_sum fun e _ => h1 e
      _ = (∑ e, Real.sqrt (len e) * Real.sqrt (θ e)) / Real.sqrt m₁ := by
          rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hSb : Λl / m₂ ≤ Sb len elem θ S := by
    unfold Sb
    rw [hΛl, Finset.sum_div]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hb2]
    have := hlen e; have := hθ e; have := hEpos e
    rw [show len e * θ e / E e / θ e = len e / E e by field_simp]
    exact div_le_div_of_nonneg_left (hlen e).le (hEpos e) (hE e).2
  have hSbpos : 0 < Λl / m₂ := div_pos hΛl0 hm₂
  have hsumb0 : 0 ≤ ∑ e, b len elem S e :=
    Finset.sum_nonneg fun e _ => (b_pos hlen hS hne e).le
  have hnum : (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) ≤
      (Real.sqrt X / Real.sqrt m₁) * (Real.sqrt Λl * Real.sqrt Θs / Real.sqrt m₁) :=
    mul_le_mul hsupb hsumb hsumb0 (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) / Sb len elem θ S
      ≤ (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) / (Λl / m₂) :=
        div_le_div_of_nonneg_left (mul_nonneg hsupb0 hsumb0) hSbpos hSb
    _ ≤ (Real.sqrt X / Real.sqrt m₁) * (Real.sqrt Λl * Real.sqrt Θs / Real.sqrt m₁) /
          (Λl / m₂) := div_le_div_of_nonneg_right hnum hSbpos.le
    _ = m₂ / m₁ * Real.sqrt (X * Θs / Λl) := by
        rw [Real.sqrt_div' _ hΛl0.le, Real.sqrt_mul hX0.le]
        obtain ⟨sm, hsm⟩ : ∃ s, s = Real.sqrt m₁ := ⟨_, rfl⟩
        obtain ⟨sl, hsl⟩ : ∃ s, s = Real.sqrt Λl := ⟨_, rfl⟩
        have hm1 : m₁ = sm ^ 2 := by rw [hsm, Real.sq_sqrt hm₁.le]
        have hl1 : Λl = sl ^ 2 := by rw [hsl, Real.sq_sqrt hΛl0.le]
        have hsm0 : 0 < sm := hsm ▸ Real.sqrt_pos.2 hm₁
        have hsl0 : 0 < sl := hsl ▸ Real.sqrt_pos.2 hΛl0
        rw [← hsm, ← hsl, hm1, hl1]
        field_simp
    _ = _ := by rw [hX, hΘs, hΛl]

end OneDimProj

/-- `r ↦ (r)` as a vector of `ℝ¹` is continuous. -/
lemma continuous_single_one : Continuous (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) := by
  have : (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) r) =
      fun r => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext r
    ext i
    fin_cases i
    simp
  rw [this]
  fun_prop

set_option maxHeartbeats 800000 in
/-- **Theorem `t:mesh1d` (a) and (b).** -/
theorem one_dimension_mesh_ab (K0 : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ) (ϑ0 : ℝ) (f : ℝ → ℝ)
    {ξl ξr yl yr : ℝ} {R : Set ℝ} (hR : IsCompact R)
    (hRreg : ∀ r ∈ R, IsRegularGradient K0 F0 (EuclideanSpace.single 0 r)) {h₀ : ℝ}
    (hgrad : ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        ∀ k, (T.disc f yl yr θe).nodalGrad xs k 0 ∈ R) :
    let E2 : ℝ → ℝ := fun r =>
      hess (energy K0) (EuclideanSpace.single 0 r) (EuclideanSpace.single 0 1)
    let Q : ℝ := sSup (E2 '' R) / sInf (E2 '' R)
    ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        let D := T.disc f yl yr θe
        let κθ := (⨆ k, D.ω k / D.θ k) / (ξr - ξl)
        D.GradStabBound (D.wStar K0 xs) (Real.sqrt 2 * (1 + Real.sqrt κθ * Q)) ∧
        (1 ≤ T.K → ∀ c₀ > 0, c₀ * D.ωθ / (4 * (1 + Real.sqrt κθ * Q) ^ 2) ≤
          c₀ * D.ωθ / (D.gradStab (D.wStar K0 xs) * (1 + D.gradStab (D.wStar K0 xs)))) := by
  intro E2 Q T θe hl hr hlenh hP xs hxs
  dsimp only
  have hθ : ∀ k, 0 < (T.disc f yl yr θe).θ k := hP.θ_pos
  have hθe : ∀ e, 0 < θe e := fun e => by
    have h := hθ (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
    change 0 < θe (T.elemOf _) at h
    rwa [Mesh1.elemOf_two_mul] at h
  have hω : ∀ k, 0 < (T.disc f yl yr θe).ω k := fun k => by
    change 0 < T.len (T.elemOf k) / 2
    exact half_pos (T.len_pos _)
  have hθsum : ∑ e, θe e = 1 / 2 := by
    have h := hP.θ_sum
    change ∑ k, θe (T.elemOf k) = 1 at h
    rw [T.sum_elemOf] at h
    linarith
  have hlen0 : ∑ e, T.len e = ξr - ξl := by rw [T.sum_len, hl, hr]
  have hE := ((T.disc f yl yr θe).slackHyp hP hω).energyHyp
  -- the gradients of the solution
  obtain ⟨ζs, hζs⟩ : ∃ ζs : Fin (T.K + 1) → ℝ,
      ζs = fun e => T.bslope yl yr e + T.slope e xs.1 := ⟨_, rfl⟩
  have hng : ∀ k, (T.disc f yl yr θe).nodalGrad xs k =
      EuclideanSpace.single 0 (ζs (T.elemOf k)) := fun k => by
    rw [Mesh1.disc_nodalGrad, hζs]
  have hζR : ∀ e, ζs e ∈ R := fun e => by
    have h := hgrad T θe hl hr hlenh hP xs hxs (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
    rw [hng, Mesh1.elemOf_two_mul] at h
    simpa using h
  -- the values of `ℰ''` on `R`
  have hE2pos : ∀ r ∈ R, 0 < E2 r := fun r hr' =>
    (hRreg r hr').2 _ (by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
      simp at this)
  have hE2cont : ContinuousOn E2 R := by
    intro r hr'
    apply ContinuousAt.continuousWithinAt
    have h3 := hE.contDiffAt_energy (F0 := F0) (hRreg r hr')
    have hc := continuousAt_hessOp_of_contDiffAt h3
    exact ((hc.comp continuous_single_one.continuousAt).clm_apply continuousAt_const).inner
      continuousAt_const
  have hRne : R.Nonempty := ⟨_, hζR 0⟩
  have hcpt : IsCompact (E2 '' R) := hR.image_of_continuousOn hE2cont
  obtain ⟨r₀, hr₀R, hr₀⟩ := hR.exists_isMinOn hRne hE2cont
  have hm₁ : sInf (E2 '' R) = E2 r₀ :=
    IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hr₀R, by
      rintro _ ⟨r, hr', rfl⟩; exact hr₀ hr'⟩
  have hm₁pos : 0 < sInf (E2 '' R) := hm₁ ▸ hE2pos r₀ hr₀R
  have hEb : ∀ e, sInf (E2 '' R) ≤ E2 (ζs e) ∧ E2 (ζs e) ≤ sSup (E2 '' R) := fun e =>
    ⟨csInf_le hcpt.bddBelow (Set.mem_image_of_mem _ (hζR e)),
      le_csSup hcpt.bddAbove (Set.mem_image_of_mem _ (hζR e))⟩
  -- the node weights
  obtain ⟨S, hS⟩ : ∃ S : Fin (2 * (T.K + 1)) → ℝ, S = fun k =>
      (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k * E2 (ζs (T.elemOf k)) := ⟨_, rfl⟩
  have hSpos : ∀ k, 0 < S k := fun k => by
    rw [hS]
    exact mul_pos (div_pos (hω k) (hθ k)) (hE2pos _ (hζR _))
  have hW : ∀ k v, (T.disc f yl yr θe).wStar K0 xs k v = S k * v 0 ^ 2 := fun k v => by
    simp only [Discretization.wStar, hng, hS]
    rw [hess_one_dim]
    ring
  have hne : ∀ e, (OneDimProj.nodes T.elemOf e).Nonempty := fun e =>
    Finset.card_pos.1 (by rw [OneDimProj.nodes, T.card_elemOf]; norm_num)
  have hcard : ∀ e, (OneDimProj.nodes T.elemOf e).card ≤ 2 := fun e => by
    rw [OneDimProj.nodes, T.card_elemOf]
  have hA : ∀ e, OneDimProj.A T.elemOf S e = T.len e * E2 (ζs e) / θe e := fun e => by
    have hc : ∀ k ∈ OneDimProj.nodes T.elemOf e, S k = T.len e / 2 / θe e * E2 (ζs e) := by
      intro k hk
      have hke : T.elemOf k = e := (Finset.mem_filter.1 hk).2
      rw [hS]
      change T.len (T.elemOf k) / 2 / θe (T.elemOf k) * E2 (ζs (T.elemOf k)) = _
      rw [hke]
    unfold OneDimProj.A
    rw [Finset.sum_congr rfl hc, Finset.sum_const, OneDimProj.nodes, T.card_elemOf, nsmul_eq_mul]
    have := hθe e
    field_simp
    ring
  -- the constant `RH_θ(b)`
  obtain ⟨RH, hRH⟩ : ∃ RH, RH = (⨆ e, OneDimProj.b T.len T.elemOf S e / θe e) *
      (∑ e, OneDimProj.b T.len T.elemOf S e) / OneDimProj.Sb T.len T.elemOf θe S := ⟨_, rfl⟩
  have hRHle : RH ≤ Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) /
      (ξr - ξl)) * Q := by
    have h := OneDimProj.RH_le (Nat.succ_pos _) T.len_pos hθe hSpos hne hm₁pos hEb hA
    rw [← hRH] at h
    refine h.trans (le_of_eq ?_)
    have hsup : (⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) =
        1 / 2 * ⨆ e, T.len e / θe e := by
      have hsurj : Function.Surjective T.elemOf := fun e => ⟨_, T.elemOf_two_mul e⟩
      change (⨆ k, T.len (T.elemOf k) / 2 / θe (T.elemOf k)) = _
      rw [hsurj.iSup_comp (fun e => T.len e / 2 / θe e), Real.mul_iSup_of_nonneg (by norm_num)]
      congr 1
      funext e
      ring
    rw [hsup, hθsum, hlen0]
    change sSup (E2 '' R) / sInf (E2 '' R) * _ = _ * (sSup (E2 '' R) / sInf (E2 '' R))
    rw [mul_comm]
    congr 2
    ring
  have hRH0 : 0 ≤ RH := by
    rw [hRH]
    have : Nonempty (Fin (T.K + 1)) := ⟨0⟩
    refine div_nonneg (mul_nonneg ?_ (Finset.sum_nonneg fun e _ =>
      (OneDimProj.b_pos T.len_pos hSpos hne e).le)) (OneDimProj.Sb_pos T.len_pos hθe hSpos hne
        (Nat.succ_pos _)).le
    exact le_trans (div_nonneg (OneDimProj.b_pos T.len_pos hSpos hne 0).le (hθe _).le)
      (le_ciSup (f := fun e => OneDimProj.b T.len T.elemOf S e / θe e)
        (Finite.bddAbove_range _) 0)
  have hQ0 : 0 ≤ Q := div_nonneg (le_trans hm₁pos.le ((hEb 0).1.trans (hEb 0).2)) hm₁pos.le
  -- (a)
  have hA' : (T.disc f yl yr θe).GradStabBound ((T.disc f yl yr θe).wStar K0 xs)
      (Real.sqrt 2 * (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
        (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q)) := by
    intro q z hqz
    obtain ⟨M, hMdef⟩ : ∃ M, M = ⨆ k, Real.sqrt ((T.disc f yl yr θe).wStar K0 xs k (q k)) :=
      ⟨_, rfl⟩
    rw [← hMdef]
    have hsq : ∀ k (v : EuclideanSpace ℝ (Fin 1)),
        Real.sqrt ((T.disc f yl yr θe).wStar K0 xs k v) = Real.sqrt (S k) * |v 0| := fun k v => by
      rw [hW, Real.sqrt_mul (hSpos k).le, Real.sqrt_sq_eq_abs]
    have hM : ∀ k, Real.sqrt (S k) * |q k 0| ≤ M := fun k => by
      rw [← hsq, hMdef]
      exact le_ciSup (f := fun k => Real.sqrt ((T.disc f yl yr θe).wStar K0 xs k (q k)))
        (Finite.bddAbove_range _) k
    have hM0 : 0 ≤ M := le_trans (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hM 0)
    -- the projection in the coordinates of Proposition `p:1d`
    have hgk : ∀ (k : Fin (2 * (T.K + 1))) (z' : EuclideanSpace ℝ (Fin T.K)),
        ((T.disc f yl yr θe).grad k z' - q k) 0 = T.slope (T.elemOf k) z' - q k 0 := fun k z' => by
      rw [Mesh1.disc_grad]
      simp
    have hF : ∀ z' : EuclideanSpace ℝ (Fin T.K),
        ∑ k, (T.disc f yl yr θe).θ k * (T.disc f yl yr θe).wStar K0 xs k
          ((T.disc f yl yr θe).grad k z' - q k) =
        OneDimProj.F T.elemOf θe S (fun k => q k 0) (fun e => T.slope e z') := fun z' => by
      unfold OneDimProj.F
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hW, hgk]
      change θe (T.elemOf k) * (S k * _) = _
      ring
    have hproj : OneDimProj.IsProj T.len T.elemOf θe S (fun k => q k 0)
        (fun e => T.slope e z) := by
      refine ⟨T.sum_len_slope z, fun ζ' hζ' => ?_⟩
      obtain ⟨z', hz'⟩ := T.exists_slope ζ' hζ'
      have h := hqz z'
      rw [hF, hF] at h
      have e' : (fun e => T.slope e z') = ζ' := funext hz'
      rwa [e'] at h
    have hζ0 := OneDimProj.isProj_unique T.len_pos hθe hSpos hne hproj
    refine ciSup_le fun k => ?_
    rw [hsq, Mesh1.disc_grad]
    have hup := OneDimProj.upper T.len_pos hθe hSpos hne (Nat.succ_pos _) hcard hM k
    rw [← hζ0, ← hRH] at hup
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    calc Real.sqrt (S k) * |T.slope (T.elemOf k) z| ≤ Real.sqrt ((2 : ℕ) : ℝ) * (1 + RH) * M :=
          hup
      _ ≤ Real.sqrt 2 * (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
            (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q) * M := by
          rw [Nat.cast_ofNat]
          gcongr
  refine ⟨hA', fun hK c₀ hc₀ => ?_⟩
  -- (b): `1 ≤ Λ* ≤ √2 (1 + κ_θ^{1/2} Q)`
  obtain ⟨Lb, hLb⟩ : ∃ Lb, Lb = Real.sqrt 2 * (1 + Real.sqrt ((⨆ k,
      (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q) := ⟨_, rfl⟩
  rw [← hLb] at hA'
  have hLb0 : 0 ≤ Lb := by rw [hLb]; positivity
  have hWs : ∃ Ws : Fin (2 * (T.K + 1)) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      (∀ k, IsPosDef (Ws k)) ∧ Discretization.quadOf Ws = (T.disc f yl yr θe).wStar K0 xs := by
    refine ⟨fun k => ((T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) •
      hessOp (energy K0) ((T.disc f yl yr θe).nodalGrad xs k), fun k => ?_, ?_⟩
    · refine IsPosDef.smul_pos (hessOp_energy_posDef_of_regular (F0 := F0) hE ?_)
        (div_pos (hω k) (hθ k))
      rw [hng]
      exact hRreg _ (hζR _)
    · funext k v
      simp [Discretization.quadOf, Discretization.wStar, hess, real_inner_smul_left]
  obtain ⟨Ws, hWsPD, hWsq⟩ := hWs
  obtain ⟨z, k₀, hk₀⟩ : ∃ (z : EuclideanSpace ℝ (Fin T.K)) (k₀ : Fin (2 * (T.K + 1))),
      (T.disc f yl yr θe).grad k₀ z ≠ 0 := by
    have hz : ((EuclideanSpace.single (⟨0, hK⟩ : Fin T.K) (1 : ℝ),
        (0 : Fin (2 * (T.K + 1)) → ℝ)) : (T.disc f yl yr θe).Var) ≠ 0 := by
      intro h
      have := congrArg (fun p : (T.disc f yl yr θe).Var => p.1 ⟨0, hK⟩) h
      simp at this
    obtain ⟨k, hk⟩ := hP.Gv_injective hz
    refine ⟨EuclideanSpace.single (⟨0, hK⟩ : Fin T.K) (1 : ℝ), k, fun h0 => hk ?_⟩
    simp [h0]
  have hΛ1 : 1 ≤ (T.disc f yl yr θe).gradStab ((T.disc f yl yr θe).wStar K0 xs) := by
    rw [← hWsq]
    exact Discretization.one_le_of_gradStabBound hθ hWsPD hk₀
      (Discretization.gradStabBound_gradStab hθ hWsPD)
  have hΛle : (T.disc f yl yr θe).gradStab ((T.disc f yl yr θe).wStar K0 xs) ≤ Lb :=
    Discretization.gradStab_le hLb0 hA'
  obtain ⟨Λs, hΛs⟩ : ∃ Λs, Λs = (T.disc f yl yr θe).gradStab ((T.disc f yl yr θe).wStar K0 xs) :=
    ⟨_, rfl⟩
  rw [← hΛs] at hΛ1 hΛle ⊢
  have hωθ : 0 < (T.disc f yl yr θe).ωθ :=
    Discretization.ωθ_pos (by positivity) hθ hω
  have hpos : 0 < Λs * (1 + Λs) := by positivity
  have hle : Λs * (1 + Λs) ≤ 4 * (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
      (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q) ^ 2 := by
    have e : 4 * (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
        (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q) ^ 2 = 2 * Lb ^ 2 := by
      rw [hLb, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [e]
    have h0 : 0 ≤ Λs := by linarith
    nlinarith [mul_le_mul hΛle hΛle h0 hLb0]
  exact div_le_div_of_nonneg_left (by positivity) hpos hle

end IPM
