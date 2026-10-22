module

public import Formal.PerNodeLemmas
public import Formal.Lib.Limits
public import Formal.Defs.Variational

/-!
# Reduction to gradient fields (Lemma `l:reduction`)

For the conic program of a discretization, the range of `G` is `{(s_k, 0, q_k)}` with `q ∈ 𝒬`.
Completing the square in the slack, `‖(s, 0, q)‖²_H = H_ss ŝ² + qᵀ S q` with the Schur complement
`S = H_qq - H_qs H_ss⁻¹ H_sq`, and the projection `Q_u` acts as the identity on `ŝ` and as the
projection `𝒫_u` onto the nodal gradient fields on `q`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

section Schur

variable {d : ℕ}

/-- The slack direction `e_s = (1, 0, 0)`. -/
def eS : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1

lemma stq_zero (s : ℝ) (q : EuclideanSpace ℝ (Fin d)) : stq s 0 q = s • eS + shiftQ q := by
  simp [stq, eS]

/-- The bilinear Schur form `Sᴴ(p, q) = ⟨H Qp, Qq⟩ - ⟨H e_s, Qp⟩⟨H e_s, Qq⟩ / ⟨H e_s, e_s⟩`, with
`Q = shiftQ`. -/
def schurB (H : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
    (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (H (shiftQ p)) (shiftQ q) -
    inner ℝ (H eS) (shiftQ p) * inner ℝ (H eS) (shiftQ q) / inner ℝ (H eS) eS

variable {H : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))}

lemma eS_ne_zero : (eS : EuclideanSpace ℝ (Fin (d + 2))) ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) => v 0) h
  simp [eS] at this

lemma schur_a_pos (hH : IsPosDef H) : 0 < inner ℝ (H eS) (eS : EuclideanSpace ℝ (Fin (d + 2))) :=
  hH.2 _ eS_ne_zero

/-- `⟨H(s e_s + Qq), s e_s + Qq⟩ = a s² + 2 s b(q) + c(q, q)`. -/
lemma schur_quad_expand (hH : IsPosDef H) (s : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (H (s • eS + shiftQ q)) (s • eS + shiftQ q) =
      inner ℝ (H eS) eS * s ^ 2 + 2 * s * inner ℝ (H eS) (shiftQ q) +
        inner ℝ (H (shiftQ q)) (shiftQ q) := by
  have hs := hH.symm (shiftQ q) eS
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hs]
  ring

/-- The bilinear Schur form at the vector with the optimal slack. -/
lemma schurB_eq_quad (hH : IsPosDef H) (q : EuclideanSpace ℝ (Fin d)) :
    schurB H q q = inner ℝ (H ((-(inner ℝ (H eS) (shiftQ q)) / inner ℝ (H eS) eS) • eS +
      shiftQ q)) ((-(inner ℝ (H eS) (shiftQ q)) / inner ℝ (H eS) eS) • eS + shiftQ q) := by
  have ha := schur_a_pos hH
  rw [schur_quad_expand hH]
  unfold schurB
  field_simp
  ring

lemma schurB_nonneg (hH : IsPosDef H) (q : EuclideanSpace ℝ (Fin d)) : 0 ≤ schurB H q q := by
  rw [schurB_eq_quad hH]
  exact hH.nonneg _

lemma schurB_symm (hH : IsPosDef H) (p q : EuclideanSpace ℝ (Fin d)) :
    schurB H p q = schurB H q p := by
  unfold schurB
  rw [hH.symm (shiftQ p) (shiftQ q)]
  ring

/-- `min_s ⟨H(s e_s + Qq), s e_s + Qq⟩ = Sᴴ(q, q)`. -/
lemma quad_ge_schur (hH : IsPosDef H) (s : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    schurB H q q ≤ inner ℝ (H (s • eS + shiftQ q)) (s • eS + shiftQ q) := by
  have ha := schur_a_pos hH
  rw [schur_quad_expand hH]
  unfold schurB
  have : inner ℝ (H eS) eS * s ^ 2 + 2 * s * inner ℝ (H eS) (shiftQ q) +
      inner ℝ (H (shiftQ q)) (shiftQ q) - (inner ℝ (H (shiftQ q)) (shiftQ q) -
        inner ℝ (H eS) (shiftQ q) * inner ℝ (H eS) (shiftQ q) / inner ℝ (H eS) eS) =
      (inner ℝ (H eS) eS * s + inner ℝ (H eS) (shiftQ q)) ^ 2 / inner ℝ (H eS) eS := by
    field_simp; ring
  have h2 : 0 ≤ (inner ℝ (H eS) eS * s + inner ℝ (H eS) (shiftQ q)) ^ 2 / inner ℝ (H eS) eS :=
    div_nonneg (sq_nonneg _) ha.le
  linarith

lemma schur_eq_schurB {F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))} (hH : IsPosDef (hessOp F0 y))
    (q : EuclideanSpace ℝ (Fin d)) : schur F0 y q = schurB (hessOp F0 y) q q := by
  unfold schur
  have hl : IsLeast (Set.range fun s : ℝ => hess F0 y (stq s 0 q)) (schurB (hessOp F0 y) q q) := by
    refine ⟨⟨-(inner ℝ (hessOp F0 y eS) (shiftQ q)) / inner ℝ (hessOp F0 y eS) eS, ?_⟩, ?_⟩
    · simp only [hess, stq_zero]
      rw [schurB_eq_quad hH]
    · rintro _ ⟨s, rfl⟩
      simp only [hess, stq_zero]
      exact quad_ge_schur hH s q
  exact hl.csInf_eq

/-- `⟨H(σ e_s + Qδ), s e_s + Qp⟩ = s (σ a + b(δ)) + σ b(p) + c(δ, p)`. -/
lemma pair_expand (hH : IsPosDef H) (σ s : ℝ) (δ p : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (H (σ • eS + shiftQ δ)) (s • eS + shiftQ p) =
      s * (σ * inner ℝ (H eS) eS + inner ℝ (H eS) (shiftQ δ)) +
        σ * inner ℝ (H eS) (shiftQ p) + inner ℝ (H (shiftQ δ)) (shiftQ p) := by
  have hs := hH.symm (shiftQ δ) eS
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hs]
  ring

/-- `Sᴴ` as a bilinear map. -/
def schurLin (H : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (schurB H)
    (fun p p' q => by simp only [schurB, map_add, inner_add_left, inner_add_right]; ring)
    (fun c p q => by
      simp only [schurB, map_smul, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
    (fun p q q' => by simp only [schurB, map_add, inner_add_right]; ring)
    (fun c p q => by
      simp only [schurB, map_smul, real_inner_smul_right, smul_eq_mul]; ring)

lemma schurLin_apply (p q : EuclideanSpace ℝ (Fin d)) : schurLin H p q = schurB H p q := rfl

end Schur

namespace Discretization

variable {d : ℕ} (D : Discretization d) (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
  (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ)

lemma toConic_G (k : Fin D.n) (x : D.Var) :
    (D.toConic K0 F0 ϑ0).G k x = stq (x.2 k) 0 (D.grad k x.1) := by
  simp only [toConic, ConicProgram.uniform, stq, zero_smul, add_zero]
  rfl

variable {D}

/-- The normal equations of the gradient projection for a positive semidefinite bilinear form. -/
lemma isGradProj_iff (hθ : ∀ k, 0 < D.θ k)
    (S : Fin D.n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (hsym : ∀ k p q, S k p q = S k q p) (hpsd : ∀ k p, 0 ≤ S k p p)
    (q : Fin D.n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin D.m)) :
    D.IsGradProj (fun k v => S k v v) q z ↔
      ∀ z', ∑ k, D.θ k * S k (D.grad k z - q k) (D.grad k z') = 0 := by
  have expand : ∀ z' : EuclideanSpace ℝ (Fin D.m), ∀ t : ℝ,
      ∑ k, D.θ k * S k (D.grad k (z + t • z') - q k) (D.grad k (z + t • z') - q k) =
        ∑ k, D.θ k * S k (D.grad k z - q k) (D.grad k z - q k) +
          2 * t * ∑ k, D.θ k * S k (D.grad k z - q k) (D.grad k z') +
            t ^ 2 * ∑ k, D.θ k * S k (D.grad k z') (D.grad k z') := by
    intro z' t
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show D.grad k (z + t • z') - q k = (D.grad k z - q k) + t • D.grad k z' by
      rw [map_add, map_smul]; abel]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym k (D.grad k z') (D.grad k z - q k)]
    ring
  constructor
  · intro h z'
    set A := ∑ k, D.θ k * S k (D.grad k z - q k) (D.grad k z')
    set B := ∑ k, D.θ k * S k (D.grad k z') (D.grad k z')
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B := fun t => by
      have := h (z + t • z')
      rw [expand z' t] at this
      linarith
    by_contra hA
    rcases le_or_gt B 0 with hB | hB
    · have := hq (-A)
      nlinarith [sq_nonneg A, mul_self_pos.2 hA]
    · have := hq (-A / B)
      have e : 2 * (-A / B) * A + (-A / B) ^ 2 * B = -(A ^ 2 / B) := by field_simp; ring
      rw [e] at this
      have : 0 < A ^ 2 / B := div_pos (by positivity) hB
      linarith
  · intro h z'
    have := expand (z' - z) 1
    rw [show z + (1 : ℝ) • (z' - z) = z' by rw [one_smul]; abel, h (z' - z), mul_zero,
      add_zero, one_pow, one_mul] at this
    rw [this]
    have : 0 ≤ ∑ k, D.θ k * S k (D.grad k (z' - z)) (D.grad k (z' - z)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hθ k).le (hpsd k _)
    linarith

variable {K0 F0 ϑ0}

/-- The normal equations of the projection for the discretization, in plain types. -/
lemma isProjW_iff_plain (hP : (D.toConic K0 F0 ϑ0).Standing) {y : (D.toConic K0 F0 ϑ0).Y}
    (hy : ∀ k, y k ∈ interior K0) (v : (D.toConic K0 F0 ϑ0).Y) (x : D.Var) :
    (D.toConic K0 F0 ϑ0).IsProjW ((D.toConic K0 F0 ϑ0).H y) v x ↔
      ∀ x' : D.Var, ∑ k : Fin D.n, D.θ k * inner ℝ (hessOp F0 (y k)
        (x.2 k • eS + shiftQ (D.grad k x.1) - (v k : EuclideanSpace ℝ (Fin (d + 2)))))
          (x'.2 k • eS + shiftQ (D.grad k x'.1)) = 0 :=
  ConicProgram.isProjW_iff' hP.θ_pos (fun k => hP.posDef hy k) v x

lemma wMax_toConic (y v : (D.toConic K0 F0 ϑ0).Y) :
    (D.toConic K0 F0 ϑ0).wMax ((D.toConic K0 F0 ϑ0).H y) v =
      ⨆ k : Fin D.n, wNorm (hessOp F0 (y k)) (v k) := rfl

lemma Gv_toConic (x : D.Var) (k : Fin D.n) :
    (D.toConic K0 F0 ϑ0).Gv x k = x.2 k • eS + shiftQ (D.grad k x.1) := rfl

/-- **Lemma `l:reduction`: reduction to gradient fields.** -/
theorem reduction (hP : (D.toConic K0 F0 ϑ0).Standing) {y : (D.toConic K0 F0 ϑ0).Y}
    (hy : ∀ k, y k ∈ interior K0) :
    (∀ L, (D.toConic K0 F0 ϑ0).StabBound y L → D.GradStabBound (fun k => schur F0 (y k)) L) ∧
      ∀ L, 0 ≤ L → D.GradStabBound (fun k => schur F0 (y k)) L →
        (D.toConic K0 F0 ϑ0).StabBound y (1 + L) := by
  have hθ : ∀ k, 0 < D.θ k := hP.θ_pos
  have hH : ∀ k : Fin D.n, IsPosDef (hessOp F0 (y k)) := fun k => hP.posDef hy k
  have hsch : ∀ (k : Fin D.n) (v : EuclideanSpace ℝ (Fin d)),
      schur F0 (y k) v = schurLin (hessOp F0 (y k)) v v := fun k v => by
    rw [schurLin_apply, schur_eq_schurB (hH k)]
  have hSsym : ∀ (k : Fin D.n) p q, schurLin (hessOp F0 (y k)) p q =
      schurLin (hessOp F0 (y k)) q p := fun k p q => schurB_symm (hH k) p q
  have hSpsd : ∀ (k : Fin D.n) p, 0 ≤ schurLin (hessOp F0 (y k)) p p :=
    fun k p => schurB_nonneg (hH k) p
  have ha : ∀ k : Fin D.n, 0 < inner ℝ (hessOp F0 (y k) eS) eS := fun k => schur_a_pos (hH k)
  refine ⟨fun L hL q z hz => ?_, fun L hL0 hL v x hx => ?_⟩
  · ---------------------------------------------------------------- (i)
    have hz' : D.IsGradProj (fun k v => schurLin (hessOp F0 (y k)) v v) q z := by
      intro z'
      have := hz z'
      simp only [hsch] at this
      exact this
    have hn := (isGradProj_iff hθ _ hSsym hSpsd q z).1 hz'
    obtain ⟨sq, hsq⟩ : ∃ sq : Fin D.n → ℝ, sq = fun k =>
        -(inner ℝ (hessOp F0 (y k) eS) (shiftQ (q k))) / inner ℝ (hessOp F0 (y k) eS) eS :=
      ⟨_, rfl⟩
    obtain ⟨sz, hsz⟩ : ∃ sz : Fin D.n → ℝ, sz = fun k =>
        -(inner ℝ (hessOp F0 (y k) eS) (shiftQ (D.grad k z))) / inner ℝ (hessOp F0 (y k) eS) eS :=
      ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : (D.toConic K0 F0 ϑ0).Y, w = fun k => sq k • eS + shiftQ (q k) :=
      ⟨_, rfl⟩
    have hwk : ∀ k : Fin D.n, w k = sq k • eS + shiftQ (q k) := fun k => by rw [hw]
    have hproj : (D.toConic K0 F0 ϑ0).IsProjW ((D.toConic K0 F0 ϑ0).H y) w (z, sz) := by
      refine (isProjW_iff_plain hP hy w (z, sz)).2 fun x' => ?_
      simp only [hwk]
      have e : ∀ k : Fin D.n, D.θ k * inner ℝ (hessOp F0 (y k)
          (sz k • eS + shiftQ (D.grad k z) - (sq k • eS + shiftQ (q k))))
            (x'.2 k • eS + shiftQ (D.grad k x'.1)) =
          D.θ k * schurLin (hessOp F0 (y k)) (D.grad k z - q k) (D.grad k x'.1) := by
        intro k
        have e1 : sz k • eS + shiftQ (D.grad k z) - (sq k • eS + shiftQ (q k)) =
            (sz k - sq k) • eS + shiftQ (D.grad k z - q k) := by
          rw [map_sub, sub_smul]; abel
        rw [e1, pair_expand (hH k), schurLin_apply]
        have hb : inner ℝ (hessOp F0 (y k) eS) (shiftQ (D.grad k z - q k)) =
            inner ℝ (hessOp F0 (y k) eS) (shiftQ (D.grad k z)) -
              inner ℝ (hessOp F0 (y k) eS) (shiftQ (q k)) := by rw [map_sub, inner_sub_right]
        have hc : inner ℝ (hessOp F0 (y k) (shiftQ (D.grad k z - q k))) (shiftQ (D.grad k x'.1)) =
            inner ℝ (hessOp F0 (y k) (shiftQ (D.grad k z))) (shiftQ (D.grad k x'.1)) -
              inner ℝ (hessOp F0 (y k) (shiftQ (q k))) (shiftQ (D.grad k x'.1)) := by
          rw [map_sub, map_sub, inner_sub_left]
        have ha' := ha k
        unfold schurB
        rw [hb, hc, hsz, hsq]
        field_simp
        ring
      rw [Finset.sum_congr rfl fun k _ => e k]
      exact hn x'.1
    have h := hL w (z, sz) hproj
    have e2 : (D.toConic K0 F0 ϑ0).wMax ((D.toConic K0 F0 ϑ0).H y) w =
        ⨆ k : Fin D.n, Real.sqrt (schur F0 (y k) (q k)) := by
      rw [wMax_toConic]
      congr 1; funext k
      rw [hwk, wNorm, hsch, schurLin_apply, schurB_eq_quad (hH k), hsq]
    have e3 : (D.toConic K0 F0 ϑ0).wMax ((D.toConic K0 F0 ϑ0).H y)
        ((D.toConic K0 F0 ϑ0).Gv (z, sz)) =
        ⨆ k : Fin D.n, Real.sqrt (schur F0 (y k) (D.grad k z)) := by
      rw [wMax_toConic]
      congr 1; funext k
      rw [Gv_toConic, wNorm, hsch, schurLin_apply, schurB_eq_quad (hH k), hsz]
    rw [e2, e3] at h
    exact h
  · ---------------------------------------------------------------- (ii)
    obtain ⟨z, s'⟩ := x
    let vv : Fin D.n → EuclideanSpace ℝ (Fin (d + 2)) := v
    have hn : ∀ x' : D.Var, ∑ k : Fin D.n, D.θ k * inner ℝ (hessOp F0 (y k)
        (s' k • eS + shiftQ (D.grad k z) - vv k)) (x'.2 k • eS + shiftQ (D.grad k x'.1)) = 0 :=
      (isProjW_iff_plain hP hy v (z, s')).1 hx
    -- the slack equations
    have hs : ∀ k, inner ℝ (hessOp F0 (y k) (s' k • eS + shiftQ (D.grad k z) - vv k)) eS = 0 := by
      intro k
      have h := hn (0, Pi.single k 1)
      rw [Finset.sum_eq_single k] at h
      · simp only [Pi.single_eq_same, one_smul, map_zero, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left (hθ k).ne'
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    -- the representation of the tangential parts
    have hrep : ∀ k, ∃ qk : EuclideanSpace ℝ (Fin d),
        (∀ p, schurLin (hessOp F0 (y k)) qk p = inner ℝ (hessOp F0 (y k) (vv k)) (shiftQ p) -
          inner ℝ (hessOp F0 (y k) eS) (shiftQ p) * inner ℝ (hessOp F0 (y k) (vv k)) eS /
            inner ℝ (hessOp F0 (y k) eS) eS) ∧
        schurLin (hessOp F0 (y k)) qk qk ≤ inner ℝ (hessOp F0 (y k) (vv k)) (vv k) := by
      intro k
      let l : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
        { toFun := fun p => inner ℝ (hessOp F0 (y k) (vv k)) (shiftQ p) -
            inner ℝ (hessOp F0 (y k) eS) (shiftQ p) * inner ℝ (hessOp F0 (y k) (vv k)) eS /
              inner ℝ (hessOp F0 (y k) eS) eS
          map_add' := fun p p' => by simp only [map_add, inner_add_right]; ring
          map_smul' := fun c p => by
            simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
      obtain ⟨qk, h1, h2⟩ := exists_rep_of_dominated (schurLin (hessOp F0 (y k))) (hSsym k)
        (hSpsd k) l ((hH k).nonneg (vv k)) (fun p => by
          have hl : l p = inner ℝ (hessOp F0 (y k) (vv k))
              ((-(inner ℝ (hessOp F0 (y k) eS) (shiftQ p)) / inner ℝ (hessOp F0 (y k) eS) eS) • eS +
                shiftQ p) := by
            simp only [l, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, real_inner_smul_right]
            ring
          have hcs := abs_inner_le_wNorm (hH k) (vv k)
            ((-(inner ℝ (hessOp F0 (y k) eS) (shiftQ p)) / inner ℝ (hessOp F0 (y k) eS) eS) • eS +
              shiftQ p)
          have hvv := wNorm_sq (hH k) (vv k)
          have huu := wNorm_sq (hH k)
            ((-(inner ℝ (hessOp F0 (y k) eS) (shiftQ p)) / inner ℝ (hessOp F0 (y k) eS) eS) • eS +
              shiftQ p)
          rw [schurLin_apply, schurB_eq_quad (hH k), hl]
          have h0 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rw [sq_abs, mul_pow, hvv, huu] at h0
          exact h0)
      exact ⟨qk, h1, h2⟩
    choose qq hqq hqqv using hrep
    -- the slack value
    have hsv : ∀ k, s' k = (inner ℝ (hessOp F0 (y k) (vv k)) eS -
        inner ℝ (hessOp F0 (y k) eS) (shiftQ (D.grad k z))) / inner ℝ (hessOp F0 (y k) eS) eS := by
      intro k
      have hsk := hs k
      rw [(hessOp F0 (y k)).map_sub, inner_sub_left] at hsk
      have e : inner ℝ (hessOp F0 (y k) (s' k • eS + shiftQ (D.grad k z))) eS =
          s' k * inner ℝ (hessOp F0 (y k) eS) eS + inner ℝ (hessOp F0 (y k) eS) (shiftQ (D.grad k z)) := by
        have := pair_expand (hH k) (s' k) 1 (D.grad k z) 0
        simp only [one_smul, map_zero, add_zero, inner_zero_right, mul_zero, one_mul] at this
        exact this
      rw [e] at hsk
      rw [eq_div_iff (ha k).ne']
      linarith
    -- `z` is the gradient projection of `qq`
    have hproj : D.IsGradProj (fun k v => schurLin (hessOp F0 (y k)) v v) qq z := by
      refine (isGradProj_iff hθ _ hSsym hSpsd qq z).2 fun z'' => ?_
      have h := hn (z'', 0)
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.zero_apply, zero_smul, zero_add]
      congr 1
      rw [(schurLin (hessOp F0 (y k))).map_sub, LinearMap.sub_apply, hqq k, schurLin_apply,
        (hessOp F0 (y k)).map_sub, inner_sub_left]
      have e : inner ℝ (hessOp F0 (y k) (s' k • eS + shiftQ (D.grad k z))) (shiftQ (D.grad k z'')) =
          s' k * inner ℝ (hessOp F0 (y k) eS) (shiftQ (D.grad k z'')) +
            inner ℝ (hessOp F0 (y k) (shiftQ (D.grad k z))) (shiftQ (D.grad k z'')) := by
        have := pair_expand (hH k) (s' k) 0 (D.grad k z) (D.grad k z'')
        simp only [zero_smul, zero_add, zero_mul] at this
        exact this
      rw [e, hsv k]
      unfold schurB
      have ha' := ha k
      field_simp
      ring
    -- the bound
    have hgs := hL qq z (by
      intro z'
      have := hproj z'
      simp only [← hsch] at this
      exact this)
    simp only [hsch] at hgs
    have hqb : (⨆ k : Fin D.n, Real.sqrt (schurLin (hessOp F0 (y k)) (qq k) (qq k))) ≤
        (D.toConic K0 F0 ϑ0).wMax ((D.toConic K0 F0 ϑ0).H y) v :=
      Real.iSup_le (fun k => (Real.sqrt_le_sqrt (hqqv k)).trans
        (ConicProgram.wNorm_le_wMax ((D.toConic K0 F0 ϑ0).H y) v k))
        (ConicProgram.wMax_nonneg _ _)
    refine ConicProgram.wMax_le' (mul_nonneg (by linarith) (ConicProgram.wMax_nonneg _ _))
      fun k => ?_
    show wNorm (hessOp F0 (y k)) (s' k • eS + shiftQ (D.grad k z)) ≤ _
    have ha' := ha k
    -- `‖G_k x‖² = ⟨H v, e_s⟩²/a + Sᴴ(∇z, ∇z)`
    have hsq : wNorm (hessOp F0 (y k)) (s' k • eS + shiftQ (D.grad k z)) ^ 2 =
        inner ℝ (hessOp F0 (y k) (vv k)) eS ^ 2 / inner ℝ (hessOp F0 (y k) eS) eS +
          schurB (hessOp F0 (y k)) (D.grad k z) (D.grad k z) := by
      rw [wNorm_sq (hH k), schur_quad_expand (hH k), hsv k]
      unfold schurB
      field_simp
      ring
    have hX : 0 ≤ inner ℝ (hessOp F0 (y k) (vv k)) eS ^ 2 / inner ℝ (hessOp F0 (y k) eS) eS :=
      div_nonneg (sq_nonneg _) ha'.le
    have hY := schurB_nonneg (hH k) (D.grad k z)
    have h1 : wNorm (hessOp F0 (y k)) (s' k • eS + shiftQ (D.grad k z)) ≤
        Real.sqrt (inner ℝ (hessOp F0 (y k) (vv k)) eS ^ 2 / inner ℝ (hessOp F0 (y k) eS) eS) +
          Real.sqrt (schurB (hessOp F0 (y k)) (D.grad k z) (D.grad k z)) := by
      rw [← Real.sqrt_sq (wNorm_nonneg _ _), hsq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hX, Real.sq_sqrt hY, Real.sqrt_nonneg (inner ℝ (hessOp F0 (y k) (vv k))
        eS ^ 2 / inner ℝ (hessOp F0 (y k) eS) eS), Real.sqrt_nonneg (schurB (hessOp F0 (y k))
        (D.grad k z) (D.grad k z)), mul_nonneg (Real.sqrt_nonneg (inner ℝ (hessOp F0 (y k) (vv k))
        eS ^ 2 / inner ℝ (hessOp F0 (y k) eS) eS)) (Real.sqrt_nonneg (schurB (hessOp F0 (y k))
        (D.grad k z) (D.grad k z)))]
    have h2 : Real.sqrt (inner ℝ (hessOp F0 (y k) (vv k)) eS ^ 2 /
        inner ℝ (hessOp F0 (y k) eS) eS) ≤ wNorm (hessOp F0 (y k)) (vv k) := by
      have hcs := abs_inner_le_wNorm (hH k) (vv k) eS
      have hee := wNorm_sq (hH k) eS
      refine Real.sqrt_le_iff.2 ⟨wNorm_nonneg _ _, ?_⟩
      rw [div_le_iff₀ ha', ← hee]
      have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at this
      exact this
    have h3 : Real.sqrt (schurB (hessOp F0 (y k)) (D.grad k z) (D.grad k z)) ≤
        L * (D.toConic K0 F0 ϑ0).wMax ((D.toConic K0 F0 ϑ0).H y) v := by
      have hk : Real.sqrt (schurLin (hessOp F0 (y k)) (D.grad k z) (D.grad k z)) ≤
          ⨆ j : Fin D.n, Real.sqrt (schurLin (hessOp F0 (y j)) (D.grad j z) (D.grad j z)) :=
        le_ciSup (f := fun j => Real.sqrt (schurLin (hessOp F0 (y j)) (D.grad j z)
          (D.grad j z))) (Set.finite_range _).bddAbove k
      rw [schurLin_apply] at hk
      exact hk.trans (hgs.trans (mul_le_mul_of_nonneg_left hqb hL0))
    have h4 : wNorm (hessOp F0 (y k)) (vv k) ≤
        (D.toConic K0 F0 ϑ0).wMax ((D.toConic K0 F0 ϑ0).H y) v :=
      ConicProgram.wNorm_le_wMax ((D.toConic K0 F0 ϑ0).H y) v k
    linarith

end Discretization

end IPM
