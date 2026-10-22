module

public import Formal.ConicBasics

/-!
# The standard normalization of the averaged barrier

The paper states its `ℓ²` results in the units of the averaged barrier `F_θ = ∑_k θ_k F_k`, which is
self-concordant with the parameter `θ_min`. The classical results apply to `F_θ / θ_min`, a
self-concordant barrier in the standard normalization with the parameter `ϑ̂ = ϑ̄ / θ_min`. The
proofs of Sections `s:classical` and `s:initial` are written in these normalized units: `φ / θ_min`,
the norms, the proximity and the Newton decrement divided by `θ_min^{1/2}`, and the algorithm
predicates of Algorithm `alg:start` with these quantities. This file defines them and proves the
dictionary between the two units. None of these definitions occurs in a statement of the paper.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology
open scoped Pointwise

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : ConicProgram X)

/-! ### The normalized quantities -/

/-- `ϑ̂ = ϑ̄ / θ_min`, the parameter of the barrier `F_θ / θ_min`. -/
def ϑhat : ℝ := P.ϑbar / P.θmin

/-- The normalized barrier function `φ(x; μ) / θ_min`. -/
def φn (μ : ℝ) (x : X) : ℝ := (P.c x / μ + ∑ k, P.θ k * P.F k (P.u x k)) / P.θmin

/-- The normalized weighted norm `(∑_k (θ_k / θ_min) ‖v_k‖²_{y_k})^{1/2}`, the local norm of
`F_θ / θ_min`. -/
def norm2n (y v : P.Y) : ℝ :=
  Real.sqrt (∑ k, P.θ k / P.θmin * localNorm (P.F k) (y k) (v k) ^ 2)

/-- Its dual `(∑_k (θ_k / θ_min) (‖w_k‖*_{y_k})²)^{1/2}`. -/
def dualNorm2n (y w : P.Y) : ℝ :=
  Real.sqrt (∑ k, P.θ k / P.θmin * dualLocalNorm (P.F k) (y k) (w k) ^ 2)

/-- The normalized proximity `(∑_k (θ_k / θ_min) π_k²)^{1/2}`. -/
def proxTwon (x : X) (l : P.Y) (μ : ℝ) : ℝ := P.dualNorm2n (P.u x) (P.resid x l μ)

/-- The classical neighborhood of radius `β` for the barrier `F_θ / θ_min`. -/
def InNbhd2n (β μ : ℝ) (x : X) (l : P.Y) : Prop :=
  P.StrictlyFeasible x l ∧ P.proxTwon x l μ ≤ β

/-- The normalized Newton decrement `(-∇φ(x; μ)ᵀd / θ_min)^{1/2}`. -/
def decrementn (μ : ℝ) (x d : X) : ℝ := Real.sqrt (-P.gradPhi μ x d / P.θmin)

/-- `κ` bounds the ratio of `‖v‖_{y,∞}` to the normalized norm on the level `V`. -/
def KappaBoundn (V : Submodule ℝ X) (y : P.Y) (κ : ℝ) : Prop :=
  ∀ d ∈ V, P.maxNorm y (P.Gv d) ≤ κ * P.norm2n y (P.Gv d)

/-- The least such `κ`. -/
def kappan (V : Submodule ℝ X) (y : P.Y) : ℝ := sInf {κ | 0 ≤ κ ∧ P.KappaBoundn V y κ}

/-- The normalized weighted Bregman distance `θ_min⁻¹ ∑_k θ_k b_k(x)`. -/
def bbarn (xc x : X) : ℝ :=
  (∑ k, P.θ k * bregman (P.F k) (P.u xc k) (P.u x k)) / P.θmin

/-- `x̂` minimizes `φn(·; μ₀)` over the strictly feasible points of `x₀ + V`. -/
def IsLevelMinn (μ₀ : ℝ) (x₀ : X) (V : Submodule ℝ X) (xh : X) : Prop :=
  P.Interior xh ∧ xh - x₀ ∈ V ∧ ∀ x, P.Interior x → x - x₀ ∈ V → P.φn μ₀ xh ≤ P.φn μ₀ x

/-- The infimum of `φn(·; μ₀)` over the strictly feasible points of `x₀ + V`. -/
def affMinn (μ₀ : ℝ) (x₀ : X) (V : Submodule ℝ X) : ℝ :=
  sInf (P.φn μ₀ '' {x | P.Interior x ∧ x - x₀ ∈ V})

/-- The Armijo condition in the normalized units. -/
def Armijon (μ : ℝ) (x d : X) (δ γ : ℝ) : Prop :=
  P.Interior (x + γ • d) ∧ P.φn μ (x + γ • d) ≤ P.φn μ x - γ * δ ^ 2 / 4

/-- One damped Newton step of Algorithm `alg:start` in the normalized units. -/
def LevelStepn (V : Submodule ℝ X) (μ βi : ℝ) (x x' : X) : Prop :=
  ∃ d, P.IsNewtonStepOn V μ x d ∧ βi < P.decrementn μ x d ∧
    ∃ m : ℕ, P.Armijon μ x d (P.decrementn μ x d) ((1 / 2) ^ m) ∧
      (∀ m' < m, ¬ P.Armijon μ x d (P.decrementn μ x d) ((1 / 2) ^ m')) ∧
      x' = x + ((1 : ℝ) / 2) ^ m • d

/-- The stopping test of a level of Algorithm `alg:start` in the normalized units. -/
def LevelDonen (V : Submodule ℝ X) (μ βi : ℝ) (x : X) : Prop :=
  ∃ d, P.IsNewtonStepOn V μ x d ∧ P.decrementn μ x d ≤ βi

/-- The loop on a level of Algorithm `alg:start` in the normalized units. -/
inductive LevelRunn (V : Submodule ℝ X) (μ βi : ℝ) (xs : X) : ℕ → X → Prop
  | start : LevelRunn V μ βi xs 0 xs
  | step {m : ℕ} {x x' : X} :
      LevelRunn V μ βi xs m x → P.LevelStepn V μ βi x x' → LevelRunn V μ βi xs (m + 1) x'

/-- The runs of Algorithm `alg:start` in the normalized units. -/
inductive Alg2Reachn (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) :
    ℕ → ℕ × ℕ × X → Prop
  | start : Alg2Reachn V J βc β μ₀ x₀ 0 (1, 0, x₀)
  | step {m i mi : ℕ} {x x' : X} : Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelStepn (V i) μ₀ (levelRad J βc β i) x x' →
      Alg2Reachn V J βc β μ₀ x₀ (m + 1) (i, mi + 1, x')
  | next {m i mi : ℕ} {x : X} : Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) →
      P.LevelDonen (V i) μ₀ (levelRad J βc β i) x → i < J →
      Alg2Reachn V J βc β μ₀ x₀ m (i + 1, 0, x)

/-- The output of Algorithm `alg:start` in the normalized units. -/
def Alg2Outn (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β μ₀ : ℝ) (x₀ : X) (m : ℕ) (s : P.State) :
    Prop :=
  ∃ mi d, P.Alg2Reachn V J βc β μ₀ x₀ m (J, mi, s.x) ∧ P.IsNewtonStepOn (V J) μ₀ s.x d ∧
    P.decrementn μ₀ s.x d ≤ β ∧ s.l = P.newtonDual μ₀ s.x d ∧ s.μ = μ₀

/-! ### The dictionary -/

section Dictionary

variable {P}

lemma Standing.sqrt_θmin_pos (hP : P.Standing) : 0 < Real.sqrt P.θmin :=
  Real.sqrt_pos.2 hP.θmin_pos

lemma θmin_mul_le_iff (hP : P.Standing) {a b : ℝ} : P.θmin * a ≤ P.θmin * b ↔ a ≤ b :=
  ⟨fun h => le_of_mul_le_mul_left h hP.θmin_pos, fun h => mul_le_mul_of_nonneg_left h hP.θmin_pos.le⟩

lemma sqrt_θmin_mul_le_iff (hP : P.Standing) {a b : ℝ} :
    Real.sqrt P.θmin * a ≤ Real.sqrt P.θmin * b ↔ a ≤ b :=
  ⟨fun h => le_of_mul_le_mul_left h hP.sqrt_θmin_pos,
    fun h => mul_le_mul_of_nonneg_left h hP.sqrt_θmin_pos.le⟩

lemma sqrt_θmin_mul_lt_iff (hP : P.Standing) {a b : ℝ} :
    Real.sqrt P.θmin * a < Real.sqrt P.θmin * b ↔ a < b :=
  ⟨fun h => lt_of_mul_lt_mul_left h hP.sqrt_θmin_pos.le,
    fun h => mul_lt_mul_of_pos_left h hP.sqrt_θmin_pos⟩

lemma φ_eq (hP : P.Standing) (μ : ℝ) (x : X) : P.φ μ x = P.θmin * P.φn μ x := by
  unfold φ φn
  field_simp [hP.θmin_pos.ne']

lemma norm2_eq (hP : P.Standing) (y v : P.Y) :
    P.norm2 y v = Real.sqrt P.θmin * P.norm2n y v := by
  unfold norm2 norm2n
  rw [← Real.sqrt_mul hP.θmin_pos.le, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hP.θmin_pos.ne']

lemma dualNorm2_eq (hP : P.Standing) (y w : P.Y) :
    P.dualNorm2 y w = Real.sqrt P.θmin * P.dualNorm2n y w := by
  unfold dualNorm2 dualNorm2n
  rw [← Real.sqrt_mul hP.θmin_pos.le, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hP.θmin_pos.ne']

lemma proxTwo_eq (hP : P.Standing) (x : X) (l : P.Y) (μ : ℝ) :
    P.proxTwo x l μ = Real.sqrt P.θmin * P.proxTwon x l μ :=
  dualNorm2_eq hP _ _

lemma decrement_eq (hP : P.Standing) (μ : ℝ) (x d : X) :
    P.decrement μ x d = Real.sqrt P.θmin * P.decrementn μ x d := by
  unfold decrement decrementn
  rw [← Real.sqrt_mul hP.θmin_pos.le]
  congr 1
  field_simp [hP.θmin_pos.ne']

lemma bbar_eq (hP : P.Standing) (xc x : X) : P.bbar xc x = P.θmin * P.bbarn xc x := by
  unfold bbar bbarn
  field_simp [hP.θmin_pos.ne']

lemma ϑhat_eq (hP : P.Standing) : Real.sqrt P.θmin * Real.sqrt P.ϑhat = Real.sqrt P.ϑbar := by
  unfold ϑhat
  rw [← Real.sqrt_mul hP.θmin_pos.le]
  congr 1
  field_simp [hP.θmin_pos.ne']

lemma inNbhd2_iff (hP : P.Standing) {β μ : ℝ} {x : X} {l : P.Y} :
    P.InNbhd2 (Real.sqrt P.θmin * β) μ x l ↔ P.InNbhd2n β μ x l := by
  unfold InNbhd2 InNbhd2n
  rw [proxTwo_eq hP, sqrt_θmin_mul_le_iff hP]

lemma armijo_iff (hP : P.Standing) {μ : ℝ} {x d : X} {δ γ : ℝ} :
    P.Armijo μ x d (Real.sqrt P.θmin * δ) γ ↔ P.Armijon μ x d δ γ := by
  unfold Armijo Armijon
  rw [φ_eq hP, φ_eq hP, mul_pow, Real.sq_sqrt hP.θmin_pos.le]
  have e : P.θmin * P.φn μ x - γ * (P.θmin * δ ^ 2) / 4 =
      P.θmin * (P.φn μ x - γ * δ ^ 2 / 4) := by ring
  rw [e, θmin_mul_le_iff hP]

lemma levelStep_iff (hP : P.Standing) {V : Submodule ℝ X} {μ βi : ℝ} {x x' : X} :
    P.LevelStep V μ βi x x' ↔ P.LevelStepn V μ βi x x' := by
  unfold LevelStep LevelStepn
  simp only [decrement_eq hP, sqrt_θmin_mul_lt_iff hP, armijo_iff hP]

lemma levelDone_iff (hP : P.Standing) {V : Submodule ℝ X} {μ βi : ℝ} {x : X} :
    P.LevelDone V μ βi x ↔ P.LevelDonen V μ βi x := by
  unfold LevelDone LevelDonen
  simp only [decrement_eq hP, sqrt_θmin_mul_le_iff hP]

lemma levelRun_iff (hP : P.Standing) {V : Submodule ℝ X} {μ βi : ℝ} {xs : X} {m : ℕ} {x : X} :
    P.LevelRun V μ βi xs m x ↔ P.LevelRunn V μ βi xs m x := by
  constructor
  · intro h
    induction h with
    | start => exact LevelRunn.start
    | step _ hs ih => exact LevelRunn.step ih ((levelStep_iff hP).1 hs)
  · intro h
    induction h with
    | start => exact LevelRun.start
    | step _ hs ih => exact LevelRun.step ih ((levelStep_iff hP).2 hs)

lemma alg2Reach_iff (hP : P.Standing) {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X}
    {m : ℕ} {t : ℕ × ℕ × X} :
    P.Alg2Reach V J βc β μ₀ x₀ m t ↔ P.Alg2Reachn V J βc β μ₀ x₀ m t := by
  constructor
  · intro h
    induction h with
    | start => exact Alg2Reachn.start
    | step _ hs ih => exact Alg2Reachn.step ih ((levelStep_iff hP).1 hs)
    | next _ hd hi ih => exact Alg2Reachn.next ih ((levelDone_iff hP).1 hd) hi
  · intro h
    induction h with
    | start => exact Alg2Reach.start
    | step _ hs ih => exact Alg2Reach.step ih ((levelStep_iff hP).2 hs)
    | next _ hd hi ih => exact Alg2Reach.next ih ((levelDone_iff hP).2 hd) hi

lemma alg2Out_iff (hP : P.Standing) {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X}
    {m : ℕ} {s : P.State} :
    P.Alg2Out V J βc β μ₀ x₀ m s ↔ P.Alg2Outn V J βc β μ₀ x₀ m s := by
  unfold Alg2Out Alg2Outn
  simp only [alg2Reach_iff hP, decrement_eq hP, sqrt_θmin_mul_le_iff hP]

lemma isLevelMin_iff (hP : P.Standing) {μ₀ : ℝ} {x₀ : X} {V : Submodule ℝ X} {xh : X} :
    P.IsLevelMin μ₀ x₀ V xh ↔ P.IsLevelMinn μ₀ x₀ V xh := by
  unfold IsLevelMin IsLevelMinn
  simp only [φ_eq hP, θmin_mul_le_iff hP]

lemma affMin_eq (hP : P.Standing) (μ₀ : ℝ) (x₀ : X) (V : Submodule ℝ X) :
    P.affMin μ₀ x₀ V = P.θmin * P.affMinn μ₀ x₀ V := by
  unfold affMin affMinn
  have e : P.φ μ₀ '' {x | P.Interior x ∧ x - x₀ ∈ V} =
      P.θmin • (P.φn μ₀ '' {x | P.Interior x ∧ x - x₀ ∈ V}) := by
    rw [← Set.image_smul, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [smul_eq_mul, φ_eq hP]
  rw [e, Real.sInf_smul_of_nonneg hP.θmin_pos.le, smul_eq_mul]

lemma kappaBound_iff (hP : P.Standing) {V : Submodule ℝ X} {y : P.Y} {κ : ℝ} :
    P.KappaBound V y κ ↔ P.KappaBoundn V y (Real.sqrt P.θmin * κ) := by
  unfold KappaBound KappaBoundn
  refine forall₂_congr fun d _ => ?_
  rw [norm2_eq hP, mul_comm (Real.sqrt P.θmin) κ, mul_assoc]

lemma kappa_eq (hP : P.Standing) (V : Submodule ℝ X) (y : P.Y) :
    P.kappa V y = (Real.sqrt P.θmin)⁻¹ * P.kappan V y := by
  unfold kappa kappan
  have hs := hP.sqrt_θmin_pos
  have e : {κ | 0 ≤ κ ∧ P.KappaBound V y κ} =
      (Real.sqrt P.θmin)⁻¹ • {κ | 0 ≤ κ ∧ P.KappaBoundn V y κ} := by
    ext κ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs.ne'), inv_inv, smul_eq_mul]
    simp only [Set.mem_setOf_eq, kappaBound_iff hP]
    constructor
    · rintro ⟨h0, h⟩; exact ⟨mul_nonneg hs.le h0, h⟩
    · rintro ⟨h0, h⟩; exact ⟨le_of_mul_le_mul_left (by rwa [mul_zero]) hs, h⟩
  rw [e, Real.sInf_smul_of_nonneg (inv_nonneg.2 hs.le), smul_eq_mul]

lemma IsCentral.φn_le (hP : P.Standing) {μ : ℝ} {x y : X} (h : P.IsCentral μ x)
    (hy : P.Interior y) : P.φn μ x ≤ P.φn μ y := by
  have := h.2 y hy
  rw [φ_eq hP, φ_eq hP] at this
  exact (θmin_mul_le_iff hP).1 this

end Dictionary

end ConicProgram

end IPM
