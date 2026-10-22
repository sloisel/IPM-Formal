module

public import Formal.Defs.Algorithms

/-!
# Algorithm `alg:pc`: predictor-corrector path following (Section `s:pc`)

The combined stepper of Hypatia without the homogeneous self-dual embedding, as in
`pd_solve` of MultiGridBarrier.jl.  Its iterates satisfy `Gᵀλ = c - r` with a residual `r`, and
`μ = ⟨λ, u⟩ / ϑ̄` is read off the pair.  The certificate uses a distinguished coordinate `t`
at each node, which the offset holds at `1` and which does not enter `G`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-- Hypatia's step schedule `A₄ = (α_1, …, α_18)`, `α_1 = 0.9999 > ⋯ > α_18 = 0.0005`. -/
def pcSchedule : Fin 18 → ℝ :=
  ![0.9999, 0.999, 0.99, 0.97, 0.95, 0.9, 0.85, 0.8, 0.7, 0.6, 0.5, 0.3, 0.1, 0.05, 0.01, 0.005,
    0.001, 0.0005]

/-- The entry `α_{j+1}` of the schedule, indexed from `0` (and `0` past the end). -/
def pcAlpha (j : ℕ) : ℝ := if h : j < 18 then pcSchedule ⟨j, h⟩ else 0

section Support

variable {N : ℕ}

/-- `v` is the Newton step `Δȳ` at `ȳ` of `ȳ ↦ ⟨λ̄, ȳ⟩ / μ + F̄(ȳ)` on the slice `t = 1`, where
`μ > 0` is the parameter of the node, `θ_k μ` in line 9 of Algorithm `alg:pc`: it minimizes
`⟨g, v⟩ + D²F(ȳ)[v, v] / 2` over the `v` with `v_t = 0`, where `g = λ̄ / μ + ∇F(ȳ)`. -/
def SliceNewton (F : EuclideanSpace ℝ (Fin N) → ℝ) (t : Fin N) (w : EuclideanSpace ℝ (Fin N))
    (μ : ℝ) (y v : EuclideanSpace ℝ (Fin N)) : Prop :=
  v t = 0 ∧ ∀ v' : EuclideanSpace ℝ (Fin N), v' t = 0 →
    inner ℝ (μ⁻¹ • w + gradient F y) v + hess F y v / 2 ≤
      inner ℝ (μ⁻¹ • w + gradient F y) v' + hess F y v' / 2

/-- The Newton decrement `δ = (-⟨g, Δȳ⟩)^{1/2}` of the step `v` (line 9). -/
def sliceDec (F : EuclideanSpace ℝ (Fin N) → ℝ) (w : EuclideanSpace ℝ (Fin N)) (μ : ℝ)
    (y v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (-inner ℝ (μ⁻¹ • w + gradient F y) v)

/-- One damped step of the support iteration (lines 9 to 15), from `ȳ` to `ȳ'`: the decrement is
at least `10⁻³` (line 10); the step length starts at `1 / (1 + δ)` if `δ > 1/4` and at `1`
otherwise (line 11), and is halved until the new point is interior (lines 12 to 14). -/
def SupportStep (K : Set (EuclideanSpace ℝ (Fin N))) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (t : Fin N) (w : EuclideanSpace ℝ (Fin N)) (μ : ℝ) (y y' : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ v, SliceNewton F t w μ y v ∧ 1 / 1000 ≤ sliceDec F w μ y v ∧
    let γ₀ : ℝ := if 1 / 4 < sliceDec F w μ y v then 1 / (1 + sliceDec F w μ y v) else 1
    ∃ m : ℕ, y + (γ₀ * (1 / 2) ^ m) • v ∈ interior K ∧
      (∀ m' < m, y + (γ₀ * (1 / 2) ^ m') • v ∉ interior K) ∧ y' = y + (γ₀ * (1 / 2) ^ m) • v

/-- `SupportRun s ȳ`: the support iteration started at `ȳ₀` reaches `ȳ` after `s` steps. -/
inductive SupportRun (K : Set (EuclideanSpace ℝ (Fin N))) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (t : Fin N) (w : EuclideanSpace ℝ (Fin N)) (μ : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) → Prop
  | start : SupportRun K F t w μ y₀ 0 y₀
  | step {s : ℕ} {y y' : EuclideanSpace ℝ (Fin N)} :
      SupportRun K F t w μ y₀ s y → SupportStep K F t w μ y y' → SupportRun K F t w μ y₀ (s + 1) y'

/-- The support iteration at a node (lines 7 to 17), started at `ȳ₀ = ū_k`, stops within its `100`
iterations at a point `ȳ` with decrement `δ < 10⁻³` (line 10), and `b` is the bound (e:support), `b
= -⟨λ̄, ȳ⟩ + μ (ϑ + (δ + √ϑ) δ / (1 - δ))` with the parameter `μ` of the node (`θ_k μ` in Algorithm
`alg:pc`), which line 17 takes as the `t`-component. -/
def SupportBound (K : Set (EuclideanSpace ℝ (Fin N))) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (t : Fin N) (w : EuclideanSpace ℝ (Fin N)) (μ : ℝ) (y₀ : EuclideanSpace ℝ (Fin N))
    (ϑ b : ℝ) : Prop :=
  ∃ s y v, s < 100 ∧ SupportRun K F t w μ y₀ s y ∧ SliceNewton F t w μ y v ∧
    sliceDec F w μ y v < 1 / 1000 ∧
    b = -inner ℝ w y + μ * (ϑ + (sliceDec F w μ y v + Real.sqrt ϑ) * sliceDec F w μ y v /
      (1 - sliceDec F w μ y v))

end Support

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A state `(x, λ, i)` of Algorithm `alg:pc`: the pair and the entry of `A₄`, indexed from `0`, at
which the next search starts. -/
structure PCState (P : ConicProgram X) where
  /-- The primal point. -/
  x : X
  /-- The dual point. -/
  l : P.Y
  /-- The first entry of the next search. -/
  i : ℕ

variable (P : ConicProgram X)

/-- The duality measure `μ = ⟨λ, u⟩ / ϑ̄`. -/
def pcMu (x : X) (l : P.Y) : ℝ := P.gap x l / P.ϑbar

/-- The residual `r = c - Gᵀλ`, as a functional on `X`. -/
def dualResid (l : P.Y) : X →L[ℝ] ℝ := P.c - ∑ k, (innerSL ℝ (l k)).comp (P.G k)

/-- `p = (Δx, Δλ)` is the direction `d(ρ, r̂)` of (e:pcdir) at `x` with the parameter `μ`:
`Δλ + μ Θ H(u) Δu = ρ`, `GᵀΔλ = r̂` and `Δu = GΔx`. -/
def IsPCDir (μ : ℝ) (x : X) (ρ : P.Y) (rh : X →L[ℝ] ℝ) (p : X × P.Y) : Prop :=
  (∀ k, p.2 k + (μ * P.θ k) • hessOp (P.F k) (P.u x k) (P.G k p.1) = ρ k) ∧
    ∀ x', ∑ k, inner ℝ (p.2 k) (P.G k x') = rh x'

/-- The four directions (e:pcdirs) at `(x, λ)`: the centering direction `d_c`, the prediction `d_p`,
and their second-order adjustments `d'_c` and `d'_p`. -/
def IsPCDirs (x : X) (l : P.Y) (dc dc' dp dp' : X × P.Y) : Prop :=
  P.IsPCDir (P.pcMu x l) x
      (fun k => -l k - (P.pcMu x l * P.θ k) • gradient (P.F k) (P.u x k)) 0 dc ∧
    P.IsPCDir (P.pcMu x l) x
      (fun k => -(P.pcMu x l / 2 * P.θ k) • third (P.F k) (P.u x k) (P.G k dc.1) (P.G k dc.1))
      0 dc' ∧
    P.IsPCDir (P.pcMu x l) x (fun k => -l k) (P.dualResid l) dp ∧
    P.IsPCDir (P.pcMu x l) x
      (fun k => (P.pcMu x l * P.θ k) • hessOp (P.F k) (P.u x k) (P.G k dp.1) -
        (P.pcMu x l / 2 * P.θ k) • third (P.F k) (P.u x k) (P.G k dp.1) (P.G k dp.1)) 0 dp'

/-- The point `(x⁺, λ⁺)` is admissible: `u⁺ ∈ int K`, `λ⁺ ∈ int K*`, and `max_k π_k ≤ 0.99` at
`μ⁺ = ⟨λ⁺, u⁺⟩ / ϑ̄`. -/
def PCAdmissible (p : X × P.Y) : Prop :=
  P.Interior p.1 ∧ (∀ k, p.2 k ∈ interior (dualCone (P.K k))) ∧
    ∀ k, P.prox p.1 p.2 (P.pcMu p.1 p.2) k ≤ 99 / 100

open Classical in
/-- The first entry `j ≥ i` of `A₄` that is admissible for the curve `C`, if any. -/
def firstAdm (C : ℝ → X × P.Y) (i : ℕ) : Option ℕ :=
  if h : ∃ j, i ≤ j ∧ j < 18 ∧ P.PCAdmissible (C (pcAlpha j)) then some (Nat.find h) else none

/-- The function `Search(C, C', i)` of Algorithm `alg:pc`: the first admissible entry `α_j`, `j ≥
i`, for `C`; if it is less than `1/2` (or there is none), also the first admissible entry `α_{j'}`,
`j' ≥ i`, for `C'`; the point of the curve with the longer step, and its entry. -/
def pcSearch (C C' : ℝ → X × P.Y) (i : ℕ) : Option ((X × P.Y) × ℕ) :=
  match P.firstAdm C i with
  | some j =>
      if 1 / 2 ≤ pcAlpha j then some (C (pcAlpha j), j)
      else
        match P.firstAdm C' i with
        | some j' =>
            if pcAlpha j < pcAlpha j' then some (C' (pcAlpha j'), j') else some (C (pcAlpha j), j)
        | none => some (C (pcAlpha j), j)
  | none =>
      match P.firstAdm C' i with
      | some j' => some (C' (pcAlpha j'), j')
      | none => none

/-- The certificate of lines 4 to 19 of Algorithm `alg:pc` at `(x, λ)`, with the coordinates `t` of
the nodes: the duality gap is at most `ε`; `λ̃ = λ + Θ H(u) G M(u)⁻¹ r` (line 5); at every node `k`
the support iteration from `ū_k`, with the parameter `θ_k μ` of the node, succeeds and its bound
(e:support) replaces the `t`-component of `λ̃_k` (lines 6 to 18); and the duality gap of the
resulting `λ̂` is at most `ε` (line 19). -/
def PCCertificate (ε : ℝ) (tc : (k : Fin P.n) → Fin (P.N k)) (x : X) (l lhat : P.Y) : Prop :=
  P.gap x l ≤ ε ∧
  ∃ z : X, (∀ d, P.mForm (P.u x) z d = P.dualResid l d) ∧
    (∀ k, ∃ b : ℝ,
      let lt := l k + P.θ k • hessOp (P.F k) (P.u x k) (P.G k z)
      let lbar := lt - lt (tc k) • EuclideanSpace.single (tc k) 1
      SupportBound (P.K k) (P.F k) (tc k) lbar (P.θ k * P.pcMu x l) (P.u x k) (P.ϑ k) b ∧
        lhat k = lbar + b • EuclideanSpace.single (tc k) 1) ∧
    P.gap x lhat ≤ ε

/-- One iteration of Algorithm `alg:pc` that does not return (lines 20 to 23): the four directions,
the search on `𝒞₁` and `𝒞₂` from the entry `i`, the next entry two above the accepted one, and,
if that search finds nothing, the search on the centering curves `𝒞₃` and `𝒞₄` from the top of
`A₄`; the algorithm fails if neither finds a point. -/
def PCStep (ε : ℝ) (tc : (k : Fin P.n) → Fin (P.N k)) (s s' : P.PCState) : Prop :=
  (¬ ∃ lhat, P.PCCertificate ε tc s.x s.l lhat) ∧
  ∃ dc dc' dp dp' : X × P.Y, P.IsPCDirs s.x s.l dc dc' dp dp' ∧
    let C1 : ℝ → X × P.Y :=
      fun α => (s.x, s.l) + α • dp + α ^ 2 • dp' + (1 - α) • dc + (1 - α) ^ 2 • dc'
    let C2 : ℝ → X × P.Y := fun α => (s.x, s.l) + α • dp + (1 - α) • dc
    let C3 : ℝ → X × P.Y := fun α => (s.x, s.l) + α • dc + α ^ 2 • dc'
    let C4 : ℝ → X × P.Y := fun α => (s.x, s.l) + α • dc
    match P.pcSearch C1 C2 s.i with
    | some (p, j) => s' = ⟨p.1, p.2, j - 2⟩
    | none =>
        match P.pcSearch C3 C4 0 with
        | some (p, _) => s' = ⟨p.1, p.2, 0⟩
        | none => False

/-- `PCReach j s`: Algorithm `alg:pc`, run from `x₀` with the levels `V` and the tolerance `ε`,
reaches the state `s` after `j` iterations. It starts (line 1) from the output of Algorithm
`alg:start` with `β_c = β = 1/4` and the value (e:mu0) of `μ₀`, with `λ = -μ₀ Θ ∇F(u)` and the first
entry. -/
inductive PCReach (V : ℕ → Submodule ℝ X) (J : ℕ) (ε : ℝ) (tc : (k : Fin P.n) → Fin (P.N k))
    (x₀ : X) : ℕ → P.PCState → Prop
  | start {m : ℕ} {μ₀ : ℝ} {s : P.State} : P.DefaultMu x₀ μ₀ →
      P.Alg2Out V J (1 / 4) (1 / 4) μ₀ x₀ m s →
      PCReach V J ε tc x₀ 0 ⟨s.x, P.centralDual μ₀ s.x, 0⟩
  | step {j : ℕ} {s s' : P.PCState} :
      PCReach V J ε tc x₀ j s → P.PCStep ε tc s s' → PCReach V J ε tc x₀ (j + 1) s'

end ConicProgram

end IPM
