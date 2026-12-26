import CVNet.GradientClipping
/-! # Orthogonalized momentum updates (Muon) are smooth optimizers

The parameters are matrices `W_j ∈ ℝ^{m × n}`, `j ∈ J`. The momentum buffer of each matrix is divided by its Frobenius norm (smoothed: `√(δ² + ‖M‖²)`), then a fixed number `N` of Newton–Schulz steps
`X ← a X + b X Xᵀ X + c X (Xᵀ X)²` drives its singular values towards `1`, and the result is the update direction. With `N` fixed and `δ > 0` this is a smooth function of the buffer with derivatives of
polynomial growth on the whole space (`muon_smooth`); hence the error bars hold for it (`muon_bars`). -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

section defs
variable {J m n : Type*} [Fintype J] [Fintype m] [Fintype n]

/-- One Newton–Schulz step `X ↦ a X + b X Xᵀ X + c X Xᵀ X Xᵀ X`. -/
def nsStep (a b c : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ := a • X + b • (X * X.transpose * X) + c • (X * X.transpose * X * X.transpose * X)

/-- `N` Newton–Schulz steps applied to `M / √(δ² + ‖M‖²)`, `‖·‖` the Frobenius norm. -/
noncomputable def orthogonalize (δ a b c : ℝ) (N : ℕ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  (nsStep a b c)^[N] ((√(δ ^ 2 + ∑ p : m × n, M p.1 p.2 ^ 2))⁻¹ • M)

/-- Hyperparameters: learning rate and decoupled weight decay (schedules), momentum, scale of the update, Nesterov momentum on or off. -/
structure MuonHP where
  lr : ℕ → ℝ
  wd : ℕ → ℝ
  mom : ℝ
  scale : ℝ
  nesterov : Bool

/-- **Muon**, state `(W, M)`: `M ← μ M + g`; `U_j` = orthogonalized `M_j` (or `g_j + μ M_j` with Nesterov momentum); `W_j ← W_j - lr_t (scale · U_j + wd_t W_j)`. -/
noncomputable def muon (δ a b c : ℝ) (N : ℕ) (q : MuonHP) : Optimizer (EuclideanSpace ℝ (J × m × n)) (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) where
  start θ₀ := (θ₀, 0)
  step t s g :=
    let M := q.mom • s.2 + g
    let G := if q.nesterov then g + q.mom • M else M
    (WithLp.toLp 2 fun i => s.1 i - q.lr t * (q.scale * orthogonalize δ a b c N (fun u v => G (i.1, u, v)) i.2.1 i.2.2 + q.wd t * s.1 i), M)
  param := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (J × m × n)) (EuclideanSpace ℝ (J × m × n))

/-- Bounded hyperparameters. -/
structure MuonHP.Bdd (q : MuonHP) (T : ℕ) (A : ℝ) : Prop where
  lr_le : ∀ t < T, |q.lr t| ≤ A
  wd_le : ∀ t < T, |q.wd t| ≤ A
  mom_le : |q.mom| ≤ A
  scale_le : |q.scale| ≤ A

variable {H D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [Fintype m] in
theorem utemp_matmul {κ : Type*} {X : H → D → Matrix m n ℝ} {Y : H → D → Matrix n κ ℝ} (hX : ∀ u v, UTemp fun a x => X a x u v) (hY : ∀ u v, UTemp fun a x => Y a x u v) (u : m) (v : κ) :
    UTemp fun a x => (X a x * Y a x) u v := by
  simp only [Matrix.mul_apply]
  exact UTemp.sum _ fun w _ => (hX u w).mul (hY w v)

theorem utemp_nsStep (a b c : ℝ) {X : H → D → Matrix m n ℝ} (hX : ∀ u v, UTemp fun a x => X a x u v) (u : m) (v : n) : UTemp fun h x => nsStep a b c (X h x) u v := by
  have hT : ∀ u v, UTemp fun h x => (X h x).transpose u v := fun u v => hX v u
  have h3 := utemp_matmul (utemp_matmul hX hT) hX
  have h5 := utemp_matmul (utemp_matmul h3 hT) hX
  have k : ∀ r : ℝ, UTemp fun (_ : H) (_ : D) => r := fun r => UTemp.const_bdd (C := ‖r‖) fun _ => le_rfl
  exact (((k a).mul (hX u v)).add ((k b).mul (h3 u v))).add ((k c).mul (h5 u v))

theorem utemp_orthogonalize {δ : ℝ} (hδ : 0 < δ) (a b c : ℝ) (N : ℕ) {X : H → D → Matrix m n ℝ} (hX : ∀ u v, UTemp fun a x => X a x u v) (u : m) (v : n) :
    UTemp fun h x => orthogonalize δ a b c N (X h x) u v := by
  unfold orthogonalize
  induction N generalizing u v with
  | zero =>
    exact (UTemp.inv_sqrt (δ := δ ^ 2) (by positivity) (f := fun (p : m × n) h x => X h x p.1 p.2) fun p => hX p.1 p.2).mul (hX u v)
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    exact utemp_nsStep a b c ih u v

/-- **Muon with a fixed number of Newton–Schulz steps is a smooth optimizer**, uniformly over bounded hyperparameters. -/
theorem muon_smooth {δ : ℝ} (hδ : 0 < δ) (a b c : ℝ) (N T : ℕ) (A : ℝ) :
    SmoothFamily T fun h : {q : MuonHP // q.Bdd T A} => (muon δ a b c N h.1 : Optimizer (EuclideanSpace ℝ (J × m × n)) _) := by
  refine SmoothFamily.of_step ⟨1, fun _ => ContinuousLinearMap.norm_fst_le _ _ _⟩ (UTemp.id'.prodMk (UTemp.const_bdd (C := 0) fun _ => by simp)) fun t ht => ?_
  have hθ : UTemp fun (_ : {q : MuonHP // q.Bdd T A}) (p : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) => p.1.1 := UTemp.id'.fst.fst
  have hg : UTemp fun (_ : {q : MuonHP // q.Bdd T A}) (p : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) => p.2 := UTemp.id'.snd
  have hμ : UTemp fun (h : {q : MuonHP // q.Bdd T A}) (_ : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) => h.1.mom :=
    UTemp.const_bdd (C := A) fun h => h.2.mom_le
  have hM : UTemp fun (h : {q : MuonHP // q.Bdd T A}) (p : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) => h.1.mom • p.1.2 + p.2 :=
    (hμ.smul UTemp.id'.fst.snd).add hg
  have hG : UTemp fun (h : {q : MuonHP // q.Bdd T A}) (p : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) =>
      if h.1.nesterov then p.2 + h.1.mom • (h.1.mom • p.1.2 + p.2) else h.1.mom • p.1.2 + p.2 := by
    have w1 : UTemp fun (h : {q : MuonHP // q.Bdd T A}) (_ : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) => if h.1.nesterov then (1 : ℝ) else 0 :=
      UTemp.const_bdd (C := 1) fun h => by split_ifs <;> simp
    have w2 : UTemp fun (h : {q : MuonHP // q.Bdd T A}) (_ : (EuclideanSpace ℝ (J × m × n) × EuclideanSpace ℝ (J × m × n)) × EuclideanSpace ℝ (J × m × n)) => if h.1.nesterov then (0 : ℝ) else 1 :=
      UTemp.const_bdd (C := 1) fun h => by split_ifs <;> simp
    have h1 := (w1.smul (hg.add (hμ.smul hM))).add (w2.smul hM)
    convert h1 using 3 with h p
    split_ifs <;> simp
  refine UTemp.prodMk (UTemp.euclid fun i => (hθ.coord i).sub ((UTemp.const_bdd (C := A) fun h => h.2.lr_le t ht).mul
    (((UTemp.const_bdd (C := A) fun h => h.2.scale_le).mul (utemp_orthogonalize hδ a b c N (fun u v => hG.coord (i.1, u, v)) i.2.1 i.2.2)).add
      ((UTemp.const_bdd (C := A) fun h => h.2.wd_le t ht).mul (hθ.coord i))))) hM

end defs

section main
variable {Z Λ J m n : Type} [MeasurableSpace Z] [Fintype J] [Fintype m] [Fintype n]

/-- **Error bars for models trained with Muon** (fixed number `N` of Newton–Schulz steps, smoothed normalisation `δ > 0`), uniformly over bounded hyperparameters. -/
theorem muon_bars (M : ParamModel Z (EuclideanSpace ℝ (J × m × n)) Λ) {δ : ℝ} (hδ : 0 < δ) (a b' c : ℝ) (N K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : MuonHP) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (J × m × n))
      (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        σ ^ 2 ≤ ((M.setup l (muon δ a b' c N q) init B).cv T (M.regular l (muon_smooth hδ a b' c N T A) ⟨q, hq⟩ init B)).s2 P →
          BarsOK ((M.setup l (muon δ a b' c N q) init B).cv T (M.regular l (muon_smooth hδ a b' c N T A) ⟨q, hq⟩ init B)) P ((M.setup l (muon δ a b' c N q) init B).table T) τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_bars M (muon_smooth (J := J) (m := m) (n := n) hδ a b' c N T A) hK ρ C₀ hσ hz hτ hη
  exact ⟨n₀, fun b hb P _ l q hq init B hi hB hs => hn b hb P l ⟨q, hq⟩ init B hi hB hs⟩

end main

end CVNet
