import PriceLean.TwoSteps.Restate
/-! # Networks of any width

The same theorem for deep linear networks with matrix layers of arbitrary widths, `f(x) = aᵀ W_h ⋯ W_1 x`, started at `a = 0`,
`W_l = ω_l Q_l` with matrices `Q_l` with orthonormal columns. Gradient descent on all entries moves such a network inside the
family "`a` along `v_h`, `W_l = ω_l Q_l` plus a multiple of `v_l v_{l-1}ᵀ`", where `v_l = Q_l ⋯ Q_1 v_0`, and there it follows the network
with one neuron per layer exactly. So the two networks make the same predictions, for every sample. -/
open MeasureTheory Matrix
open scoped ENNReal

namespace TwoStepNetwork
open PriceOfTable

/-- Index set of the parameters of a network with `h` hidden layers and the widths `m 0` (input), `m 1, …, m h`: the output
weights, and the entries of the hidden matrices. -/
abbrev WideIdx (m : ℕ → ℕ) (h : ℕ) := Fin (m h) ⊕ (Σ l : Fin h, Fin (m (l + 1)) × Fin (m l))

/-- Parameters of the wide network. -/
abbrev WideParams (m : ℕ → ℕ) (h : ℕ) := EuclideanSpace ℝ (WideIdx m h)

section Defs
variable {m : ℕ → ℕ} {h : ℕ}

/-- The weight matrix that maps layer `l` to layer `l + 1` (zero if there is no such layer). -/
noncomputable def layer (Θ : WideParams m h) (l : ℕ) : Matrix (Fin (m (l + 1))) (Fin (m l)) ℝ :=
  if hl : l < h then Matrix.of fun i j => Θ (Sum.inr ⟨⟨l, hl⟩, i, j⟩) else 0

/-- The values in layer `l` for the input `v`: `z_0 = v`, `z_{l+1} = W_{l+1} z_l`. -/
noncomputable def hidden (Θ : WideParams m h) (v : Fin (m 0) → ℝ) : (l : ℕ) → Fin (m l) → ℝ
  | 0 => v
  | l + 1 => layer Θ l *ᵥ hidden Θ v l

/-- The wide network `f(v) = aᵀ W_h ⋯ W_1 v`. -/
noncomputable def wideNet (Θ : WideParams m h) (v : Fin (m 0) → ℝ) : ℝ := (fun i => Θ (Sum.inl i)) ⬝ᵥ hidden Θ v h

/-- Average squared loss of the wide network on pairs `(x, y)`; the input is the vector `x v₀`. -/
noncomputable def wideTrainLoss (v₀ : Fin (m 0) → ℝ) (S : Multiset (ℝ × ℝ)) (Θ : WideParams m h) : ℝ :=
  (S.map fun z => (z.2 - wideNet Θ (z.1 • v₀)) ^ 2).sum / Multiset.card S

/-- One full-batch gradient step on all entries of all layers, with one step size. -/
noncomputable def wideStep (η : ℝ) (v₀ : Fin (m 0) → ℝ) (S : Multiset (ℝ × ℝ)) (Θ : WideParams m h) : WideParams m h :=
  Θ - η • gradient (wideTrainLoss v₀ S) Θ

/-- The learning rule: two gradient steps from `Θ₀`, scored with the same squared loss. -/
noncomputable def wideRule (η : ℝ) (v₀ : Fin (m 0) → ℝ) (Θ₀ : WideParams m h) : Rule (ℝ × ℝ) := fun S z =>
  (z.2 - wideNet (wideStep η v₀ S (wideStep η v₀ S Θ₀)) (z.1 • v₀)) ^ 2

/-- Initial value: output weights zero, hidden matrices `ω_l Q_l`. -/
noncomputable def wideStart (ω : Fin h → ℝ) (Q : (l : ℕ) → Matrix (Fin (m (l + 1))) (Fin (m l)) ℝ) : WideParams m h :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) fun s => ω s.1 * Q s.1 s.2.1 s.2.2)

/-! ## Derivative along a line -/

/-- Derivative of the layer values in the direction `dΘ`. -/
noncomputable def dhidden (Θ dΘ : WideParams m h) (v : Fin (m 0) → ℝ) : (l : ℕ) → Fin (m l) → ℝ
  | 0 => 0
  | l + 1 => layer dΘ l *ᵥ hidden Θ v l + layer Θ l *ᵥ dhidden Θ dΘ v l

lemma layer_line (Θ dΘ : WideParams m h) (t : ℝ) (l : ℕ) (i : Fin (m (l + 1))) (j : Fin (m l)) :
    layer (Θ + t • dΘ) l i j = layer Θ l i j + t * layer dΘ l i j := by
  unfold layer
  split_ifs <;> simp

lemma hasDerivAt_hidden (Θ dΘ : WideParams m h) (v : Fin (m 0) → ℝ) (l : ℕ) (i : Fin (m l)) :
    HasDerivAt (fun t : ℝ => hidden (Θ + t • dΘ) v l i) (dhidden Θ dΘ v l i) 0 := by
  induction l with
  | zero => simpa [hidden, dhidden] using hasDerivAt_const (0 : ℝ) (v i)
  | succ l ih =>
    have e : (fun t : ℝ => hidden (Θ + t • dΘ) v (l + 1) i)
        = fun t => ∑ j, (layer Θ l i j + t * layer dΘ l i j) * hidden (Θ + t • dΘ) v l j := by
      funext t
      simp only [hidden, mulVec, dotProduct, layer_line]
    have h1 : ∀ j, HasDerivAt (fun t : ℝ => layer Θ l i j + t * layer dΘ l i j) (layer dΘ l i j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (layer dΘ l i j)).const_add (layer Θ l i j)
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (ih j)
    rw [e]
    refine h2.congr_deriv ?_
    simp only [dhidden, Pi.add_apply, mulVec, dotProduct, zero_smul, add_zero, zero_mul, Finset.sum_add_distrib]

lemma differentiable_layer (l : ℕ) (i : Fin (m (l + 1))) (j : Fin (m l)) :
    Differentiable ℝ fun Θ : WideParams m h => layer Θ l i j := by
  unfold layer
  split_ifs
  · simp only [Matrix.of_apply]; fun_prop
  · simp

lemma differentiable_hidden (v : Fin (m 0) → ℝ) (l : ℕ) (i : Fin (m l)) :
    Differentiable ℝ fun Θ : WideParams m h => hidden Θ v l i := by
  induction l with
  | zero => simp only [hidden]; fun_prop
  | succ l ih =>
    simp only [hidden, mulVec, dotProduct]
    exact Differentiable.fun_sum fun j _ => (differentiable_layer l i j).mul (ih j)

lemma differentiable_wideNet (v : Fin (m 0) → ℝ) : Differentiable ℝ fun Θ : WideParams m h => wideNet Θ v := by
  unfold wideNet dotProduct
  refine Differentiable.fun_sum fun i _ => ?_
  exact Differentiable.mul (by fun_prop) (differentiable_hidden v h i)

lemma fderiv_wideNet (Θ dΘ : WideParams m h) (v : Fin (m 0) → ℝ) :
    fderiv ℝ (fun Θ : WideParams m h => wideNet Θ v) Θ dΘ
      = (fun i => dΘ (Sum.inl i)) ⬝ᵥ hidden Θ v h + (fun i => Θ (Sum.inl i)) ⬝ᵥ dhidden Θ dΘ v h := by
  have line : HasDerivAt (fun t : ℝ => Θ + t • dΘ) dΘ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dΘ).const_add Θ
  have d0 : HasFDerivAt (fun Θ : WideParams m h => wideNet Θ v) (fderiv ℝ (fun Θ : WideParams m h => wideNet Θ v) Θ) (Θ + (0 : ℝ) • dΘ) := by
    rw [zero_smul, add_zero]; exact (differentiable_wideNet v Θ).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => wideNet (Θ + t • dΘ) v) (fderiv ℝ (fun Θ : WideParams m h => wideNet Θ v) Θ dΘ) 0 := by
    have h0 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => Θ + t • dΘ) (0 : ℝ) d0 line
    exact h0
  have h2 : HasDerivAt (fun t : ℝ => wideNet (Θ + t • dΘ) v)
      (∑ i, (dΘ (Sum.inl i) * hidden Θ v h i + Θ (Sum.inl i) * dhidden Θ dΘ v h i)) 0 := by
    have e : (fun t : ℝ => wideNet (Θ + t • dΘ) v)
        = fun t => ∑ i, (Θ (Sum.inl i) + t * dΘ (Sum.inl i)) * hidden (Θ + t • dΘ) v h i := by
      funext t; simp [wideNet, dotProduct]
    have a1 : ∀ i, HasDerivAt (fun t : ℝ => Θ (Sum.inl i) + t * dΘ (Sum.inl i)) (dΘ (Sum.inl i)) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dΘ (Sum.inl i))).const_add (Θ (Sum.inl i))
    have a2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (a1 i).mul (hasDerivAt_hidden Θ dΘ v h i)
    rw [e]
    refine a2.congr_deriv ?_
    simp
  rw [h1.unique h2, Finset.sum_add_distrib]
  rfl

end Defs

/-! ## Aligned parameters -/

section Aligned
variable {m : ℕ → ℕ} {h : ℕ} (Q : (l : ℕ) → Matrix (Fin (m (l + 1))) (Fin (m l)) ℝ) (v₀ : Fin (m 0) → ℝ) (ω : Fin h → ℝ)

/-- `v_l = Q_l ⋯ Q_1 v₀`. -/
noncomputable def axis : (l : ℕ) → Fin (m l) → ℝ
  | 0 => v₀
  | l + 1 => Q l *ᵥ axis l

/-- The wide network that belongs to the parameters `θ` of the network with one neuron per layer. -/
noncomputable def lift (θ : Params h) : WideParams m h :=
  WithLp.toLp 2 (Sum.elim (fun i => θ 0 * axis Q v₀ h i)
    fun s => ω s.1 * Q s.1 s.2.1 s.2.2 + (θ s.1.succ - ω s.1) * (axis Q v₀ (s.1 + 1) s.2.1 * axis Q v₀ s.1 s.2.2))

/-- The linear part of `lift`. -/
noncomputable def liftDir (u : Params h) : WideParams m h :=
  WithLp.toLp 2 (Sum.elim (fun i => u 0 * axis Q v₀ h i)
    fun s => u s.1.succ * (axis Q v₀ (s.1 + 1) s.2.1 * axis Q v₀ s.1 s.2.2))

lemma lift_start : lift Q v₀ ω (start ω) = wideStart ω Q := by
  unfold lift wideStart start
  congr 1
  funext s
  rcases s with i | s <;> simp

lemma lift_sub (θ u : Params h) (η r : ℝ) : lift Q v₀ ω θ - η • (r • liftDir Q v₀ u) = lift Q v₀ ω (θ - η • (r • u)) := by
  ext s
  rcases s with i | s
  · simp [lift, liftDir]; ring
  · simp [lift, liftDir]; ring

variable {Q v₀ ω} (hQ : ∀ l < h, (Q l)ᵀ * Q l = 1) (hv : v₀ ⬝ᵥ v₀ = 1)
include hQ

lemma axis_back {l : ℕ} (hl : l < h) : axis Q v₀ (l + 1) ᵥ* Q l = axis Q v₀ l := by
  show (Q l *ᵥ axis Q v₀ l) ᵥ* Q l = _
  rw [← mulVec_transpose, mulVec_mulVec, hQ l hl, one_mulVec]

include hv

lemma axis_unit {l : ℕ} (hl : l ≤ h) : axis Q v₀ l ⬝ᵥ axis Q v₀ l = 1 := by
  induction l with
  | zero => exact hv
  | succ l ih =>
    have h1 : axis Q v₀ (l + 1) ⬝ᵥ axis Q v₀ (l + 1) = axis Q v₀ (l + 1) ⬝ᵥ (Q l *ᵥ axis Q v₀ l) := rfl
    rw [h1, dotProduct_mulVec, axis_back hQ (by omega)]
    exact ih (by omega)

omit hQ hv in
lemma layer_lift (θ : Params h) {l : ℕ} (hl : l < h) : layer (lift Q v₀ ω θ) l
    = ω ⟨l, hl⟩ • Q l + (θ (Fin.succ ⟨l, hl⟩) - ω ⟨l, hl⟩) • vecMulVec (axis Q v₀ (l + 1)) (axis Q v₀ l) := by
  ext i j
  simp [layer, hl, lift, vecMulVec_apply]

lemma layer_lift_mulVec (θ : Params h) {l : ℕ} (hl : l < h) :
    layer (lift Q v₀ ω θ) l *ᵥ axis Q v₀ l = θ (Fin.succ ⟨l, hl⟩) • axis Q v₀ (l + 1) := by
  rw [layer_lift θ hl, add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, axis_unit hQ hv hl.le]
  ext i
  simp [axis]
  ring

lemma vecMul_layer_lift (θ : Params h) {l : ℕ} (hl : l < h) :
    axis Q v₀ (l + 1) ᵥ* layer (lift Q v₀ ω θ) l = θ (Fin.succ ⟨l, hl⟩) • axis Q v₀ l := by
  rw [layer_lift θ hl, vecMul_add, vecMul_smul, vecMul_smul, axis_back hQ hl, vecMul_vecMulVec, axis_unit hQ hv (by omega : l + 1 ≤ h)]
  ext i
  simp
  ring

/-- The hidden weights below layer `l`. -/
def below (h l : ℕ) : Finset (Fin h) := Finset.univ.filter fun i => i.val < l

omit hQ hv in
lemma below_succ {l : ℕ} (hl : l < h) : below h (l + 1) = insert ⟨l, hl⟩ (below h l) := by
  ext i; simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

omit hQ hv in
lemma notMem_below {l : ℕ} (hl : l < h) : (⟨l, hl⟩ : Fin h) ∉ below h l := by simp [below]

omit hQ hv in
lemma below_top : below h h = Finset.univ := by ext i; simp [below]

/-- The layer values of an aligned network. -/
lemma hidden_lift (θ : Params h) {l : ℕ} (hl : l ≤ h) :
    hidden (lift Q v₀ ω θ) v₀ l = (∏ i ∈ below h l, θ i.succ) • axis Q v₀ l := by
  induction l with
  | zero => simp [hidden, axis, below]
  | succ l ih =>
    have hl' : l < h := by omega
    show layer (lift Q v₀ ω θ) l *ᵥ hidden (lift Q v₀ ω θ) v₀ l = _
    rw [ih (by omega), mulVec_smul, layer_lift_mulVec hQ hv θ hl', smul_smul, below_succ hl', Finset.prod_insert (notMem_below hl'),
      mul_comm]

/-- The derivative of the layer values of an aligned network, along the axis. -/
lemma axis_dhidden (θ : Params h) (dΘ : WideParams m h) {l : ℕ} (hl : l ≤ h) :
    axis Q v₀ l ⬝ᵥ dhidden (lift Q v₀ ω θ) dΘ v₀ l
      = ∑ i ∈ below h l, (∏ j ∈ (below h l).erase i, θ j.succ) * (axis Q v₀ (i + 1) ⬝ᵥ (layer dΘ i *ᵥ axis Q v₀ i)) := by
  induction l with
  | zero => simp [dhidden, below]
  | succ l ih =>
    have hl' : l < h := by omega
    have e : axis Q v₀ (l + 1) ⬝ᵥ dhidden (lift Q v₀ ω θ) dΘ v₀ (l + 1)
        = axis Q v₀ (l + 1) ⬝ᵥ (layer dΘ l *ᵥ hidden (lift Q v₀ ω θ) v₀ l)
          + axis Q v₀ (l + 1) ⬝ᵥ (layer (lift Q v₀ ω θ) l *ᵥ dhidden (lift Q v₀ ω θ) dΘ v₀ l) := by
      rw [← dotProduct_add]; rfl
    rw [e, hidden_lift hQ hv θ (by omega), mulVec_smul, dotProduct_smul, dotProduct_mulVec (axis Q v₀ (l + 1)) (layer (lift Q v₀ ω θ) l),
      vecMul_layer_lift hQ hv θ hl', smul_dotProduct, ih (by omega), below_succ hl', Finset.sum_insert (notMem_below hl'),
      Finset.erase_insert (notMem_below hl')]
    simp only [smul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : (⟨l, hl'⟩ : Fin h) ≠ i := fun e => notMem_below hl' (e ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert fun hh => notMem_below hl' (Finset.mem_of_mem_erase hh)]
    ring

omit hQ hv in
lemma prod_erase_succ (θ : Params h) (l : Fin h) :
    ∏ j ∈ Finset.univ.erase l.succ, θ j = θ 0 * ∏ j ∈ Finset.univ.erase l, θ j.succ := by
  have e : Finset.univ.erase l.succ = insert 0 ((Finset.univ.erase l).map (Fin.succEmb h)) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Fin.succ_ne_zero, eq_comm]
    · simp
  rw [e, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

/-- The prediction of an aligned network is the prediction of the network with one neuron per layer. -/
lemma wideNet_lift (θ : Params h) (x : ℝ) : wideNet (lift Q v₀ ω θ) (x • v₀) = net θ x := by
  have hs : ∀ l, hidden (lift Q v₀ ω θ) (x • v₀) l = x • hidden (lift Q v₀ ω θ) v₀ l := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => simp only [hidden, ih, mulVec_smul]
  unfold wideNet
  rw [hs, hidden_lift hQ hv θ le_rfl, below_top]
  have e : (fun i => lift Q v₀ ω θ (Sum.inl i)) = θ 0 • axis Q v₀ h := by funext i; simp [lift]
  rw [e, smul_dotProduct, dotProduct_smul, dotProduct_smul, axis_unit hQ hv le_rfl]
  unfold net
  rw [Fin.prod_univ_succ]
  simp only [smul_eq_mul]; ring

/-- The gradient of the prediction at an aligned network. -/
lemma fderiv_lift (θ : Params h) : fderiv ℝ (fun Θ : WideParams m h => wideNet Θ v₀) (lift Q v₀ ω θ)
    = InnerProductSpace.toDual ℝ (WideParams m h) (liftDir Q v₀ (others θ)) := by
  ext dΘ
  have e : (fun i => lift Q v₀ ω θ (Sum.inl i)) = θ 0 • axis Q v₀ h := by funext i; simp [lift]
  rw [fderiv_wideNet, hidden_lift hQ hv θ le_rfl, e, smul_dotProduct, axis_dhidden hQ hv θ dΘ le_rfl, below_top,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · rw [dotProduct_smul, dotProduct, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [liftDir, others_apply, prod_erase_zero]
    ring
  · rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type, ← mul_assoc, ← prod_erase_succ]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [liftDir, others_apply, layer]
    ring

/-- One gradient step of an aligned network is one gradient step of the network with one neuron per layer. -/
theorem wideStep_lift (η : ℝ) (S : Multiset (ℝ × ℝ)) (θ : Params h) :
    wideStep η v₀ S (lift Q v₀ ω θ) = lift Q v₀ ω (gdStep η S θ) := by
  have hs : ∀ (Θ : WideParams m h) (x : ℝ), wideNet Θ (x • v₀) = wideNet Θ v₀ * x := fun Θ x => by
    have h1 : ∀ l, hidden Θ (x • v₀) l = x • hidden Θ v₀ l := fun l => by
      induction l with
      | zero => rfl
      | succ l ih => simp only [hidden, ih, mulVec_smul]
    unfold wideNet
    rw [h1, dotProduct_smul, smul_eq_mul, mul_comm]
  have e : (wideTrainLoss v₀ S : WideParams m h → ℝ) = fun Θ =>
      avgYY S - 2 * avgXY S * wideNet Θ v₀ + avgXX S * wideNet Θ v₀ ^ 2 := by
    funext Θ
    have key : (S.map fun z : ℝ × ℝ => (z.2 - wideNet Θ (z.1 • v₀)) ^ 2).sum = (S.map fun z => z.2 ^ 2).sum
        - 2 * (S.map fun z => z.1 * z.2).sum * wideNet Θ v₀ + (S.map fun z => z.1 ^ 2).sum * wideNet Θ v₀ ^ 2 := by
      induction S using Multiset.induction_on with
      | empty => simp
      | cons z S ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [ih, hs]; ring
    unfold wideTrainLoss avgYY avgXY avgXX
    rw [key]; ring
  have hF : HasFDerivAt (fun Θ : WideParams m h => wideNet Θ v₀)
      (InnerProductSpace.toDual ℝ (WideParams m h) (liftDir Q v₀ (others θ))) (lift Q v₀ ω θ) := by
    rw [← fderiv_lift (ω := ω) hQ hv θ]; exact (differentiable_wideNet v₀ _).hasFDerivAt
  have hβ : wideNet (lift Q v₀ ω θ) v₀ = ∏ l, θ l := by
    have := wideNet_lift (ω := ω) hQ hv θ 1
    rw [one_smul] at this
    rw [this]; unfold net; ring
  have h2 : HasFDerivAt (wideTrainLoss v₀ S) (InnerProductSpace.toDual ℝ (WideParams m h)
      ((2 * (avgXX S * (∏ l, θ l) - avgXY S)) • liftDir Q v₀ (others θ))) (lift Q v₀ ω θ) := by
    rw [e]
    refine (((hasFDerivAt_const (avgYY S) _).sub (hF.const_mul (2 * avgXY S))).add
      ((hF.pow 2).const_mul (avgXX S))).congr_fderiv ?_
    ext dΘ
    rw [hβ]
    simp
    ring
  unfold wideStep gdStep
  rw [(hasGradientAt_iff_hasFDerivAt.2 h2).gradient, gradient_trainLoss, lift_sub]

/-- **The wide network and the network with one neuron per layer define the same learning rule.** -/
theorem wideRule_eq (η : ℝ) : wideRule η v₀ (wideStart ω Q) = twoStepRule η (start ω) := by
  funext S z
  unfold wideRule twoStepRule
  rw [← lift_start Q v₀ ω, wideStep_lift hQ hv, wideStep_lift hQ hv, wideNet_lift hQ hv]

end Aligned

/-! ## The theorem for any width -/

/-- **Two gradient steps, any width.** `K ≥ 2` folds of size `b ≥ 1`, `L = (K-1) b`, and `q` is the odd number among `K-2` and `K-1`.
The network `f(v) = aᵀ W_h ⋯ W_1 v` has `h = (q-1)/2` hidden layers of arbitrary widths `m 1, …, m h`; the inputs are `x v₀` with
`x = ±1` and a unit vector `v₀` of `ℝ^{m 0}` (for `m 0 = 1` and `v₀ = 1` the input is the number `x`). Every fold starts at `a = 0`,
`W_l = ω_l Q_l` with matrices `Q_l` with orthonormal columns and takes two full-batch gradient steps, with one step size `η`, on the
average squared loss; the same loss scores the held-out points. There are `η > 0` and `ω_l > 0`, depending on `K` and `b` only, such
that for all widths, all such `Q`, and all laws of uncorrelated signs, `D > 0` and `C = (L C((K-2)b, q-1) / C(L, q)) D`. For even `K` the factor
is `μ_{K,b}`. -/
theorem two_steps_network_wide {K b q : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    (∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
      ∀ (m : ℕ → ℕ) (Q : (l : ℕ) → Matrix (Fin (m (l + 1))) (Fin (m l)) ℝ) (v₀ : Fin (m 0) → ℝ),
        (∀ l < (q - 1) / 2, (Q l)ᵀ * Q l = 1) → v₀ ⬝ᵥ v₀ = 1 →
      ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P], SignData P →
        0 < Dn K b (wideRule η v₀ (wideStart ω Q)) P ∧
        Cn K b (wideRule η v₀ (wideStart ω Q)) P
          = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q
            * Dn K b (wideRule η v₀ (wideStart ω Q)) P) ∧
    (Even K → (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q = mu K b) := by
  obtain ⟨⟨η, ω, h3, h4, H⟩, H'⟩ := two_steps_network hK hb hq hqK
  refine ⟨⟨η, ω, h3, h4, fun m Q v₀ hQ hv P _ hP => ?_⟩, H'⟩
  rw [wideRule_eq hQ hv]
  exact H P hP

/-! ## One number as input, all hidden layers of the same width -/

/-- Widths of a network with one number as input and hidden layers of width `w`. -/
def widths (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | _ + 1 => w

/-- The first matrix is the column `u`, the others are the square matrices `O 0, O 1, …`. -/
def layersOf {w : ℕ} (u : Fin w → ℝ) (O : ℕ → Matrix (Fin w) (Fin w) ℝ) :
    (l : ℕ) → Matrix (Fin (widths w (l + 1))) (Fin (widths w l)) ℝ
  | 0 => Matrix.of fun i _ => u i
  | l + 1 => O l

lemma layersOf_orth {w : ℕ} {u : Fin w → ℝ} {O : ℕ → Matrix (Fin w) (Fin w) ℝ} (hu : u ⬝ᵥ u = 1) (hO : ∀ l, (O l)ᵀ * O l = 1)
    (l : ℕ) : (layersOf u O l)ᵀ * layersOf u O l = 1 := by
  cases l with
  | zero =>
    ext i j
    have hi : i = j := Subsingleton.elim (α := Fin 1) i j
    subst hi
    rw [one_apply_eq]
    exact hu
  | succ l => exact hO l

/-- **Two gradient steps, fixed width.** As `two_steps_network_wide`, for one number `x` as input and `h = (q-1)/2` hidden layers of the
same width `w`, started at `a = 0`, `W_1 = ω_1 u` with a unit vector `u` and `W_{l+2} = ω_{l+2} O_l` with orthogonal matrices `O_l`. The
step size and the layer scales do not depend on the width. -/
theorem two_steps_network_width {K b q : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
      ∀ (w : ℕ) (u : Fin w → ℝ) (O : ℕ → Matrix (Fin w) (Fin w) ℝ), u ⬝ᵥ u = 1 → (∀ l, (O l)ᵀ * O l = 1) →
      ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P], SignData P →
        0 < Dn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) P ∧
        Cn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) P
          = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q
            * Dn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) P := by
  obtain ⟨⟨η, ω, h3, h4, H⟩, -⟩ := two_steps_network_wide hK hb hq hqK
  refine ⟨η, ω, h3, h4, fun w u O hu hO P _ hP => ?_⟩
  exact H (widths w) (layersOf u O) (fun _ => 1) (fun l _ => layersOf_orth hu hO l)
    (by show ∑ _i : Fin 1, (1 : ℝ) * 1 = 1; simp) P hP

end TwoStepNetwork
