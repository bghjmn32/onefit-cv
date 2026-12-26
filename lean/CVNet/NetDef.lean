import CVNet.TraceMain
import CVNet.TemperateGrowth
/-! # Networks with `tanh` units: definitions -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet

/-- A sample: `d`-dimensional features and a 0/1 label. -/
abbrev Smp (d : ℕ) := EuclideanSpace ℝ (Fin d) × Bool

/-- Parameters above the first layer: `H` matrices of size `m × m`, `H+1` groups of biases,
output weights and output bias. -/
abbrev UpIx (m H : ℕ) := (Fin H × Fin m × Fin m) ⊕ (Fin (H + 1) × Fin m) ⊕ Fin m ⊕ Unit
abbrev Up (m H : ℕ) := EuclideanSpace ℝ (UpIx m H)

/-- All parameters: first-layer weights `W ∈ ℝ^{m × d}` and the upper-layer parameters `v`. -/
abbrev Par (d m H : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Up m H)
/-- The readout: the `m` linear readings `W x` of the first layer together with the upper-layer
parameters `v`. -/
abbrev Rd (m H : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin m) × Up m H)

section net
variable {m H : ℕ}

/-- Bias of unit `i` in layer `l` (zero beyond the number of layers). -/
noncomputable def bias (v : Up m H) (l : ℕ) (i : Fin m) : ℝ :=
  if h : l < H + 1 then v (.inr (.inl (⟨l, h⟩, i))) else 0
/-- The `l`-th hidden matrix. -/
noncomputable def wmat (v : Up m H) (l : ℕ) (i j : Fin m) : ℝ :=
  if h : l < H then v (.inl (⟨l, h⟩, i, j)) else 0

/-- Output of layer `l`. -/
noncomputable def hid (e : Rd m H) : ℕ → Fin m → ℝ
  | 0 => fun i => Real.tanh (e.fst i + bias e.snd 0 i)
  | l + 1 => fun i => Real.tanh ((∑ j, wmat e.snd l i j * hid e l j) + bias e.snd (l + 1) i)

/-- Network output (a scalar). -/
noncomputable def netOut (e : Rd m H) : ℝ :=
  (∑ i, e.snd (.inr (.inr (.inl i))) * hid e H i) + e.snd (.inr (.inr (.inr ())))

/-- Numerical value of a label. -/
def lab (y : Bool) : ℝ := if y then 1 else 0
/-- Logistic loss. -/
noncomputable def logis (y : Bool) (f : ℝ) : ℝ := Real.log (1 + Real.exp f) - lab y * f
/-- Brier score (squared difference between predicted probability and label). -/
noncomputable def brier (y : Bool) (f : ℝ) : ℝ := ((1 + Real.exp (-f))⁻¹ - lab y) ^ 2
end net

/-- Linear readings of the first layer, `W ↦ W x`. -/
noncomputable def wxL (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun W := WithLp.toLp 2 fun i => ∑ j, W (i, j) * x j
  map_add' W W' := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c W := by
    ext i
    simp [Finset.mul_sum, mul_assoc]

/-- The readout map `(W, v) ↦ (W x, v)`. -/
noncomputable def rdL (d m H : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Par d m H →L[ℝ] Rd m H :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) (Up m H)).symm :
      (EuclideanSpace ℝ (Fin m) × Up m H) →L[ℝ] Rd m H).comp
    (((LinearMap.toContinuousLinearMap (wxL d m x)).prodMap (ContinuousLinearMap.id ℝ (Up m H))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m × Fin d)) (Up m H)) :
        Par d m H →L[ℝ] (EuclideanSpace ℝ (Fin m × Fin d) × Up m H)))

theorem rdL_fst (d m H : ℕ) (x : EuclideanSpace ℝ (Fin d)) (θ : Par d m H) (i : Fin m) :
    (rdL d m H x θ).fst i = ∑ j, θ.fst (i, j) * x j := rfl
theorem rdL_snd (d m H : ℕ) (x : EuclideanSpace ℝ (Fin d)) (θ : Par d m H) : (rdL d m H x θ).snd = θ.snd := rfl

/-- Training settings: initial values of the folds, step-size table, momentum, weight decay,
sample weights (mini-batches); none depends on the data. -/
structure HP (d m H K b : ℕ) where
  init : Fin K → Par d m H
  keep : ℕ → ℝ
  mom : ℕ → ℝ
  lr : ℕ → ℝ
  ext : ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ

/-- The training settings are bounded. -/
structure HP.Bdd {d m H K b : ℕ} (q : HP d m H K b) (T : ℕ) (A C₀ : ℝ) : Prop where
  init_le : ∀ k, ‖q.init k‖ ≤ C₀
  keep_le : ∀ t < T, |q.keep t| ≤ A
  mom_le : ∀ t < T, |q.mom t| ≤ A
  lr_le : ∀ t < T, |q.lr t| ≤ A
  ext_le : ∀ t < T, |q.ext t| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |q.wt k t s| ≤ A

/-- Gradient of the logistic loss with respect to the readout. -/
noncomputable def netGrad (m H : ℕ) (y : Bool) (e : Rd m H) : Rd m H := gradient (fun e => logis y (netOut e)) e

section TemperateNets
variable {m H : ℕ}

theorem tg_temperate_fst (i : Fin m) : (fun e : Rd m H => e.fst i).HasTemperateGrowth :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (Up m H))).hasTemperateGrowth

theorem tg_temperate_snd (ix : UpIx m H) : (fun e : Rd m H => e.snd ix).HasTemperateGrowth :=
  ((EuclideanSpace.proj ix : Up m H →L[ℝ] ℝ).comp
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) (Up m H))).hasTemperateGrowth

theorem tg_temperate_bias (l : ℕ) (i : Fin m) : (fun e : Rd m H => bias e.snd l i).HasTemperateGrowth := by
  by_cases h : l < H + 1
  · simpa only [bias, h, dite_true] using tg_temperate_snd (.inr (.inl (⟨l, h⟩, i)))
  · simpa only [bias, h, dite_false] using Function.HasTemperateGrowth.const (0 : ℝ)

theorem tg_temperate_wmat (l : ℕ) (i j : Fin m) : (fun e : Rd m H => wmat e.snd l i j).HasTemperateGrowth := by
  by_cases h : l < H
  · simpa only [wmat, h, dite_true] using tg_temperate_snd (.inl (⟨l, h⟩, i, j))
  · simpa only [wmat, h, dite_false] using Function.HasTemperateGrowth.const (0 : ℝ)

theorem tg_temperate_hid (l : ℕ) : ∀ i : Fin m, (fun e : Rd m H => hid e l i).HasTemperateGrowth := by
  induction l with
  | zero =>
    intro i
    exact tg_temperate_tanh.comp ((tg_temperate_fst i).fun_add (tg_temperate_bias 0 i))
  | succ l ih =>
    intro i
    exact tg_temperate_tanh.comp ((Function.HasTemperateGrowth.sum fun j _ =>
      (tg_temperate_wmat l i j).fun_mul (ih j)).fun_add (tg_temperate_bias (l + 1) i))

theorem tg_temperate_netOut : (fun e : Rd m H => netOut e).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.sum fun i _ =>
    (tg_temperate_snd (.inr (.inr (.inl i)))).fun_mul (tg_temperate_hid H i)).fun_add
    (tg_temperate_snd (.inr (.inr (.inr ()))))

theorem tg_temperate_logis (y : Bool) : (logis y).HasTemperateGrowth :=
  tg_temperate_softplus.fun_sub ((Function.HasTemperateGrowth.const (lab y)).fun_mul .id')

theorem tg_temperate_brier (y : Bool) : (brier y).HasTemperateGrowth :=
  (tg_temperate_sigmoid.fun_sub (Function.HasTemperateGrowth.const (lab y))).fun_pow 2

theorem tg_temperate_loss (y : Bool) : (fun e : Rd m H => logis y (netOut e)).HasTemperateGrowth :=
  (tg_temperate_logis y).comp tg_temperate_netOut

theorem tg_temperate_netGrad (y : Bool) : (netGrad m H y).HasTemperateGrowth :=
  tg_temperate_gradient (tg_temperate_loss y)

theorem tg_temperate_netScore (y : Bool) : (fun e : Rd m H => brier y (netOut e)).HasTemperateGrowth :=
  (tg_temperate_brier y).comp tg_temperate_netOut
end TemperateNets

theorem tg_measurable_label {d m H : ℕ} {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    (g : Bool → Rd m H → F) (hg : ∀ y, Continuous (g y)) :
    Measurable (Function.uncurry fun (z : Smp d) (e : Rd m H) => g z.2 e) := by
  have h : Measurable (Function.uncurry g) :=
    measurable_from_prod_countable_right fun y => (hg y).measurable
  exact h.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem measurable_rdL (d m H : ℕ) (ϑ : Par d m H) : Measurable fun z : Smp d => rdL d m H z.1 ϑ := by
  have h : Continuous fun x : EuclideanSpace ℝ (Fin d) => rdL d m H x ϑ := by
    refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ continuous_const)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j)
  exact h.measurable.comp measurable_fst
theorem measurable_netGrad (d m H : ℕ) :
    Measurable (Function.uncurry fun (z : Smp d) (e : Rd m H) => netGrad m H z.2 e) :=
  tg_measurable_label (netGrad m H) fun y => (tg_temperate_netGrad y).1.continuous
theorem measurable_netScore (d m H : ℕ) :
    Measurable (Function.uncurry fun (z : Smp d) (e : Rd m H) => brier z.2 (netOut e)) :=
  tg_measurable_label (fun y e => brier y (netOut e)) fun y => (tg_temperate_netScore y).1.continuous

/-- The tanh network trained on the logistic loss and evaluated by the Brier score. -/
noncomputable def netSpec {d m H K b : ℕ} (q : HP d m H K b) : GDSpec (Smp d) (Par d m H) (Rd m H) K b where
  read z := rdL d m H z.1
  grad z := netGrad m H z.2
  score z e := brier z.2 (netOut e)
  init := q.init
  keep := q.keep
  mom := q.mom
  lr := q.lr
  ext := q.ext
  wt := q.wt
  meas_read := measurable_rdL d m H
  meas_grad := measurable_netGrad d m H
  meas_score := measurable_netScore d m H

/-- Sub-Gaussian in every direction: `E exp(⟨x, u⟩² / C₁²) ≤ 2` for `‖u‖ ≤ 1`. The mean need not
be zero and the coordinates need not be independent; labels are arbitrary. -/
def SubG {d : ℕ} (C₁ : ℝ) (P : Measure (Smp d)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) ∂P ≤ 2

end CVNet
