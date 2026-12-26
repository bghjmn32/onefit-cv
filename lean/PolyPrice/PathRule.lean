import PolyPrice.PathGate
/-! # A training rule with unit step size at every step -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

section
variable {m r d K b T : ℕ}

/-- A sample with `T` additional scalar noises. -/
abbrev Zc (m r d T : ℕ) := Zp m r d × (Fin T → ℝ)
/-- Parameters with an additional clock. -/
abbrev Tc (m r d : ℕ) := Xl (Ix m r d)
/-- Readouts with an additional clock. -/
abbrev Ec (m r : ℕ) := Xl (Ox m r)

lemma app_add {ι : Type*} [Fintype ι] (e e' : EuclideanSpace ℝ ι) (c c' : ℝ) : app (e + e') (c + c') = app e c + app e' c' :=
  ext_xl rfl rfl
lemma app_smul {ι : Type*} [Fintype ι] (s : ℝ) (e : EuclideanSpace ℝ ι) (c : ℝ) : app (s • e) (s * c) = s • app e c :=
  ext_xl rfl rfl

/-- The readout map: the original readout together with the clock. -/
noncomputable def rdC (z : Zc m r d T) : Tc m r d →L[ℝ] Ec m r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => app (rdP z.1 (drp θ)) (clk θ)
      map_add' := fun θ θ' => by rw [map_add, map_add, map_add, app_add]
      map_smul' := fun s θ => by rw [map_smul, map_smul, map_smul, smul_eq_mul, app_smul]; rfl }

lemma rdC_app (z : Zc m r d T) (θ : Tc m r d) : rdC z θ = app (rdP z.1 (drp θ)) (clk θ) := rfl

lemma measurable_app {ι : Type*} [Fintype ι] (c : ℝ) : Measurable fun e : EuclideanSpace ℝ ι => app e c := by
  have h : Measurable fun e : EuclideanSpace ℝ ι => (Sum.elim e.ofLp fun _ => c : ι ⊕ Unit → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    rcases i with i | u
    · exact (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.measurable
    · exact measurable_const
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

/-- Training loss, the same at every step: `Ψ⁺(e, c) = a(c) Ψ(e) - c`. -/
noncomputable def PsiC (e : Ec m r) : ℝ := open' (stp r) (clk e) * Psi (drp e) - clk e

lemma temperate_PsiC : (PsiC : Ec m r → ℝ).HasTemperateGrowth :=
  (((temperate_open (stp r)).comp (clk (ι := Ox m r)).hasTemperateGrowth).fun_mul
    (temperate_Psi.comp (drp (ι := Ox m r)).hasTemperateGrowth)).fun_sub (clk (ι := Ox m r)).hasTemperateGrowth

/-- Gradient of the training loss with respect to the readout. -/
noncomputable def gradC (e : Ec m r) : Ec m r := gradient PsiC e

lemma hasGradientAt_PsiC (e : Ec m r) : HasGradientAt PsiC (gradC e) e :=
  ((temperate_PsiC.1.differentiable (by simp)) e).hasGradientAt

lemma temperate_gradC : (gradC : Ec m r → Ec m r).HasTemperateGrowth := tg_temperate_gradient temperate_PsiC

lemma inner_gradC (e : Ep m r) (s : ℕ) (u : Ec m r) :
    inner ℝ (gradC (app e s)) u = (if s < stp r then 1 else 0) * inner ℝ (gradP e) (drp u) - clk u := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = if s < stp r then 1 else 0 := ⟨_, rfl⟩
  have h1 : (PsiC : Ec m r → ℝ) =ᶠ[𝓝 (app e (s : ℝ))] fun y => g * Psi (drp y) - clk y := by
    have hc : Tendsto (clk : Ec m r → ℝ) (𝓝 (app e (s : ℝ))) (𝓝 (s : ℝ)) := (clk (ι := Ox m r)).continuous.continuousAt
    refine (hc.eventually (open_near (stp r) s)).mono fun y hy => ?_
    unfold PsiC
    rw [hy, hg]
  have h2 : HasFDerivAt (fun y : Ec m r => g * Psi (drp y) - clk y)
      (g • (InnerProductSpace.toDual ℝ (Ep m r) (gradP e)).comp (drp (ι := Ox m r)) - clk) (app e (s : ℝ)) := by
    have a : HasFDerivAt (Psi : Ep m r → ℝ) (InnerProductSpace.toDual ℝ (Ep m r) (gradP e)) (drp (app e (s : ℝ))) :=
      (hasGradientAt_Psi e).hasFDerivAt
    exact ((a.comp _ (drp (ι := Ox m r)).hasFDerivAt).const_mul g).fun_sub (clk (ι := Ox m r)).hasFDerivAt
  have h3 := (hasGradientAt_PsiC (app e (s : ℝ))).hasFDerivAt.unique (h2.congr_of_eventuallyEq h1)
  have h4 := congrArg (fun L : Ec m r →L[ℝ] ℝ => L u) h3
  simp only [InnerProductSpace.toDual_apply_apply] at h4
  rw [h4, ← hg]
  rfl

lemma inner_adjC (z : Zc m r d T) (θ : Tp m r d) (s : ℕ) (u : Tc m r d) :
    inner ℝ (ContinuousLinearMap.adjoint (rdC z) (gradC (rdC z (app θ s)))) u
      = (if s < stp r then 1 else 0) * inner ℝ (ContinuousLinearMap.adjoint (rdP z.1) (gradP (rdP z.1 θ))) (drp u) - clk u := by
  rw [ContinuousLinearMap.adjoint_inner_left, show rdC z (app θ (s : ℝ)) = app (rdP z.1 θ) (s : ℝ) from rfl, inner_gradC,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Evaluation score: step `T` shows the original score, a step `t < T` shows only
`f_H(ξ^{(t)})`. Every term is squashed before it is multiplied by the gate. -/
noncomputable def scoreC (H tau lam : ℝ) (T : ℕ) (z : Zc m r d T) (e : Ec m r) : ℝ :=
  gate T (clk e) * scoreP H tau lam z.1 (drp e) + ∑ t : Fin T, gate t (clk e) * sq H (z.2 t)

lemma scoreC_last (H tau lam : ℝ) (z : Zc m r d T) (e : Ep m r) : scoreC H tau lam T z (app e (T : ℝ)) = scoreP H tau lam z.1 e := by
  unfold scoreC
  rw [clk_app, drp_app, gate_nat, ite_eq_left rfl, one_mul, Finset.sum_eq_zero, add_zero]
  intro t _
  rw [gate_nat, ite_eq_right (by have := t.2; omega), zero_mul]

lemma scoreC_early (H tau lam : ℝ) (z : Zc m r d T) (e : Ep m r) (t : Fin T) :
    scoreC H tau lam T z (app e ((t : ℕ) : ℝ)) = sq H (z.2 t) := by
  unfold scoreC
  rw [clk_app, drp_app, gate_nat, ite_eq_right (by have := t.2; omega), zero_mul, zero_add, Finset.sum_eq_single t]
  · rw [gate_nat, ite_eq_left rfl, one_mul]
  · intro s _ hs
    rw [gate_nat, ite_eq_right (fun h => hs (Fin.ext h.symm)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma measurable_scoreC (H tau lam : ℝ) : Measurable (Function.uncurry (scoreC H tau lam T : Zc m r d T → Ec m r → ℝ)) := by
  have hg : ∀ t : ℕ, Measurable fun q : Zc m r d T × Ec m r => gate t (clk q.2) := fun t => by
    have a : Measurable fun e : Ec m r => gate t (clk e) :=
      (temperate_gate t).1.continuous.measurable.comp (clk (ι := Ox m r)).continuous.measurable
    exact a.comp measurable_snd
  have h1 : Measurable fun q : Zc m r d T × Ec m r => scoreP H tau lam q.1.1 (drp q.2) := by
    have a1 : Measurable fun q : Zc m r d T × Ec m r => q.1.1 := measurable_fst.comp measurable_fst
    have a2 : Measurable (drp : Ec m r → Ep m r) := (drp (ι := Ox m r)).continuous.measurable
    have a3 : Measurable fun q : Zc m r d T × Ec m r => drp q.2 := a2.comp measurable_snd
    have a4 : Measurable fun q : Zp m r d × Ep m r => scoreP H tau lam q.1 q.2 := measurable_scoreP H tau lam
    have a : Measurable fun q : Zc m r d T × Ec m r => ((q.1.1, drp q.2) : Zp m r d × Ep m r) := a1.prodMk a3
    exact Measurable.comp (g := fun q : Zp m r d × Ep m r => scoreP H tau lam q.1 q.2)
      (f := fun q : Zc m r d T × Ec m r => ((q.1.1, drp q.2) : Zp m r d × Ep m r)) a4 a
  have h2 : ∀ t : Fin T, Measurable fun q : Zc m r d T × Ec m r => sq H (q.1.2 t) := fun t =>
    (measurable_sq H).comp ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun q : Zc m r d T × Ec m r => gate T (clk q.2) * scoreP H tau lam q.1.1 (drp q.2) := (hg T).mul h1
  have h4 : Measurable fun q : Zc m r d T × Ec m r => ∑ t : Fin T, gate t (clk q.2) * sq H (q.1.2 t) :=
    Finset.measurable_fun_sum _ fun t _ => (hg t).mul (h2 t)
  have h5 : Measurable fun q : Zc m r d T × Ec m r =>
      gate T (clk q.2) * scoreP H tau lam q.1.1 (drp q.2) + ∑ t : Fin T, gate t (clk q.2) * sq H (q.1.2 t) := h3.add h4
  exact h5

/-- Training rule: full-batch gradient descent with step size 1 at every step, one initial value
for all folds, no momentum, no decay. -/
noncomputable def specC (H tau lam : ℝ) (m r d K b T : ℕ) : GDSpec (Zc m r d T) (Tc m r d) (Ec m r) K b where
  read := rdC
  grad _ := gradC
  score := scoreC H tau lam T
  init _ := app (mkT 0 0 (fun _ => 1) 0) 0
  keep _ := 1
  mom _ := 0
  lr _ := 1
  ext _ := 0
  wt _ _ _ := 1
  meas_read θ := (measurable_app (clk θ)).comp ((measurable_rdP (drp θ)).comp measurable_fst)
  meas_grad := temperate_gradC.1.continuous.measurable.comp measurable_snd
  meas_score := measurable_scoreC H tau lam

lemma par_succC (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (specC H tau lam m r d K b T).par x k B (t + 1) = (specC H tau lam m r d K b T).par x k B t
      - (Lr K b)⁻¹ • ∑ a ∈ GDSpec.trainPts k B,
        ContinuousLinearMap.adjoint (rdC (x a)) (gradC (rdC (x a) ((specC H tau lam m r d K b T).par x k B t))) := by
  simp only [GDSpec.par, GDSpec.run, GDSpec.gsum, specC, one_smul, zero_smul, zero_add, sub_zero, Lr]

lemma card_trainPts (hK : 2 ≤ K) (k : Fin K) : ((GDSpec.trainPts (b := b) k ∅).card : ℝ) = Lr K b := by
  have h : (GDSpec.trainPts (b := b) k ∅) = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext p
    simp [GDSpec.trainPts]
  rw [h, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rfl

theorem par_eqC (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (k : Fin K) (t : ℕ) :
    (specC H tau lam m r d K b T).par x k ∅ t = app ((specP H tau lam m r d K b).par (fun p => (x p).1) k ∅ t) t := by
  have hL := Lr_pos hK hb
  induction t with
  | zero =>
    show app (mkT 0 0 (fun _ => 1) 0) 0 = app _ ((0 : ℕ) : ℝ)
    rw [Nat.cast_zero]; rfl
  | succ t ih =>
    rw [par_succC, ih, par_succ]
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (specP H tau lam m r d K b).par (fun p => (x p).1) k ∅ t := ⟨_, rfl⟩
    rw [← hθ]
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_sub_left, real_inner_smul_left, sum_inner, inner_xl (app θ _), inner_xl (app _ _)]
    simp only [inner_adjC, drp_app, clk_app]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, card_trainPts hK, mul_sub, inv_mul_cancel_left₀ hL.ne']
    push_cast
    ring

theorem phiC_last (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (k : Fin K) (z : Zc m r d T) :
    ((specC H tau lam m r d K b T).toCV T).φ x k ∅ z
      = ((specP H tau lam m r d K b).toCV T).φ (fun p => (x p).1) k ∅ z.1 := by
  show scoreC H tau lam T z (rdC z ((specC H tau lam m r d K b T).par x k ∅ T)) = _
  rw [par_eqC hK hb, rdC_app, drp_app, clk_app, scoreC_last]
  rfl

theorem phiC_early (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (k : Fin K) (z : Zc m r d T) (t : Fin T) :
    ((specC H tau lam m r d K b T).toCV t).φ x k ∅ z = sq H (z.2 t) := by
  show scoreC H tau lam T z (rdC z ((specC H tau lam m r d K b T).par x k ∅ t)) = _
  rw [par_eqC hK hb, rdC_app, drp_app, clk_app, scoreC_early]

end
end PolyPrice.Train
