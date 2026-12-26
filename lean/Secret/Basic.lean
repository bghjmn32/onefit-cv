import Secret.Iface
/-! # Measurability and change-of-mean lemmas shared by all blocks -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot measurable_dot measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret

section
variable {K b d : ℕ}

instance (u : Fin d → ℝ) : IsProbabilityMeasure (pop u) := by unfold pop; infer_instance
instance : IsProbabilityMeasure (prior K d) := by unfold prior; infer_instance

theorem slot_apply (a w : Fin d → ℝ) (s m : Fin K) : slot a w s m = if m = s then w else a := by
  unfold slot; rw [Function.update_apply]

@[fun_prop] theorem measurable_meanOf : Measurable (meanOf (d := d)) := by unfold meanOf; fun_prop
@[fun_prop] theorem measurable_sig : Measurable (sig (K := K) (d := d)) := by unfold sig; fun_prop

@[fun_prop] theorem measurable_shift : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => shift q.1 q.2 := by
  unfold shift meanOf; fun_prop

@[fun_prop] theorem measurable_avec (k : Fin K) : Measurable fun x : Pt K b → Raw d => avec x k := by
  unfold avec; fun_prop

theorem measurable_slot {A : Type*} [MeasurableSpace A] {f g : A → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) (s m : Fin K)
    (i : Fin d) : Measurable fun q => slot (f q) (g q) s m i := by
  simp only [slot_apply]
  split_ifs
  · exact (measurable_pi_apply i).comp hg
  · exact (measurable_pi_apply i).comp hf

theorem measurable_tform {A : Type*} [MeasurableSpace A] {y : A → Hid K d → ℝ} (hy : Measurable y) {v : A → Fin K → Fin d → ℝ}
    (hv : ∀ m i, Measurable fun q => v q m i) (l : Fin K) : Measurable fun q => tform (y q) l (v q) := by
  unfold tform ten
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun J _ => ?_) _
  exact ((measurable_pi_apply _).comp hy).mul (Finset.measurable_fun_prod _ fun m _ => hv m _)

/-- The secret term is jointly measurable in the hidden constants, the example and both blocks. -/
theorem measurable_sec {A : Type*} [MeasurableSpace A] (hard : Bool) (e0 : ℝ) (κ : ℕ) {h : A → Secrets K d} (hh : Measurable h)
    {z : A → Raw d} (hz : Measurable z) {a w : A → Fin d → ℝ} (ha : Measurable a) (hw : Measurable w) :
    Measurable fun q => sec hard e0 κ (h q) (z q) (a q) (w q) := by
  have h1 : Measurable fun q => ∑ s, tform (h q).1 (tagOf hard s) (slot (a q) (w q) s) :=
    Finset.measurable_fun_sum _ fun s _ => measurable_tform (measurable_fst.comp hh) (fun m i => measurable_slot ha hw s m i) _
  have hy : ∀ i, Measurable fun q => (h q).1 i := fun i => (measurable_pi_apply i).comp (measurable_fst.comp hh)
  have h2 : Measurable fun q => form0 (h q).1 (w q) (a q) := by unfold form0; fun_prop
  have h3 : Measurable fun q => form1 (h q).1 (z q).2 (a q) := by unfold form1; fun_prop
  have h4 : Measurable fun q => dot (z q).1 (w q) := measurable_dot₂ (measurable_fst.comp hz) hw
  have h5 : Measurable fun q => dot (sig (h q).1) (a q) := measurable_dot₂ (measurable_sig.comp (measurable_fst.comp hh)) ha
  have h6 : Measurable fun q => dot (meanOf (h q).2) (w q) := measurable_dot₂ (measurable_meanOf.comp (measurable_snd.comp hh)) hw
  unfold sec
  exact (((h1.const_mul _).const_mul _).add (h2.const_mul _)).add ((h3.mul h4).const_mul _) |>.add ((h5.mul h6).const_mul _)

/-- The final output weights are jointly measurable in the hidden constants and the data. -/
@[fun_prop] theorem measurable_wvec (hard : Bool) (e0 : ℝ) (κ : ℕ) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => wvec hard e0 κ q.1 q.2 := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun j => ?_
  unfold wvec
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun s _ => ?_) _
  exact measurable_sec hard e0 κ measurable_fst ((measurable_pi_apply s).comp measurable_snd)
    ((measurable_avec k).comp measurable_snd) measurable_const

/-- Changing the unknown mean is a shift of the first vector. -/
theorem pop_eq_map (u : Fin d → ℝ) : pop u = (pop 0).map fun z => (fun j => u j + z.1 j, z.2) := by
  have h1 : (Measure.pi fun j => gaussianReal (u j) 1) = (Measure.pi fun j : Fin d => gaussianReal ((0 : Fin d → ℝ) j) 1).map fun x j => u j + x j := by
    rw [Measure.pi_map_pi (μ := fun j : Fin d => gaussianReal ((0 : Fin d → ℝ) j) 1) (f := fun j x => u j + x)
      (fun j => (measurable_const_add _).aemeasurable)]
    congr 1
    funext j
    rw [gaussianReal_map_const_add]
    simp
  unfold pop
  rw [h1]
  have := Measure.map_prod_map (Measure.pi fun j : Fin d => gaussianReal ((0 : Fin d → ℝ) j) 1) (gs (Fin d))
    (f := fun x j => u j + x j) (g := id) (by fun_prop) measurable_id
  rw [Measure.map_id] at this
  rw [this]
  rfl

/-- The sample with unknown mean `d^{-1/2} v` is the shifted centred sample. -/
theorem sampleLaw_eq_map (v : Fin d → ℝ) : sampleLaw K b (pop (meanOf v)) = (sampleLaw K b (pop 0)).map (shift v) := by
  unfold sampleLaw
  have h1 := Measure.pi_map_pi (μ := fun _ : Pt K b => pop (0 : Fin d → ℝ)) (f := fun _ z => ((fun j => meanOf v j + z.1 j, z.2) : Raw d))
    (fun _ => (by fun_prop : Measurable fun z : Raw d => ((fun j => meanOf v j + z.1 j, z.2) : Raw d)).aemeasurable)
  simp only [← pop_eq_map] at h1
  exact h1.symm

/-- The risk is jointly measurable in the unknown mean and the output weights. -/
theorem measurable_risk {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => risk φ q.1 q.2 := by
  have h1 : ∀ q : (Fin d → ℝ) × (Fin d → ℝ), risk φ q.1 q.2 = ∫ z, φ (dot (fun j => q.1 j + z.1 j) q.2) ∂pop 0 := fun q => by
    unfold risk
    rw [pop_eq_map q.1, integral_map (by fun_prop)]
    exact (hφ.comp ((measurable_dot₂ measurable_fst measurable_const))).aestronglyMeasurable
  simp only [h1]
  have h2 : Measurable fun p : ((Fin d → ℝ) × (Fin d → ℝ)) × Raw d => φ (dot (fun j => p.1.1 j + p.2.1 j) p.1.2) :=
    hφ.comp (measurable_dot₂ (by fun_prop) (by fun_prop))
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := pop 0)).measurable

/-- `R̂` is jointly measurable in the data and the weights. -/
theorem measurable_RhatW {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun q : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => RhatW φ q.1 q.2 := by
  unfold RhatW
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun p _ => ?_) _
  have h1 : Measurable fun q : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => (q.1 p).1 :=
    measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst)
  have h2 : Measurable fun q : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => q.2 p.1 := (measurable_pi_apply p.1).comp measurable_snd
  exact hφ.comp (measurable_dot₂ h1 h2)

/-- The scaled error is jointly measurable in the unknown mean, the data and the weights. -/
theorem measurable_errW {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => errW φ q.1 q.2.1 q.2.2 := by
  have h1 : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => RhatW φ q.2.1 q.2.2 := by
    exact (measurable_RhatW hφ).comp measurable_snd
  have h3 : ∀ k : Fin K, Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => risk φ q.1 (q.2.2 k) := fun k => by
    have h4 : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => (q.1, q.2.2 k) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have h5 := (measurable_risk (d := d) hφ).comp h4
    simp only [Function.comp_def] at h5
    exact h5
  have h2 : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => RbarW φ q.1 q.2.2 := by
    unfold RbarW
    exact (Finset.measurable_fun_sum _ fun k _ => h3 k).div_const _
  unfold errW
  exact (h1.sub h2).const_mul _

/-- Composition form of `measurable_errW`. -/
theorem Measurable.errW {A : Type*} [MeasurableSpace A] {φ : ℝ → ℝ} (hφ : Measurable φ) {u : A → Fin d → ℝ} {x : A → Pt K b → Raw d}
    {W : A → Fin K → Fin d → ℝ} (hu : Measurable u) (hx : Measurable x) (hW : Measurable W) :
    Measurable fun a => errW φ (u a) (x a) (W a) := by
  have h2 : Measurable fun a => (u a, x a, W a) := hu.prodMk (hx.prodMk hW)
  have h := (measurable_errW (K := K) (b := b) (d := d) hφ).comp h2
  exact h

/-- Composition form of `measurable_RhatW`. -/
theorem Measurable.RhatW {A : Type*} [MeasurableSpace A] {φ : ℝ → ℝ} (hφ : Measurable φ) {x : A → Pt K b → Raw d}
    {W : A → Fin K → Fin d → ℝ} (hx : Measurable x) (hW : Measurable W) : Measurable fun a => RhatW φ (x a) (W a) := by
  have h2 : Measurable fun a => (x a, W a) := hx.prodMk hW
  have h := (measurable_RhatW (K := K) (b := b) (d := d) hφ).comp h2
  exact h

/-- Composition form of `measurable_wvec`. -/
theorem Measurable.wvec {A : Type*} [MeasurableSpace A] (hard : Bool) (e0 : ℝ) (κ : ℕ) {h : A → Secrets K d} {x : A → Pt K b → Raw d}
    (hh : Measurable h) (hx : Measurable x) : Measurable fun a => wvec hard e0 κ (h a) (x a) := by
  have h2 : Measurable fun a => (h a, x a) := hh.prodMk hx
  have h := (measurable_wvec (K := K) (b := b) (d := d) hard e0 κ).comp h2
  exact h

/-- Composition form of `measurable_shift`. -/
theorem Measurable.shift {A : Type*} [MeasurableSpace A] {v : A → Fin d → ℝ} {x : A → Pt K b → Raw d} (hv : Measurable v)
    (hx : Measurable x) : Measurable fun a => shift (v a) (x a) := by
  have h2 : Measurable fun a => (v a, x a) := hv.prodMk hx
  have h := (measurable_shift (K := K) (b := b) (d := d)).comp h2
  exact h

end

/-- Two properties that hold for all large parameters hold together. -/
theorem Ev.and {P Q : ℝ → ℕ → ℕ → Prop} (hP : Ev P) (hQ : Ev Q) : Ev fun e κ b => P e κ b ∧ Q e κ b := by
  obtain ⟨e1, h1, H1⟩ := hP
  obtain ⟨e2, h2, H2⟩ := hQ
  refine ⟨min e1 e2, lt_min h1 h2, fun e0 h0 hle => ?_⟩
  obtain ⟨k1, K1⟩ := H1 e0 h0 (hle.trans (min_le_left _ _))
  obtain ⟨k2, K2⟩ := H2 e0 h0 (hle.trans (min_le_right _ _))
  refine ⟨max k1 k2, fun κ hκ => ?_⟩
  obtain ⟨b1, B1⟩ := K1 κ ((le_max_left _ _).trans hκ)
  obtain ⟨b2, B2⟩ := K2 κ ((le_max_right _ _).trans hκ)
  exact ⟨max b1 b2, fun b hb => ⟨B1 b ((le_max_left _ _).trans hb), B2 b ((le_max_right _ _).trans hb)⟩⟩

theorem Ev.mono {P Q : ℝ → ℕ → ℕ → Prop} (hP : Ev P) (h : ∀ e κ b, P e κ b → Q e κ b) : Ev Q := by
  obtain ⟨e1, h1, H1⟩ := hP
  refine ⟨e1, h1, fun e0 h0 hle => ?_⟩
  obtain ⟨k1, K1⟩ := H1 e0 h0 hle
  refine ⟨k1, fun κ hκ => ?_⟩
  obtain ⟨b1, B1⟩ := K1 κ hκ
  exact ⟨b1, fun b hb => h _ _ _ (B1 b hb)⟩

/-- A property that always holds for `e0 ≤ 1`, `κ ≥ 1`, `b ≥ 2` can be added. -/
theorem Ev.of_forall {P : ℝ → ℕ → ℕ → Prop} (h : ∀ e κ b, 0 < e → e ≤ 1 → 1 ≤ κ → 2 ≤ b → P e κ b) : Ev P :=
  ⟨1, one_pos, fun e0 h0 hle => ⟨1, fun κ hκ => ⟨2, fun b hb => h e0 κ b h0 hle hκ hb⟩⟩⟩

end Secret
