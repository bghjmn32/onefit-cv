import PolyPrice.TrainLaw
import PolyPrice.SlotM
/-! # Moments of the score at a new point -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

lemma gauss_two (v : ℝ≥0) : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v = v := by
  have h := (gauss_sq v 0).2
  simpa using h

lemma gauss_four (v : ℝ≥0) : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v = m4 * (v : ℝ) ^ 2 := by
  have h2 : (gaussianReal 0 1).map (fun y => √(v : ℝ) * y) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  rw [← h2, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, show √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg, m4]
  ring

lemma law_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ} {g : β → ℝ} (mf : Measurable f) (mg : Measurable g)
    {v₁ v₂ : ℝ} (h1 : 0 ≤ v₁) (h2 : 0 ≤ v₂) (hf : μ.map f = gaussianReal 0 (Real.toNNReal v₁))
    (hg : ν.map g = gaussianReal 0 (Real.toNNReal v₂)) :
    (μ.prod ν).map (fun q => f q.1 + g q.2) = gaussianReal 0 (Real.toNNReal (v₁ + v₂)) := by
  have e1 : (μ.prod ν).map (fun q => f q.1) = gaussianReal 0 (Real.toNNReal v₁) := by
    have : (fun q : α × β => f q.1) = f ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map mf measurable_fst, measurePreserving_fst.map_eq, hf]
  have e2 : (μ.prod ν).map (fun q => g q.2) = gaussianReal 0 (Real.toNNReal v₂) := by
    have : (fun q : α × β => g q.2) = g ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map mg measurable_snd, measurePreserving_snd.map_eq, hg]
  have hi : IndepFun (fun q : α × β => f q.1) (fun q : α × β => g q.2) (μ.prod ν) := indepFun_prod mf mg
  have h := gaussianReal_add_gaussianReal_of_indepFun hi ⟨(mf.comp measurable_fst).aemeasurable, e1⟩
    ⟨(mg.comp measurable_snd).aemeasurable, e2⟩
  rw [add_zero, ← Real.toNNReal_add h1 h2] at h
  exact h

section
variable {m r d : ℕ}

/-- What the score at a new point reads. -/
abbrev Rd (m r d : ℕ) := Fs m r d × (Fs m r d × ((Fin m → ℝ) × ℝ))

/-- Law of everything except `A`. -/
noncomputable def ncM (m r d : ℕ) : Measure (Fs m r d × ((Fin m → ℝ) × ℝ)) :=
  (FM m r d).prod ((gs (Fin m)).prod (gaussianReal 0 1))

instance (m r d : ℕ) : IsProbabilityMeasure (ncM m r d) := by unfold ncM; infer_instance

/-- What the score reads. -/
def prj (z : Zp m r d) : Rd m r d := (z.1.1, (z.1.2.2, (z.2.1, z.2.2.1)))

lemma measurable_prj : Measurable (prj : Zp m r d → Rd m r d) := by unfold prj; fun_prop

lemma mp_prj (hd : Bool) (kap : ℝ) : MeasurePreserving prj (popP hd kap m r d) ((FM m r d).prod (ncM m r d)) := by
  have a2 : MeasurePreserving (fun q : (Fin m → ℝ) × (ℝ × ℝ) => (q.1, q.2.1))
      ((gs (Fin m)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) ((gs (Fin m)).prod (gaussianReal 0 1)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have key : ∀ {σ : Fs m r d × Fs m r d → Fs m r d}, MeasurePreserving σ ((FM m r d).prod (FM m r d)) (FM m r d) →
      MeasurePreserving (fun q : Zp m r d => ((q.1.1, (σ q.1.2, (q.2.1, q.2.2.1))) : Rd m r d)) (rawP m r d)
        ((FM m r d).prod (ncM m r d)) := by
    intro σ hσ
    have a1 : MeasurePreserving (fun q : Fs m r d × (Fs m r d × Fs m r d) => (q.1, σ q.2))
        ((FM m r d).prod ((FM m r d).prod (FM m r d))) ((FM m r d).prod (FM m r d)) := (MeasurePreserving.id _).prod hσ
    exact (measurePreserving_prodAssoc (FM m r d) (FM m r d) ((gs (Fin m)).prod (gaussianReal 0 1))).comp (a1.prod a2)
  refine ⟨measurable_prj, ?_⟩
  unfold popP
  rw [Measure.map_map measurable_prj (measurable_mkP hd kap)]
  cases hd
  · exact (key measurePreserving_snd).map_eq
  · exact (key measurePreserving_fst).map_eq

/-- Normalising factor. -/
noncomputable def an (m r : ℕ) : ℝ := (√(((r : ℝ) + 1) * m))⁻¹

lemma an_sq (m r : ℕ) : an m r ^ 2 = (((r : ℝ) + 1) * m)⁻¹ := by
  unfold an; rw [inv_pow, Real.sq_sqrt (by positivity)]

/-- The score as a function of what it reads. -/
noncomputable def Yc (tau : ℝ) (W V : Fs m r d) (q : Rd m r d) : ℝ :=
  an m r * ∑ h, (q.2.2.1 h * ∏ s, dot (W (h, s)) (q.1 (h, s)) + ∑ s, dot (V (h, s)) (q.2.1 (h, s))) + tau * q.2.2.2

lemma Yf_eq (tau : ℝ) (W V : Fs m r d) (z : Zp m r d) : Yf tau W V z = Yc tau W V (prj z) := rfl

lemma measurable_Yc (tau : ℝ) (W V : Fs m r d) : Measurable (Yc tau W V) := by
  have m1 : ∀ h : Fin m, Measurable fun q : Rd m r d => q.2.2.1 h := fun h => by fun_prop
  have m2 : ∀ i : Sl m r, Measurable fun q : Rd m r d => dot (W i) (q.1 i) := fun i =>
    (measurable_dot _).comp ((measurable_pi_apply i).comp measurable_fst)
  have m3 : ∀ i : Sl m r, Measurable fun q : Rd m r d => dot (V i) (q.2.1 i) := fun i =>
    (measurable_dot _).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have m4 : Measurable fun q : Rd m r d => q.2.2.2 := by fun_prop
  have m5 : Measurable fun q : Rd m r d => ∑ h, (q.2.2.1 h * ∏ s, dot (W (h, s)) (q.1 (h, s))
      + ∑ s, dot (V (h, s)) (q.2.1 (h, s))) := Finset.measurable_fun_sum _ fun h _ =>
    ((m1 h).mul (Finset.measurable_fun_prod _ fun s _ => m2 (h, s))).add (Finset.measurable_fun_sum _ fun s _ => m3 (h, s))
  exact (m5.const_mul _).add (m4.const_mul _)

lemma mp_neg_gs (ι : Type*) [Fintype ι] : MeasurePreserving (fun (x : ι → ℝ) i => -x i) (gs ι) (gs ι) :=
  measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1) fun _ =>
    ⟨measurable_neg, by have := gaussianReal_map_neg (μ := 0) (v := 1); simpa using this⟩

lemma mp_neg_FM : MeasurePreserving (fun (B : Fs m r d) i j => -B i j) (FM m r d) (FM m r d) :=
  measurePreserving_pi (fun _ => gs (Fin d)) (fun _ => gs (Fin d)) fun _ => mp_neg_gs (Fin d)

lemma mp_neg_one : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨measurable_neg, by have := gaussianReal_map_neg (μ := 0) (v := 1); simpa using this⟩

/-- Changes the sign of everything except `A`. -/
def flp (q : Rd m r d) : Rd m r d := (q.1, ((fun i j => -q.2.1 i j), ((fun h => -q.2.2.1 h), -q.2.2.2)))

lemma mp_flp : MeasurePreserving (flp : Rd m r d → _) ((FM m r d).prod (ncM m r d)) ((FM m r d).prod (ncM m r d)) :=
  (MeasurePreserving.id _).prod (mp_neg_FM.prod ((mp_neg_gs (Fin m)).prod mp_neg_one))

lemma dot_neg_right {ι : Type*} [Fintype ι] (u v : ι → ℝ) : dot u (fun i => -v i) = -dot u v := by
  simp [dot]

lemma Yc_flp (tau : ℝ) (W V : Fs m r d) (q : Rd m r d) : Yc tau W V (flp q) = -Yc tau W V q := by
  unfold Yc flp
  simp only [dot_neg_right, Finset.sum_neg_distrib, neg_mul, mul_neg, ← neg_add]

lemma Yf_sym (hd : Bool) (kap tau : ℝ) (W V : Fs m r d) :
    (popP hd kap m r d).map (fun z => -Yf tau W V z) = (popP hd kap m r d).map (Yf tau W V) := by
  have h1 : (popP hd kap m r d).map (Yf tau W V) = ((FM m r d).prod (ncM m r d)).map (Yc tau W V) := by
    have : Yf tau W V = Yc tau W V ∘ prj := rfl
    rw [this, ← Measure.map_map (measurable_Yc tau W V) measurable_prj, (mp_prj hd kap).map_eq]
  have h2 : (popP hd kap m r d).map (fun z => -Yf tau W V z)
      = ((FM m r d).prod (ncM m r d)).map (fun q => -Yc tau W V q) := by
    have : (fun z => -Yf tau W V z) = (fun q => -Yc tau W V q) ∘ prj := rfl
    have mn : Measurable fun q : Rd m r d => -Yc tau W V q := (measurable_Yc tau W V).neg
    rw [this, ← Measure.map_map mn measurable_prj, (mp_prj hd kap).map_eq]
  have h3 : (fun q => -Yc tau W V q) = Yc tau W V ∘ flp := by funext q; exact (Yc_flp tau W V q).symm
  rw [h1, h2, h3, ← Measure.map_map (measurable_Yc tau W V) mp_flp.measurable, mp_flp.map_eq]

lemma law_FM (V : Fs m r d) : (FM m r d).map (fun B => ∑ i, dot (V i) (B i))
    = gaussianReal 0 (Real.toNNReal (∑ i, dot (V i) (V i))) := by
  have h1 := map_flat (Sl m r) (Fin d)
  have m1 : Measurable fun (G : Sl m r → Fin d → ℝ) (p : Sl m r × Fin d) => G p.1 p.2 := by fun_prop
  have e : (fun B : Fs m r d => ∑ i, dot (V i) (B i)) = (fun x => dot (fun p : Sl m r × Fin d => V p.1 p.2) x)
      ∘ fun (G : Sl m r → Fin d → ℝ) (p : Sl m r × Fin d) => G p.1 p.2 := by
    funext B
    simp only [Function.comp, NetPrice.dot]
    exact (Fintype.sum_prod_type (f := fun p : Sl m r × Fin d => V p.1 p.2 * B p.1 p.2)).symm
  have h2 : (FM m r d) = gaussCoord (Sl m r) (Fin d) := rfl
  rw [e, ← Measure.map_map (measurable_dot _) m1, h2, h1, map_dot_one]
  congr 2
  exact Fintype.sum_prod_type (f := fun p : Sl m r × Fin d => V p.1 p.2 * V p.1 p.2)

/-- Product inside a group, `∏_s ⟨W^{hs}, A^{hs}⟩`. -/
noncomputable def ch (W A : Fs m r d) (h : Fin m) : ℝ := ∏ s, dot (W (h, s)) (A (h, s))

/-- Conditional variance given `A`. -/
noncomputable def SA (tau : ℝ) (W V A : Fs m r d) : ℝ :=
  an m r ^ 2 * ∑ i, dot (V i) (V i) + (an m r ^ 2 * ∑ h, ch W A h ^ 2 + tau ^ 2)

lemma SA_nonneg (tau : ℝ) (W V A : Fs m r d) : 0 ≤ SA tau W V A := by
  unfold SA
  have h1 : 0 ≤ ∑ i, dot (V i) (V i) := Finset.sum_nonneg fun i _ => dot_self_nonneg _
  have h2 : 0 ≤ ∑ h, ch W A h ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

lemma law_Yc (tau : ℝ) (W V A : Fs m r d) :
    (ncM m r d).map (fun q => Yc tau W V (A, q)) = gaussianReal 0 (Real.toNNReal (SA tau W V A)) := by
  have h1 : (FM m r d).map (fun B => ∑ i, dot (fun j => an m r * V i j) (B i))
      = gaussianReal 0 (Real.toNNReal (an m r ^ 2 * ∑ i, dot (V i) (V i))) := by
    rw [law_FM fun i j => an m r * V i j]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dot_smul_left, dot_smul_right]; ring
  have h2 : (gs (Fin m)).map (fun g => dot (fun h => an m r * ch W A h) g)
      = gaussianReal 0 (Real.toNNReal (an m r ^ 2 * ∑ h, ch W A h ^ 2)) := by
    rw [map_dot_one]
    congr 2
    rw [dot_smul_left, dot_smul_right, NetPrice.dot, ← mul_assoc, ← _root_.sq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (_root_.sq _).symm
  have h3 : (gaussianReal 0 1).map (fun x => tau * x) = gaussianReal 0 (Real.toNNReal (tau ^ 2)) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [Real.coe_toNNReal _ (sq_nonneg tau)]
  have m1 : Measurable fun B : Fs m r d => ∑ i, dot (fun j => an m r * V i j) (B i) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_dot _).comp (measurable_pi_apply i)
  have h4 := law_add (measurable_dot (fun h => an m r * ch W A h)) (measurable_const_mul tau)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)) (sq_nonneg tau) h2 h3
  have m2 : Measurable fun q : (Fin m → ℝ) × ℝ => dot (fun h => an m r * ch W A h) q.1 + tau * q.2 :=
    ((measurable_dot _).comp measurable_fst).add (measurable_snd.const_mul tau)
  have h5 := law_add m1 m2 (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => dot_self_nonneg _))
    (add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)) (sq_nonneg tau)) h1 h4
  have e : (fun q => Yc tau W V (A, q)) = fun q : Fs m r d × ((Fin m → ℝ) × ℝ) =>
      ∑ i, dot (fun j => an m r * V i j) (q.1 i) + (dot (fun h => an m r * ch W A h) q.2.1 + tau * q.2.2) := by
    funext q
    unfold Yc
    simp only [dot_smul_left]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have : dot (ch W A) q.2.1 = ∑ h, q.2.1 h * ∏ s, dot (W (h, s)) (A (h, s)) := by
      unfold NetPrice.dot ch
      exact Finset.sum_congr rfl fun h _ => mul_comm _ _
    rw [this]; ring
  rw [e]
  exact h5

end
end PolyPrice.Train
