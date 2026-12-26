import NetPrice.Law
/-! # Sizes of the fold weights and intercepts -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

section
variable {d K b : ℕ}

lemma bm_sgn (p : Pt K b) : BM fun v : Pt K b → Bool => Witness.sgn (v p) :=
  ⟨measurable_sgn.comp (measurable_pi_apply p), 1, fun _v => abs_sgn_le _⟩

lemma integral_sgn (p : Pt K b) : ∫ v, Witness.sgn (v p) ∂coins K b = 0 := by
  have h : (coins K b).map (fun v => v p) = coin := (measurePreserving_eval (fun _ : Pt K b => coin) p).map_eq
  have h2 := integral_map (μ := coins K b) (φ := fun v => v p) (f := Witness.sgn) (measurable_pi_apply p).aemeasurable
    measurable_sgn.aestronglyMeasurable
  rw [← h2, h, integral_coin]; simp [Witness.sgn]

lemma integral_sgn_mul (p q : Pt K b) : ∫ v, Witness.sgn (v p) * Witness.sgn (v q) ∂coins K b = if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst h
    have : ∀ v : Pt K b → Bool, Witness.sgn (v p) * Witness.sgn (v p) = 1 := fun v => by rw [← sq, Witness.sgn_sq]
    simp [this]
  · have h1 : (coins K b).map (fun v => (v p, v q)) = coin.prod coin := map_pair coin h
    have m : Measurable fun v : Pt K b → Bool => (v p, v q) := (measurable_pi_apply p).prodMk (measurable_pi_apply q)
    have hb : BM fun x : Bool × Bool => Witness.sgn x.1 * Witness.sgn x.2 :=
      BM.mul ⟨measurable_sgn.comp measurable_fst, 1, fun x => abs_sgn_le _⟩
        ⟨measurable_sgn.comp measurable_snd, 1, fun x => abs_sgn_le _⟩
    have h2 := integral_map (μ := coins K b) m.aemeasurable (f := fun x : Bool × Bool => Witness.sgn x.1 * Witness.sgn x.2)
      hb.1.aestronglyMeasurable
    simp only at h2
    rw [← h2, h1, integral_prod _ hb.integrable, ite_eq_right h]
    simp only [integral_coin]
    simp [Witness.sgn]

lemma integral_sgn_sum : ∫ v : Pt K b → Bool, (∑ p, Witness.sgn (v p)) ^ 2 ∂coins K b = (K : ℝ) * b := by
  rw [integral_sq_sum univ fun p _ => bm_sgn p]
  simp only [integral_sgn_mul]
  simp [Pt]

theorem integral_smp (pm : Pm) (h : Bool) {F : (Pt K b → Zs d) → ℝ} (mF : Measurable F)
    {G : Fg K b d × (Pt K b → Bool) → ℝ} (mG : Measurable G) (hFG : ∀ f : Fl K b d, F (smp pm h f) = G ((f.1, f.2.1), f.2.2)) :
    ∫ x, F x ∂sampleLaw K b (popn pm h d) = ∫ q, G q ∂(fgM K b d).prod (coins K b) := by
  have ms : Measurable fun f : Fl K b d => ((f.1, f.2.1), f.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  rw [← map_smp, ← flM_split, integral_map (measurable_smp pm h).aemeasurable mF.aestronglyMeasurable,
    integral_map ms.aemeasurable mG.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ hFG)

lemma map_fgM_X : (fgM K b d).map (fun q => q.1.1) = gaussCoord (Pt K b) (Fin d) := by
  have h1 : (fgM K b d).map Prod.fst = (gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)) :=
    measurePreserving_fst.map_eq
  have h2 : ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map Prod.fst = gaussCoord (Pt K b) (Fin d) :=
    measurePreserving_fst.map_eq
  rw [← h2, ← h1, Measure.map_map measurable_fst measurable_fst]
  rfl

lemma map_fgM_n : (fgM K b d).map (fun q => q.2) = (gs (Pt K b)).prod (gs (Pt K b)) :=
  measurePreserving_snd.map_eq

/-- Fold weights on the sign-free coordinates. -/
noncomputable def wG (pm : Pm) (q : Fg K b d) (k : Fin K) : Fin d → ℝ := wv (pm.l * (Lr K b)⁻¹) q.1.1 k
/-- Intercept on the sign-free coordinates. -/
noncomputable def tG (pm : Pm) (h : Bool) (q : Fg K b d) (k : Fin K) : ℝ := tk k (etaF pm h q.2)
/-- Unbounded table on the sign-free coordinates. -/
noncomputable def uG (pm : Pm) (h : Bool) (q : Fg K b d) : Pt K b → ℝ := (uE pm h q).1

lemma wG_eq (pm : Pm) (f : Fl K b d) (k : Fin K) : wf pm f k = wG pm (f.1, f.2.1) k := rfl
lemma tG_eq (pm : Pm) (h : Bool) (f : Fl K b d) (k : Fin K) : tf pm h f k = tG pm h (f.1, f.2.1) k := rfl
lemma uG_eq (pm : Pm) (h : Bool) (f : Fl K b d) (p : Pt K b) : uf pm h f p = uG pm h (f.1, f.2.1) p := rfl

lemma measurable_wG (pm : Pm) (k : Fin K) : Measurable fun q : Fg K b d => wG pm q k :=
  (measurable_wv _ k).comp (measurable_fst.comp measurable_fst)

lemma measurable_etaF (pm : Pm) (h : Bool) :
    Measurable (etaF pm h : (Pt K b → ℝ) × (Pt K b → ℝ) → Pt K b → ℝ) := by
  unfold etaF; fun_prop

lemma measurable_tk (k : Fin K) : Measurable (tk k : (Pt K b → ℝ) → ℝ) := by unfold tk; fun_prop

lemma measurable_tG (pm : Pm) (h : Bool) (k : Fin K) : Measurable fun q : Fg K b d => tG pm h q k :=
  (measurable_tk k).comp ((measurable_etaF pm h).comp measurable_snd)

lemma measurable_uG (pm : Pm) (h : Bool) : Measurable (uG pm h : Fg K b d → _) := measurable_fst.comp (measurable_uE pm h)

lemma integral_len_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hd : 0 < d) {w : Ω → Fin d → ℝ}
    (hw : Measurable w) (h : μ.map (fun ω j => √d * w ω j) = gs (Fin d)) :
    Integrable (fun ω => dot (w ω) (w ω)) μ ∧ ∫ ω, dot (w ω) (w ω) ∂μ = 1 := by
  obtain ⟨n1, n2⟩ := integral_dot_self (Fin d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have i1 : Integrable (fun h : Fin d → ℝ => dot h h / d) (gs (Fin d)) := n1.div_const _
  have i2 : ∫ h, dot h h / d ∂gs (Fin d) = 1 := by rw [integral_div, n2]; simp [hd'.ne']
  have mf : Measurable fun h : Fin d → ℝ => dot h h / d := (measurable_dot₂ measurable_id measurable_id).div_const _
  have mg : Measurable fun (ω : Ω) (j : Fin d) => √d * w ω j :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp hw).const_mul _
  rw [← h] at i1 i2
  rw [integrable_map_measure mf.aestronglyMeasurable mg.aemeasurable] at i1
  rw [integral_map mg.aemeasurable mf.aestronglyMeasurable] at i2
  have e : ∀ ω, dot (fun j => √d * w ω j) (fun j => √d * w ω j) / d = dot (w ω) (w ω) := by
    intro ω
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, Real.mul_self_sqrt hd'.le]; field_simp
  simp only [e] at i2
  refine ⟨i1.congr (ae_of_all _ fun ω => ?_), i2⟩
  simp only [Function.comp, e]

lemma map_wG (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {pm : Pm} (hN : Nrm pm K b d) (k : Fin K) :
    (fgM K b d).map (fun q j => √d * wG pm q k j) = gs (Fin d) := by
  have mX : Measurable fun q : Fg K b d => q.1.1 := measurable_fst.comp measurable_fst
  have mw : Measurable fun (X : Pt K b → Fin d → ℝ) (j : Fin d) => √d * wv (cw K b d) X k j :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp (measurable_wv _ k)).const_mul _
  rw [← map_wv hK hb hd k, ← map_fgM_X, Measure.map_map mw mX]
  unfold wG
  rw [hN]
  rfl

lemma integral_wG_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {pm : Pm} (hN : Nrm pm K b d) (k : Fin K) :
    Integrable (fun q : Fg K b d => dot (wG pm q k) (wG pm q k)) (fgM K b d) ∧
      ∫ q, dot (wG pm q k) (wG pm q k) ∂fgM K b d = 1 :=
  integral_len_one _ hd (measurable_wG pm k) (map_wG hK hb hd hN k)

lemma integral_wG_dev (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {pm : Pm} (hN : Nrm pm K b d) (k : Fin K) :
    Integrable (fun q : Fg K b d => (dot (wG pm q k) (wG pm q k) - 1) ^ 2) (fgM K b d) ∧
      ∫ q, (dot (wG pm q k) (wG pm q k) - 1) ^ 2 ∂fgM K b d = c4 / d :=
  integral_len _ hd (measurable_wG pm k) (map_wG hK hb hd hN k)

lemma integrable_dot_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) : Integrable (fun y => dot c y ^ 2) (gs ι) := by
  have h : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (Real.toNNReal (dot c c))) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← map_dot_one, integrable_map_measure (by fun_prop) (measurable_dot c).aemeasurable] at h
  exact h

lemma integral_tG_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (pm : Pm) (h : Bool) (k : Fin K) :
    Integrable (fun q : Fg K b d => tG pm h q k ^ 2) (fgM K b d) ∧
      ∫ q, tG pm h q k ^ 2 ∂fgM K b d = (pm.be h ^ 2 + pm.ga h ^ 2) / Lr K b := by
  have hL := (Lr_pos hK hb).ne'
  let p : Pt K b := (k, ⟨0, hb⟩)
  let c : Pt K b ⊕ Pt K b → ℝ := Sum.elim (fun r => pm.be h * ((Lr K b)⁻¹ * dif r p)) (fun r => pm.ga h * ((Lr K b)⁻¹ * dif r p))
  have e1 : ∀ x : (Pt K b → ℝ) × (Pt K b → ℝ), tk k (etaF pm h x) = dot c (Sum.elim x.1 x.2) := by
    intro x
    rw [dot_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    rw [dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
    unfold dot tk etaF
    rw [sum_dif_mul, sum_dif_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have e2 : dot c c = (pm.be h ^ 2 + pm.ga h ^ 2) / Lr K b := by
    rw [dot_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    have e3 : dot (fun r => dif r p) (fun r => dif r p) = Lr K b := by
      unfold dot
      rw [← sum_dif hK p]
      exact Finset.sum_congr rfl fun r _ => by unfold dif; by_cases h : r.1 = p.1 <;> simp [h]
    simp only [dot_smul_left, dot_smul_right, e3]
    field_simp
  have mj := measurable_join (ι := Pt K b) (ι' := Pt K b)
  have mc : Measurable fun y : Pt K b ⊕ Pt K b → ℝ => dot c y ^ 2 := (measurable_dot c).pow_const 2
  have hm : (fgM K b d).map (fun q => (Sum.elim q.2.1 q.2.2 : Pt K b ⊕ Pt K b → ℝ)) = gs (Pt K b ⊕ Pt K b) := by
    rw [← gs_join, ← map_fgM_n (d := d), Measure.map_map mj measurable_snd]; rfl
  have m2 : Measurable fun q : Fg K b d => (Sum.elim q.2.1 q.2.2 : Pt K b ⊕ Pt K b → ℝ) := mj.comp measurable_snd
  have e4 : ∀ q : Fg K b d, tG pm h q k ^ 2 = (fun y => dot c y ^ 2) (Sum.elim q.2.1 q.2.2) := fun q => by
    simp only [tG, e1]
  have i1 : Integrable (fun y => dot c y ^ 2) (gs (Pt K b ⊕ Pt K b)) := integrable_dot_sq c
  simp only [e4]
  constructor
  · rw [← hm, integrable_map_measure mc.aestronglyMeasurable m2.aemeasurable] at i1; exact i1
  · rw [← integral_map (φ := fun q : Fg K b d => (Sum.elim q.2.1 q.2.2 : Pt K b ⊕ Pt K b → ℝ)) m2.aemeasurable
      mc.aestronglyMeasurable, hm, integral_dot_sq, e2]

end
end NetPrice
