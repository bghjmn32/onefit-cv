import NetPrice.Rule
/-! # Loss, risk and conditional variance in flat coordinates -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

lemma gauss_sin (v : ℝ≥0) (om t : ℝ) :
    ∫ y, Real.sin (om * (y + t)) ∂gaussianReal 0 v = Real.sin (om * t) * Real.exp (-(om ^ 2 * v / 2)) := by
  have e : ∀ x, Real.sin (om * (x + t)) = Real.sin (om * t) * Real.cos (om * x) + Real.cos (om * t) * Real.sin (om * x) := by
    intro x; rw [mul_add, Real.sin_add]; ring
  have i1 : Integrable (fun x => Real.cos (om * x)) (gaussianReal 0 v) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have i2 : Integrable (fun x => Real.sin (om * x)) (gaussianReal 0 v) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_sin_le_one _)
  simp only [e]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_cos_one,
    integral_sin_one, mul_zero, add_zero, mul_comm (v : ℝ)]

lemma gauss_sq (v : ℝ≥0) (t : ℝ) :
    Integrable (fun y => (y + t) ^ 2) (gaussianReal 0 v) ∧ ∫ y, (y + t) ^ 2 ∂gaussianReal 0 v = v + t ^ 2 := by
  have m1 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have i1 : Integrable (fun y : ℝ => y) (gaussianReal 0 v) := m1.integrable one_le_two
  have i2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) := m1.integrable_sq
  have h0 : ∫ y : ℝ, y ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have h2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v = v := by
    have h := variance_eq_sub m1
    rw [variance_id_gaussianReal] at h
    simp only [Pi.pow_apply, id] at h
    rw [h0] at h; linarith
  have e : ∀ y : ℝ, (y + t) ^ 2 = y ^ 2 + (2 * t * y + t ^ 2) := fun y => by ring
  simp only [e]
  have i3 : Integrable (fun y : ℝ => 2 * t * y + t ^ 2) (gaussianReal 0 v) := (i1.const_mul _).add (integrable_const _)
  refine ⟨i2.add i3, ?_⟩
  rw [integral_add i2 i3, integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, h0, h2]
  simp

lemma abs_sl_le_abs {om : ℝ} (h : 0 < om) (u : ℝ) : |sl om u| ≤ |u| := by
  unfold sl
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos h]; ring

lemma abs_sgn_le (v : Bool) : |Witness.sgn v| ≤ 1 := (Witness.abs_sgn v).le

section
variable {d K b : ℕ}

theorem map_fresh (h : Bool) (a s : ℝ) (w : Fin d → ℝ) :
    (rawM d).map (fun r => (a * dot w (ch h r.1) + s * r.2.1.1, r.2.2))
      = (gaussianReal 0 (Real.toNNReal (a ^ 2 * dot w w + s ^ 2))).prod coin := by
  have m1 : Measurable (Prod.map (ch h : (Fin d → ℝ) × (Fin d → ℝ) → _) (Prod.map (Prod.fst : ℝ × ℝ → ℝ) (id : Bool → Bool))) :=
    (measurable_ch h).prodMap (measurable_fst.prodMap measurable_id)
  have e1 : (rawM d).map (Prod.map (ch h) (Prod.map Prod.fst id)) = (gs (Fin d)).prod ((gaussianReal 0 1).prod coin) := by
    unfold rawM
    rw [← Measure.map_prod_map _ _ (measurable_ch h) (measurable_fst.prodMap measurable_id), map_ch,
      ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, measurePreserving_fst.map_eq]
  have e2 : ((gs (Fin d)).prod ((gaussianReal 0 1).prod coin)).map (MeasurableEquiv.prodAssoc.symm)
      = ((gs (Fin d)).prod (gaussianReal 0 1)).prod coin :=
    ((measurePreserving_prodAssoc (gs (Fin d)) (gaussianReal 0 1) coin).symm _).map_eq
  have mg : Measurable fun q : (Fin d → ℝ) × ℝ => a * dot w q.1 + s * q.2 :=
    (((measurable_dot w).comp measurable_fst).const_mul a).add (measurable_snd.const_mul s)
  have e3 : ((gs (Fin d)).prod (gaussianReal 0 1)).map (fun q => a * dot w q.1 + s * q.2)
      = gaussianReal 0 (Real.toNNReal (a ^ 2 * dot w w + s ^ 2)) := by
    have hu : (gs Unit).map (fun z => z ()) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq
    have mu : Measurable fun z : Unit → ℝ => z () := measurable_pi_apply ()
    have ms : Measurable fun x : Fin d ⊕ Unit → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)) := by fun_prop
    have h1 : (gs (Fin d)).prod (gaussianReal 0 1)
        = (gs (Fin d ⊕ Unit)).map (fun x => ((fun i => x (Sum.inl i)), x (Sum.inr ()))) := by
      have h2 := Measure.map_prod_map (gs (Fin d)) (gs Unit) measurable_id mu
      rw [Measure.map_id, hu, ← gs_sum, Measure.map_map (measurable_id.prodMap mu) ms] at h2
      exact h2
    have mh : Measurable fun x : Fin d ⊕ Unit → ℝ => ((fun i => x (Sum.inl i)), x (Sum.inr ())) := by fun_prop
    rw [h1, Measure.map_map mg mh]
    have h3 := map_dot_one (Sum.elim (fun i => a * w i) (fun _ : Unit => s))
    have h4 : dot (Sum.elim (fun i => a * w i) (fun _ : Unit => s)) (Sum.elim (fun i => a * w i) (fun _ : Unit => s))
        = a ^ 2 * dot w w + s ^ 2 := by
      rw [dot_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [dot_smul_left, dot_smul_right]; simp [dot]; ring
    rw [h4] at h3
    rw [← h3]
    congr 1
    funext x
    rw [dot_sum_type]
    simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]
    rw [dot_smul_left]; simp [dot]
  have m2 : Measurable fun q : ((Fin d → ℝ) × ℝ) × Bool => (a * dot w q.1.1 + s * q.1.2, q.2) :=
    (mg.comp measurable_fst).prodMk measurable_snd
  have e4 := congrArg (fun μ : Measure (((Fin d → ℝ) × ℝ) × Bool) => μ.map fun q => (a * dot w q.1.1 + s * q.1.2, q.2)) e2
  rw [← e1, Measure.map_map (MeasurableEquiv.measurable _) m1,
    Measure.map_map m2 ((MeasurableEquiv.measurable _).comp m1)] at e4
  have e5 := Measure.map_prod_map ((gs (Fin d)).prod (gaussianReal 0 1)) coin mg measurable_id
  rw [e3, Measure.map_id] at e5
  rw [e5]
  exact e4

/-- Feature weights of fold `k`. -/
noncomputable def wf (pm : Pm) (f : Fl K b d) (k : Fin K) : Fin d → ℝ := wv (pm.l * (Lr K b)⁻¹) f.1.1 k
/-- `η_a = β ξ_a + g ζ_a`. -/
noncomputable def etaF (pm : Pm) (h : Bool) (n : (Pt K b → ℝ) × (Pt K b → ℝ)) (a : Pt K b) : ℝ :=
  pm.be h * n.1 a + pm.ga h * n.2 a
/-- Intercept of fold `k`: average of `η` outside the fold. -/
noncomputable def tf (pm : Pm) (h : Bool) (f : Fl K b d) (k : Fin K) : ℝ := tk k (etaF pm h f.2.1)
/-- The score table `T`. -/
noncomputable def Tf (pm : Pm) (h : Bool) (f : Fl K b d) (p : Pt K b) : ℝ := dot (wf pm f p.1) (ch h (f.1.1 p, f.1.2 p))
/-- The unbounded table `u`. -/
noncomputable def uf (pm : Pm) (h : Bool) (f : Fl K b d) (p : Pt K b) : ℝ :=
  pm.a * Tf pm h f p + pm.s * f.2.1.1 p + tf pm h f p.1
/-- Closed form of the risk. -/
noncomputable def rk (om a s : ℝ) (w : Fin d → ℝ) (t : ℝ) : ℝ := sl om t * Real.exp (-(om ^ 2 * (a ^ 2 * dot w w + s ^ 2) / 2))

lemma trainPts_empty (k : Fin K) : (GDSpec.trainPts k ∅ : Finset (Pt K b)) = univ.filter fun a : Pt K b => a.1 ≠ k := by
  ext p; simp [GDSpec.trainPts]

theorem phi_mk (om tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) (k : Fin K) (r : Rw d) :
    (oneSpec om tau d K b).phi (t + 1) (smp pm h f) k ∅ (mk pm h r)
      = sl om (pm.a * dot (wf pm f k) (ch h r.1) + pm.s * r.2.1.1 + tf pm h f k) + tau * Witness.sgn r.2.2 := by
  rw [spec_phi, trainPts_empty]
  have e1 : ∀ s : Pt K b, dot (mk pm h r).1.2 (smp pm h f s).1.1
      = etaF pm h f.2.1 s + pm.a * (pm.l * dot (f.1.1 s) (ch h r.1)) := by
    intro s
    unfold smp mk etaF
    simp only
    rw [dot_cons, dot_smul_left, dot_smul_right, dot_comm (ch h r.1)]; ring
  have e2 : dot (wf pm f k) (ch h r.1)
      = pm.l * (Lr K b)⁻¹ * ∑ s ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), dot (f.1.1 s) (ch h r.1) := by
    have : wf pm f k = fun j => pm.l * (Lr K b)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), f.1.1 a j := rfl
    rw [this, dot_smul_left, dot_sum_left]
  have e3 : (mk pm h r).2.1 = pm.s * r.2.1.1 := rfl
  have e4 : (mk pm h r).2.2 = r.2.2 := rfl
  simp only [e1]
  rw [e2, e3, e4, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  unfold tf tk; ring

theorem loss_smp (om tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) (p : Pt K b) :
    ((oneSpec om tau d K b).toCV (t + 1)).loss (smp pm h f) p ∅ = sl om (uf pm h f p) + tau * Witness.sgn (f.2.2 p) :=
  phi_mk om tau t pm h f p.1 ((f.1.1 p, f.1.2 p), ((f.2.1.1 p, f.2.1.2 p), f.2.2 p))

lemma measurable_phi_mk (a s : ℝ) (h : Bool) (w : Fin d → ℝ) :
    Measurable fun r : Rw d => (a * dot w (ch h r.1) + s * r.2.1.1, r.2.2) :=
  ((((measurable_dot w).comp ((measurable_ch h).comp measurable_fst)).const_mul a).add
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).const_mul s)).prodMk
    (measurable_snd.comp measurable_snd)

lemma bm_fresh {om : ℝ} (hom : 0 < om) (tau t : ℝ) :
    BM fun q : ℝ × Bool => sl om (q.1 + t) + tau * Witness.sgn q.2 := by
  have h1 : BM fun q : ℝ × Bool => sl om (q.1 + t) :=
    ⟨(measurable_sl om).comp (measurable_fst.add_const t), 1 / om, fun q => abs_sl_le hom _⟩
  have h2 : BM fun q : ℝ × Bool => Witness.sgn q.2 := ⟨measurable_sgn.comp measurable_snd, 1, fun q => abs_sgn_le _⟩
  exact h1.add (h2.const_mul tau)

theorem integral_popn {om : ℝ} (hom : 0 < om) (tau : ℝ) (pm : Pm) (h : Bool) (w : Fin d → ℝ) (c : ℝ) {F : Zs d → ℝ}
    (mF : Measurable F)
    (hF : ∀ r : Rw d, F (mk pm h r) = sl om (pm.a * dot w (ch h r.1) + pm.s * r.2.1.1 + c) + tau * Witness.sgn r.2.2)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ζ, g (F ζ) ∂popn pm h d
      = ∫ q, g (sl om (q.1 + c) + tau * Witness.sgn q.2)
          ∂((gaussianReal 0 (Real.toNNReal (pm.a ^ 2 * dot w w + pm.s ^ 2))).prod coin) := by
  have hB := bm_fresh hom tau c
  have m1 := measurable_phi_mk pm.a pm.s h w
  have m2 : Measurable fun q : ℝ × Bool => g (sl om (q.1 + c) + tau * Witness.sgn q.2) := hg.comp hB.1
  have m3 : Measurable fun ζ : Zs d => g (F ζ) := hg.comp mF
  rw [← map_fresh h pm.a pm.s w, integral_map m1.aemeasurable m2.aestronglyMeasurable, popn,
    integral_map (measurable_mk pm h).aemeasurable m3.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun r => congrArg g (hF r))

lemma measurable_phi_gen {Z : Type*} [MeasurableSpace Z] (A : CVArray Z K b) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) : Measurable (A.φ x k B) := (A.meas k B).comp measurable_prodMk_left

theorem integral_fresh {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) (k : Fin K)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ζ, g (((oneSpec om tau d K b).toCV (t + 1)).φ (smp pm h f) k ∅ ζ) ∂popn pm h d
      = ∫ q, g (sl om (q.1 + tf pm h f k) + tau * Witness.sgn q.2)
          ∂((gaussianReal 0 (Real.toNNReal (pm.a ^ 2 * dot (wf pm f k) (wf pm f k) + pm.s ^ 2))).prod coin) :=
  integral_popn hom tau pm h (wf pm f k) (tf pm h f k) (measurable_phi_gen _ _ k ∅) (phi_mk om tau t pm h f k) hg

theorem risk_smp {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) (k : Fin K) :
    ((oneSpec om tau d K b).toCV (t + 1)).risk (popn pm h d) (smp pm h f) k ∅
      = rk om pm.a pm.s (wf pm f k) (tf pm h f k) := by
  have hB := bm_fresh hom tau (tf pm h f k)
  have h0 := integral_fresh hom tau t pm h f k (g := id) measurable_id
  have h1 : ((oneSpec om tau d K b).toCV (t + 1)).risk (popn pm h d) (smp pm h f) k ∅
      = ∫ ζ, id (((oneSpec om tau d K b).toCV (t + 1)).φ (smp pm h f) k ∅ ζ) ∂popn pm h d := rfl
  rw [h1, h0]
  simp only [id]
  rw [integral_prod _ hB.integrable]
  have e1 : ∀ y : ℝ, ∫ v, (sl om (y + tf pm h f k) + tau * Witness.sgn v) ∂coin = sl om (y + tf pm h f k) := by
    intro y; rw [integral_coin]; simp [Witness.sgn]; ring
  simp only [e1]
  unfold rk sl
  rw [integral_div, gauss_sin, Real.coe_toNNReal _ (by have := dot_self_nonneg (wf pm f k); positivity)]
  ring

lemma var_two {om : ℝ} (hom : 0 < om) (tau c : ℝ) (v : ℝ≥0) (R : ℝ)
    (hR : R = ∫ q, (sl om (q.1 + c) + tau * Witness.sgn q.2) ∂((gaussianReal 0 v).prod coin)) :
    ∫ q, (sl om (q.1 + c) + tau * Witness.sgn q.2 - R) ^ 2 ∂((gaussianReal 0 v).prod coin) ≤ v + c ^ 2 + tau ^ 2 := by
  have hB := bm_fresh hom tau c
  have i1 : Integrable (fun q : ℝ × Bool => (sl om (q.1 + c) + tau * Witness.sgn q.2) ^ 2) ((gaussianReal 0 v).prod coin) :=
    (hB.pow 2).integrable
  have i0 : Integrable (fun q : ℝ × Bool => sl om (q.1 + c) + tau * Witness.sgn q.2) ((gaussianReal 0 v).prod coin) :=
    hB.integrable
  have e3 : ∫ q, (sl om (q.1 + c) + tau * Witness.sgn q.2 - R) ^ 2 ∂((gaussianReal 0 v).prod coin)
      ≤ ∫ q, (sl om (q.1 + c) + tau * Witness.sgn q.2) ^ 2 ∂((gaussianReal 0 v).prod coin) := by
    have e4 : ∀ q : ℝ × Bool, (sl om (q.1 + c) + tau * Witness.sgn q.2 - R) ^ 2
        = (sl om (q.1 + c) + tau * Witness.sgn q.2) ^ 2 - (2 * R * (sl om (q.1 + c) + tau * Witness.sgn q.2) - R ^ 2) := fun q => by ring
    have i2 : Integrable (fun q : ℝ × Bool => 2 * R * (sl om (q.1 + c) + tau * Witness.sgn q.2)) ((gaussianReal 0 v).prod coin) :=
      i0.const_mul _
    have i3 : Integrable (fun q : ℝ × Bool => 2 * R * (sl om (q.1 + c) + tau * Witness.sgn q.2) - R ^ 2)
        ((gaussianReal 0 v).prod coin) := i2.sub (integrable_const _)
    simp only [e4]
    rw [integral_sub i1 i3, integral_sub i2 (integrable_const _), integral_const_mul, ← hR, integral_const, probReal_univ,
      one_smul]
    nlinarith [sq_nonneg R]
  refine e3.trans ?_
  rw [integral_prod _ i1]
  have e5 : ∀ y : ℝ, ∫ u, (sl om (y + c) + tau * Witness.sgn u) ^ 2 ∂coin = sl om (y + c) ^ 2 + tau ^ 2 := by
    intro y; rw [integral_coin]; simp [Witness.sgn]; ring
  simp only [e5]
  obtain ⟨g1, g2⟩ := gauss_sq v c
  have hs : BM fun y : ℝ => sl om (y + c) ^ 2 :=
    BM.pow ⟨(measurable_sl om).comp (measurable_id.add_const c), 1 / om, fun y => abs_sl_le hom _⟩ 2
  rw [integral_add hs.integrable (integrable_const _), integral_const, probReal_univ, one_smul]
  have e6 : ∫ y, sl om (y + c) ^ 2 ∂gaussianReal 0 v ≤ ∫ y, (y + c) ^ 2 ∂gaussianReal 0 v :=
    integral_mono hs.integrable g1 fun y => by
      have := abs_sl_le_abs hom (y + c)
      show sl om (y + c) ^ 2 ≤ (y + c) ^ 2
      rw [← sq_abs, ← sq_abs (y + c)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [g2] at e6
  linarith

theorem condVar_smp_le {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) (k : Fin K) :
    ((oneSpec om tau d K b).toCV (t + 1)).condVar (popn pm h d) (smp pm h f) k ∅
      ≤ pm.a ^ 2 * dot (wf pm f k) (wf pm f k) + pm.s ^ 2 + tf pm h f k ^ 2 + tau ^ 2 := by
  obtain ⟨R, hR⟩ : ∃ R, R = ((oneSpec om tau d K b).toCV (t + 1)).risk (popn pm h d) (smp pm h f) k ∅ := ⟨_, rfl⟩
  have h1 := integral_fresh hom tau t pm h f k (g := fun x => (x - R) ^ 2) (by fun_prop)
  have h0 := integral_fresh hom tau t pm h f k (g := id) measurable_id
  have e1 : ((oneSpec om tau d K b).toCV (t + 1)).condVar (popn pm h d) (smp pm h f) k ∅
      = ∫ ζ, (((oneSpec om tau d K b).toCV (t + 1)).φ (smp pm h f) k ∅ ζ - R) ^ 2 ∂popn pm h d := by rw [hR]; rfl
  have e2 : R = ∫ ζ, id (((oneSpec om tau d K b).toCV (t + 1)).φ (smp pm h f) k ∅ ζ) ∂popn pm h d := by rw [hR]; rfl
  rw [h0] at e2
  rw [e1, h1]
  refine (var_two hom tau (tf pm h f k) _ R e2).trans (le_of_eq ?_)
  rw [Real.coe_toNNReal _ (by have := dot_self_nonneg (wf pm f k); positivity)]

end
end NetPrice
