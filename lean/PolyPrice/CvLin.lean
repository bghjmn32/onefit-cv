import PolyPrice.CvCoef
/-! # Comparison of covariances: linear representation -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

/-- Turns the noise vector back into `((g, (ξ, ζ)), N)`. -/
def cv_nz (n : CvNx K b m → ℝ) : ((Fin m → Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ))) × (Pt K b → ℝ) :=
  (((fun h a => n (Sum.inl (Sum.inl (h, a)))), ((fun a => n (Sum.inr (Sum.inl a))), fun a => n (Sum.inr (Sum.inr a)))),
    fun a => n (Sum.inl (Sum.inr a)))

/-- The feature part `B^{hs} = reY β^{hs} B''^{hs}`. -/
noncomputable def cv_ft (q : UU K b m r d × (Ft K b m r d × Ft K b m r d)) :
    Ft K b m r d × (Ft K b m r d × Ft K b m r d) :=
  (q.1.1, ((fun s => reY (q.1.2 s) (q.2.1 s)), q.2.2))

/-- Recovers `(f, N)` from `((A, β), (B'', B'))` and the noise vector. -/
noncomputable def cv_lift (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) :
    Fl K b m r d × (Pt K b → ℝ) :=
  ((cv_ft q.1, (cv_nz q.2).1), (cv_nz q.2).2)

lemma cv_mp_sum (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun x : ι ⊕ κ → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j))) (gs (ι ⊕ κ))
      ((gs ι).prod (gs κ)) := ⟨by fun_prop, gs_sum⟩

lemma cv_mp_x {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β)
    (ρ : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun q : (α × β) × γ => ((q.1.1, q.2), q.1.2)) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 : MeasurePreserving (Prod.map (id : α → α) (Prod.swap : β × γ → γ × β)) (μ.prod (ν.prod ρ)) (μ.prod (ρ.prod ν)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have h3 := (measurePreserving_prodAssoc μ ρ ν).symm
  exact (h3.comp h2).comp h1

lemma cv_mp_nz : MeasurePreserving (cv_nz : (CvNx K b m → ℝ) → _) (gs (CvNx K b m))
    (((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (gs (Pt K b))) := by
  have s2 : MeasurePreserving (fun (x : Fin m × Pt K b → ℝ) h a => x (h, a)) (gs (Fin m × Pt K b))
      (Measure.pi fun _ : Fin m => gs (Pt K b)) := mp_curry (ι := Fin m) (κ := Pt K b) (gaussianReal 0 1)
  have h1 := (((s2.prod (MeasurePreserving.id (gs (Pt K b)))).comp (cv_mp_sum (Fin m × Pt K b) (Pt K b))).prod
    (cv_mp_sum (Pt K b) (Pt K b))).comp (cv_mp_sum (CvNz K b m) (Pt K b ⊕ Pt K b))
  exact (cv_mp_x _ _ _).comp h1

lemma cv_mp_ft (hb : 1 ≤ b) : MeasurePreserving (cv_ft : UU K b m r d × (Ft K b m r d × Ft K b m r d) → _)
    ((uuM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d)))
    ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d))) := by
  have h0 : MeasurePreserving (fun q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => reY q.1 q.2)
      ((gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))) (gaussCoord (Pt K b) (Fin d)) :=
    ⟨measurable_reY, map_reY hb⟩
  have h1 : MeasurePreserving (fun (q : (Sl m r → Fin K → Fin d → ℝ) × (Sl m r → Pt K b → Fin d → ℝ)) s =>
        reY (q.1 s) (q.2 s))
      ((Measure.pi fun _ : Sl m r => gaussCoord (Fin K) (Fin d)).prod (ftM K b m r d)) (ftM K b m r d) :=
    (measurePreserving_pi (fun _ : Sl m r => (gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)))
      (fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)) fun _ => h0).comp
      (mp_zip (S := Sl m r) (gaussCoord (Fin K) (Fin d)) (gaussCoord (Pt K b) (Fin d)))
  have h2 := measurePreserving_prodAssoc (ftM K b m r d) (Measure.pi fun _ : Sl m r => gaussCoord (Fin K) (Fin d))
    ((ftM K b m r d).prod (ftM K b m r d))
  have h3 := (measurePreserving_prodAssoc (Measure.pi fun _ : Sl m r => gaussCoord (Fin K) (Fin d)) (ftM K b m r d)
    (ftM K b m r d)).symm
  exact ((MeasurePreserving.id (ftM K b m r d)).prod
    ((h1.prod (MeasurePreserving.id (ftM K b m r d))).comp h3)).comp h2

lemma cv_mp_lift (hb : 1 ≤ b) : MeasurePreserving (cv_lift : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ) → _)
    (((uuM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d))).prod (gs (CvNx K b m)))
    ((flM K b m r d).prod (gs (Pt K b))) :=
  ((measurePreserving_prodAssoc ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d)))
    ((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))) (gs (Pt K b))).symm).comp
    ((cv_mp_ft hb).prod cv_mp_nz)

theorem cv_transport (hb : 1 ≤ b) {C : Type*} [MeasurableSpace C] {T : Fl K b m r d × (Pt K b → ℝ) → C} (hT : Measurable T)
    {F : UU K b m r d × (CvNx K b m → ℝ) → C} (hF : Measurable F)
    (h : ∀ q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ), T (cv_lift q) = F (q.1.1, q.2)) :
    ((flM K b m r d).prod (gs (Pt K b))).map T = ((uuM K b m r d).prod (gs (CvNx K b m))).map F := by
  have h1 := cv_mp_lift (K := K) (m := m) (r := r) (d := d) hb
  have h2 : MeasurePreserving (Prod.map (Prod.fst : UU K b m r d × (Ft K b m r d × Ft K b m r d) → UU K b m r d)
      (id : (CvNx K b m → ℝ) → _)) (((uuM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d))).prod (gs (CvNx K b m)))
      ((uuM K b m r d).prod (gs (CvNx K b m))) := measurePreserving_fst.prod (MeasurePreserving.id _)
  rw [← h1.map_eq, Measure.map_map hT h1.measurable, ← h2.map_eq, Measure.map_map hF h2.measurable]
  congr 1
  funext q; exact h q

lemma cv_yy (hb : 1 ≤ b) (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) (h : Fin m) (s : Fin r)
    (k : Fin K) (p : Pt K b) : yy (cv_lift q).1 h s k p = ys k (gU (gr2 q.1.1 h) p s) := by
  have e : yy (cv_lift q).1 h s k p = dot (wv (cw K b d) (reY (q.1.1.2 (h, s)) (q.1.2.1 (h, s))) k) (q.1.1.1 (h, s) p) := rfl
  rw [e, wv_reY hb, dot_smul_left, dot_smul_left, dot_sum_left]
  have e2 : ys k (gU (gr2 q.1.1 h) p s)
      = ∑ l ∈ univ.filter (fun l => l ≠ k), cw K b d * √b * dot (q.1.1.1 (h, s) p) (q.1.1.2 (h, s) l) := rfl
  rw [e2, ← Finset.mul_sum, mul_assoc]
  simp only [dot_comm (q.1.1.1 (h, s) p)]

lemma cv_ctr (hb : 1 ≤ b) (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) (p : Pt K b) :
    ctr (cv_lift q).1 p = cvA m r * ∑ h, gP (gr2 q.1.1 h) p * q.2 (Sum.inl (Sum.inl (h, p))) := by
  unfold ctr cvA
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_comm]
  simp only [cv_yy hb]
  rfl

lemma cv_reY_mean (hb : 1 ≤ b) (β : Fin K → Fin d → ℝ) (X : Pt K b → Fin d → ℝ) (k : Fin K) (v : Fin d → ℝ) :
    (b : ℝ)⁻¹ * ∑ i, dot v (reY β X (k, i)) = (√b)⁻¹ * dot v (β k) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : ∀ i, dot v (reY β X (k, i))
      = (√b)⁻¹ * dot v (β k) + (dot v (X (k, i)) - (b : ℝ)⁻¹ * ∑ i', dot v (X (k, i'))) := by
    intro i
    have : reY β X (k, i) = fun j => (√b)⁻¹ * β k j + (X (k, i) j + (-(b : ℝ)⁻¹) * ∑ i', X (k, i') j) := by
      funext j; unfold reY; ring
    rw [this, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_sum_right]; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma cv_leaf (hb : 1 ≤ b) (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) (k : Fin K) :
    fm (leaf true (cv_lift q).1) k
      = cvA m r * ∑ h, (b : ℝ)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k),
          gQ (gr2 q.1.1 h) a k * q.2 (Sum.inl (Sum.inl (h, a))) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : 0 < √(b : ℝ) := Real.sqrt_pos.2 hb0
  set f := (cv_lift q).1 with hf
  have h1 : ∀ (h : Fin m) (s : Fin r), (b : ℝ)⁻¹ * ∑ i, dot (vv f h s k) (f.1.2.1 (h, s) (k, i))
      = (b : ℝ)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k),
          (gU (gr2 q.1.1 h) a s k * ∏ s' ∈ univ.erase s, ys k (gU (gr2 q.1.1 h) a s')) * q.2 (Sum.inl (Sum.inl (h, a))) := by
    intro h s
    have e1 : f.1.2.1 (h, s) = reY (q.1.1.2 (h, s)) (q.1.2.1 (h, s)) := rfl
    rw [e1, cv_reY_mean hb]
    unfold vv
    rw [dot_smul_left, dot_sum_left]
    simp only [dot_smul_left, hf, cv_yy hb]
    have e2 : ∀ a : Pt K b, gU (gr2 q.1.1 h) a s k = cw K b d * √b * dot (q.1.1.1 (h, s) a) (q.1.1.2 (h, s) k) := fun a => rfl
    simp only [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e3 : (cv_lift q).1.2.1 h a = q.2 (Sum.inl (Sum.inl (h, a))) := rfl
    have e4 : (cv_lift q).1.1.1 (h, s) a = q.1.1.1 (h, s) a := rfl
    rw [e3, e4]
    have e5 : (√(b : ℝ))⁻¹ = (b : ℝ)⁻¹ * √b := by
      rw [← Real.sqrt_div_self, div_eq_inv_mul]
    rw [e5]; ring
  have h2 : fm (leaf true f) k = cvA m r * ∑ h, ∑ s, (b : ℝ)⁻¹ * ∑ i, dot (vv f h s k) (f.1.2.1 (h, s) (k, i)) := by
    unfold fm leaf cvA
    have e6 : ∀ i : Fin b, bev true f = f.1.2.1 := fun _ => rfl
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((b : ℝ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    rfl
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [h1]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  rfl

lemma cv_split (n : CvNx K b m → ℝ) :
    n = Sum.elim (fun i => n (Sum.inl i)) (Sum.elim (fun a => n (Sum.inr (Sum.inl a))) fun a => n (Sum.inr (Sum.inr a))) := by
  funext i; rcases i with i | i | i <;> rfl

lemma cv_dotH (x : UU K b m r d) (p : Pt K b) (y : CvNz K b m → ℝ) :
    dot (cvH x p) y = cvA m r * ∑ h, gP (gr2 x h) p * y (Sum.inl (h, p))
      + cvA m r * (∑ h, (b : ℝ)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), gQ (gr2 x h) a p.1 * y (Sum.inl (h, a)))
      + rr r * (y (Sum.inr p) - fm (fun a => y (Sum.inr a)) p.1) := by
  rw [dot_sum_type]
  simp only [cvH, Sum.elim_inl, Sum.elim_inr]
  have e1 : dot (fun i : Fin m × Pt K b => cvA m r * (ide i.2 p * gP (gr2 x i.1) i.2
        + (b : ℝ)⁻¹ * (dif i.2 p * gQ (gr2 x i.1) i.2 p.1))) (fun i => y (Sum.inl i))
      = cvA m r * ∑ h, (gP (gr2 x h) p * y (Sum.inl (h, p))
          + (b : ℝ)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), gQ (gr2 x h) a p.1 * y (Sum.inl (h, a))) := by
    rw [dot_smul_left]
    congr 1
    unfold NetPrice.dot
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e2 : ∀ a : Pt K b, (ide a p * gP (gr2 x h) a + (b : ℝ)⁻¹ * (dif a p * gQ (gr2 x h) a p.1)) * y (Sum.inl (h, a))
        = ide a p * (gP (gr2 x h) a * y (Sum.inl (h, a)))
          + (b : ℝ)⁻¹ * (dif a p * (gQ (gr2 x h) a p.1 * y (Sum.inl (h, a)))) := fun a => by ring
    simp only [e2]
    rw [Finset.sum_add_distrib, sum_ide_mul, ← Finset.mul_sum, sum_dif_mul]
  have e3 : dot (fun a : Pt K b => rr r * (ide a p + (-(b : ℝ)⁻¹) * (1 - dif a p))) (fun a => y (Sum.inr a))
      = rr r * (y (Sum.inr p) - fm (fun a => y (Sum.inr a)) p.1) := by
    rw [dot_smul_left, dot_add_left, dot_smul_left]
    have a1 : dot (fun a => ide a p) (fun a => y (Sum.inr a)) = y (Sum.inr p) := by unfold NetPrice.dot; rw [sum_ide_mul]
    have a2 : dot (fun a => 1 - dif a p) (fun a => y (Sum.inr a)) = ∑ i, y (Sum.inr (p.1, i)) := by
      unfold NetPrice.dot
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · simp [dif]
      · intro k _ hk; simp [dif, hk]
      · simp
    rw [a1, a2, fm]; ring
  rw [e1, e3, Finset.sum_add_distrib, mul_add]

lemma cv_dotE (x : UU K b m r d) (p : Pt K b) (y : CvNz K b m → ℝ) :
    dot (cvE x p) y = cvA m r * ∑ h, gP (gr2 x h) p * y (Sum.inl (h, p)) + rr r * y (Sum.inr p) := by
  rw [dot_sum_type]
  simp only [cvE, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_left]
  have a1 : dot (fun a => ide a p) (fun a => y (Sum.inr a)) = y (Sum.inr p) := by unfold NetPrice.dot; rw [sum_ide_mul]
  rw [a1]
  congr 2
  unfold NetPrice.dot
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [mul_assoc]
  rw [sum_ide_mul p fun a => gP (gr2 x h) a * y (Sum.inl (h, a))]

lemma cv_tkrh (lam kap : ℝ) (f : Fl K b m r d) (k : Fin K) :
    lam * tk k (rh kap f) = tk k (fun a => (lam * kap) * f.2.2.1 a + (lam * √(1 - kap ^ 2)) * f.2.2.2 a) := by
  unfold tk rh
  rw [← mul_assoc, mul_comm lam, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

lemma cv_mnrh (lam kap : ℝ) (f : Fl K b m r d) :
    tgt lam kap f = mn (fun a => (lam * kap) * f.2.2.1 a + (lam * √(1 - kap ^ 2)) * f.2.2.2 a) := by
  unfold tgt mn rh
  rw [← mul_assoc, mul_comm lam, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem cv_tabH (hb : 1 ≤ b) (tau lam kap : ℝ)
    (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) (p : Pt K b) :
    tabH tau lam kap (cv_lift q) p
      = dot (cU (fun _ => (1 : ℝ)) (cvH q.1.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 := by
  conv_rhs => rw [cv_split q.2]
  rw [dot_cU_apply, cv_dotH, one_mul]
  unfold tabH
  rw [cv_ctr hb, cv_leaf hb, cv_tkrh]
  rfl

theorem cv_tabE (hb : 1 ≤ b) (tau lam kap : ℝ)
    (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) (p : Pt K b) :
    tabE tau lam kap (cv_lift q) p
      = dot (cU (fun _ => (1 : ℝ)) (cvE q.1.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 := by
  conv_rhs => rw [cv_split q.2]
  rw [dot_cU_apply, cv_dotE, one_mul]
  unfold tabE
  rw [cv_ctr hb, cv_tkrh]
  rfl

theorem cv_tgt (lam kap : ℝ) (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) :
    tgt lam kap (cv_lift q).1 = dot (cE (CvNz K b m) K b (lam * kap) (lam * √(1 - kap ^ 2))) q.2 := by
  conv_rhs => rw [cv_split q.2]
  rw [dot_cE_apply, cv_mnrh]
  rfl

end
end PolyPrice
