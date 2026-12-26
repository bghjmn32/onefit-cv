import NetPrice.Flat
/-! # Joint law of table and target on both populations -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace NetPrice
open PriceOfTable CVNet

section
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem gs_join : ((gs ι).prod (gs ι')).map (fun q => (Sum.elim q.1 q.2 : ι ⊕ ι' → ℝ)) = gs (ι ⊕ ι') := by
  have mj : Measurable fun q : (ι → ℝ) × (ι' → ℝ) => (Sum.elim q.1 q.2 : ι ⊕ ι' → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  have ms : Measurable fun x : ι ⊕ ι' → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)) := by fun_prop
  rw [← gs_sum, Measure.map_map mj ms]
  have : ((fun q : (ι → ℝ) × (ι' → ℝ) => (Sum.elim q.1 q.2 : ι ⊕ ι' → ℝ)) ∘
      fun x : ι ⊕ ι' → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j))) = id := by
    funext x i; cases i <;> rfl
  rw [this, Measure.map_id]

lemma measurable_join : Measurable fun q : (ι → ℝ) × (ι' → ℝ) => (Sum.elim q.1 q.2 : ι ⊕ ι' → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr i => exact (measurable_pi_apply i).comp measurable_snd

theorem map_flat (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (gaussCoord ι κ).map (fun G (p : ι × κ) => G p.1 p.2) = gs (ι × κ) := by
  classical
  have h1 := map_lin_eq_of_ip_eq (ι := ι) (κ := κ) (ι' := Unit) (κ' := ι × κ) (τ := ι × κ)
    (fun p => unitVec p.1 p.2) (fun p (_ : Unit) c => if c = p then 1 else 0) (fun s t => by
      rw [ip_unitVec_left, ip_unit]
      have := dot_single s fun c => if c = t then (1 : ℝ) else 0
      rw [this]; unfold unitVec
      by_cases h : s = t
      · subst h; simp
      · have h' : ¬ (s.1 = t.1 ∧ s.2 = t.2) := fun e => h (Prod.ext e.1 e.2)
        simp [h, h'])
  simp only [lin_unitVec, lin_unit, dot_single] at h1
  rw [h1, gs_eq]

end

section
variable {d K b : ℕ}

/-- Flat coordinates without the signs. -/
abbrev Fg (K b d : ℕ) := ((Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) × ((Pt K b → ℝ) × (Pt K b → ℝ))

/-- Law of the flat coordinates without the signs. -/
noncomputable def fgM (K b d : ℕ) : Measure (Fg K b d) :=
  ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).prod ((gs (Pt K b)).prod (gs (Pt K b)))

instance : IsProbabilityMeasure (fgM K b d) := by unfold fgM; infer_instance

theorem flM_split : (flM K b d).map (fun f => ((f.1, f.2.1), f.2.2)) = (fgM K b d).prod (coins K b) :=
  ((measurePreserving_prodAssoc ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)))
    ((gs (Pt K b)).prod (gs (Pt K b))) (coins K b)).symm _).map_eq

/-- Builds (table, target) from `(T, (ξ, ζ))`. -/
noncomputable def Phi2 (a s β g : ℝ) (q : (Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ))) : (Pt K b → ℝ) × ℝ :=
  ((fun p => a * q.1 p + s * q.2.1 p + tk p.1 (fun a => β * q.2.1 a + g * q.2.2 a)), mn fun a => β * q.2.1 a + g * q.2.2 a)

lemma measurable_Phi2 (a s β g : ℝ) : Measurable (Phi2 a s β g : (Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)) → _) := by
  unfold Phi2 tk mn; fun_prop

theorem tvLe_table {ι : Type*} [Fintype ι] (cT : Pt K b → ι → ℝ) {μT : Measure (Pt K b → ℝ)} [IsProbabilityMeasure μT]
    {ε : ℝ} (h : TVLe μT ((gs ι).map fun y p => dot (cT p) y) ε) (a s β g : ℝ) :
    TVLe ((μT.prod ((gs (Pt K b)).prod (gs (Pt K b)))).map (Phi2 a s β g))
      ((gs (ι ⊕ (Pt K b ⊕ Pt K b))).map
        fun x => ((fun p => dot (cU (fun _ => a) cT s β g p) x), dot (cE ι K b β g) x)) ε := by
  have mT : Measurable fun (y : ι → ℝ) (p : Pt K b) => dot (cT p) y := Measurable.of_eval fun p => measurable_dot _
  have i1 : IsProbabilityMeasure ((gs ι).map fun y (p : Pt K b) => dot (cT p) y) :=
    (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 inferInstance
  have h1 := (h.prod_right ((gs (Pt K b)).prod (gs (Pt K b)))).map (measurable_Phi2 (K := K) (b := b) a s β g)
  have mj : Measurable fun q : (ι → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)) =>
      (Sum.elim q.1 (Sum.elim q.2.1 q.2.2) : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ) :=
    measurable_join.comp (measurable_fst.prodMk (measurable_join.comp measurable_snd))
  have e1 : ((gs ι).prod ((gs (Pt K b)).prod (gs (Pt K b)))).map
      (fun q => (Sum.elim q.1 (Sum.elim q.2.1 q.2.2) : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ)) = gs (ι ⊕ (Pt K b ⊕ Pt K b)) := by
    have h2 := Measure.map_prod_map (gs ι) ((gs (Pt K b)).prod (gs (Pt K b))) measurable_id
      (measurable_join (ι := Pt K b) (ι' := Pt K b))
    rw [Measure.map_id, gs_join] at h2
    rw [← gs_join (ι := ι) (ι' := Pt K b ⊕ Pt K b), h2, Measure.map_map measurable_join (measurable_id.prodMap measurable_join)]
    rfl
  have e2 : ((gs ι).map fun y (p : Pt K b) => dot (cT p) y).prod ((gs (Pt K b)).prod (gs (Pt K b)))
      = ((gs ι).prod ((gs (Pt K b)).prod (gs (Pt K b)))).map (Prod.map (fun y p => dot (cT p) y) id) := by
    rw [← Measure.map_prod_map _ _ mT measurable_id, Measure.map_id]
  have mU : Measurable fun x : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ =>
      ((fun p => dot (cU (fun _ => a) cT s β g p) x), dot (cE ι K b β g) x) :=
    (Measurable.of_eval fun p => measurable_dot _).prodMk (measurable_dot _)
  rw [e2, Measure.map_map (measurable_Phi2 a s β g) (mT.prodMap measurable_id)] at h1
  rw [← e1, Measure.map_map mU mj]
  convert h1 using 2
  funext q
  simp only [Function.comp, Phi2, Prod.map, id, dot_cU_apply, dot_cE_apply]

/-- The constant in the fold weights normalises exactly. -/
def Nrm (pm : Pm) (K b d : ℕ) : Prop := pm.l * (Lr K b)⁻¹ = cw K b d

/-- Laws of `T` on the hard and easy sides. -/
noncomputable def TT (h : Bool) (c : ℝ) (q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) (p : Pt K b) : ℝ :=
  dot (wv c q.1 p.1) (ch h (q.1 p, q.2 p))

lemma TT_true (c : ℝ) (q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) : TT true c q = hT c q.1 := rfl
lemma TT_false (c : ℝ) (q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) : TT false c q = eT c q.1 q.2 := rfl

lemma measurable_TT (h : Bool) (c : ℝ) :
    Measurable (TT h c : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) → Pt K b → ℝ) := by
  cases h
  · exact measurable_eT c
  · exact (measurable_hT c).comp measurable_fst

/-- Unbounded table and target as functions of the flat coordinates without signs. -/
noncomputable def uE (pm : Pm) (h : Bool) (q : Fg K b d) : (Pt K b → ℝ) × ℝ :=
  Phi2 pm.a pm.s (pm.be h) (pm.ga h) (TT h (pm.l * (Lr K b)⁻¹) q.1, q.2)

lemma uE_eq (pm : Pm) (h : Bool) (f : Fl K b d) :
    uE pm h (f.1, f.2.1) = (uf pm h f, mn (etaF pm h f.2.1)) := rfl

lemma measurable_uE (pm : Pm) (h : Bool) : Measurable (uE pm h : Fg K b d → _) :=
  (measurable_Phi2 _ _ _ _).comp (((measurable_TT h _).comp measurable_fst).prodMk measurable_snd)

lemma map_uE (pm : Pm) (h : Bool) : (fgM K b d).map (uE pm h)
    = ((((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map (TT h (pm.l * (Lr K b)⁻¹))).prod
        ((gs (Pt K b)).prod (gs (Pt K b)))).map (Phi2 pm.a pm.s (pm.be h) (pm.ga h)) := by
  have h1 := Measure.map_prod_map ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)))
    ((gs (Pt K b)).prod (gs (Pt K b))) (measurable_TT h (pm.l * (Lr K b)⁻¹)) measurable_id
  rw [Measure.map_id] at h1
  rw [h1, Measure.map_map (measurable_Phi2 _ _ _ _) ((measurable_TT h _).prodMap measurable_id)]
  rfl

/-- Surrogate table shared by both sides. -/
noncomputable def Qt (pm : Pm) (K b : ℕ) : Measure (Pt K b → ℝ) :=
  (gs (((Fin K × Fin K) ⊕ Pt K b) ⊕ (Pt K b ⊕ Pt K b))).map
    fun x (p : Pt K b) => dot (cU (fun _ => pm.a) cT1 pm.s (pm.be true) (pm.ga true) p) x

instance (pm : Pm) : IsProbabilityMeasure (Qt pm K b) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun _ => measurable_dot _).aemeasurable).2 inferInstance

/-- Total variation error of the feature part. -/
noncomputable def e1 (K b d : ℕ) : ℝ := √(2 * ((K : ℝ) * b * (c4 / d)))

/-- Algebraic relations satisfied by the parameters. -/
structure Pm.Good (pm : Pm) : Prop where
  hard : pm.s * pm.be true = -(2 * pm.a ^ 2 + pm.s ^ 2)
  same : pm.a ^ 2 + 2 * (pm.s * pm.be true) = 2 * (pm.s * pm.be false)
  var : pm.be true ^ 2 + pm.ga true ^ 2 = pm.be false ^ 2 + pm.ga false ^ 2

theorem tv_hard (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {pm : Pm} (hg : pm.Good) (hN : Nrm pm K b d) :
    TVLe ((fgM K b d).map (uE pm true))
      (gaussTarget (Qt pm K b) mn (Real.toNNReal ((2 * pm.a ^ 2 + pm.s ^ 2) / ((K : ℝ) * b)))) (e1 K b d + wErr d K) := by
  have i1 : IsProbabilityMeasure ((gaussCoord (Pt K b) (Fin d)).map (hT (cw K b d))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hT _).aemeasurable).2 inferInstance
  have h1 : ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map (TT true (pm.l * (Lr K b)⁻¹))
      = (gaussCoord (Pt K b) (Fin d)).map (hT (cw K b d)) := by
    have h2 : (TT true (pm.l * (Lr K b)⁻¹) : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) → Pt K b → ℝ)
        = hT (cw K b d) ∘ Prod.fst := by rw [hN]; rfl
    rw [h2, ← Measure.map_map (measurable_hT _) measurable_fst, measurePreserving_fst.map_eq]
  have h3 : ((gaussCoord (Fin K) (Fin K)).prod (gs (Pt K b))).map (fun q => hS (up q.1) q.2)
      = (gs ((Fin K × Fin K) ⊕ Pt K b)).map (fun y (p : Pt K b) => dot (cT1 p) y) := by
    have m0 : Measurable fun (G : Fin K → Fin K → ℝ) (p : Fin K × Fin K) => G p.1 p.2 := by fun_prop
    have h4 := Measure.map_prod_map (gaussCoord (Fin K) (Fin K)) (gs (Pt K b)) m0 measurable_id
    rw [map_flat, Measure.map_id] at h4
    have mT : Measurable fun (y : (Fin K × Fin K) ⊕ Pt K b → ℝ) (p : Pt K b) => dot (cT1 p) y :=
      Measurable.of_eval fun p => measurable_dot _
    rw [← gs_join, h4, Measure.map_map measurable_join (m0.prodMap measurable_id),
      Measure.map_map mT (measurable_join.comp (m0.prodMap measurable_id))]
    congr 1
    funext q p
    exact (dot_cT1_apply p q.1 q.2).symm
  have h5 := tvLe_hardT hK hb hd
  rw [h3] at h5
  have h6 := tvLe_table cT1 h5 pm.a pm.s (pm.be true) (pm.ga true)
  rw [map_hard_target hK hb (dot_cT1 hK hb) hg.hard] at h6
  rw [map_uE, h1]
  exact h6

theorem tv_easy (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {pm : Pm} (hg : pm.Good) (hN : Nrm pm K b d) :
    TVLe ((fgM K b d).map fun q => (uE pm false q).1) (Qt pm K b) (e1 K b d) := by
  have me : Measurable fun q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => eT (cw K b d) q.1 q.2 := measurable_eT _
  have i1 : IsProbabilityMeasure (((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map
      fun q => eT (cw K b d) q.1 q.2) :=
    (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 inferInstance
  have h1 : ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map (TT false (pm.l * (Lr K b)⁻¹))
      = ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map fun q => eT (cw K b d) q.1 q.2 := by
    rw [hN]; rfl
  have h5 : TVLe (((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map fun q => eT (cw K b d) q.1 q.2)
      ((gs (Pt K b)).map fun y (p : Pt K b) => dot (cT0 p) y) (e1 K b d) := by
    have h2 : (fun (y : Pt K b → ℝ) (p : Pt K b) => dot (cT0 p) y) = id := by funext y p; exact dot_cT0_apply p y
    rw [h2, Measure.map_id]
    exact tvLe_easyT hK hb hd
  have h6 := (tvLe_table cT0 h5 pm.a pm.s (pm.be false) (pm.ga false)).map measurable_fst
  have mU : Measurable fun x : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ =>
      ((fun p : Pt K b => dot (cU (fun _ => pm.a) cT0 pm.s (pm.be false) (pm.ga false) p) x),
        dot (cE (Pt K b) K b (pm.be false) (pm.ga false)) x) :=
    (Measurable.of_eval fun p => measurable_dot _).prodMk (measurable_dot _)
  rw [← h1, ← map_uE, Measure.map_map measurable_fst (measurable_uE pm false), Measure.map_map measurable_fst mU] at h6
  have h7 := map_table_eq hK hb hg.same hg.var
  unfold Qt
  rw [h7]
  exact h6

end
end NetPrice
