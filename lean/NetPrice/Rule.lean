import NetPrice.Table
import NetPrice.Trig
import CVNet.NonemptyClass
/-! # The training rule and the two populations (one step) -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

/-- Sample space. -/
abbrev Zs (d : ℕ) := ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) × (ℝ × Bool)
/-- Parameter space. -/
abbrev Th (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
/-- Readout space. -/
abbrev Eo := EuclideanSpace ℝ (Fin 2)

section
variable {d K b : ℕ}

/-- The readout map as a linear map. -/
noncomputable def rdM (z : Zs d) : Th d →ₗ[ℝ] Eo where
  toFun θ := WithLp.toLp 2 ![dot z.1.1 θ.ofLp, dot z.1.2 θ.ofLp]
  map_add' θ θ' := by
    ext i; fin_cases i <;> simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' c θ := by
    ext i; fin_cases i <;> simp [dot, Finset.mul_sum, mul_left_comm]

/-- The readout map. -/
noncomputable def rd (z : Zs d) : Th d →L[ℝ] Eo := LinearMap.toContinuousLinearMap (rdM z)

lemma rd_apply (z : Zs d) (θ : Th d) : rd z θ = WithLp.toLp 2 ![dot z.1.1 θ.ofLp, dot z.1.2 θ.ofLp] := rfl
lemma rd_zero (z : Zs d) (θ : Th d) : rd z θ 0 = dot z.1.1 θ.ofLp := by rw [rd_apply]; simp
lemma rd_one (z : Zs d) (θ : Th d) : rd z θ 1 = dot z.1.2 θ.ofLp := by rw [rd_apply]; simp

lemma norm_rd_sq (z : Zs d) (θ : Th d) : ‖rd z θ‖ ^ 2 = dot z.1.1 θ.ofLp ^ 2 + dot z.1.2 θ.ofLp ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rd_zero, rd_one]; simp

lemma measurable_rd (θ : Th d) : Measurable fun z : Zs d => rd z θ := by
  have h1 : Measurable fun z : Zs d => (![dot z.1.1 θ.ofLp, dot z.1.2 θ.ofLp] : Fin 2 → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact measurable_dot₂ (measurable_fst.comp measurable_fst) measurable_const
    · exact measurable_dot₂ (measurable_snd.comp measurable_fst) measurable_const
  exact (PiLp.continuous_toLp 2 _).measurable.comp h1

/-- Gradient of the training loss with respect to the readout, constantly `(-1, 0)`. -/
noncomputable def gv : Eo := WithLp.toLp 2 ![-1, 0]

lemma adj_rd (z : Zs d) : ContinuousLinearMap.adjoint (rd z) gv = -(WithLp.toLp 2 z.1.1 : Th d) := by
  refine ext_inner_right ℝ fun θ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, rd_zero, rd_one]
  simp only [gv, dot, PiLp.neg_apply]
  simp [Finset.sum_neg_distrib, mul_comm]

/-- Bounded squashing `sin(ωu)/ω`. -/
noncomputable def sl (om u : ℝ) : ℝ := Real.sin (om * u) / om

lemma abs_sl_le {om : ℝ} (h : 0 < om) (u : ℝ) : |sl om u| ≤ 1 / om := by
  unfold sl; rw [abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) h.le

@[fun_prop] lemma measurable_sl (om : ℝ) : Measurable (sl om) := by unfold sl; fun_prop

lemma measurable_sgn : Measurable Witness.sgn := Measurable.of_discrete

/-- Evaluation loss. -/
noncomputable def scr (om tau : ℝ) (z : Zs d) (e : Eo) : ℝ := sl om (e 1 + z.2.1) + tau * Witness.sgn z.2.2

lemma measurable_scr (om tau : ℝ) : Measurable (Function.uncurry (scr om tau : Zs d → Eo → ℝ)) := by
  have h1 : Measurable fun q : Zs d × Eo => q.2 1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.comp measurable_snd
  have h2 : Measurable fun q : Zs d × Eo => q.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun q : Zs d × Eo => Witness.sgn q.1.2.2 :=
    measurable_sgn.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact ((measurable_sl om).comp (h1.add h2)).add (h3.const_mul tau)

/-- Training rule: every fold starts at zero with the same weights; only step 0 moves the
parameters. -/
noncomputable def oneSpec (om tau : ℝ) (d K b : ℕ) : GDSpec (Zs d) (Th d) Eo K b where
  read := rd
  grad _ _ := gv
  score := scr om tau
  init _ := 0
  keep _ := 1
  mom _ := 0
  lr t := if t = 0 then 1 else 0
  ext _ := 0
  wt _ _ _ := 1
  meas_read := measurable_rd
  meas_grad := measurable_const
  meas_score := measurable_scr om tau

theorem spec_par (om tau : ℝ) (x : Pt K b → Zs d) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (oneSpec om tau d K b).par x k B (t + 1)
      = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, (WithLp.toLp 2 (x s).1.1 : Th d) := by
  induction t with
  | zero =>
    simp only [GDSpec.par, GDSpec.run, GDSpec.gsum, oneSpec, adj_rd, ite_true, one_smul, zero_smul, smul_zero, zero_add,
      zero_sub, Finset.sum_neg_distrib, smul_neg, neg_neg, neg_zero, sub_zero]
  | succ t ih =>
    rw [← ih]
    show (oneSpec om tau d K b).keep (t + 1) • ((oneSpec om tau d K b).run x k B (t + 1)).1
        - (oneSpec om tau d K b).lr (t + 1) • _ - (oneSpec om tau d K b).ext (t + 1) • _
          = ((oneSpec om tau d K b).run x k B (t + 1)).1
    simp [oneSpec]

theorem spec_phi (om tau : ℝ) (x : Pt K b → Zs d) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) (ζ : Zs d) :
    (oneSpec om tau d K b).phi (t + 1) x k B ζ
      = sl om ((Lr K b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, dot ζ.1.2 (x s).1.1 + ζ.2.1) + tau * Witness.sgn ζ.2.2 := by
  have h1 : (oneSpec om tau d K b).phi (t + 1) x k B ζ
      = scr om tau ζ (rd ζ ((oneSpec om tau d K b).par x k B (t + 1))) := rfl
  rw [h1, scr, rd_one, spec_par]
  have h2 : ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, (WithLp.toLp 2 (x s).1.1 : Th d)).ofLp
      = fun i => (Lr K b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, (x s).1.1 i := by
    funext i
    simp [Lr, Finset.sum_apply]
  rw [h2, dot_smul_right, dot_sum_right]

/-- Raw random variables of one sample: two independent copies of the features, two independent
normals, one fair sign. -/
abbrev Rw (d : ℕ) := ((Fin d → ℝ) × (Fin d → ℝ)) × ((ℝ × ℝ) × Bool)

/-- A fair sign. -/
noncomputable def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure coin := ⟨by
  rw [coin, smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard, smul_eq_mul]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma integral_coin (f : Bool → ℝ) : ∫ v, f v ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_count, Fintype.sum_bool]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Law of the raw random variables. -/
noncomputable def rawM (d : ℕ) : Measure (Rw d) :=
  ((gs (Fin d)).prod (gs (Fin d))).prod (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod coin)

instance : IsProbabilityMeasure (rawM d) := by unfold rawM; infer_instance

/-- Population parameters. `be true, ga true` gives the hard population, `be false, ga false` the
easy one. -/
structure Pm where
  a : ℝ
  s : ℝ
  l : ℝ
  be : Bool → ℝ
  ga : Bool → ℝ

/-- Which copy of the features is evaluated: the training copy on the hard side, an independent
copy on the easy side. -/
def ch (h : Bool) (q : (Fin d → ℝ) × (Fin d → ℝ)) : Fin d → ℝ := if h then q.1 else q.2

lemma measurable_ch (h : Bool) : Measurable (ch h : (Fin d → ℝ) × (Fin d → ℝ) → _) := by
  cases h
  · exact measurable_snd
  · exact measurable_fst

lemma map_ch (h : Bool) : ((gs (Fin d)).prod (gs (Fin d))).map (ch h) = gs (Fin d) := by
  cases h
  · exact measurePreserving_snd.map_eq
  · exact measurePreserving_fst.map_eq

/-- Builds a sample from the raw random variables. -/
noncomputable def mk (pm : Pm) (h : Bool) (r : Rw d) : Zs d :=
  ((Fin.cons (pm.be h * r.2.1.1 + pm.ga h * r.2.1.2) (fun j => pm.l * r.1.1 j), Fin.cons 1 (fun j => pm.a * ch h r.1 j)),
    (pm.s * r.2.1.1, r.2.2))

lemma measurable_mk (pm : Pm) (h : Bool) : Measurable (mk pm h : Rw d → Zs d) := by
  have m0 : Measurable fun r : Rw d => r.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have m1 : Measurable fun r : Rw d => r.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have m2 : Measurable fun r : Rw d => ch h r.1 := (measurable_ch h).comp measurable_fst
  have m3 : Measurable fun r : Rw d => r.1.1 := measurable_fst.comp measurable_fst
  refine ((Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun i => ?_)).prodMk
    ((m0.const_mul _).prodMk (measurable_snd.comp measurable_snd))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact (m0.const_mul _).add (m1.const_mul _)
    · simp only [Fin.cons_succ]; exact ((measurable_pi_apply j).comp m3).const_mul _
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact measurable_const
    · simp only [Fin.cons_succ]; exact ((measurable_pi_apply j).comp m2).const_mul _

/-- The populations: `popn pm true` is hard, `popn pm false` is easy. -/
noncomputable def popn (pm : Pm) (h : Bool) (d : ℕ) : Measure (Zs d) := (rawM d).map (mk pm h)

instance (pm : Pm) (h : Bool) : IsProbabilityMeasure (popn pm h d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mk pm h).aemeasurable).2 inferInstance

lemma dot_cons (x y : ℝ) (u v : Fin d → ℝ) :
    dot (Fin.cons x u : Fin (d + 1) → ℝ) (Fin.cons y v) = x * y + dot u v := by
  unfold dot; rw [Fin.sum_univ_succ]; simp

/-- Flat coordinates `((X, X'), ((ξ, ζ), V))`. -/
abbrev Fl (K b d : ℕ) := ((Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) × (((Pt K b → ℝ) × (Pt K b → ℝ)) × (Pt K b → Bool))

/-- Independent fair signs. -/
noncomputable def coins (K b : ℕ) : Measure (Pt K b → Bool) := Measure.pi fun _ => coin

instance : IsProbabilityMeasure (coins K b) := by unfold coins; infer_instance

/-- Law of the flat coordinates: all independent. -/
noncomputable def flM (K b d : ℕ) : Measure (Fl K b d) :=
  ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).prod
    (((gs (Pt K b)).prod (gs (Pt K b))).prod (coins K b))

instance : IsProbabilityMeasure (flM K b d) := by unfold flM; infer_instance

/-- Builds the whole sample from the flat coordinates. -/
noncomputable def smp (pm : Pm) (h : Bool) (f : Fl K b d) : Pt K b → Zs d := fun p =>
  mk pm h ((f.1.1 p, f.1.2 p), ((f.2.1.1 p, f.2.1.2 p), f.2.2 p))

lemma measurable_smp (pm : Pm) (h : Bool) : Measurable (smp pm h : Fl K b d → Pt K b → Zs d) := by
  refine Measurable.of_eval fun p => (measurable_mk pm h).comp ?_
  have e := measurable_pi_apply (X := fun _ : Pt K b => Fin d → ℝ) p
  have e' := measurable_pi_apply (X := fun _ : Pt K b => ℝ) p
  have e'' := measurable_pi_apply (X := fun _ : Pt K b => Bool) p
  exact ((e.comp (measurable_fst.comp measurable_fst)).prodMk (e.comp (measurable_snd.comp measurable_fst))).prodMk
    (((e'.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      (e'.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).prodMk
      (e''.comp (measurable_snd.comp measurable_snd)))

lemma flM_eq : (Measure.pi fun _ : Pt K b => rawM d).map (fun r =>
    (((fun p => (r p).1.1), fun p => (r p).1.2), (((fun p => (r p).2.1.1), fun p => (r p).2.1.2), fun p => (r p).2.2)))
      = flM K b d := by
  have h1 := map_unzip (ι := Pt K b) ((gs (Fin d)).prod (gs (Fin d)))
    (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod coin)
  have h2 := map_unzip (ι := Pt K b) (gs (Fin d)) (gs (Fin d))
  have h3 := map_unzip (ι := Pt K b) ((gaussianReal 0 1).prod (gaussianReal 0 1)) coin
  have h4 := map_unzip (ι := Pt K b) (gaussianReal 0 1) (gaussianReal 0 1)
  have m : ∀ (α β : Type) [MeasurableSpace α] [MeasurableSpace β],
      Measurable fun G : Pt K b → α × β => ((fun i => (G i).1), fun i => (G i).2) := by
    intro α β _ _
    exact (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have e1 : flM K b d = ((Measure.pi fun _ : Pt K b => (gs (Fin d)).prod (gs (Fin d))).prod
      (Measure.pi fun _ : Pt K b => ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod coin)).map
      (Prod.map (fun G => ((fun i => (G i).1), fun i => (G i).2))
        (fun G => (((fun i => (G i).1.1), fun i => (G i).1.2), fun i => (G i).2))) := by
    have h5 : (Measure.pi fun _ : Pt K b => ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod coin).map
        (fun G => (((fun i => (G i).1.1), fun i => (G i).1.2), fun i => (G i).2))
        = ((gs (Pt K b)).prod (gs (Pt K b))).prod (coins K b) := by
      have h6 := congrArg (fun μ : Measure ((Pt K b → ℝ × ℝ) × (Pt K b → Bool)) => μ.map
        (Prod.map (fun G : Pt K b → ℝ × ℝ => ((fun i => (G i).1), fun i => (G i).2)) id)) h3
      rw [Measure.map_map ((m ℝ ℝ).prodMap measurable_id) (m (ℝ × ℝ) Bool),
        ← Measure.map_prod_map _ _ (m ℝ ℝ) measurable_id, h4, Measure.map_id] at h6
      exact h6
    have m5 : Measurable fun G : Pt K b → (ℝ × ℝ) × Bool => (((fun i => (G i).1.1), fun i => (G i).1.2), fun i => (G i).2) :=
      ((m ℝ ℝ).prodMap measurable_id).comp (m (ℝ × ℝ) Bool)
    rw [← Measure.map_prod_map _ _ (m (Fin d → ℝ) (Fin d → ℝ)) m5, h5, h2]
    rfl
  rw [e1, ← h1, Measure.map_map _ (m _ _)]
  · rfl
  · exact (m (Fin d → ℝ) (Fin d → ℝ)).prodMap (((m ℝ ℝ).prodMap measurable_id).comp (m (ℝ × ℝ) Bool))

theorem map_smp (pm : Pm) (h : Bool) : (flM K b d).map (smp pm h) = sampleLaw K b (popn pm h d) := by
  have h1 : sampleLaw K b (popn pm h d) = (Measure.pi fun _ : Pt K b => rawM d).map (fun r p => mk pm h (r p)) := by
    unfold sampleLaw popn
    have s1 : ∀ _ : Pt K b, SigmaFinite ((rawM d).map (mk pm h)) := fun _ => by
      have : IsProbabilityMeasure ((rawM d).map (mk pm h)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_mk pm h).aemeasurable).2 inferInstance
      infer_instance
    exact (Measure.pi_map_pi (μ := fun _ : Pt K b => rawM d) (f := fun _ => mk pm h)
      fun _ => (measurable_mk pm h).aemeasurable).symm
  have m0 : Measurable fun r : Pt K b → Rw d =>
      (((fun p => (r p).1.1), fun p => (r p).1.2), (((fun p => (r p).2.1.1), fun p => (r p).2.1.2), fun p => (r p).2.2)) := by
    have e := fun p : Pt K b => measurable_pi_apply (X := fun _ : Pt K b => Rw d) p
    exact ((Measurable.of_eval fun p => measurable_fst.comp (measurable_fst.comp (e p))).prodMk
      (Measurable.of_eval fun p => measurable_snd.comp (measurable_fst.comp (e p)))).prodMk
      (((Measurable.of_eval fun p => measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (e p)))).prodMk
        (Measurable.of_eval fun p => measurable_snd.comp (measurable_fst.comp (measurable_snd.comp (e p))))).prodMk
        (Measurable.of_eval fun p => measurable_snd.comp (measurable_snd.comp (e p))))
  rw [h1, ← flM_eq, Measure.map_map (measurable_smp pm h) m0]
  rfl

end
end NetPrice
