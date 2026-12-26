import CVNet.Main
/-! # A non-degenerate instance for all structural constants and sample sizes -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVNet
universe u

namespace Witness

/-- A sample made of two signs: `u` enters the training gradient, `v` enters the evaluation only. -/
structure Sgn2 : Type u where
  u : Bool
  v : Bool

/-- Identification with `Bool × Bool`. -/
def Sgn2.equiv : Bool × Bool ≃ Sgn2.{u} where
  toFun q := ⟨q.1, q.2⟩
  invFun s := (s.u, s.v)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Sgn2.{u} := Fintype.ofEquiv _ Sgn2.equiv
instance : MeasurableSpace Sgn2.{u} := ⊤
instance : DiscreteMeasurableSpace Sgn2.{u} := ⟨fun _ => trivial⟩

/-- A Boolean read as a sign. -/
def sgn (e : Bool) : ℝ := if e then 1 else -1

theorem abs_sgn (e : Bool) : |sgn e| = 1 := by cases e <;> simp [sgn]
theorem sgn_sq (e : Bool) : sgn e ^ 2 = 1 := by cases e <;> simp [sgn]
theorem sgn_not (e : Bool) : sgn (!e) = -sgn e := by cases e <;> simp [sgn]
theorem sgn_ne_zero (e : Bool) : sgn e ≠ 0 := by cases e <;> simp [sgn]

theorem sum_sgn2 (f : Sgn2.{u} → ℝ) :
    ∑ s, f s = f ⟨true, true⟩ + f ⟨true, false⟩ + f ⟨false, true⟩ + f ⟨false, false⟩ := by
  rw [← Sgn2.equiv.sum_comp f, Fintype.sum_prod_type]
  simp [Sgn2.equiv, add_assoc]

/-- Law of two independent fair signs: uniform on four points. -/
noncomputable def fair : Measure Sgn2.{u} := (4 : ℝ≥0∞)⁻¹ • Measure.count

theorem card_sgn2 : Nat.card Sgn2.{u} = 4 := by
  rw [← Nat.card_congr Sgn2.equiv.{u}]; simp

instance : IsProbabilityMeasure fair.{u} := ⟨by
  rw [fair, smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard, card_sgn2, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem integral_fair (f : Sgn2.{u} → ℝ) :
    ∫ s, f s ∂fair = (f ⟨true, true⟩ + f ⟨true, false⟩ + f ⟨false, true⟩ + f ⟨false, false⟩) / 4 := by
  rw [fair, integral_smul_measure, integral_count, sum_sgn2]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Flips `V`. -/
def flipV (s : Sgn2.{u}) : Sgn2.{u} := ⟨s.u, !s.v⟩

theorem flipV_flipV (s : Sgn2.{u}) : flipV (flipV s) = s := by simp [flipV]

theorem measurePreserving_flipV : MeasurePreserving flipV fair.{u} fair.{u} where
  measurable := Measurable.of_discrete
  map_eq := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply Measurable.of_discrete hs, fair, smul_apply, smul_apply]
    congr 1
    have h : flipV ⁻¹' s = flipV '' s := by
      ext a
      constructor
      · intro ha; exact ⟨flipV a, ha, flipV_flipV a⟩
      · rintro ⟨c, hc, rfl⟩; change flipV (flipV c) ∈ s; rwa [flipV_flipV]
    rw [h]
    exact Measure.count_injective_image (fun a c hac => by rw [← flipV_flipV a, hac, flipV_flipV]) s

section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ι : E ≃ₗᵢ[ℝ] ℝ)

/-- Training rule: `θ ∈ ℝ`, identity readout, training loss `1 - U sin θ`, score `1/2 + (V + U
sin θ)/4`, step size 1 at step 0 and 0 afterwards. -/
noncomputable def toySpec (K b : ℕ) : GDSpec Sgn2.{u} E E K b where
  read _ := ContinuousLinearMap.id ℝ E
  grad s e := ι.symm (-sgn s.u * Real.cos (ι e))
  score s e := 1 / 2 + (sgn s.v + sgn s.u * Real.sin (ι e)) / 4
  init _ := 0
  keep _ := 1
  mom _ := 0
  lr t := if t = 0 then 1 else 0
  ext _ := 0
  wt _ _ _ := 1
  meas_read _ := measurable_const
  meas_grad := by
    have h1 : Measurable fun q : Sgn2.{u} × E => -sgn q.1.u * Real.cos (ι q.2) := by
      have h2 : Measurable fun s : Sgn2.{u} => -sgn s.u := Measurable.of_discrete
      exact (h2.comp measurable_fst).mul
        (Real.measurable_cos.comp (ι.continuous.measurable.comp measurable_snd))
    exact ι.symm.continuous.measurable.comp h1
  meas_score := by
    have h2 : Measurable fun s : Sgn2.{u} => sgn s.u := Measurable.of_discrete
    have h3 : Measurable fun s : Sgn2.{u} => sgn s.v := Measurable.of_discrete
    have h4 : Measurable fun q : Sgn2.{u} × E => Real.sin (ι q.2) :=
      Real.measurable_sin.comp (ι.continuous.measurable.comp measurable_snd)
    exact (((h3.comp measurable_fst).add ((h2.comp measurable_fst).mul h4)).div_const 4).const_add _

variable {K b : ℕ}

/-- Sum of `U` over the points outside fold `k` after removing `B`, divided by `L`. -/
noncomputable def avgU (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) : ℝ :=
  (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, sgn (x s).u

theorem toy_par (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    ι ((toySpec ι K b).par x k B (t + 1)) = avgU x k B := by
  induction t with
  | zero =>
    have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.adjoint_id
    simp only [GDSpec.par, GDSpec.run, GDSpec.gsum, toySpec, hadj, ContinuousLinearMap.id_apply, map_zero,
      Real.cos_zero, mul_one, ite_true, one_smul, zero_smul, smul_zero, zero_add, neg_zero, sub_zero, zero_sub, map_neg,
      Finset.sum_neg_distrib, smul_neg, neg_neg, map_smul, map_sum, LinearIsometryEquiv.apply_symm_apply,
      smul_eq_mul, avgU]
  | succ t ih =>
    rw [← ih]
    congr 1
    show (toySpec ι K b).keep (t + 1) • ((toySpec ι K b).run x k B (t + 1)).1
        - (toySpec ι K b).lr (t + 1) • _ - (toySpec ι K b).ext (t + 1) • _ = ((toySpec ι K b).run x k B (t + 1)).1
    simp [toySpec]

theorem abs_avgU_le (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) :
    |avgU x k B| ≤ 1 := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  have hcard : ((GDSpec.trainPts k B : Finset (Pt K b)).card : ℝ) ≤ ((K : ℝ) - 1) * b := by
    have h1 : (GDSpec.trainPts k B : Finset (Pt K b)) ⊆ (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
      intro p hp
      simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and] at hp
      simp [hp.1]
    have h2 := card_le_card h1
    rw [card_product, card_erase_of_mem (mem_univ k), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h2
    have h3 : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h3]
    exact_mod_cast h2
  have h1 : |∑ s ∈ GDSpec.trainPts k B, sgn (x s).u| ≤ ((K : ℝ) - 1) * b := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_sgn, sum_const, nsmul_eq_mul, mul_one]
    exact hcard
  rw [avgU, abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, mul_one]
  exact h1

theorem avgU_sub (x : Pt K b → Sgn2.{u}) (k : Fin K) (q : Pt K b) (hq : q.1 ≠ k) :
    avgU x k ∅ - avgU x k {q} = (((K : ℝ) - 1) * b)⁻¹ * sgn (x q).u := by
  have h : (GDSpec.trainPts k ∅ : Finset (Pt K b)) = insert q (GDSpec.trainPts k {q}) := by
    ext p
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, notMem_empty,
      not_false_eq_true, and_true]
    constructor
    · intro hp
      by_cases hpq : p = q
      · exact Or.inl hpq
      · exact Or.inr ⟨hp, hpq⟩
    · rintro (rfl | hp)
      · exact hq
      · exact hp.1
  have hnot : q ∉ (GDSpec.trainPts k {q} : Finset (Pt K b)) := by simp [GDSpec.trainPts]
  unfold avgU
  rw [h, sum_insert hnot]
  ring

theorem toy_stackNorm_le (x : Pt K b → Sgn2.{u}) :
    stackNorm (toySpec ι K b).read x ≤ √((K : ℝ) * b) := by
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨ϑ, hϑ, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖ϑ‖ ≤ 1 := by simpa using hϑ
  have h2 : ‖ϑ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ϑ]
  simp only [toySpec, ContinuousLinearMap.id_apply, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  have h3 : (0 : ℝ) ≤ (K : ℝ) * b := by positivity
  nlinarith

theorem toy_hyp (κ : Const) (b : ℕ) :
    GDHyp (toySpec ι κ.K b) fair κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp := by
  have hA := κ.one_le_A
  have hC₀ := κ.one_le_C₀
  have hC := κ.one_le_C
  have hM := κ.one_le_M
  have hgrow : ∀ e : E, 1 ≤ κ.C * (1 + ‖e‖) ^ κ.c := fun e =>
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith [norm_nonneg e]))
  have hsc : ∀ (s : Sgn2.{u}) (r : ℝ), |1 / 2 + (sgn s.v + sgn s.u * Real.sin r) / 4| ≤ 1 := by
    intro s r
    have h1 := abs_sgn s.v
    have h2 : |sgn s.u * Real.sin r| ≤ 1 := by rw [abs_mul, abs_sgn, one_mul]; exact Real.abs_sin_le_one r
    have h3 := abs_le.mp h1.le
    have h4 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith
  exact
    { init_le := fun k => by simp only [toySpec, norm_zero]; linarith
      keep_le := fun t _ => by simpa [toySpec] using hA
      mom_le := fun t _ => by simp only [toySpec, abs_zero]; linarith
      lr_le := fun t _ => by
        simp only [toySpec]
        split_ifs
        · simpa using hA
        · simp only [abs_zero]; linarith
      ext_le := fun t _ => by simp only [toySpec, abs_zero]; linarith
      wt_le := fun k t _ s => by simpa [toySpec] using hA
      grad_smooth := fun s =>
        ι.symm.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).comp ι.contDiff)
      grad_le := fun s e i _ => by
        have h1 : (toySpec ι κ.K b).grad s = ι.symm ∘ ((fun r => -sgn s.u * Real.cos r) ∘ ι) := rfl
        rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, norm_mul, norm_neg,
          Real.norm_eq_abs, abs_sgn, one_mul]
        exact (Real.abs_iteratedDeriv_cos_le_one i _).trans (hgrow e)
      score_smooth := fun s =>
        (contDiff_const.add ((contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).div_const 4)).comp ι.contDiff
      score_le := fun s e i _ => by
        have h1 : (toySpec ι κ.K b).score s
            = (fun r => (1 / 2 + sgn s.v / 4) + sgn s.u / 4 * Real.sin r) ∘ ι := by
          funext e
          simp only [toySpec, Function.comp]; ring
        rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        refine le_trans ?_ (hgrow e)
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [iteratedDeriv_zero, Real.norm_eq_abs]
          have h2 := hsc s (ι e)
          rwa [show 1 / 2 + (sgn s.v + sgn s.u * Real.sin (ι e)) / 4
            = 1 / 2 + sgn s.v / 4 + sgn s.u / 4 * Real.sin (ι e) by ring] at h2
        · rw [iteratedDeriv_const_add hi, iteratedDeriv_const_mul_field, norm_mul, norm_div, Real.norm_eq_abs, abs_sgn,
            Real.norm_eq_abs]
          have h3 := Real.abs_iteratedDeriv_sin_le_one i (ι e)
          have h4 : |(4 : ℝ)| = 4 := by norm_num
          rw [h4, Real.norm_eq_abs]
          linarith
      score_bdd := fun s e => (hsc s (ι e)).trans hM
      dir_int := fun q ϑ => by
        have h0 : (fun s : Sgn2.{u} => ‖(toySpec ι κ.K b).read s ϑ‖ ^ q) = fun _ => ‖ϑ‖ ^ q := rfl
        rw [h0]
        exact integrable_const _
      dir_mom := fun q ϑ => by
        simp only [toySpec, ContinuousLinearMap.id_apply, integral_const, probReal_univ, one_smul]
        exact le_mul_of_one_le_left (by positivity) (κ.one_le_Cp q)
      op_int := fun q => by
        have h0 : (fun x : Pt κ.K b → Sgn2.{u} => stackNorm (toySpec ι κ.K b).read x ^ q)
            = fun _ => stackNorm (toySpec ι κ.K b).read (fun _ => ⟨true, true⟩) ^ q := rfl
        rw [h0]
        exact integrable_const _
      op_mom := fun q => by
        have h0 : Integrable (fun x : Pt κ.K b → Sgn2.{u} => stackNorm (toySpec ι κ.K b).read x ^ q)
            (sampleLaw κ.K b fair) := by
          have h0' : (fun x : Pt κ.K b → Sgn2.{u} => stackNorm (toySpec ι κ.K b).read x ^ q)
              = fun _ => stackNorm (toySpec ι κ.K b).read (fun _ => ⟨true, true⟩) ^ q := rfl
          rw [h0']
          exact integrable_const _
        have h1 : ∀ x : Pt κ.K b → Sgn2.{u}, stackNorm (toySpec ι κ.K b).read x ^ q ≤ √((κ.K : ℝ) * b) ^ q := fun x =>
          pow_le_pow_left₀ (stackNorm_nonneg _ _) (toy_stackNorm_le ι x) q
        have h2 : ∫ x : Pt κ.K b → Sgn2.{u}, stackNorm (toySpec ι κ.K b).read x ^ q ∂sampleLaw κ.K b fair
            ≤ ∫ _x : Pt κ.K b → Sgn2.{u}, √((κ.K : ℝ) * b) ^ q ∂sampleLaw κ.K b fair :=
          integral_mono h0 (integrable_const _) h1
        refine h2.trans ?_
        rw [integral_const, probReal_univ, one_smul]
        exact le_mul_of_one_le_left (by positivity) (κ.one_le_Cp q) }

/-- The part of the score that depends on the parameters. -/
noncomputable def pr (T : ℕ) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) : ℝ :=
  ι ((toySpec ι K b).par x k B T)

theorem toy_loss (T : ℕ) (x : Pt K b → Sgn2.{u}) (p : Pt K b) (B : Finset (Pt K b)) :
    ((toySpec ι K b).toCV T).loss x p B
      = 1 / 2 + (sgn (x p).v + sgn (x p).u * Real.sin (pr ι T x p.1 B)) / 4 := rfl

theorem toy_risk (T : ℕ) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) :
    ((toySpec ι K b).toCV T).risk fair x k B = 1 / 2 := by
  have h : ((toySpec ι K b).toCV T).risk fair x k B
      = ∫ s : Sgn2.{u}, (1 / 2 + (sgn s.v + sgn s.u * Real.sin (pr ι T x k B)) / 4) ∂fair := rfl
  rw [h, integral_fair]
  simp [sgn]
  ring

theorem pr_flip (T : ℕ) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) :
    pr ι T (fun p => flipV (x p)) k B = pr ι T x k B := by
  cases T with
  | zero => rfl
  | succ t => simp only [pr, toy_par, avgU, flipV]

/-- Sum of `V`. -/
noncomputable def sumV (x : Pt K b → Sgn2.{u}) : ℝ := ∑ p, sgn (x p).v
/-- The remainder, a function of `U` only. -/
noncomputable def restU (T : ℕ) (x : Pt K b → Sgn2.{u}) : ℝ :=
  ∑ p, sgn (x p).u * Real.sin (pr ι T x p.1 ∅)

theorem toy_diff (hK : 2 ≤ K) (hb : 2 ≤ b) (T : ℕ) (x : Pt K b → Sgn2.{u}) :
    ((toySpec ι K b).toCV T).Rhat x - ((toySpec ι K b).toCV T).Rbar fair x
      = (sumV x + restU ι T x) / (4 * ((K : ℝ) * b)) := by
  have hK' : (K : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  have hb' : (b : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ b := by exact_mod_cast hb
                               linarith
  have h1 : ∑ p, ((toySpec ι K b).toCV T).loss x p ∅ = (K : ℝ) * b / 2 + (sumV x + restU ι T x) / 4 := by
    simp only [toy_loss, sumV, restU]
    rw [sum_add_distrib, ← sum_div univ (fun p => sgn (x p).v + sgn (x p).u * Real.sin (pr ι T x p.1 ∅)),
      sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  have h2 : ((toySpec ι K b).toCV T).Rbar fair x = 1 / 2 := by
    unfold CVArray.Rbar
    simp only [toy_risk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [CVArray.Rhat, h1, h2]
  field_simp
  ring

theorem integral_sumV_sq : ∫ x, (sumV x) ^ 2 ∂sampleLaw K b fair.{u} = (K : ℝ) * b := by
  have hm : Measurable fun s : Sgn2.{u} => sgn s.v := Measurable.of_discrete
  have hL : MemLp (fun s : Sgn2.{u} => sgn s.v) 2 fair :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_sgn])
  have h0 : ∫ s : Sgn2.{u}, sgn s.v ∂fair = 0 := by rw [integral_fair]; simp [sgn]
  have h2 : Var[fun s : Sgn2.{u} => sgn s.v; fair] = 1 := by
    rw [variance_of_integral_eq_zero hm.aemeasurable h0]
    simp only [sgn_sq, integral_const, probReal_univ, one_smul]
  have h1 := variance_sum_pi (ι := Pt K b) (μ := fun _ => fair.{u}) (X := fun _ s => sgn s.v) fun _ => hL
  have h3 : (∑ i : Pt K b, fun ω : Pt K b → Sgn2.{u} => sgn (ω i).v) = sumV := by
    funext x; simp [sumV]
  have hmp : ∀ p : Pt K b, Measurable fun x : Pt K b → Sgn2.{u} => sgn (x p).v := fun p =>
    hm.comp (measurable_pi_apply p)
  have h5 : ∀ p : Pt K b, ∫ x : Pt K b → Sgn2.{u}, sgn (x p).v ∂sampleLaw K b fair = 0 := by
    intro p
    have h6 := (measurePreserving_eval (fun _ : Pt K b => fair.{u}) p).map_eq
    have h7 := integral_map (μ := sampleLaw K b fair.{u}) (φ := fun x => x p) (f := fun s : Sgn2.{u} => sgn s.v)
      (measurable_pi_apply p).aemeasurable hm.aestronglyMeasurable
    rw [← h7]
    change ∫ y, sgn y.v ∂Measure.map (Function.eval p) (Measure.pi fun _ => fair.{u}) = 0
    rw [h6, h0]
  have h4 : ∫ x, sumV x ∂sampleLaw K b fair.{u} = 0 := by
    unfold sumV
    rw [integral_finsetSum _ fun p _ => Integrable.of_bound (hmp p).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_sgn])]
    exact sum_eq_zero fun p _ => h5 p
  have hmV : Measurable (sumV : (Pt K b → Sgn2.{u}) → ℝ) := Finset.measurable_fun_sum _ fun p _ => hmp p
  rw [h3] at h1
  have h8 : Var[sumV; sampleLaw K b fair.{u}] = ∑ _p : Pt K b, Var[fun s : Sgn2.{u} => sgn s.v; fair] := h1
  rw [variance_of_integral_eq_zero hmV.aemeasurable h4] at h8
  rw [h8, sum_congr rfl fun p _ => h2]
  simp

theorem toy_s2_ge (hK : 2 ≤ K) (hb : 2 ≤ b) (T : ℕ) :
    1 / 16 ≤ ((toySpec ι K b).toCV T).s2 fair := by
  have hn : 0 < (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hmV : Measurable (sumV : (Pt K b → Sgn2.{u}) → ℝ) := Finset.measurable_fun_sum _ fun p _ =>
    (Measurable.of_discrete : Measurable fun s : Sgn2.{u} => sgn s.v).comp (measurable_pi_apply p)
  have hmθ : ∀ k, Measurable fun x : Pt K b → Sgn2.{u} => pr ι T x k ∅ := fun k =>
    ι.continuous.measurable.comp ((toySpec ι K b).measurable_run k ∅ T).fst
  have hmU : Measurable (restU ι T : (Pt K b → Sgn2.{u}) → ℝ) := Finset.measurable_fun_sum _ fun p _ =>
    ((Measurable.of_discrete : Measurable fun s : Sgn2.{u} => sgn s.u).comp (measurable_pi_apply p)).mul
      (Real.measurable_sin.comp (hmθ p.1))
  have hbV : ∀ x : Pt K b → Sgn2.{u}, |sumV x| ≤ (K : ℝ) * b := fun x => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_sgn]
  have hbU : ∀ x : Pt K b → Sgn2.{u}, |restU ι T x| ≤ (K : ℝ) * b := fun x => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun p _ => ?_ : _ ≤ ∑ _p : Pt K b, (1 : ℝ)).trans (by simp)
    rw [abs_mul, abs_sgn, one_mul]
    exact Real.abs_sin_le_one _
  have hint : ∀ f : (Pt K b → Sgn2.{u}) → ℝ, Measurable f → (∀ x, |f x| ≤ 2 * ((K : ℝ) * b)) →
      Integrable (fun x => f x ^ 2) (sampleLaw K b fair) := fun f hf hB =>
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable ((2 * ((K : ℝ) * b)) ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
  have hflip : ∫ x, (sumV x + restU ι T x) ^ 2 ∂sampleLaw K b fair
      = ∫ x, (-sumV x + restU ι T x) ^ 2 ∂sampleLaw K b fair := by
    have hmp : MeasurePreserving (fun (x : Pt K b → Sgn2.{u}) p => flipV (x p)) (sampleLaw K b fair) (sampleLaw K b fair) :=
      measurePreserving_pi (fun _ => fair) (fun _ => fair) fun _ => measurePreserving_flipV
    have h1 := integral_map (μ := sampleLaw K b fair.{u}) hmp.measurable.aemeasurable
      (f := fun x => (sumV x + restU ι T x) ^ 2) ((hmV.add hmU).pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at h1
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h2 : sumV (fun p => flipV (x p)) = -sumV x := by
      simp only [sumV, flipV, sgn_not, sum_neg_distrib]
    have h3 : restU ι T (fun p => flipV (x p)) = restU ι T x := by
      unfold restU
      simp only [pr_flip]
      rfl
    simp only [h2, h3]
  have hsum : ∫ x, (sumV x) ^ 2 ∂sampleLaw K b fair.{u} ≤ ∫ x, (sumV x + restU ι T x) ^ 2 ∂sampleLaw K b fair := by
    have h1 : ∫ x, (sumV x + restU ι T x) ^ 2 ∂sampleLaw K b fair
        + ∫ x, (-sumV x + restU ι T x) ^ 2 ∂sampleLaw K b fair
        = 2 * ∫ x, (sumV x) ^ 2 ∂sampleLaw K b fair + 2 * ∫ x, (restU ι T x) ^ 2 ∂sampleLaw K b fair := by
      rw [← integral_add, ← integral_const_mul, ← integral_const_mul, ← integral_add]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only; ring
      · exact (hint _ hmV fun x => (hbV x).trans (by linarith)).const_mul 2
      · exact (hint _ hmU fun x => (hbU x).trans (by linarith)).const_mul 2
      · exact hint _ (hmV.add hmU) fun x => (abs_add_le _ _).trans (by linarith [hbV x, hbU x])
      · exact hint _ (hmV.neg.add hmU) fun x => (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hbV x, hbU x])
    have h2 : 0 ≤ ∫ x, (restU ι T x) ^ 2 ∂sampleLaw K b fair := integral_nonneg fun x => sq_nonneg _
    linarith
  rw [integral_sumV_sq] at hsum
  have h3 : ((toySpec ι K b).toCV T).s2 fair
      = (∫ x, (sumV x + restU ι T x) ^ 2 ∂sampleLaw K b fair) / (16 * ((K : ℝ) * b)) := by
    unfold CVArray.s2
    simp only [toy_diff ι hK hb T, div_pow]
    rw [integral_div]
    field_simp
    ring
  rw [h3, le_div_iff₀ (by positivity)]
  linarith

theorem toy_delTable_ne (hK : 2 ≤ K) (hb : 2 ≤ b) {T : ℕ} (hT : 0 < T) (x : Pt K b → Sgn2.{u}) (p q : Pt K b)
    (hpq : p.1 ≠ q.1) : ((toySpec ι K b).toCV T).delTable x p q ≠ 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  unfold CVArray.delTable
  rw [ite_eq_right hpq, toy_loss, toy_loss]
  simp only [pr, toy_par]
  intro h
  have h1 : sgn (x p).u * (Real.sin (avgU x p.1 ∅) - Real.sin (avgU x p.1 {q})) = 0 := by linarith
  have h2 : Real.sin (avgU x p.1 ∅) = Real.sin (avgU x p.1 {q}) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sgn_ne_zero _))
  have hmem : ∀ B, avgU x p.1 B ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro B
    have h3 := abs_le.mp (abs_avgU_le hK hb x p.1 B)
    have h4 := Real.pi_gt_three
    constructor <;> linarith [h3.1, h3.2]
  have h5 := Real.injOn_sin (hmem ∅) (hmem {q}) h2
  have h6 := avgU_sub x p.1 q (Ne.symm hpq)
  rw [h5, sub_self] at h6
  exact (mul_ne_zero (inv_ne_zero hL.ne') (sgn_ne_zero _)) h6.symm

end

/-- Isometry between one-dimensional Euclidean space and `ℝ`, at any universe level. -/
noncomputable def lineIso : EuclideanSpace ℝ PUnit.{u + 1} ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton PUnit.{u + 1} ℝ).repr.symm

/-- A concrete instance. -/
noncomputable def toyInst (κ : Const) (b : ℕ) (hb : 2 ≤ b) : Inst.{u} κ where
  b := b
  two_le_b := hb
  Z := Sgn2.{u}
  Θ := EuclideanSpace ℝ PUnit.{u + 1}
  E := EuclideanSpace ℝ PUnit.{u + 1}
  P := fair
  S := toySpec lineIso κ.K b
  hyp := toy_hyp lineIso κ b

end Witness

theorem exists_nondegenerate_inst (κ : Const) (b : ℕ) (hb : 2 ≤ b) :
    ∃ I : Inst.{u} κ, I.b = b ∧ (1 / 16 : ℝ) ≤ I.cv.s2 I.P ∧
      (0 < κ.T → ∀ (x : I.Ω) (p q : Pt κ.K I.b), p.1 ≠ q.1 → I.cv.delTable x p q ≠ 0) :=
  ⟨Witness.toyInst κ b hb, rfl, Witness.toy_s2_ge Witness.lineIso κ.two_le_K hb κ.T,
    fun hT x p q hpq => Witness.toy_delTable_ne Witness.lineIso κ.two_le_K hb hT x p q hpq⟩

end CVNet
