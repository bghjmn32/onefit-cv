import PriceLean.SqNear
/-! # Ridge regression with the squared loss: table, target, `D` and `C` -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma contDiff_sq_table {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ} (hl : 0 < lam) (p : Pt K b) :
    ContDiff ℝ 1 fun x : Pt K b → ℝ × (ι → ℝ) => lossTable (sqRidge ι lam) x p := by
  have cy : ∀ a : Pt K b, ContDiff ℝ 1 fun x : Pt K b → ℝ × (ι → ℝ) => (x a).1 := fun a => by fun_prop
  have cx : ∀ (a : Pt K b) (i : ι), ContDiff ℝ 1 fun x : Pt K b → ℝ × (ι → ℝ) => (x a).2 i := fun a i => by fun_prop
  have cM : ∀ i j, ContDiff ℝ 1 fun x : Pt K b → ℝ × (ι → ℝ) =>
      (lam • (1 : Matrix ι ι ℝ) + gramS (trainSet x p.1)) i j := by
    intro i j
    simp only [Matrix.add_apply, gramS, Matrix.of_apply, sq_sum_trainSet, card_trainSet']
    exact contDiff_const.add ((ContDiff.sum fun a _ => (cx a i).mul (cx a j)).div_const _)
  have cm : ∀ i, ContDiff ℝ 1 fun x : Pt K b → ℝ × (ι → ℝ) => xyS (trainSet x p.1) i := by
    intro i
    simp only [xyS, sq_sum_trainSet, card_trainSet']
    exact (ContDiff.sum fun a _ => (cy a).mul (cx a i)).div_const _
  have cw : ∀ i, ContDiff ℝ 1 fun x : Pt K b → ℝ × (ι → ℝ) => sqFit lam (trainSet x p.1) i := fun i =>
    contDiff_solve cM (fun x => det_ne (gramS_nonneg _) hl) cm i
  unfold lossTable sqRidge sqLoss
  exact (((cy p).sub (ContDiff.sum fun i _ => (cx p i).mul (cw i))).pow 2).div_const _

lemma measurable_sq_table {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ} (hl : 0 < lam) :
    Measurable (lossTable (K := K) (b := b) (sqRidge ι lam)) :=
  Measurable.of_eval fun p => (contDiff_sq_table hl p).continuous.measurable

lemma measurable_sc {ι : Type*} [Fintype ι] (lam ε : ℝ) : Measurable (sc (ι := ι) lam ε) := by
  unfold sc; fun_prop

/-- The population: `rpop π m` after an affine change of variables. -/
noncomputable def spop (lam ε : ℝ) (π : RPar) (m : ℕ) : Measure (ℝ × (Option (Fin m) → ℝ)) := (rpop π m).map (sc lam ε)

instance (lam ε : ℝ) (π : RPar) (m : ℕ) : IsProbabilityMeasure (spop lam ε π m) := by
  unfold spop
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sc lam ε).aemeasurable).2 inferInstance

/-- Linear part of that change. -/
noncomputable def scLin (ι : Type*) [Fintype ι] (lam ε : ℝ) : (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ × (ι → ℝ) where
  toFun z := (ε * z.1, fun i => √lam * ε * z.2 i)
  map_add' x y := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Prod.fst_add]; ring
    · simp only [Prod.snd_add, Pi.add_apply]; ring
  map_smul' c x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem isGaussian_spop (lam ε : ℝ) (π : RPar) (m : ℕ) : IsGaussian (spop lam ε π m) := by
  have h0 : IsGaussian (rpop π m) := isGaussian_rpop π m
  have e : spop lam ε π m = ((rpop π m).map (LinearMap.toContinuousLinearMap (scLin (Option (Fin m)) lam ε))).map
      (fun z => ((1 / ε, fun _ => 0) : ℝ × (Option (Fin m) → ℝ)) + z) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    unfold spop
    congr 1
    funext z
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [sc, scLin]
    · simp [sc, scLin]
  rw [e]
  infer_instance

section Out
variable (π : RPar) (m : ℕ)

/-- A data point as an affine image of the normal coordinates. -/
noncomputable def sqPt (lam ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) : Pt K b → ℝ × (Option (Fin m) → ℝ) :=
  fun p => sc lam ε (rpoint π m (ω p))

lemma measurable_sqPt (lam ε : ℝ) : Measurable (sqPt (K := K) (b := b) π m lam ε) :=
  Measurable.of_eval fun p => (measurable_sc lam ε).comp ((measurable_rpoint π m).comp (measurable_pi_apply p))

lemma sampleLaw_spop (lam ε : ℝ) : sampleLaw K b (spop lam ε π m)
    = (gaussCoord (Pt K b) (Option (Option (Fin m)))).map (sqPt π m lam ε) := by
  have inst : ∀ _ : Pt K b, SigmaFinite ((rpop π m).map (sc lam ε)) := fun _ => by
    have : IsProbabilityMeasure (spop lam ε π m) := inferInstance
    unfold spop at this; infer_instance
  have e1 : sampleLaw K b (spop lam ε π m) = (sampleLaw K b (rpop π m)).map fun x p => sc lam ε (x p) := by
    show Measure.pi (fun _ => (rpop π m).map (sc lam ε)) = _
    rw [← Measure.pi_map_pi (hμ := inst) fun _ => (measurable_sc lam ε).aemeasurable]
    rfl
  have m1 : Measurable fun (x : Pt K b → ℝ × (Option (Fin m) → ℝ)) p => sc lam ε (x p) :=
    Measurable.of_eval fun p => (measurable_sc lam ε).comp (measurable_pi_apply p)
  have m2 : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint π m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  rw [e1, sampleLaw_rpop, Measure.map_map m1 m2]
  rfl

variable {lam ε : ℝ}

lemma sq_table (hl : 0 < lam) (hε : ε ≠ 0) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    lossTable (sqRidge _ lam) (sqPt π m lam ε ω) p = 1 / (2 * ε ^ 2) + sqTab π m ε ω p := by
  unfold lossTable sqPt
  rw [trainSet_comp (sc lam ε) (fun q => rpoint π m (ω q)) p.1, sq_scaled hl hε]
  rfl

lemma sq_foldRisk (hl : 0 < lam) (hε : ε ≠ 0) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) :
    foldRisk (sqRidge _ lam) (spop lam ε π m) (sqPt π m lam ε ω) k = 1 / (2 * ε ^ 2) + sqRk π m ε ω k := by
  unfold foldRisk sqPt spop
  rw [trainSet_comp (sc lam ε) (fun q => rpoint π m (ω q)) k]
  set S := trainSet (fun q => rpoint π m (ω q)) k with hS
  have mL : Measurable fun z : ℝ × (Option (Fin m) → ℝ) => sqRidge _ lam (S.map (sc lam ε)) z := by
    unfold sqRidge sqLoss; fun_prop
  rw [integral_map (measurable_sc lam ε).aemeasurable mL.aestronglyMeasurable]
  simp only [sq_scaled hl hε]
  have m1 := sq_memLp (rpop_ridgeSq π m) (vS ε S)
  have i1 : Integrable (fun z : ℝ × (Option (Fin m) → ℝ) => rS ε S z + ε ^ 2 * rS ε S z ^ 2 / 2) (rpop π m) :=
    (m1.integrable one_le_two).add ((m1.integrable_sq.const_mul _).div_const 2)
  rw [integral_add (integrable_const _) i1, integral_const]
  simp only [probReal_univ, one_smul]
  rfl

lemma sq_Rbar (hK : 1 ≤ K) (hl : 0 < lam) (hε : ε ≠ 0) (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    Rbar (sqRidge _ lam) (spop lam ε π m) (sqPt π m lam ε ω) = 1 / (2 * ε ^ 2) + sqTar π m ε ω := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold Rbar sqTar
  simp only [sq_foldRisk π m hl hε]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hK']

/-- Translates loss table and target together by `c`. -/
def shiftBoth (c : ℝ) (q : (Pt K b → ℝ) × ℝ) : (Pt K b → ℝ) × ℝ := (fun p => c + q.1 p, c + q.2)

lemma measurable_shiftBoth (c : ℝ) : Measurable (shiftBoth (K := K) (b := b) c) := by
  unfold shiftBoth; fun_prop

theorem sq_joint (hK : 1 ≤ K) (hb : 1 ≤ b) (hl : 0 < lam) (hε : ε ≠ 0) :
    jointLaw K b (sqRidge _ lam) (spop lam ε π m) = (sqLaw K b π m ε).map (shiftBoth (1 / (2 * ε ^ 2))) := by
  have mT := measurable_sq_table (K := K) (b := b) (ι := Option (Fin m)) hl
  have mR : Measurable (Rbar (K := K) (b := b) (sqRidge _ lam) (spop lam ε π m)) := measurable_Rbar_gen hb mT
  unfold jointLaw sqLaw
  rw [sampleLaw_spop, Measure.map_map (mT.prodMk mR) (measurable_sqPt π m lam ε),
    Measure.map_map (measurable_shiftBoth _) (measurable_sqPair ε)]
  congr 1
  funext ω
  refine Prod.ext (funext fun p => ?_) ?_
  · exact sq_table π m hl hε ω p
  · exact sq_Rbar π m hK hl hε ω

/-- The centred loss (the common constant cancels). -/
noncomputable def sqJ (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : ℝ :=
  sqTab π m ε ω p - sqRk π m ε ω p.1

lemma tame_J (p : Pt K b) : Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => sqJ π m ε ω p :=
  (tame_tab π m p).sub (tame_rk π m p.1)

lemma sq_resid (hl : 0 < lam) (hε : ε ≠ 0) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    resid (sqRidge _ lam) (spop lam ε π m) (sqPt π m lam ε ω) p = sqJ π m ε ω p := by
  unfold resid sqJ
  rw [sq_table π m hl hε, sq_foldRisk π m hl hε]; ring

lemma sq_EJJ (hb : 1 ≤ b) (hl : 0 < lam) (hε : ε ≠ 0) (p q : Pt K b) :
    ∫ x, resid (sqRidge _ lam) (spop lam ε π m) x p * resid (sqRidge _ lam) (spop lam ε π m) x q
      ∂sampleLaw K b (spop lam ε π m)
      = ∫ ω, sqJ π m ε ω p * sqJ π m ε ω q ∂gaussCoord (Pt K b) (Option (Option (Fin m))) := by
  have mT := measurable_sq_table (K := K) (b := b) (ι := Option (Fin m)) hl
  have mJ : ∀ p, Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      resid (sqRidge _ lam) (spop lam ε π m) x p := fun p =>
    ((measurable_pi_apply p).comp mT).sub (measurable_foldRisk_gen hb mT p.1)
  have mm : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      resid (sqRidge _ lam) (spop lam ε π m) x p * resid (sqRidge _ lam) (spop lam ε π m) x q := (mJ p).mul (mJ q)
  rw [sampleLaw_spop, integral_map (measurable_sqPt π m lam ε).aemeasurable mm.aestronglyMeasurable]
  simp only [sq_resid π m hl hε]

lemma sq_EJJ_zero (hb : 1 ≤ b) (p q : Pt K b) :
    ∫ x, resid (ridge _) (rpop π m) x p * resid (ridge _) (rpop π m) x q ∂sampleLaw K b (rpop π m)
      = ∫ ω, sqJ π m 0 ω p * sqJ π m 0 ω q ∂gaussCoord (Pt K b) (Option (Option (Fin m))) := by
  have mT := measurable_ridge_table (K := K) (b := b) (ι := Option (Fin m))
  have mJ : ∀ p, Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      resid (ridge _) (rpop π m) x p := fun p =>
    ((measurable_pi_apply p).comp mT).sub (measurable_foldRisk_gen hb mT p.1)
  have mm : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      resid (ridge _) (rpop π m) x p * resid (ridge _) (rpop π m) x q := (mJ p).mul (mJ q)
  have m2 : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint π m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  rw [sampleLaw_rpop, integral_map m2.aemeasurable mm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [resid, sqJ, sqTab_zero, sqRk_zero]

theorem sq_Dn (hb : 1 ≤ b) (hl : 0 < lam) :
    Tendsto (fun ε => Dn K b (sqRidge _ lam) (spop lam ε π m)) (𝓝[>] 0) (𝓝 (Dn K b (ridge _) (rpop π m))) := by
  have e0 : Dn K b (ridge _) (rpop π m)
      = (∑ p : Pt K b, ∫ ω, sqJ π m 0 ω p * sqJ π m 0 ω p ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b) := by
    unfold Dn
    simp only [pow_two, sq_EJJ_zero π m hb]
  have h : Tendsto (fun ε => (∑ p : Pt K b, ∫ ω, sqJ π m ε ω p * sqJ π m ε ω p
      ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b)) (𝓝[>] 0) (𝓝 (Dn K b (ridge _) (rpop π m))) := by
    rw [e0]
    refine (tendsto_finsetSum _ fun p _ => ?_).div_const _
    exact ((tame_J π m p).mul (tame_J π m p)).tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := (ne_of_gt hε)
  unfold Dn
  simp only [pow_two, sq_EJJ π m hb hl hε']

theorem sq_Cn (hb : 1 ≤ b) (hl : 0 < lam) :
    Tendsto (fun ε => Cn K b (sqRidge _ lam) (spop lam ε π m)) (𝓝[>] 0) (𝓝 (Cn K b (ridge _) (rpop π m))) := by
  have e0 : Cn K b (ridge _) (rpop π m)
      = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
          ∫ ω, sqJ π m 0 ω p * sqJ π m 0 ω q ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b) := by
    unfold Cn
    simp only [sq_EJJ_zero π m hb]
  have h : Tendsto (fun ε => (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
      ∫ ω, sqJ π m ε ω p * sqJ π m ε ω q ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b)) (𝓝[>] 0)
      (𝓝 (Cn K b (ridge _) (rpop π m))) := by
    rw [e0]
    refine (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_).div_const _
    by_cases hpq : p.1 = q.1
    · simp only [hpq, ite_true]; exact tendsto_const_nhds
    · simp only [hpq, ite_false]
      exact ((tame_J π m p).mul (tame_J π m q)).tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := (ne_of_gt hε)
  unfold Cn
  simp only [sq_EJJ π m hb hl hε']

end Out

end PriceOfTable
