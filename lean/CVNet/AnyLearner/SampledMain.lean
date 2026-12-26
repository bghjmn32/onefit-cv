import CVNet.AnyLearner.Main
import CVNet.AnyLearner.SampledTables
/-! # Intervals that read the correction from sampled sources, for an arbitrary learner

`R` independent rounds; each round draws `h` source points in every fold, with or without random signs. The cost of
sampling enters the coverage error through the conditional variance of the reading, `ℓ⁴ / (R h)`,
and not through its square root: the coverage error is `O(ℓ⁴ / √n + ℓ⁸ / (R h))`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVNet
universe u

/-- Joint measurability and boundedness when the second variable ranges over a finite discrete space. -/
theorem bm_of_fintype {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    {f : X → Ω → ℝ} (h : ∀ ω, BM fun x => f x ω) : BM fun q : X × Ω => f q.1 q.2 := by
  choose hm C hC using h
  refine ⟨measurable_from_prod_countable_left hm, ∑ ω, |C ω|, fun q => ?_⟩
  refine (hC q.2 q.1).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun ω => |C ω|) (fun ω _ => abs_nonneg _) (mem_univ q.2)

/-- One round of sampling: the sources of every fold, and a sign for every point. -/
def Round (K b : ℕ) : Type := (Fin K → Finset (Fin b)) × (Pt K b → Bool)

namespace Round
variable {K b : ℕ}

instance : Fintype (Round K b) := inferInstanceAs (Fintype ((Fin K → Finset (Fin b)) × (Pt K b → Bool)))
instance : MeasurableSpace (Round K b) := ⊤
instance : DiscreteMeasurableSpace (Round K b) := ⟨fun _ => trivial⟩

/-- The sources. -/
def src (ω : Round K b) : Fin K → Finset (Fin b) := ω.1
/-- The signs. -/
def sign (ω : Round K b) : Pt K b → Bool := ω.2

/-- The admissible rounds: `h` sources in every fold, arbitrary signs. -/
def admissible (K b h : ℕ) : Finset (Round K b) := srcs K b h ×ˢ (univ : Finset (Pt K b → Bool))

/-- Law of one round: uniform sources without replacement, independent across folds, and independent uniform signs. -/
noncomputable def law (K b h : ℕ) : Measure (Round K b) :=
  ((admissible K b h).card : ℝ≥0∞)⁻¹ • ∑ ω ∈ admissible K b h, Measure.dirac ω

theorem admissible_nonempty {h : ℕ} (hb : h ≤ b) : (admissible K b h).Nonempty :=
  (dsg_srcs_nonempty hb).product univ_nonempty

theorem isProbabilityMeasure_law {h : ℕ} (hb : h ≤ b) : IsProbabilityMeasure (law K b h) := ⟨by
  have hc : ((admissible K b h).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (admissible_nonempty (K := K) hb).card_pos.ne'
  unfold law
  rw [smul_apply, sum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)⟩

/-- Expectations over one round are averages over designs and signs. -/
theorem integral_law (h : ℕ) (f : Round K b → ℝ) :
    ∫ ω, f ω ∂law K b h = srcMean h (fun a => signMean fun e => f (a, e)) := by
  unfold law
  rw [integral_smul_measure, integral_finsetSum_measure fun ω _ => (Integrable.of_finite : Integrable f (Measure.dirac ω))]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcard : ((admissible K b h).card : ℝ) = (srcs K b h).card * (2 : ℝ) ^ (K * b) := by
    have h1 : (admissible K b h).card = (srcs K b h).card * (univ : Finset (Pt K b → Bool)).card := Finset.card_product _ _
    rw [h1, Finset.card_univ, Nat.cast_mul]
    congr 1
    simp [Pt, Fintype.card_prod]
  have hsum : ∑ ω ∈ admissible K b h, f ω = ∑ a ∈ srcs K b h, ∑ e : Pt K b → Bool, f (a, e) := Finset.sum_product _ _ _
  rw [hcard, hsum]
  unfold srcMean signMean
  rw [← Finset.sum_div, div_div, inv_mul_eq_div, mul_comm]

/-- Law of `R` independent rounds. -/
noncomputable def lawR (K b h R : ℕ) : Measure (Fin R → Round K b) := Measure.pi fun _ => law K b h

theorem isProbabilityMeasure_lawR {h : ℕ} (hb : h ≤ b) (R : ℕ) : IsProbabilityMeasure (lawR K b h R) := by
  have := isProbabilityMeasure_law (K := K) hb
  unfold lawR; infer_instance

theorem bm_round (g : Round K b → ℝ) : BM g :=
  ⟨Measurable.of_discrete, ∑ ω, |g ω|, fun ω => Finset.single_le_sum (f := fun ω => |g ω|) (fun _ω _ => abs_nonneg _) (mem_univ ω)⟩

/-- Second moment of the average of `R` independent centred readings. -/
theorem integral_avg_sq {h R : ℕ} (hb : h ≤ b) (hR : 1 ≤ R) {g : Round K b → ℝ} (hg : ∫ ω, g ω ∂law K b h = 0) :
    ∫ ω, ((∑ ρ, g (ω ρ)) / R) ^ 2 ∂lawR K b h R = (∫ ω, g ω ^ 2 ∂law K b h) / R := by
  have := isProbabilityMeasure_law (K := K) hb
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have bg := bm_round g
  have bf : ∀ ρ : Fin R, BM fun ω : Fin R → Round K b => g (ω ρ) := fun ρ => bg.comp (measurable_pi_apply ρ)
  unfold lawR
  simp only [div_pow]
  rw [integral_div, NormalApprox.int_sq_sum_orth (Measure.pi fun _ : Fin R => law K b h) univ (f := fun ρ ω => g (ω ρ)) bf]
  · have h1 : ∀ ρ : Fin R, ∫ ω, g (ω ρ) ^ 2 ∂(Measure.pi fun _ : Fin R => law K b h) = ∫ ω, g ω ^ 2 ∂law K b h := by
      intro ρ
      have h2 := (measurePreserving_eval (fun _ : Fin R => law K b h) ρ).map_eq
      conv_rhs => rw [← h2]
      rw [integral_map (measurable_pi_apply ρ).aemeasurable (bg.pow 2).1.aestronglyMeasurable]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro ρ _ ρ' _ hne
    rw [integral_resample (law K b h) ρ ((bf ρ).mul (bf ρ'))]
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hne), integral_mul_const, hg, zero_mul, integral_zero]

end Round

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b)

/-- Average over the rounds of the readings of the quadratic form of the table `M`. -/
noncomputable def avgReading (signed : Bool) (h : ℕ) {R : ℕ} (M : Pt K b → Pt K b → ℝ) (ω : Fin R → Round K b) : ℝ :=
  (∑ ρ, sampledForm signed h M (ω ρ).src (ω ρ).sign) / R

/-- **The variance estimate from sampled sources**: the within-fold sample variance plus the average of `R`
readings of the centred deletion table. Only rows and columns of sampled points are read for the products. -/
noncomputable def sampledVhat (signed : Bool) (h : ℕ) {R : ℕ} (x : Pt K b → Z) (ω : Fin R → Round K b) : ℝ :=
  A.Dhat x + avgReading signed h (center (A.delTable x)) ω

/-- The same estimate with the point `r` removed, read with the same rounds. -/
noncomputable def sampledVhatDel (signed : Bool) (h : ℕ) {R : ℕ} (r : Pt K b) (x : Pt K b → Z) (ω : Fin R → Round K b) : ℝ :=
  withinForm (A.lossDel x r) + avgReading signed h (center (A.tableDel x r)) ω

/-- Error of the averaged reading, as an average of centred errors. -/
theorem avgReading_sub (signed : Bool) (h : ℕ) {R : ℕ} (hR : 1 ≤ R) (M : Pt K b → Pt K b → ℝ) (ω : Fin R → Round K b) :
    avgReading signed h M ω - Qform M = (∑ ρ, (sampledForm signed h M (ω ρ).src (ω ρ).sign - Qform M)) / R := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  unfold avgReading
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hR0]

theorem integral_sampledForm (signed : Bool) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) {M : Pt K b → Pt K b → ℝ}
    (hM : ∀ i j : Pt K b, i.1 = j.1 → M i j = 0) :
    ∫ w : Round K b, (sampledForm signed h M w.src w.sign - Qform M) ∂Round.law K b h = 0 := by
  have := Round.isProbabilityMeasure_law (K := K) hb
  rw [integral_sub (Round.bm_round fun w : Round K b => sampledForm signed h M w.src w.sign).integrable (integrable_const _),
    Round.integral_law]
  have h1 := mean_sampledForm signed hh hb hM
  rw [show srcMean h (fun a => signMean fun e => sampledForm signed h M (Round.src (a, e)) (Round.sign (a, e))) = Qform M from h1]
  simp

theorem integral_avgReading (signed : Bool) {h R : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (hR : 1 ≤ R) {M : Pt K b → Pt K b → ℝ}
    (hM : ∀ i j : Pt K b, i.1 = j.1 → M i j = 0) :
    ∫ ω : Fin R → Round K b, avgReading signed h M ω ∂Round.lawR K b h R = Qform M := by
  have := Round.isProbabilityMeasure_law (K := K) hb
  have := Round.isProbabilityMeasure_lawR (K := K) hb R
  have bg := Round.bm_round fun w : Round K b => sampledForm signed h M w.src w.sign - Qform M
  have bf : ∀ ρ : Fin R, BM fun ω : Fin R → Round K b => sampledForm signed h M (ω ρ).src (ω ρ).sign - Qform M :=
    fun ρ => bg.comp (measurable_pi_apply ρ)
  have e : ∀ ω : Fin R → Round K b, avgReading signed h M ω
      = Qform M + (∑ ρ, (sampledForm signed h M (ω ρ).src (ω ρ).sign - Qform M)) / R := by
    intro ω; rw [← avgReading_sub signed h hR M ω]; ring
  simp only [e]
  rw [integral_add (integrable_const _) ((BM.sum _ fun ρ _ => bf ρ).div_const _).integrable, integral_div,
    integral_finsetSum _ fun ρ _ => (bf ρ).integrable]
  have h1 : ∀ ρ : Fin R, ∫ ω : Fin R → Round K b, (sampledForm signed h M (ω ρ).src (ω ρ).sign - Qform M) ∂Round.lawR K b h R = 0 := by
    intro ρ
    have h2 := (measurePreserving_eval (fun _ : Fin R => Round.law K b h) ρ).map_eq
    have h3 := integral_sampledForm signed hh hb hM
    rw [← h2, integral_map (measurable_pi_apply ρ).aemeasurable bg.1.aestronglyMeasurable] at h3
    exact h3
  simp [h1]

theorem bm_sampledForm_center (signed : Bool) (h : ℕ) {S : (Pt K b → Z) → Pt K b → Pt K b → ℝ} (hS : ∀ p q, BM fun x => S x p q)
    (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) : BM fun x => sampledForm signed h (center (S x)) a e := by
  have hc : ∀ p q, BM fun x => center (S x) p q := fun p q =>
    (hS p q).sub ((BM.sum _ fun u _ => hS (p.1, u) q).div_const _)
  unfold sampledForm
  refine BM.div_const (BM.const_mul _ ?_) _
  cases signed
  · simp only [Bool.false_eq_true, ite_false]
    exact BM.sum _ fun i _ => BM.sum _ fun j _ => (hc i j).mul (hc j i)
  · simp only [ite_true]
    exact BM.sum _ fun i _ => (BM.sum _ fun j _ => (hc i j).const_mul _).mul (BM.sum _ fun j _ => (hc j i).const_mul _)

theorem bm_avgReading (signed : Bool) (h : ℕ) {R : ℕ} {S : (Pt K b → Z) → Pt K b → Pt K b → ℝ} (hS : ∀ p q, BM fun x => S x p q)
    (ω : Fin R → Round K b) : BM fun x => avgReading signed h (center (S x)) ω :=
  (BM.sum _ fun ρ _ => bm_sampledForm_center signed h hS (ω ρ).src (ω ρ).sign).div_const _

end CVArray

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

/-- **The sampled estimate satisfies the hypotheses on variance estimates**, with conditional
variance `noiseConst · ℓ⁴ / (R h)` in addition to the squared radius of the complete table. -/
theorem varianceEstimate (signed : Bool) (hK : 2 ≤ K) (hb : 2 ≤ b) (hA : 1 ≤ A₀) {h R : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) (hR : 1 ≤ R) :
    AnyLearner.VarianceEstimate P (Round.lawR K b h R) (NormalApprox.W A P) T.tame
      (fun x ω => A.sampledVhat signed h x ω) (fun i x ω => A.sampledVhatDel signed h i x ω) A.Vhat A.VhatDel
      (radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b))
      (√(noiseConst K * ℓ ^ 4 / h / R + (radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b)) ^ 2))
      (4 * A₀ * √K * ℓ) := by
  have := Round.isProbabilityMeasure_law (K := K) hhb
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hn := T.size_pos hK hb
  have hC := T.Cω_nonneg hK hb
  have hℓ := T.one_le
  have hNC := noiseConst_nonneg K
  have g1 := (radiusConst_bounds (K := K) hA0 hC).1
  set r := radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b) with hr
  have hr0 : 0 < r := by have := zero_lt_one.trans_le g1; positivity
  set N := noiseConst K * ℓ ^ 4 / h / R with hN
  have hN0 : 0 ≤ N := by positivity
  have hς : √(N + r ^ 2) ^ 2 = N + r ^ 2 := Real.sq_sqrt (by positivity)
  have hK1 : 1 ≤ √(K : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ K))
  have hm1 : 1 ≤ 4 * A₀ * √K := by nlinarith
  have hrς : r ≤ √(N + r ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hM : ∀ x (i j : Pt K b), i.1 = j.1 → center (A.delTable x) i j = 0 := fun x i j hij =>
    center_same (fun p q h => A.delTable_same x (p := p) (q := q) h) i j hij
  have hM' : ∀ r x (i j : Pt K b), i.1 = j.1 → center (A.tableDel x r) i j = 0 := fun r x i j hij =>
    center_same (fun p q h => A.tableDel_same x r (p := p) (q := q) h) i j hij
  refine
    { bm_v := bm_of_fintype fun ω => (A.bm_Dhat T.bdd).add
        (CVArray.bm_avgReading signed h (fun p q => A.bm_delTable T.bdd p q) ω)
      bm_v' := fun i => bm_of_fintype fun ω => (bm_withinForm fun p => A.bm_lossDel T.bdd i p).add
        (CVArray.bm_avgReading signed h (fun p q => A.bm_tableDel T.bdd i p q) ω)
      v'_free := fun i x z ω => by
        show A.sampledVhatDel signed h i _ ω = A.sampledVhatDel signed h i _ ω
        unfold CVArray.sampledVhatDel
        rw [show A.lossDel (Function.update x i z) i = A.lossDel x i from funext fun p => A.lossDel_update x i p z,
          show A.tableDel (Function.update x i z) i = A.tableDel x i from
            funext fun p => funext fun q => A.tableDel_update x i p q z]
      mean := fun x => ?_
      mean' := fun i x => ?_
      mse := T.mse_le_radius hK hb hA0
      F_le := fun x hx => T.abs_W_le hK hb hx
      stable := fun x hx => T.stable_le_radius hK hb hA0 (T.tame_subset hx)
      noise := fun x hx => ?_
      noise_stable := fun x hx => ?_
      r_le := hrς
      one_le := one_le_mul_of_one_le_of_one_le hm1 hℓ
      log_le := ?_ }
  · show ∫ ω, (A.Dhat x + CVArray.avgReading signed h (center (A.delTable x)) ω) ∂Round.lawR K b h R = A.Vhat x
    rw [integral_add (integrable_const _) Integrable.of_finite, CVArray.integral_avgReading signed hh hhb hR (hM x)]
    simp [CVArray.Vhat]
  · show ∫ ω, (withinForm (A.lossDel x i) + CVArray.avgReading signed h (center (A.tableDel x i)) ω) ∂Round.lawR K b h R = A.VhatDel i x
    rw [integral_add (integrable_const _) Integrable.of_finite, CVArray.integral_avgReading signed hh hhb hR (hM' i x)]
    simp [CVArray.VhatDel]
  · rw [hς]
    have e : ∀ ω : Fin R → Round K b, A.sampledVhat signed h x ω - A.Vhat x
        = (∑ ρ, (sampledForm signed h (center (A.delTable x)) (ω ρ).src (ω ρ).sign - Qform (center (A.delTable x)))) / R := by
      intro ω
      rw [← CVArray.avgReading_sub signed h hR]
      unfold CVArray.sampledVhat CVArray.Vhat; ring
    simp only [e]
    rw [Round.integral_avg_sq hhb hR (g := fun w : Round K b => sampledForm signed h (center (A.delTable x)) w.src w.sign
      - Qform (center (A.delTable x))) (CVArray.integral_sampledForm signed hh hhb (hM x)), Round.integral_law]
    have h1 := T.reading_noise signed hK hb hh hhb (T.tame_subset hx)
    have h2 := div_le_div_of_nonneg_right h1 hR0.le
    refine (show _ ≤ N from h2).trans ?_
    linarith [sq_nonneg r]
  · rw [hς]
    have e : ∀ (i : Pt K b) (ω : Fin R → Round K b),
        A.sampledVhat signed h x ω - A.sampledVhatDel signed h i x ω - (A.Vhat x - A.VhatDel i x)
        = (∑ ρ, (sampledForm signed h (center (A.delTable x)) (ω ρ).src (ω ρ).sign
            - sampledForm signed h (center (A.tableDel x i)) (ω ρ).src (ω ρ).sign
            - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x i))))) / R := by
      intro i ω
      have e1 := CVArray.avgReading_sub signed h hR (center (A.delTable x)) ω
      have e2 := CVArray.avgReading_sub signed h hR (center (A.tableDel x i)) ω
      have e3 : ∀ ρ, sampledForm signed h (center (A.delTable x)) (ω ρ).src (ω ρ).sign
            - sampledForm signed h (center (A.tableDel x i)) (ω ρ).src (ω ρ).sign
            - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x i)))
          = (sampledForm signed h (center (A.delTable x)) (ω ρ).src (ω ρ).sign - Qform (center (A.delTable x)))
            - (sampledForm signed h (center (A.tableDel x i)) (ω ρ).src (ω ρ).sign - Qform (center (A.tableDel x i))) := by
        intro ρ; ring
      simp only [e3]
      rw [Finset.sum_sub_distrib, sub_div, ← e1, ← e2]
      unfold CVArray.sampledVhat CVArray.sampledVhatDel CVArray.Vhat CVArray.VhatDel; ring
    simp only [e]
    have e4 : ∀ i : Pt K b, ∫ w : Round K b, (sampledForm signed h (center (A.delTable x)) w.src w.sign
            - sampledForm signed h (center (A.tableDel x i)) w.src w.sign
            - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x i)))) ∂Round.law K b h = 0 := by
      intro i
      have h1 := CVArray.integral_sampledForm signed hh hhb (hM x)
      have h2 := CVArray.integral_sampledForm signed hh hhb (hM' i x)
      have h3 := integral_sub (Round.bm_round fun w : Round K b => sampledForm signed h (center (A.delTable x)) w.src w.sign
          - Qform (center (A.delTable x))).integrable
        (Round.bm_round fun w : Round K b => sampledForm signed h (center (A.tableDel x i)) w.src w.sign
          - Qform (center (A.tableDel x i))).integrable (μ := Round.law K b h)
      rw [h1, h2, sub_zero] at h3
      rw [← h3]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      ring
    have e5 : ∀ i : Pt K b, ∫ ω : Fin R → Round K b, ((∑ ρ, (sampledForm signed h (center (A.delTable x)) (ω ρ).src (ω ρ).sign
            - sampledForm signed h (center (A.tableDel x i)) (ω ρ).src (ω ρ).sign
            - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x i))))) / R) ^ 2 ∂Round.lawR K b h R
        = srcMean h (fun a => signMean fun e =>
          (sampledForm signed h (center (A.delTable x)) a e - sampledForm signed h (center (A.tableDel x i)) a e
            - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x i)))) ^ 2) / R := by
      intro i
      rw [Round.integral_avg_sq hhb hR (g := fun w : Round K b => sampledForm signed h (center (A.delTable x)) w.src w.sign
            - sampledForm signed h (center (A.tableDel x i)) w.src w.sign
            - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x i)))) (e4 i), Round.integral_law]
      rfl
    simp only [e5]
    rw [← Finset.sum_div]
    have h1 := T.reading_noise_stable signed hK hb hh hhb (T.tame_subset hx)
    have h2 := div_le_div_of_nonneg_right h1 hR0.le
    refine (show _ ≤ N from h2).trans ?_
    linarith [sq_nonneg r]
  · refine le_trans ?_ (T.log_radius_le hK hb g1 hm1)
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr0 hrς)

end CVArray.DeletionTables

/-- **Coverage of the interval with sampled sources, for every learner.** `R` independent rounds, each
with `h` source points per fold drawn without replacement, with or without random signs. On the class
described by the interface, for every level,
`|P(|√n (R̂ - R̄)| ≤ z √V̂_samp) - (1 - α)| ≤ C (ℓ⁴ / √n + ℓ⁸ / (R h))`,
where the probability is over the data and the sampling. The constant depends neither on the learner,
the data law, the dimension and `n`, nor on `h` and `R`. -/
theorem any_learner_sampled_interval (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (signed : Bool) (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → ∀ z α : ℝ, IsTwoSided z α →
        |((sampleLaw K b P).prod (Round.lawR K b h R)).real
            {q | |√((K : ℝ) * b) * (A.Rhat q.1 - A.Rbar P q.1)| ≤ z * √(A.sampledVhat signed h q.1 q.2)} - (1 - α)|
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 8 / ((R : ℝ) * h)) := by
  set A₁ := max A₀ 1 with hA₁
  set C₁ := max Cω 0 with hC₁
  have hA1 : 1 ≤ A₁ := le_max_right _ _
  have hA0 : 0 ≤ A₁ := zero_le_one.trans hA1
  obtain ⟨C, hC0, hC⟩ := AnyLearner.studentized_coverage.{0, u, 0} (2 * K * A₁) c₀
  set Rc := radiusConst K A₁ C₁ with hRc
  set m := 4 * A₁ * √K with hm
  have hNC := noiseConst_nonneg K
  have g := radiusConst_bounds (K := K) hA0 (le_max_right Cω 0)
  have hK1 : 1 ≤ √(K : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ K))
  have hm1 : 1 ≤ m := by rw [hm]; nlinarith
  have hR1 : 1 ≤ Rc := g.1
  refine ⟨C * (Rc ^ 2 + m * Rc + m ^ 4 * Rc ^ 2 + m ^ 4 * noiseConst K) + 1, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T₀ signed h R hh hhb hR z α hz
  have T := T₀.weaken (le_max_left A₀ 1) (le_max_left Cω 0)
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have hℓ := T.one_le
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set s := √((K : ℝ) * b) with hsd
  set p := ((sampleLaw K b P).prod (Round.lawR K b h R)).real
    {q | |s * (A.Rhat q.1 - A.Rbar P q.1)| ≤ z * √(A.sampledVhat signed h q.1 q.2)} with hp
  have hu0 : 0 ≤ ℓ ^ 4 / s := by positivity
  have hv0 : 0 ≤ ℓ ^ 8 / ((R : ℝ) * h) := by positivity
  rcases le_total (ℓ ^ 4) s with hsmall | hbig
  swap
  · have h1 : 0 ≤ p ∧ p ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have h2 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have h3 : |p - (1 - α)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h4 : 1 ≤ ℓ ^ 4 / s := (one_le_div hs).mpr hbig
    have h5 : 0 ≤ C * (Rc ^ 2 + m * Rc + m ^ 4 * Rc ^ 2 + m ^ 4 * noiseConst K) := by positivity
    calc |p - (1 - α)| ≤ 1 * (ℓ ^ 4 / s + ℓ ^ 8 / ((R : ℝ) * h)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hE := hC (Pt K b) Z (Fin R → Round K b) P (Round.lawR K b h R) _ _ _ _ _ _ _ _ _ _ _
    (T.leaveOneOut hK hb hc hA1) (T.varianceEstimate signed hK hb hA1 hh hhb hR) z α hz
  rw [NormalApprox.card_pt, Real.sq_sqrt (by positivity)] at hE
  refine (show |p - (1 - α)| ≤ _ from hE).trans ?_
  have e1 : s * (Rc * ℓ ^ 2 / s) ^ 2 = Rc ^ 2 * (ℓ ^ 4 / s) := by field_simp
  have e2 : m * ℓ * (Rc * ℓ ^ 2 / s) ≤ m * Rc * (ℓ ^ 4 / s) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h3 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
    calc m * ℓ * (Rc * ℓ ^ 2) = m * Rc * ℓ ^ 3 := by ring
      _ ≤ _ := by gcongr
  have e3 : (m * ℓ) ^ 4 * (noiseConst K * ℓ ^ 4 / h / R + (Rc * ℓ ^ 2 / s) ^ 2)
      ≤ m ^ 4 * noiseConst K * (ℓ ^ 8 / ((R : ℝ) * h)) + m ^ 4 * Rc ^ 2 * (ℓ ^ 4 / s) := by
    have h3 : (m * ℓ) ^ 4 * (noiseConst K * ℓ ^ 4 / h / R + (Rc * ℓ ^ 2 / s) ^ 2)
        = m ^ 4 * noiseConst K * (ℓ ^ 8 / ((R : ℝ) * h)) + m ^ 4 * Rc ^ 2 * (ℓ ^ 4 / s) * (ℓ ^ 4 / s) := by
      field_simp
    rw [h3]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) ((div_le_one hs).mpr hsmall))
  rw [e1]
  set u := ℓ ^ 4 / s
  set w := ℓ ^ 8 / ((R : ℝ) * h)
  have a1 : 0 ≤ (Rc ^ 2 + m * Rc + m ^ 4 * Rc ^ 2) * w := by positivity
  have a2 : 0 ≤ m ^ 4 * noiseConst K * u := by positivity
  calc _ ≤ C * (Rc ^ 2 * u + m * Rc * u + (m ^ 4 * noiseConst K * w + m ^ 4 * Rc ^ 2 * u)) := by gcongr
    _ ≤ C * ((Rc ^ 2 + m * Rc + m ^ 4 * Rc ^ 2 + m ^ 4 * noiseConst K) * (u + w)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        nlinarith
    _ ≤ _ := by
        have : 0 ≤ u + w := by positivity
        nlinarith

end CVNet
