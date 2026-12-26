import PriceLean.BridgePrice
import PriceLean.SqOut
import PriceLean.Final
import PriceLean.Upper
/-! # Natural learners on Gaussian data: genuine integrals -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

namespace PriceOfTable

lemma regular_of_table {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]
    (hb : 1 ≤ b) (hT : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P))
    (hz : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P) : Regular K b ℓ P where
  newLoss := hz
  loss := h2
  resid := memLp_resid_gen hb hT h2
  risk k := (memLp_foldRisk hb hT h2 k).integrable one_le_two
  target := measurable_Rbar_gen hb hT

section Sample
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P]

lemma sample_eval (p : Pt K b) : MeasurePreserving (fun x : Pt K b → Z => x p) (sampleLaw K b P) P :=
  measurePreserving_eval (fun _ : Pt K b => P) p

lemma allLp_trainMean {f : Z → ℝ} (hf : AllLp f P) (k : Fin K) :
    AllLp (fun x : Pt K b → Z => ((trainSet x k).map f).sum / Multiset.card (trainSet x k)) (sampleLaw K b P) := by
  have e : (fun x : Pt K b → Z => ((trainSet x k).map f).sum / Multiset.card (trainSet x k))
      = fun x => ((outFold K b k).card : ℝ)⁻¹ * ∑ a ∈ outFold K b k, f (x a) := by
    funext x
    unfold trainSet
    rw [Multiset.map_map, Multiset.card_map, div_eq_inv_mul]; rfl
  rw [e]
  exact (AllLp.sum _ fun a _ => hf.comp (sample_eval a)).const_mul _

end Sample

/-- Every coordinate of the population has finite moments of all orders. -/
structure CoordLp {ι : Type*} [Fintype ι] (P : Measure (ℝ × (ι → ℝ))) : Prop where
  y : AllLp (fun z : ℝ × (ι → ℝ) => z.1) P
  x : ∀ i, AllLp (fun z : ℝ × (ι → ℝ) => z.2 i) P

lemma coordLp_of_gaussian {ι : Type*} [Fintype ι] {P : Measure (ℝ × (ι → ℝ))} (h : IsGaussian P) : CoordLp P where
  y p := by
    have := IsGaussian.memLp_dual P (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)) p (by simp)
    exact this
  x i p := by
    have := IsGaussian.memLp_dual P ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) p (by simp)
    exact this

section Affine
variable {K b : ℕ} {ι : Type*} [Fintype ι] {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P]

lemma allLp_affTable (h : CoordLp P) (p : Pt K b) {w : (Pt K b → ℝ × (ι → ℝ)) → ι → ℝ}
    (hw : ∀ i, AllLp (fun x => w x i) (sampleLaw K b P)) :
    AllLp (fun x : Pt K b → ℝ × (ι → ℝ) => affLoss (w x) (x p)) (sampleLaw K b P) :=
  (h.y.comp (sample_eval p)).add (AllLp.sum _ fun i _ => ((h.x i).comp (sample_eval p)).mul (hw i))

omit [IsProbabilityMeasure P] in
lemma integrable_affLoss (h : CoordLp P) (w : ι → ℝ) : Integrable (fun z => affLoss w z) P :=
  h.y.integrable.add (integrable_finsetSum _ fun i _ => (h.x i).integrable.mul_const _)

lemma allLp_ridgeFit (h : CoordLp P) (k : Fin K) (i : ι) :
    AllLp (fun x : Pt K b → ℝ × (ι → ℝ) => ridgeFit (trainSet x k) i) (sampleLaw K b P) :=
  (allLp_trainMean (h.x i) k).neg

end Affine

theorem regular_ridge {K b : ℕ} (hb : 1 ≤ b) {ι : Type*} [Fintype ι] {P : Measure (ℝ × (ι → ℝ))} (h : IsGaussian P) :
    Regular K b (ridge ι) P := by
  have : IsProbabilityMeasure P := by have := h; infer_instance
  have hP := coordLp_of_gaussian h
  exact regular_of_table hb measurable_ridge_table (fun p => (allLp_affTable hP p fun i => allLp_ridgeFit hP p.1 i).two)
    fun x k => integrable_affLoss hP _

theorem regular_bridge {K b : ℕ} (hb : 1 ≤ b) (s : ℕ) {κ : Type*} [Fintype κ] {P : Measure (ℝ × (Option κ → ℝ))}
    (h : IsGaussian P) : Regular K b (bridge s κ) P := by
  have : IsProbabilityMeasure P := by have := h; infer_instance
  have hP := coordLp_of_gaussian h
  refine regular_of_table hb (measurable_bridge_table s) (fun p => (allLp_affTable hP p fun i => ?_).two)
    fun x k => integrable_affLoss hP _
  cases i with
  | none => exact allLp_ridgeFit hP p.1 none
  | some j => exact (allLp_ridgeFit hP p.1 (some j)).pow s

section Square
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sqFit_bound {lam : ℝ} (hl : 0 < lam) (S : Multiset (ℝ × (ι → ℝ))) (i : ι) :
    |sqFit lam S i| ≤ 1 + ∑ j, (lam⁻¹ * xyS S j) ^ 2 := by
  have hG := gramS_nonneg S
  have hG' : QNonneg (lam⁻¹ • gramS S) := fun v => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 hl).le (hG v)
  have e : ((1 : ℝ) • (1 : Matrix ι ι ℝ) + lam⁻¹ • gramS S) *ᵥ sqFit lam S = lam⁻¹ • xyS S := by
    have h1 : (lam • (1 : Matrix ι ι ℝ) + gramS S) *ᵥ sqFit lam S = xyS S := solve_eq hG hl _
    have h2 : (1 : ℝ) • (1 : Matrix ι ι ℝ) + lam⁻¹ • gramS S = lam⁻¹ • (lam • (1 : Matrix ι ι ℝ) + gramS S) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hl.ne']
    rw [h2, Matrix.smul_mulVec, h1]
  have h3 := solve_bound hG' (lam⁻¹ • xyS S) i
  rw [solve_unique hG' one_pos e] at h3
  simpa only [Pi.smul_apply, smul_eq_mul] using h3

theorem regular_sqRidge {K b : ℕ} (hb : 1 ≤ b) {lam : ℝ} (hl : 0 < lam) {P : Measure (ℝ × (ι → ℝ))} (h : IsGaussian P) :
    Regular K b (sqRidge ι lam) P := by
  have : IsProbabilityMeasure P := by have := h; infer_instance
  have hP := coordLp_of_gaussian h
  have mT : Measurable (lossTable (K := K) (b := b) (sqRidge ι lam)) := measurable_sq_table hl
  refine regular_of_table hb mT (fun p => ?_) fun x k => ?_
  · have hB : ∀ i, AllLp (fun x : Pt K b → ℝ × (ι → ℝ) =>
        |(x p).2 i| * (1 + ∑ j, (lam⁻¹ * xyS (trainSet x p.1) j) ^ 2)) (sampleLaw K b P) := fun i =>
      (AllLp.abs ((hP.x i).comp (sample_eval p))).mul
        ((AllLp.const 1).add (AllLp.sum _ fun j _ => ((allLp_trainMean (hP.y.mul (hP.x j)) p.1).const_mul lam⁻¹).pow 2))
    have hH : AllLp (fun x : Pt K b → ℝ × (ι → ℝ) => (2 : ℝ)⁻¹ *
        (|(x p).1| + ∑ i, |(x p).2 i| * (1 + ∑ j, (lam⁻¹ * xyS (trainSet x p.1) j) ^ 2)) ^ 2) (sampleLaw K b P) :=
      (((AllLp.abs (hP.y.comp (sample_eval p))).add (AllLp.sum _ fun i _ => hB i)).pow 2).const_mul _
    refine hH.two.mono ((measurable_pi_apply p).comp mT).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    set H := |(x p).1| + ∑ i, |(x p).2 i| * (1 + ∑ j, (lam⁻¹ * xyS (trainSet x p.1) j) ^ 2) with hHd
    have k1 : |(x p).1 - ∑ i, (x p).2 i * sqFit lam (trainSet x p.1) i| ≤ H := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (sqFit_bound hl _ i) (abs_nonneg _)
    show ‖((x p).1 - ∑ i, (x p).2 i * sqFit lam (trainSet x p.1) i) ^ 2 / 2‖ ≤ ‖(2 : ℝ)⁻¹ * H ^ 2‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) k1 2
  · have h1 : AllLp (fun z : ℝ × (ι → ℝ) => (2 : ℝ)⁻¹ * (z.1 + -(∑ i, z.2 i * sqFit lam (trainSet x k) i)) ^ 2) P :=
      ((hP.y.add (AllLp.sum _ fun i _ => (hP.x i).mul (AllLp.const _)).neg).pow 2).const_mul _
    refine h1.integrable.congr (ae_of_all _ fun z => ?_)
    show _ = (z.1 - ∑ i, z.2 i * sqFit lam (trainSet x k) i) ^ 2 / 2
    rw [div_eq_inv_mul, sub_eq_add_neg]

end Square

end PriceOfTable
