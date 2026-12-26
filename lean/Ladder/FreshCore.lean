import Ladder.FreshGram
import Ladder.FreshBlocks
import Ladder.GaussShift
import PolyPrice.Leaf
import Mathlib.Analysis.InnerProductSpace.Positive
/-! # Predictions at fresh inputs are nearly independent of the training data

`near_ref`: keep the whole training sample and the fresh features and labels. The predictions of the `K` final models at `q` fresh inputs,
jointly with all that, are within `√(q C / m) + small` in total variation of a Gaussian family that does not depend on the training data. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

namespace Ladder.Fresh
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {K b m r d q : ℕ}

/-- The lower bound of the expected covariance. -/
noncomputable def wLow (K r : ℕ) : ℝ := (1 - qK K ^ r) / ((r : ℝ) + 1)

lemma wLow_pos (hK : 2 ≤ K) (hr : 1 ≤ r) : 0 < wLow K r := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : qK K < 1 := by unfold qK; rw [div_lt_one (by linarith)]; linarith
  have h0 : 0 ≤ qK K := div_nonneg (by linarith) (by linarith)
  have h2 : qK K ^ r < 1 := pow_lt_one₀ h0 h1 (by omega)
  unfold wLow
  exact div_pos (by linarith) (by positivity)

lemma meanS_symm (k l : Fin K) : meanS K b d r k l = meanS K b d r l k := by
  unfold meanS
  have h : ∀ ω : GB K b d r, gV k l ω = gV l k ω := fun ω => Finset.sum_congr rfl fun s _ => dot_comm _ _
  simp only [h, eq_comm]

/-- The expected covariance is `w` times the identity plus a sum of squares. -/
lemma exists_common (hK : 2 ≤ K) : ∃ (n : ℕ) (B : Fin n → Fin K → ℝ), ∀ k l : Fin K,
    meanS K b d r k l = (if k = l then wLow K r else 0) + ∑ i, B i k * B i l := by
  have h : (Matrix.of fun k l : Fin K => meanS K b d r k l - if k = l then wLow K r else 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext k l
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [meanS_symm]; simp only [eq_comm]
    · have h1 := meanS_lower (b := b) (d := d) (r := r) hK x
      have e : star x ⬝ᵥ (Matrix.mulVec (Matrix.of fun k l : Fin K => meanS K b d r k l - if k = l then wLow K r else 0) x)
          = ∑ k, ∑ l, x k * x l * meanS K b d r k l - wLow K r * ∑ k, x k ^ 2 := by
        unfold dotProduct Matrix.mulVec dotProduct
        simp only [Matrix.of_apply, star_trivial, sub_mul, Finset.sum_sub_distrib, mul_sub]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp; ring
      rw [e]
      unfold wLow
      linarith
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h
  refine ⟨n, v, fun k l => ?_⟩
  have h2 := congrFun (congrFun hv k) l
  rw [Matrix.sum_apply] at h2
  simp only [Matrix.of_apply, Matrix.vecMulVec_apply, star_trivial] at h2
  rw [← h2]; ring

/-- The noise of one fresh input: the group signs `g'` and the evaluation features. -/
abbrev Nz (m r d : ℕ) := Fin m ⊕ (Sl m r × Fin d)

/-- The training sample, the fresh features and the fresh label noise. -/
abbrev Bs (K b m r d q : ℕ) := Fl K b m r d × ((Fin q → Sl m r → Fin d → ℝ) × (Fin q → ℝ))

/-- Their law. -/
noncomputable def bsM (K b m r d q : ℕ) : Measure (Bs K b m r d q) :=
  (flM K b m r d).prod ((Measure.pi fun _ : Fin q => frA m r d).prod (gs (Fin q)))

instance : IsProbabilityMeasure (bsM K b m r d q) := by unfold bsM; infer_instance

/-- The coefficients of the prediction of model `k` at the fresh input `j`. -/
noncomputable def cfN (x : Bs K b m r d q) (k : Fin K) (j : Fin q) : Nz m r d → ℝ :=
  Sum.elim (fun h => (√(((r : ℝ) + 1) * m))⁻¹ * ∏ s, dot (wv (cw K b d) (x.1.1.2.1 (h, s)) k) (x.2.1 j (h, s)))
    fun σ => (√(((r : ℝ) + 1) * m))⁻¹ * vv x.1 σ.1.1 σ.1.2 k σ.2

lemma cfN_gram (x : Bs K b m r d q) (k l : Fin K) (j : Fin q) :
    ∑ t, cfN x k j t * cfN x l j t = gramS x.1 (x.2.1 j) k l := by
  have hs : (√(((r : ℝ) + 1) * m))⁻¹ * (√(((r : ℝ) + 1) * m))⁻¹ = (((r : ℝ) + 1) * m)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [Fintype.sum_sum_type]
  unfold cfN gramS
  simp only [Sum.elim_inl, Sum.elim_inr, mul_mul_mul_comm _ _ _ _, hs]
  rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    unfold gW pW
    rw [Finset.prod_mul_distrib]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold gV
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← vv_eq, ← vv_eq]
    unfold NetPrice.dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, hs]

lemma measurable_cfN (k : Fin K) (j : Fin q) (t : Nz m r d) : Measurable fun x : Bs K b m r d q => cfN x k j t := by
  rcases t with h | σ
  · have h1 : ∀ s : Fin r, Measurable fun x : Bs K b m r d q => dot (wv (cw K b d) (x.1.1.2.1 (h, s)) k) (x.2.1 j (h, s)) := fun s => by
      refine measurable_dot₂ ((measurable_wv _ k).comp ?_) ?_
      · exact (measurable_pi_apply (h, s)).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      · exact (measurable_pi_apply (h, s)).comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    exact (Finset.measurable_fun_prod _ fun s _ => h1 s).const_mul _
  · have h1 : Measurable fun f : Fl K b m r d => vv f σ.1.1 σ.1.2 k σ.2 := measurable_vv _ _ _ _
    exact (h1.comp measurable_fst).const_mul _

lemma measurable_blkN : Measurable fun s : Bs K b m r d q × (Fin q × Nz m r d → ℝ) => (s.1, fun a : Fin K × Fin q => dot (blk (cfN s.1) a) s.2) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun a => ?_)
  simp only [dot_blk]
  exact Finset.measurable_fun_sum _ fun t _ => ((measurable_cfN a.1 a.2 t).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd)

lemma measurable_blkR {n : ℕ} (w : ℝ) (B : Fin n → Fin K → ℝ) :
    Measurable fun s : Bs K b m r d q × (Fin q × (Fin K ⊕ Fin n) → ℝ) => (s.1, fun a : Fin K × Fin q => dot (blk (refC w B) a) s.2) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun a => ?_)
  simp only [dot_blk]
  exact Finset.measurable_fun_sum _ fun t _ => measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)

/-- **Without the shift.** -/
theorem near_gauss (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m b d : ℕ, 1 ≤ m → 1 ≤ b → 1 ≤ d → ∀ (q n : ℕ) (B : Fin n → Fin K → ℝ),
    (∀ k l : Fin K, meanS K b d r k l = (if k = l then wLow K r else 0) + ∑ i, B i k * B i l) →
    TVLe (((bsM K b m r d q).prod (gs (Fin q × Nz m r d))).map fun s => (s.1, fun a : Fin K × Fin q => dot (blk (cfN s.1) a) s.2))
      (((bsM K b m r d q).prod (gs (Fin q × (Fin K ⊕ Fin n)))).map fun s => (s.1, fun a : Fin K × Fin q => dot (blk (refC (wLow K r) B) a) s.2))
      (√(q * C / m)) := by
  obtain ⟨C, hC0, hC⟩ := gramS_sq (K := K) (r := r) hK hr
  have hw := wLow_pos hK hr
  refine ⟨2 * ((wLow K r)⁻¹ ^ 2 * (K * (K * C))), by positivity, fun m b d hm hb hd q n B hB => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨E, hE⟩ : ∃ E : Bs K b m r d q → ℝ, E = fun x => 2 * ((wLow K r)⁻¹ ^ 2 * ∑ j, ∑ k, ∑ l, (gramS x.1 (x.2.1 j) k l - meanS K b d r k l) ^ 2) := ⟨_, rfl⟩
  have mpj : ∀ j : Fin q, MeasurePreserving (fun x : Bs K b m r d q => (x.1, x.2.1 j)) (bsM K b m r d q) ((flM K b m r d).prod (frA m r d)) := fun j =>
    (MeasurePreserving.id _).prod ((measurePreserving_eval (fun _ : Fin q => frA m r d) j).comp measurePreserving_fst)
  have mo1 : ∀ (j : Fin q) (k l : Fin K), Mo (bsM K b m r d q) (fun x => (gramS x.1 (x.2.1 j) k l - meanS K b d r k l) ^ 2) := fun j k l =>
    ((hC m b d hm hb hd k l).1.comp (mpj j)).pow 2
  have moE : Mo (bsM K b m r d q) E := by
    rw [hE]
    exact ((Mo.sum _ fun j => Mo.sum _ fun k => Mo.sum _ fun l => mo1 j k l).cmul _).cmul _
  have E0 : ∀ x, 0 ≤ E x := fun x => by
    rw [hE]
    have : 0 ≤ ∑ j, ∑ k, ∑ l, (gramS x.1 (x.2.1 j) k l - meanS K b d r k l) ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    positivity
  have hEint : ∫ x, E x ∂bsM K b m r d q ≤ q * (2 * ((wLow K r)⁻¹ ^ 2 * (K * (K * C)))) / m := by
    rw [hE]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (Mo.sum _ fun k => Mo.sum _ fun l => mo1 j k l).int]
    have h1 : ∀ j : Fin q, ∫ x, ∑ k, ∑ l, (gramS x.1 (x.2.1 j) k l - meanS K b d r k l) ^ 2 ∂bsM K b m r d q ≤ K * (K * (C / m)) := by
      intro j
      rw [integral_finsetSum _ fun k _ => (Mo.sum _ fun l => mo1 j k l).int]
      have h2 : ∀ k : Fin K, ∫ x, ∑ l, (gramS x.1 (x.2.1 j) k l - meanS K b d r k l) ^ 2 ∂bsM K b m r d q ≤ K * (C / m) := by
        intro k
        rw [integral_finsetSum _ fun l _ => (mo1 j k l).int]
        have h3 : ∀ l : Fin K, ∫ x, (gramS x.1 (x.2.1 j) k l - meanS K b d r k l) ^ 2 ∂bsM K b m r d q ≤ C / m := fun l =>
          (mp_int (mpj j) ((hC m b d hm hb hd k l).1.pow 2).aes).trans_le (hC m b d hm hb hd k l).2
        refine (Finset.sum_le_sum fun l _ => h3 l).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin q))) => h1 j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    calc _ ≤ 2 * ((wLow K r)⁻¹ ^ 2 * (q * (K * (K * (C / m))))) := by gcongr
      _ = _ := by ring
  obtain ⟨i1, i2⟩ := integral_sqrt_le (bsM K b m r d q) moE.int E0
  have key := tvLe_kernel (bsM K b m r d q) (gs (Fin q × Nz m r d)) (gs (Fin q × (Fin K ⊕ Fin n))) (measurable_blkN (K := K))
    (measurable_blkR (wLow K r) B) i1 fun x => by
      have h := (tvLe_gramC (blk (cfN x)) (blk (refC (q := q) (wLow K r) B)) hw (refC_lower hw.le B)).map (measurable_prodMk_left (x := x))
      rw [Measure.map_map measurable_prodMk_left (Measurable.of_eval fun a => measurable_dot _),
        Measure.map_map measurable_prodMk_left (Measurable.of_eval fun a => measurable_dot _)] at h
      refine h.mono (le_of_eq ?_)
      rw [hE, gramD_blk]
      simp only [cfN_gram, refC_gram hw.le, ← hB]
  exact key.mono (i2.trans (Real.sqrt_le_sqrt hEint))

/-- **Near independence of the predictions at fresh inputs**, with a small shift `t` that may depend on the training data. -/
theorem near_ref (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m b d : ℕ, 1 ≤ m → 1 ≤ b → 1 ≤ d → ∀ q : ℕ,
    ∃ (n : ℕ) (B : Fin n → Fin K → ℝ), ∀ t : Bs K b m r d q → Fin K → ℝ, Measurable t →
      (∀ k, Integrable (fun x => t x k) (bsM K b m r d q)) →
    TVLe (((bsM K b m r d q).prod (gs (Fin q × Nz m r d))).map
        fun s => (s.1, fun a : Fin K × Fin q => dot (blk (cfN s.1) a) s.2 + t s.1 a.1))
      (((bsM K b m r d q).prod (gs (Fin q × (Fin K ⊕ Fin n)))).map fun s => (s.1, fun a : Fin K × Fin q => dot (blk (refC (wLow K r) B) a) s.2))
      (√(q * C / m) + q * ((√(wLow K r))⁻¹ * ∑ k, ∫ x, |t x k| ∂bsM K b m r d q)) := by
  obtain ⟨C, hC0, hC⟩ := near_gauss (K := K) (r := r) hK hr
  have hw := wLow_pos hK hr
  have hsw : 0 < √(wLow K r) := Real.sqrt_pos.2 hw
  refine ⟨C, hC0, fun m b d hm hb hd q => ?_⟩
  obtain ⟨n, B, hB⟩ := exists_common (K := K) (b := b) (d := d) (r := r) hK
  refine ⟨n, B, fun t mt it => ?_⟩
  -- add the shift on both sides
  have mS : Measurable fun s : Bs K b m r d q × (Fin K × Fin q → ℝ) => (s.1, fun a : Fin K × Fin q => s.2 a + t s.1 a.1) :=
    measurable_fst.prodMk (Measurable.of_eval fun a => ((measurable_pi_apply a).comp measurable_snd).add
      ((measurable_pi_apply a.1).comp (mt.comp measurable_fst)))
  have h1 := (hC m b d hm hb hd q n B hB).map mS
  rw [Measure.map_map mS measurable_blkN, Measure.map_map mS (measurable_blkR _ B)] at h1
  refine TVLe.trans h1 ?_
  -- move the shift into the independent coordinates
  obtain ⟨μ, hμ⟩ : ∃ μ : Bs K b m r d q → Fin q × (Fin K ⊕ Fin n) → ℝ,
      μ = fun x p => Sum.elim (fun k => (√(wLow K r))⁻¹ * t x k) (fun _ => 0) p.2 := ⟨_, rfl⟩
  have hsum : ∀ x, ∑ p, |μ x p| = q * ((√(wLow K r))⁻¹ * ∑ k, |t x k|) := by
    intro x
    rw [hμ, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_zero, Finset.sum_const_zero, add_zero, abs_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, abs_of_pos (inv_pos.2 hsw)]
  have ie : Integrable (fun x => q * ((√(wLow K r))⁻¹ * ∑ k, |t x k|)) (bsM K b m r d q) :=
    ((integrable_finsetSum _ fun k _ => (it k).abs).const_mul _).const_mul _
  have eint : ∫ x, q * ((√(wLow K r))⁻¹ * ∑ k, |t x k|) ∂bsM K b m r d q = q * ((√(wLow K r))⁻¹ * ∑ k, ∫ x, |t x k| ∂bsM K b m r d q) := by
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => (it k).abs]
  rw [← eint]
  refine tvLe_kernel (bsM K b m r d q) (gs (Fin q × (Fin K ⊕ Fin n))) (gs (Fin q × (Fin K ⊕ Fin n)))
    (mS.comp (measurable_blkR (wLow K r) B)) (measurable_blkR (wLow K r) B) ie fun x => ?_
  have mL : Measurable fun y : Fin q × (Fin K ⊕ Fin n) → ℝ => (x, fun a : Fin K × Fin q => dot (blk (refC (wLow K r) B) a) y) :=
    (measurable_blkR (wLow K r) B).comp measurable_prodMk_left
  have h2 := (tvLe_shift (μ x)).map mL
  rw [Measure.map_map mL (Measurable.of_eval fun i => (measurable_pi_apply i).add_const _), hsum x] at h2
  have e : (fun y : Fin q × (Fin K ⊕ Fin n) → ℝ => ((fun s : Bs K b m r d q × (Fin K × Fin q → ℝ) => (s.1, fun a : Fin K × Fin q => s.2 a + t s.1 a.1)) ∘
        fun s : Bs K b m r d q × (Fin q × (Fin K ⊕ Fin n) → ℝ) => (s.1, fun a : Fin K × Fin q => dot (blk (refC (wLow K r) B) a) s.2)) (x, y))
      = (fun y => (x, fun a : Fin K × Fin q => dot (blk (refC (wLow K r) B) a) y)) ∘ fun (y : Fin q × (Fin K ⊕ Fin n) → ℝ) i => y i + μ x i := by
    funext y
    simp only [Function.comp]
    congr 1
    funext a
    rw [dot_blk, dot_blk]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hμ, Fintype.sum_sum_type]
    unfold refC
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a.1]
    · simp only [ite_true]
      rw [← mul_assoc, mul_inv_cancel₀ hsw.ne', one_mul]
    · intro i _ hi; simp [hi]
    · simp
  rw [e]
  exact h2

end
end Ladder.Fresh
