import NetPrice.Mix
import CVNet.Conds
/-! # One training step: expansion in the training points -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace NetPrice
open CVNet
universe u
variable {κ : Const}

/-- Coefficient of the point `r` in the update of fold `k` (zero for points of the same fold,
which do not train). -/
noncomputable def gc (I : Inst.{u} κ) (k : Fin κ.K) (r : Pt κ.K I.b) : ℝ :=
  if r.1 = k then 0 else -((I.S.lr 0 + I.S.ext 0) * (((κ.K : ℝ) - 1) * I.b)⁻¹ * I.S.wt k 0 r)

/-- Contribution to the parameters of fold `k` when the point `r` takes the value `z`. -/
noncomputable def gam (I : Inst.{u} κ) (k : Fin κ.K) (r : Pt κ.K I.b) (z : I.Z) : I.Θ :=
  gc I k r • (ContinuousLinearMap.adjoint (I.S.read z)) (I.S.grad z (I.S.read z (I.S.init k)))

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem measurable_gamS1 (S : GDSpec Z Θ E K b) (θ₀ : Θ) : Measurable fun z : Z => S.grad z (S.read z θ₀) := by
  have hq : Measurable fun z : Z => (z, S.read z θ₀) := measurable_id.prodMk (S.meas_read θ₀)
  have h := S.meas_grad.comp hq
  exact h

theorem measurable_gamS2 (S : GDSpec Z Θ E K b) (G : Z → E) (hG : Measurable G) :
    Measurable fun z : Z => (ContinuousLinearMap.adjoint (S.read z)) (G z) := by
  have hq : Measurable fun z : Z => (z, G z) := measurable_id.prodMk hG
  have h := S.measurable_adjoint_uncurry.comp hq
  exact h

theorem measurable_gamS3 (H : Z → Θ) (hH : Measurable H) (c : ℝ) : Measurable fun z : Z => c • H z :=
  hH.const_smul c

theorem measurable_gamS (S : GDSpec Z Θ E K b) (c : ℝ) (θ₀ : Θ) :
    Measurable fun z : Z => c • (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z θ₀)) :=
  measurable_gamS3 _ (measurable_gamS2 S _ (measurable_gamS1 S θ₀)) c
end

theorem measurable_gam (I : Inst.{u} κ) (k : Fin κ.K) (r : Pt κ.K I.b) :
    Measurable fun z : I.Z => gam I k r z :=
  measurable_gamS I.S (gc I k r) (I.S.init k)

theorem theta_one (hT : κ.T = 1) (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    I.θ x k κ.T B = I.S.keep 0 • I.S.init k + ∑ s ∈ univ.filter (fun s => s ∉ B), gam I k s (x s) := by
  rw [hT]
  have h : I.θ x k 1 B = I.S.keep 0 • I.S.init k
      - I.S.lr 0 • (I.S.mom 0 • (0 : I.Θ) + I.S.gsum x k B 0 (I.S.init k))
      - I.S.ext 0 • I.S.gsum x k B 0 (I.S.init k) := rfl
  have hs : ∑ s ∈ univ.filter (fun s => s ∉ B), gam I k s (x s)
      = -(I.S.lr 0 + I.S.ext 0) • I.S.gsum x k B 0 (I.S.init k) := by
    unfold GDSpec.gsum GDSpec.trainPts gam gc
    rw [Finset.smul_sum, Finset.smul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s.1 = k
    · simp [h1]
    · by_cases h2 : s ∈ B
      · simp [h2]
      · simp only [h1, h2, not_false_eq_true, ite_true, ite_false, ne_eq, and_self, smul_smul]
        congr 1; ring
  rw [h, hs]
  module

theorem del_theta (hT : κ.T = 1) (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) {B : Finset (Pt κ.K I.b)}
    {r : Pt κ.K I.b} (hr : r ∉ B) : del r (I.θ x k κ.T) B = gam I k r (x r) := by
  have h0 : del r (I.θ x k κ.T) B = I.θ x k κ.T B - I.θ x k κ.T (insert r B) := rfl
  rw [h0, theta_one hT, theta_one hT]
  have h1 : univ.filter (fun s => s ∉ insert r B) = (univ.filter fun s => s ∉ B).erase r := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or, Finset.mem_erase]
  rw [h1, ← Finset.add_sum_erase _ _ (show r ∈ univ.filter (fun s => s ∉ B) by simp [hr])]
  abel

theorem q1_one (hT : κ.T = 1) (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) {B : Finset (Pt κ.K I.b)} (ζ : I.Z)
    {r : Pt κ.K I.b} (hr : r ∉ B) : I.q1 x k B ζ r = I.S.read ζ (gam I k r (x r)) := by
  unfold Inst.q1; rw [del_theta hT I x k hr]

theorem q2_one (hT : κ.T = 1) (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) {B : Finset (Pt κ.K I.b)} (ζ : I.Z)
    {r j : Pt κ.K I.b} (hrj : r ≠ j) (hj : j ∉ B) : I.q2 x k B ζ r j = 0 := by
  unfold Inst.q2
  have h0 : del r (del j (I.θ x k κ.T)) B = del j (I.θ x k κ.T) B - del j (I.θ x k κ.T) (insert r B) := rfl
  rw [h0, del_theta hT I x k hj, del_theta hT I x k (by simp [hrj.symm, hj]), sub_self, map_zero]

/-- Second difference `δ_q δ_j` of the loss with empty base set; test point `x i`, model of the
fold containing `i`. -/
noncomputable def lsd (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) : ℝ :=
  del q (del j (I.ls x i.1 (x i))) ∅

/-- Its linear functional in `γ_q`. The base point uses the parameters after deleting `q`, so it
does not depend on `x q`. -/
noncomputable def lin (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) : I.E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ (I.S.score (x i))) (I.S.read (x i) (I.θ x i.1 κ.T {q}))).flip
    (I.S.read (x i) (gam I i.1 j (x j)))

theorem lin_free (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hqi : q ≠ i) (hqj : q ≠ j) (x : I.Ω) (z : I.Z) :
    lin I i j q (Function.update x q z) = lin I i j q x := by
  unfold lin
  rw [Function.update_of_ne hqi.symm, Function.update_of_ne hqj.symm,
    CondsAux.θ_update I x i.1 κ.T {q} q (Or.inr (Finset.mem_singleton_self q)) z]

/-- Derivative bound at the test point. -/
noncomputable def Qp (I : Inst.{u} κ) (i : Pt κ.K I.b) (x : I.Ω) : ℝ := I.Qs x i.1 ∅ (x i)
/-- Contribution of a single point as read at the test point. -/
noncomputable def rg (I : Inst.{u} κ) (i q : Pt κ.K I.b) (x : I.Ω) : ℝ := ‖I.S.read (x i) (gam I i.1 q (x q))‖

theorem rg_eq (hT : κ.T = 1) (I : Inst.{u} κ) (i q : Pt κ.K I.b) (x : I.Ω) :
    rg I i q x = ‖I.q1 x i.1 ∅ (x i) q‖ := by
  rw [q1_one hT I x i.1 (x i) (Finset.notMem_empty q)]; rfl

theorem Qp_nonneg (I : Inst.{u} κ) (i : Pt κ.K I.b) (x : I.Ω) : 0 ≤ Qp I i x := I.Qs_nonneg x i.1 ∅ (x i)
theorem rg_nonneg (I : Inst.{u} κ) (i q : Pt κ.K I.b) (x : I.Ω) : 0 ≤ rg I i q x := norm_nonneg _

theorem lin_le (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) :
    ‖lin I i j q x‖ ≤ Qp I i x * rg I i j x := by
  have hn := (taylor_norms (I.S.score (x i)) (I.hyp.score_smooth (x i)) (I.score_der x i.1 ∅ (x i))
    (p := I.S.read (x i) (I.θ x i.1 κ.T {q})) (I.rad_ge_one x i.1 ∅ (x i) q)).2.2
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Qp_nonneg I i x) (rg_nonneg I i j x)) fun e => ?_
  unfold lin
  rw [ContinuousLinearMap.flip_apply]
  calc ‖(fderiv ℝ (fderiv ℝ (I.S.score (x i))) (I.S.read (x i) (I.θ x i.1 κ.T {q})) e)
        (I.S.read (x i) (gam I i.1 j (x j)))‖
      ≤ ‖fderiv ℝ (fderiv ℝ (I.S.score (x i))) (I.S.read (x i) (I.θ x i.1 κ.T {q})) e‖
          * ‖I.S.read (x i) (gam I i.1 j (x j))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Qp I i x * ‖e‖) * rg I i j x := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    _ = _ := by ring

theorem lsd_le (hT : κ.T = 1) (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hqj : q ≠ j) (x : I.Ω) :
    |lsd I i j q x| ≤ Qp I i x * (rg I i q x * rg I i j x) := by
  have h := I.ls_two x i.1 ∅ (x i) q j
  rw [q2_one hT I x i.1 (x i) hqj (Finset.notMem_empty j), norm_zero, add_zero] at h
  rw [rg_eq hT, rg_eq hT]
  exact h

theorem lsd_approx (hT : κ.T = 1) (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hqj : q ≠ j) (x : I.Ω) :
    |lsd I i j q x - lin I i j q x (I.S.read (x i) (gam I i.1 q (x q)))|
      ≤ 2 * Qp I i x * (rg I i q x + rg I i j x) * (rg I i q x * rg I i j x) := by
  have h := I.ls_two_rem x i.1 ∅ (x i) q j
  have hq := q1_one hT I x i.1 (x i) (Finset.notMem_empty q)
  have hj := q1_one hT I x i.1 (x i) (Finset.notMem_empty j)
  rw [q2_one hT I x i.1 (x i) hqj (Finset.notMem_empty j), norm_zero, map_zero, add_zero, zero_add, sub_zero,
    hq, hj] at h
  have hrad0 := I.rad_nonneg x i.1 ∅ (x i)
  have hl := (grp_lips (I.S.score (x i)) (I.hyp.score_smooth (x i)) (I.score_der x i.1 ∅ (x i))
    (x := I.S.read (x i) (I.θ x i.1 κ.T (insert q ∅))) (y := I.S.read (x i) (I.θ x i.1 κ.T ∅))
    ((I.rad_ge_one x i.1 ∅ (x i) q).trans (by linarith))
    ((I.rad_ge_none x i.1 ∅ (x i)).trans (by linarith))).2.2
  rw [← I.q1_eq x i.1 ∅ (x i) q, hq] at hl
  set D0 := fderiv ℝ (fderiv ℝ (I.S.score (x i))) (I.S.read (x i) (I.θ x i.1 κ.T ∅)) with hD0
  set D1 := fderiv ℝ (fderiv ℝ (I.S.score (x i))) (I.S.read (x i) (I.θ x i.1 κ.T (insert q ∅))) with hD1
  set a := I.S.read (x i) (gam I i.1 q (x q)) with ha
  set c := I.S.read (x i) (gam I i.1 j (x j)) with hc
  have hQ := Qp_nonneg I i x
  have e0 : lin I i j q x a = D1 a c := rfl
  have h2 : |D0 a c - D1 a c| ≤ Qp I i x * ‖a‖ * (‖a‖ * ‖c‖) := by
    have e1 : D0 a c - D1 a c = ((D0 - D1) a) c := rfl
    rw [e1, ← Real.norm_eq_abs]
    calc ‖((D0 - D1) a) c‖ ≤ ‖(D0 - D1) a‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D0 - D1‖ * ‖a‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (Qp I i x * ‖a‖ * ‖a‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have h1 : |lsd I i j q x - D0 a c| ≤ Qp I i x * (‖a‖ + ‖c‖) * (‖a‖ * ‖c‖) := h
  have ra : rg I i q x = ‖a‖ := rfl
  have rc : rg I i j x = ‖c‖ := rfl
  rw [e0, ra, rc]
  have h3 : |lsd I i j q x - D1 a c| ≤ |lsd I i j q x - D0 a c| + |D0 a c - D1 a c| := abs_sub_le _ _ _
  have na := norm_nonneg a
  have nc := norm_nonneg c
  have h4 : Qp I i x * ‖a‖ * (‖a‖ * ‖c‖) ≤ Qp I i x * (‖a‖ + ‖c‖) * (‖a‖ * ‖c‖) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hQ) (mul_nonneg na nc)
    linarith
  calc _ ≤ _ := h3
    _ ≤ Qp I i x * (‖a‖ + ‖c‖) * (‖a‖ * ‖c‖) + Qp I i x * (‖a‖ + ‖c‖) * (‖a‖ * ‖c‖) :=
        add_le_add h1 (h2.trans h4)
    _ = _ := by ring

theorem Qp_dom : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b) (fun I i x => Qp I i x) 0 :=
  (CondsAux.Qs_pt_dom (κ := κ)).reindex fun I (i : Pt κ.K I.b) => (i, ∅)

theorem rg_dom (hT : κ.T = 1) : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b)
    (fun I t x => rg I t.1 t.2 x) (-1 / 2) := by
  refine ((CondsAux.q1_pt_dom (κ := κ)).reindex
    fun I (t : Pt κ.K I.b × Pt κ.K I.b) => ((t.1, (∅ : Finset (Pt κ.K I.b))), t.2)).mono ?_
  rintro I ⟨i, q⟩ x
  exact le_of_eq (congrArg abs (rg_eq hT I i q x))

theorem d1_dom (hT : κ.T = 1) : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b)
    (fun I t x => Qp I t.1 x * rg I t.1 t.2 x) (-1 / 2) :=
  (((Qp_dom (κ := κ)).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b) => t.1).mul (rg_dom hT)).cexp (by norm_num)

theorem d2_dom (hT : κ.T = 1) : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b)
    (fun I t x => Qp I t.1 x * (rg I t.1 t.2.2 x * rg I t.1 t.2.1 x)) (-1) := by
  have hQ := (Qp_dom (κ := κ)).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) => t.1
  have hq := (rg_dom (κ := κ) hT).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) => (t.1, t.2.2)
  have hj := (rg_dom (κ := κ) hT).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) => (t.1, t.2.1)
  exact (hQ.mul (hq.mul hj)).cexp (by norm_num)

theorem d3_dom (hT : κ.T = 1) : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b)
    (fun I t x => 2 * Qp I t.1 x * (rg I t.1 t.2.2 x + rg I t.1 t.2.1 x)
      * (rg I t.1 t.2.2 x * rg I t.1 t.2.1 x)) (-3 / 2) := by
  have hQ := (Qp_dom (κ := κ)).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) => t.1
  have hq := (rg_dom (κ := κ) hT).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) => (t.1, t.2.2)
  have hj := (rg_dom (κ := κ) hT).reindex fun I (t : Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) => (t.1, t.2.1)
  have h2 := Dom.const (κ := κ) (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b × Pt κ.K I.b) 2
  exact (((h2.mul hQ).mul (hq.add hj)).mul (hq.mul hj)).cexp (by norm_num)

theorem gam_dom (hT : κ.T = 1) : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Pt κ.K I.b)
    (fun I t x => ‖gam I t.1 t.2 (x t.2)‖) (-1 / 2) := by
  refine ((run1_dom (κ := κ) κ.T le_rfl).reindex
    fun I (t : Fin κ.K × Pt κ.K I.b) => (t.1, (∅ : Finset (Pt κ.K I.b)), t.2)).mono ?_
  rintro I ⟨k, q⟩ x
  rw [abs_norm, abs_norm, ← del_theta hT I x k (Finset.notMem_empty q)]
  exact norm_fst_le (del q (I.run x k κ.T) ∅)

theorem gc_le (hT : κ.T = 1) (I : Inst.{u} κ) (k : Fin κ.K) (r : Pt κ.K I.b) :
    |gc I k r| ≤ 4 * κ.A ^ 2 * I.n ^ (-1 : ℝ) := by
  have hA := κ.one_le_A
  have hA0 : 0 ≤ κ.A := by linarith
  have h0 : 0 < κ.T := by omega
  have hn : 0 < I.n := I.n_pos
  have hrhs : 0 ≤ 4 * κ.A ^ 2 * I.n ^ (-1 : ℝ) := by positivity
  unfold gc
  split_ifs with h
  · simpa using hrhs
  · have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
    have hb : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
    have hL : 0 < ((κ.K : ℝ) - 1) * I.b := mul_pos (by linarith) (by linarith)
    have hL2 : (((κ.K : ℝ) - 1) * I.b)⁻¹ ≤ 2 * I.n⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hL hn]
      unfold Inst.n; nlinarith
    have h1 : |I.S.lr 0 + I.S.ext 0| ≤ 2 * κ.A :=
      (abs_add_le _ _).trans (by linarith [I.hyp.lr_le 0 h0, I.hyp.ext_le 0 h0])
    have h2 := I.hyp.wt_le k 0 h0 r
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hL), Real.rpow_neg_one]
    calc |I.S.lr 0 + I.S.ext 0| * (((κ.K : ℝ) - 1) * I.b)⁻¹ * |I.S.wt k 0 r|
        ≤ (2 * κ.A) * (2 * I.n⁻¹) * κ.A :=
          mul_le_mul (mul_le_mul h1 hL2 (inv_nonneg.2 hL.le) (by positivity)) h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem gam_dir_dom (hT : κ.T = 1) :
    Dom (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
      (fun I t x => ⟪(t.2 : I.Θ), gam I t.1.1 t.1.2 (x t.1.2)⟫) (-1) := by
  have h1 : Dom (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
      (fun I t x => ‖I.S.read (x t.1.2) (t.2 : I.Θ)‖) 0 := by
    have h0 : Dom (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
        (fun I t _ => ‖(t.2 : I.Θ)‖) 0 :=
      (Dom.const (κ := κ) 1).mono fun I t x => by rw [abs_norm, abs_one]; exact t.2.2
    have m0 : ∀ (I : Inst.{u} κ) (t : (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1}),
        Measurable fun _ : I.Ω => (t.2 : I.Θ) := fun I t => measurable_const
    exact Dom.indep_one (κ := κ) (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
      (a := 0) (fun I t => t.1.2) (fun I t _ => (t.2 : I.Θ)) m0 (fun I t x z => rfl) h0
  have h2 : Dom (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
      (fun I t x => ‖I.S.read (x t.1.2) (I.S.init t.1.1)‖) 0 := by
    have h0 : Dom (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
        (fun I t _ => ‖I.S.init t.1.1‖) 0 :=
      (Dom.const (κ := κ) κ.C₀).mono fun I t x => by
        rw [abs_norm]; exact (I.hyp.init_le _).trans (le_abs_self _)
    have m0 : ∀ (I : Inst.{u} κ) (t : (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1}),
        Measurable fun _ : I.Ω => I.S.init t.1.1 := fun I t => measurable_const
    exact Dom.indep_one (κ := κ) (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1})
      (a := 0) (fun I t => t.1.2) (fun I t _ => I.S.init t.1.1) m0 (fun I t x z => rfl) h0
  have h3 := (((Dom.const (κ := κ) (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1}) 1).add
    h2).pow κ.c)
  have h4 := (((Dom.const (κ := κ)
    (ι := fun I : Inst.{u} κ => (Fin κ.K × Pt κ.K I.b) × {w : I.Θ // ‖w‖ ≤ 1}) (4 * κ.A ^ 2 * κ.C)).mul
      (Dom.npow (κ := κ) (-1))).mul h1).mul h3
  refine (h4.cexp (a' := -1) (by simp)).mono ?_
  rintro I ⟨⟨k, q⟩, w, hw⟩ x
  have hC : 0 ≤ κ.C := by linarith [κ.one_le_C]
  have hn : 0 ≤ I.n ^ (-1 : ℝ) := Real.rpow_nonneg I.n_pos.le _
  have g1 : ‖I.S.grad (x q) (I.S.read (x q) (I.S.init k))‖
      ≤ κ.C * (1 + ‖I.S.read (x q) (I.S.init k)‖) ^ κ.c := by
    have := I.hyp.grad_le (x q) (I.S.read (x q) (I.S.init k)) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  have e1 : ⟪w, gam I k q (x q)⟫
      = gc I k q * ⟪I.S.read (x q) w, I.S.grad (x q) (I.S.read (x q) (I.S.init k))⟫ := by
    unfold gam
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  simp only
  rw [e1, abs_mul]
  have g2 : |⟪I.S.read (x q) w, I.S.grad (x q) (I.S.read (x q) (I.S.init k))⟫|
      ≤ ‖I.S.read (x q) w‖ * (κ.C * (1 + ‖I.S.read (x q) (I.S.init k)‖) ^ κ.c) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left g1 (norm_nonneg _))
  have hpos : 0 ≤ 4 * κ.A ^ 2 * κ.C * I.n ^ (-1 : ℝ) * ‖I.S.read (x q) w‖
      * (1 + ‖I.S.read (x q) (I.S.init k)‖) ^ κ.c := by positivity
  rw [abs_of_nonneg hpos]
  calc |gc I k q| * |⟪I.S.read (x q) w, I.S.grad (x q) (I.S.read (x q) (I.S.init k))⟫|
      ≤ (4 * κ.A ^ 2 * I.n ^ (-1 : ℝ))
          * (‖I.S.read (x q) w‖ * (κ.C * (1 + ‖I.S.read (x q) (I.S.init k)‖) ^ κ.c)) :=
        mul_le_mul (gc_le hT I k q) g2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

end NetPrice
