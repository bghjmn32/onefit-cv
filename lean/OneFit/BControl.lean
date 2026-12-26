import OneFit.BCount
/-! # The deleted points are a fair control group

The error of the control group is a sum of three parts: the weighted losses of the additional model on the deleted points minus its
risk, the risk times the error of the total weight, and the error of the weighted average of the old losses. Each part has mean
square at most `M² / (b c)`, where `c` is a lower bound for the selection probabilities. A second decomposition uses the difference
between the losses of the two models. It shows what the old losses are for: the error is smaller when the two models are close. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex emb)

namespace OneFit

universe u

namespace BlkB

section General
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {k : Fin K} {c : ℝ} (r : Rule Z K b k c)
variable (A : CVNet.CVArray Z K b) (P : Measure Z)

/-- Error of the control group for a general rule: the average of the values `old` over fold `k`, corrected by the weighted average
difference between the losses of the additional model and the old values on the deleted points, against the risk of this model. -/
noncomputable def gap (old : (CVNet.Pt K b → Z) → Fin b → ℝ) (q : Fin K) (x : CVNet.Pt K b → Z) (D : Finset (Fin b)) : ℝ :=
  (∑ i, old x i) / b + (∑ i ∈ D, (back A x q k D i - old x i) / r.p x i) / b - A.risk P x q (D.map (emb k))

/-- Loss function of the model of fold `q` that is trained without the points `D` of fold `k`. -/
def new (q k : Fin K) (D : Finset (Fin b)) (x : CVNet.Pt K b → Z) (ζ : Z) : ℝ := A.φ x q (D.map (emb k)) ζ

/-- The same loss function minus the loss function of the model of fold `k` in the `K`-fold run. -/
def change (q k : Fin K) (D : Finset (Fin b)) (x : CVNet.Pt K b → Z) (ζ : Z) : ℝ := new A q k D x ζ - A.φ x k ∅ ζ

/-- The three parts of the error. -/
theorem gap_eq (hb : 0 < b) (old : (CVNet.Pt K b → Z) → Fin b → ℝ) (q : Fin K) (x : CVNet.Pt K b → Z) (D : Finset (Fin b)) :
    gap r A P old q x D = (∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹) / b
      + A.risk P x q (D.map (emb k)) * (wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b)
      - (wavg (r.p x) (old x) D - (∑ i, old x i) / b) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : ∑ i ∈ D, (back A x q k D i - old x i) / r.p x i = ∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹
      + A.risk P x q (D.map (emb k)) * ∑ i ∈ D, 1 * (r.p x i)⁻¹ - ∑ i ∈ D, old x i * (r.p x i)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold excess new back CVNet.CVArray.risk
    ring
  have e2 : (∑ _i : Fin b, (1 : ℝ)) / b = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hb']
  unfold gap wavg
  rw [e1, e2]
  ring

variable [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

omit [IsProbabilityMeasure P] in
theorem unseen_new (q k : Fin K) : Unseen k (new A q k) where
  bm := fun D => ⟨A.meas q (D.map (emb k)), M, fun y => hM y.1 q _ y.2⟩
  upd := fun _ i hi x z => A.phi_update x q _ (k, i) z (Or.inr (Finset.mem_map.mpr ⟨i, hi, rfl⟩))

omit [IsProbabilityMeasure P] in
theorem unseen_change (q k : Fin K) : Unseen k (change A q k) where
  bm := fun D => ((unseen_new A hM q k).bm D).sub ⟨A.meas k ∅, M, fun y => hM y.1 k _ y.2⟩
  upd := fun D i hi x z => by
    unfold change
    rw [(unseen_new A hM q k).upd D i hi x z, A.phi_update x k ∅ (k, i) z (Or.inl rfl)]

theorem integral_new_sq_le (q k : Fin K) (D : Finset (Fin b)) (x : CVNet.Pt K b → Z) : ∫ ζ, new A q k D x ζ ^ 2 ∂P ≤ M ^ 2 := by
  have h : ∫ ζ, new A q k D x ζ ^ 2 ∂P ≤ ∫ _ζ, M ^ 2 ∂P := by
    refine integral_mono ((bm_section ((unseen_new A hM q k).bm D) x).pow 2).integrable (integrable_const _) fun ζ => ?_
    exact sq_le_sq' (abs_le.mp (hM x q _ ζ)).1 (abs_le.mp (hM x q _ ζ)).2
  simpa using h

theorem bm_gap {old : (CVNet.Pt K b → Z) → Fin b → ℝ} (hold : ∀ i, CVNet.BM fun x => old x i) (q : Fin K) (D : Finset (Fin b)) :
    CVNet.BM fun x => gap r A P old q x D := by
  have h1 : CVNet.BM fun x => (∑ i, old x i) / (b : ℝ) := (CVNet.BM.sum _ fun i _ => hold i).div_const _
  have h2 : CVNet.BM fun x => (∑ i ∈ D, (back A x q k D i - old x i) / r.p x i) / (b : ℝ) := by
    refine (CVNet.BM.sum _ fun i _ => ?_).div_const _
    have h3 : CVNet.BM fun x : CVNet.Pt K b → Z => back A x q k D i := ⟨measurable_back A q k D i, M, fun x => hM x q _ (x (k, i))⟩
    simp only [div_eq_mul_inv]
    exact (h3.sub (hold i)).mul (r.bm_inv i)
  exact (h1.add h2).sub (A.bm_risk P hM q _)

/-- **Deleted points are a fair control group, for a general rule.** The learner is bounded by `M` and otherwise arbitrary. -/
theorem integral_gap_sq_le (hb : 0 < b) {old : (CVNet.Pt K b → Z) → Fin b → ℝ} (hold : ∀ i, CVNet.BM fun x => old x i)
    (hM' : ∀ x i, |old x i| ≤ M) (q : Fin K) :
    ∫ x, Ex (r.p x) (fun D => gap r A P old q x D ^ 2) ∂CVNet.sampleLaw K b P ≤ 9 * M ^ 2 / (b * c) := by
  have hc := r.pos
  have hF := unseen_new A hM q k
  have b1 : CVNet.BM fun x => Ex (r.p x) (fun D => ((∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2) :=
    r.bm_Ex fun D => ((CVNet.BM.sum _ fun i _ => bm_term r P hF D i).div_const _).pow 2
  have h1 : ∀ x, Ex (r.p x) (fun D => gap r A P old q x D ^ 2)
      ≤ 3 * Ex (r.p x) (fun D => ((∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2) + 6 * M ^ 2 / (b * c) := by
    intro x
    have p0 : ∀ i, 0 ≤ r.p x i := fun i => (r.p_pos x i).le
    have p1 : ∀ i, r.p x i ≤ 1 := r.le_one x
    have h2 := Ex_wavg_sq_le (p := r.p x) (a := fun _ => 1) (M := 1) hb hc (r.ge x) p1 (fun _ => by simp)
    have h3 := Ex_wavg_sq_le (p := r.p x) (a := old x) hb hc (r.ge x) p1 (hM' x)
    have h4 : ∀ D, gap r A P old q x D ^ 2 ≤ 3 * ((∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2
        + (3 * M ^ 2 * (wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b) ^ 2
          + 3 * (wavg (r.p x) (old x) D - (∑ i, old x i) / b) ^ 2) := by
      intro D
      have h5 := abs_le.mp (A.abs_risk_le P hM x q (D.map (emb k)))
      have h6 := sq_le_sq' h5.1 h5.2
      rw [gap_eq r A P hb old q x D]
      generalize (∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹) / (b : ℝ) = u
      generalize wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b = v
      generalize wavg (r.p x) (old x) D - (∑ i, old x i) / b = w
      generalize A.risk P x q (D.map (emb k)) = R at h6
      have h7 : (R * v) ^ 2 ≤ M ^ 2 * v ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h6 (sq_nonneg v)
      nlinarith [sq_nonneg (u - R * v), sq_nonneg (u + w), sq_nonneg (R * v + w)]
    refine (EchoFit.Ex_mono p0 p1 h4).trans ?_
    rw [EchoFit.Ex_add, EchoFit.Ex_add, EchoFit.Ex_const_mul, EchoFit.Ex_const_mul, EchoFit.Ex_const_mul]
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * M ^ 2)
    have e : 6 * M ^ 2 / (b * c) = 3 * M ^ 2 * (1 ^ 2 / (b * c)) + 3 * (M ^ 2 / (b * c)) := by ring
    rw [e]
    linarith
  have h9 := integral_group_sq_le r P hF (integral_new_sq_le A P hM q k) hb
  refine (integral_mono (r.bm_Ex fun D => (bm_gap r A P hM hold q D).pow 2).integrable
    ((b1.const_mul 3).add (CVNet.BM.const _)).integrable h1).trans ?_
  rw [integral_add (b1.const_mul 3).integrable (CVNet.BM.const _).integrable, integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have e : 9 * M ^ 2 / (b * c) = 3 * (M ^ 2 / (b * c)) + 6 * M ^ 2 / (b * c) := by ring
  rw [e]
  linarith

/-! ### Two models that are close to each other -/

/-- The three parts of the error when the old values are the held-out losses of fold `k`. -/
theorem gap_eq_change (hb : 0 < b) (q : Fin K) (x : CVNet.Pt K b → Z) (D : Finset (Fin b)) :
    gap r A P (fun x i => A.loss x (k, i) ∅) q x D = (∑ i ∈ D, excess P (change A q k D) (k, i) x * (r.p x i)⁻¹) / b
      + (∫ ζ, change A q k D x ζ ∂P) * (wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b)
      + (∑ i, A.J P x (k, i) ∅) / b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hm : ∫ ζ, change A q k D x ζ ∂P = A.risk P x q (D.map (emb k)) - A.risk P x k ∅ :=
    integral_sub (A.bm_phi hM x q _).integrable (A.bm_phi hM x k ∅).integrable
  have e1 : ∑ i ∈ D, (back A x q k D i - A.loss x (k, i) ∅) / r.p x i
      = ∑ i ∈ D, excess P (change A q k D) (k, i) x * (r.p x i)⁻¹ + (∫ ζ, change A q k D x ζ ∂P) * ∑ i ∈ D, 1 * (r.p x i)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold excess
    have : change A q k D x (x (k, i)) = back A x q k D i - A.loss x (k, i) ∅ := rfl
    rw [this]
    ring
  have e2 : (∑ _i : Fin b, (1 : ℝ)) / b = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hb']
  have e3 : (∑ i, A.J P x (k, i) ∅) / b = (∑ i, A.loss x (k, i) ∅) / b - A.risk P x k ∅ := by
    have h : ∀ i, A.J P x (k, i) ∅ = A.loss x (k, i) ∅ - A.risk P x k ∅ := fun _ => rfl
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  unfold gap wavg
  rw [e1, e2, e3, hm]
  ring

/-- **What the old losses are for.** If the losses of the two models differ by at most `ρ` in mean square, the error of the control
group is at most `6 ρ² / (b c) + 3 M² / b`. The part that both models have in common is averaged over the whole fold. -/
theorem integral_gap_sq_le_of_close (hb : 0 < b) (q : Fin K) {ρ : ℝ} (hρ : ∀ D x, ∫ ζ, change A q k D x ζ ^ 2 ∂P ≤ ρ) :
    ∫ x, Ex (r.p x) (fun D => gap r A P (fun x i => A.loss x (k, i) ∅) q x D ^ 2) ∂CVNet.sampleLaw K b P
      ≤ 6 * ρ / (b * c) + 3 * M ^ 2 / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc := r.pos
  have hF := unseen_change A hM q k
  have b1 : CVNet.BM fun x => Ex (r.p x) (fun D => ((∑ i ∈ D, excess P (change A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2) :=
    r.bm_Ex fun D => ((CVNet.BM.sum _ fun i _ => bm_term r P hF D i).div_const _).pow 2
  have b2 : CVNet.BM fun x => (∑ i, A.J P x (k, i) ∅) ^ 2 := (CVNet.BM.sum _ fun i _ => A.bm_J P hM (k, i) ∅).pow 2
  have h1 : ∀ x, Ex (r.p x) (fun D => gap r A P (fun x i => A.loss x (k, i) ∅) q x D ^ 2)
      ≤ 3 * Ex (r.p x) (fun D => ((∑ i ∈ D, excess P (change A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2)
        + (3 * ρ / (b * c) + 3 / (b : ℝ) ^ 2 * (∑ i, A.J P x (k, i) ∅) ^ 2) := by
    intro x
    have p0 : ∀ i, 0 ≤ r.p x i := fun i => (r.p_pos x i).le
    have p1 : ∀ i, r.p x i ≤ 1 := r.le_one x
    have h2 := Ex_wavg_sq_le (p := r.p x) (a := fun _ => 1) (M := 1) hb hc (r.ge x) p1 (fun _ => by simp)
    have hρ0 : 0 ≤ ρ := (integral_nonneg fun ζ => sq_nonneg (change A q k ∅ x ζ)).trans (hρ ∅ x)
    have h4 : ∀ D, gap r A P (fun x i => A.loss x (k, i) ∅) q x D ^ 2
        ≤ 3 * ((∑ i ∈ D, excess P (change A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2
        + (3 * ρ * (wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b) ^ 2
          + 3 / (b : ℝ) ^ 2 * (∑ i, A.J P x (k, i) ∅) ^ 2) := by
      intro D
      have h6 : (∫ ζ, change A q k D x ζ ∂P) ^ 2 ≤ ρ := by
        have h := CVNet.integral_sq_sub_mean_le P (bm_section (hF.bm D) x) 0
        have b3 := bm_section (hF.bm D) x
        have h5 : ∫ ζ, (change A q k D x ζ - ∫ ζ, change A q k D x ζ ∂P) ^ 2 ∂P
            = ∫ ζ, change A q k D x ζ ^ 2 ∂P - (∫ ζ, change A q k D x ζ ∂P) ^ 2 := by
          generalize hm : ∫ ζ, change A q k D x ζ ∂P = m
          have e : ∀ ζ, (change A q k D x ζ - m) ^ 2 = change A q k D x ζ ^ 2 - (2 * m * change A q k D x ζ - m ^ 2) :=
            fun ζ => by ring
          simp only [e]
          rw [integral_sub (b3.pow 2).integrable ((b3.const_mul (2 * m)).sub (CVNet.BM.const _)).integrable,
            integral_sub (b3.const_mul (2 * m)).integrable (CVNet.BM.const _).integrable, integral_const_mul, hm]
          simp; ring
        have h7 : 0 ≤ ∫ ζ, (change A q k D x ζ - ∫ ζ, change A q k D x ζ ∂P) ^ 2 ∂P := integral_nonneg fun ζ => sq_nonneg _
        linarith [hρ D x]
      rw [gap_eq_change r A P hM hb q x D]
      generalize (∑ i ∈ D, excess P (change A q k D) (k, i) x * (r.p x i)⁻¹) / (b : ℝ) = u
      generalize wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b = v
      generalize ∫ ζ, change A q k D x ζ ∂P = R at h6
      have e : 3 / (b : ℝ) ^ 2 * (∑ i, A.J P x (k, i) ∅) ^ 2 = 3 * ((∑ i, A.J P x (k, i) ∅) / b) ^ 2 := by rw [div_pow]; ring
      rw [e]
      generalize (∑ i, A.J P x (k, i) ∅) / (b : ℝ) = w
      have h7 : (R * v) ^ 2 ≤ ρ * v ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h6 (sq_nonneg v)
      nlinarith [sq_nonneg (u - R * v), sq_nonneg (u - w), sq_nonneg (R * v - w)]
    refine (EchoFit.Ex_mono p0 p1 h4).trans ?_
    rw [EchoFit.Ex_add, EchoFit.Ex_add, EchoFit.Ex_const_mul, EchoFit.Ex_const_mul, EchoFit.Ex_const]
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * ρ)
    have e : 3 * ρ / (b * c) = 3 * ρ * (1 ^ 2 / (b * c)) := by ring
    rw [e]
    linarith
  have h9 := integral_group_sq_le r P hF hρ hb
  have h10 : ∫ x, (∑ i, A.J P x (k, i) ∅) ^ 2 ∂CVNet.sampleLaw K b P ≤ b * M ^ 2 := by
    rw [A.integral_foldSum_sq P hM k]
    refine mul_le_mul_of_nonneg_left ?_ hb'.le
    exact (integral_mono (A.bm_condVar P hM k ∅).integrable (integrable_const (M ^ 2)) fun x => (A.condVar_le P hM x k ∅).2).trans
      (by simp)
  refine (integral_mono (r.bm_Ex fun D => (bm_gap r A P hM (fun i => A.bm_loss hM (k, i) ∅) q D).pow 2).integrable
    ((b1.const_mul 3).add ((CVNet.BM.const _).add (b2.const_mul _))).integrable h1).trans ?_
  rw [integral_add (b1.const_mul 3).integrable ((CVNet.BM.const _).add (b2.const_mul _)).integrable, integral_const_mul,
    integral_add (CVNet.BM.const _).integrable (b2.const_mul _).integrable, integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 3 / (b : ℝ) ^ 2)
  have e1 : 3 / (b : ℝ) ^ 2 * (b * M ^ 2) = 3 * M ^ 2 / b := by field_simp
  have e2 : 6 * ρ / (b * c) = 3 * (ρ / (b * c)) + 3 * ρ / (b * c) := by ring
  rw [e1] at h11
  rw [e2]
  linarith

end General

/-- The rule of the algorithm: the probability grows linearly with the held-out loss. -/
noncomputable def linRule {Z : Type u} [MeasurableSpace Z] {K b h : ℕ} (A : CVNet.CVArray Z K b) {s M : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hM0 : 0 < M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hh : 0 < h) (hhb : h ≤ b) (k : Fin K) : Rule Z K b k ((1 - s) * base s b h) where
  p := incls A s M h k
  meas := measurable_incls A s M h k
  pos := mul_pos (by linarith) (base_pos hs0 (hh.trans_le hhb) hh)
  ge := fun x i => (incl_mem hs0 hM0 (hh.trans_le hhb) (hM x k ∅ (x (k, i)))).1
  le_one := fun x i => (incl_mem hs0 hM0 (hh.trans_le hhb) (hM x k ∅ (x (k, i)))).2.trans (by
    have : (0 : ℝ) < b := by exact_mod_cast hh.trans_le hhb
    rw [div_le_one this]; exact_mod_cast hhb)
  upd := fun i j hj x z => by
    have hji : ((k, j) : CVNet.Pt K b) ≠ (k, i) := fun e => hj (Prod.mk.inj e).2
    show incl s M b h (A.φ (Function.update x (k, i) z) k ∅ (Function.update x (k, i) z (k, j))) = _
    rw [A.phi_update x k ∅ (k, i) z (Or.inl rfl), Function.update_of_ne hji]
    rfl

end BlkB

section Linear
variable {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Z : Type u} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {K b h : ℕ} (A : CVNet.CVArray Z K b) {M : ℝ} (hM0 : 0 < M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hh : 0 < h) (hhb : h ≤ b)
include hs0 hs1 hM0 hM hh hhb

theorem bm_control_sq (k q : Fin K) : CVNet.BM (fun x => Ex (incls A s M h k x) (fun D => control A P s M h k q x D ^ 2)) :=
  (BlkB.linRule A hs0 hs1 hM0 hM hh hhb k).bm_Ex fun D =>
    (BlkB.bm_gap (BlkB.linRule A hs0 hs1 hM0 hM hh hhb k) A P hM (fun i => A.bm_loss hM (k, i) ∅) q D).pow 2

/-- **The deleted points are a fair control group.** Explicit constant `9 (1 + s) / (1 - s)`; the learner is bounded by `M` and
otherwise arbitrary. -/
theorem integral_control_sq_le (k q : Fin K) : ∫ x, Ex (incls A s M h k x) (fun D => control A P s M h k q x D ^ 2) ∂CVNet.sampleLaw K b P
    ≤ 9 * (1 + s) / (1 - s) * M ^ 2 / h := by
  refine (BlkB.integral_gap_sq_le (BlkB.linRule A hs0 hs1 hM0 hM hh hhb k) A P hM (hh.trans_le hhb)
    (fun i => A.bm_loss hM (k, i) ∅) (fun x i => hM x k ∅ (x (k, i))) q).trans (le_of_eq ?_)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (hh.trans_le hhb).ne'
  have h3 : (1 - s) ≠ 0 := by linarith
  have h4 : (1 + s) ≠ 0 := by linarith
  unfold base
  field_simp

/-- **What the old losses are for.** If the losses of the additional model and of the model of fold `k` differ by at most `ρ` in mean
square, the error of the control group is at most `6 (1 + s) / (1 - s) ρ / h + 3 M² / b`. -/
theorem integral_control_sq_le_of_close (k q : Fin K) {ρ : ℝ}
    (hρ : ∀ (D : Finset (Fin b)) x, ∫ ζ, (A.φ x q (D.map (emb k)) ζ - A.φ x k ∅ ζ) ^ 2 ∂P ≤ ρ) :
    ∫ x, Ex (incls A s M h k x) (fun D => control A P s M h k q x D ^ 2) ∂CVNet.sampleLaw K b P
      ≤ 6 * (1 + s) / (1 - s) * ρ / h + 3 * M ^ 2 / b := by
  refine (BlkB.integral_gap_sq_le_of_close (BlkB.linRule A hs0 hs1 hM0 hM hh hhb k) A P hM (hh.trans_le hhb) q hρ).trans (le_of_eq ?_)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (hh.trans_le hhb).ne'
  have h3 : (1 - s) ≠ 0 := by linarith
  have h4 : (1 + s) ≠ 0 := by linarith
  unfold base
  field_simp

end Linear

/-- **The deleted points are a fair control group**, in the form that is used by the main theorem. -/
theorem blockControl {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : BlockControl.{u} s := by
  refine ⟨9 * (1 + s) / (1 - s), div_nonneg (by linarith) (by linarith), ?_⟩
  intro Z _ P _ K b h A M hM0 hM hh hhb k q _
  exact ⟨bm_control_sq hs0 hs1 P A hM0 hM hh hhb k q, integral_control_sq_le hs0 hs1 P A hM0 hM hh hhb k q⟩

end OneFit
