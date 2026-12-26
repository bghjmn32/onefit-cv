import OneFit.BControl
/-! # The control group, every definition written out

The learner, the selection of the points and the additional model are written in terms of the data and of the random numbers;
nothing has to be looked up. `Z` is the space of data points and `P` their law. The sample `x` has `K` folds with `b` independent
points each; `(k, i)` is the point `i` of fold `k`. The random numbers `t` are independent and uniform on `[0, 1]`, one for each
point of fold `k`.

`train m S x` is the loss function of model number `m` after training on the points `S` of the sample `x`. It reads only these
points and its values are at most `M` in absolute value. Nothing else is assumed about the learner: no stability, no smoothness, no
symmetry. Random seeds are fixed; they may depend on `m` and on `S`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex emb pick)

namespace OneFit

universe u

namespace BlkB

/-- The `K`-fold procedure of a learner. -/
def ofLearner {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (train : Fin K → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (reads : ∀ m S x x', (∀ i ∈ S, x i = x' i) → train m S x = train m S x')
    (meas : ∀ m S, Measurable fun y : (Fin K × Fin b → Z) × Z => train m S y.1 y.2) : CVNet.CVArray Z K b where
  φ x m B := train m (univ.filter fun j => j.1 ≠ m ∧ j ∉ B) x
  reads := by
    intro m B B' x x' h1 h2
    have e : (univ.filter fun j : Fin K × Fin b => j.1 ≠ m ∧ j ∉ B) = univ.filter fun j : Fin K × Fin b => j.1 ≠ m ∧ j ∉ B' :=
      Finset.filter_congr fun j _ => and_congr_right fun h => not_congr (h1 j h)
    show train m _ x = train m _ x'
    rw [← e]
    exact reads m _ x x' fun j hj => h2 j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
  meas := fun m _ => meas m _

theorem ofLearner_empty {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {train : Fin K → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ}
    (reads : ∀ m S x x', (∀ i ∈ S, x i = x' i) → train m S x = train m S x')
    (meas : ∀ m S, Measurable fun y : (Fin K × Fin b → Z) × Z => train m S y.1 y.2) (m : Fin K) (x : Fin K × Fin b → Z) :
    (ofLearner train reads meas).φ x m ∅ = train m (univ.filter fun j => j.1 ≠ m) x := by
  show train m (univ.filter fun j : Fin K × Fin b => j.1 ≠ m ∧ j ∉ (∅ : Finset (Fin K × Fin b))) x = _
  congr 1
  exact Finset.filter_congr fun j _ => by simp

theorem ofLearner_group {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {train : Fin K → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ}
    (reads : ∀ m S x x', (∀ i ∈ S, x i = x' i) → train m S x = train m S x')
    (meas : ∀ m S, Measurable fun y : (Fin K × Fin b → Z) × Z => train m S y.1 y.2) (q k : Fin K) (D : Finset (Fin b))
    (x : Fin K × Fin b → Z) : (ofLearner train reads meas).φ x q (D.map (emb k))
      = train q (univ.filter fun j => j.1 ≠ q ∧ ¬(j.1 = k ∧ j.2 ∈ D)) x := by
  show train q (univ.filter fun j : Fin K × Fin b => j.1 ≠ q ∧ j ∉ D.map (emb k)) x = _
  congr 1
  refine Finset.filter_congr fun j _ => and_congr_right fun _ => not_congr ?_
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, hi⟩
  · rintro ⟨h1, h2⟩; exact ⟨j.2, h2, Prod.ext h1.symm rfl⟩

section Dice
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {k : Fin K} {c : ℝ} (r : Rule Z K b k c)

theorem bm_group {G : (Fin K × Fin b → Z) → Finset (Fin b) → ℝ} (hG : ∀ D, CVNet.BM fun x => G x D) :
    CVNet.BM fun y : (Fin K × Fin b → Z) × (Fin b → ℝ) => G y.1 (pick (r.p y.1) y.2) := by
  refine ⟨EchoFit.measurable_pick (p := fun y : (Fin K × Fin b → Z) × (Fin b → ℝ) => r.p y.1) (u := fun y => y.2)
    (fun j => (r.meas j).comp measurable_fst) (fun j => (measurable_pi_apply j).comp measurable_snd) (F := fun y D => G y.1 D)
    fun D => (hG D).1.comp measurable_fst, ?_⟩
  choose C hC using fun D => (hG D).2
  exact ⟨∑ D, |C D|, fun y => ((hC _ y.1).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun D => |C D|) (fun D _ => abs_nonneg _) (Finset.mem_univ _))⟩

/-- The mean over the sample and over the uniform numbers. -/
theorem integral_group (P : Measure Z) [IsProbabilityMeasure P] {G : (Fin K × Fin b → Z) → Finset (Fin b) → ℝ}
    (hG : ∀ D, CVNet.BM fun x => G x D) :
    ∫ y, G y.1 (pick (r.p y.1) y.2) ∂(CVNet.sampleLaw K b P).prod (dice b) = ∫ x, Ex (r.p x) (G x) ∂CVNet.sampleLaw K b P := by
  rw [integral_prod _ (bm_group r hG).integrable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => EchoFit.integral_pick (fun i => (r.p_pos x i).le) (r.le_one x) (G x))

end Dice

end BlkB

/-- **Points that were selected by their losses are a fair test set for a model that is trained without them.** The points of fold
`k` are selected one by one. The probability `p x i` of the point `i` may depend on this point, for example on its held-out loss,
and on everything outside fold `k`; it is at least `c > 0`. The selected points `D` are removed from the training set of the model
of fold `q`. Its average loss at the selected points, weighted by `1 / p`, estimates its true risk with mean square error at most
`4 M² / (b c)`. -/
theorem selected_points_are_a_fair_test_set {Z : Type u} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {K b : ℕ}
    (hb : 0 < b) {M c : ℝ} (hc : 0 < c) (train : Fin K → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (reads : ∀ m S x x', (∀ i ∈ S, x i = x' i) → train m S x = train m S x')
    (meas : ∀ m S, Measurable fun y : (Fin K × Fin b → Z) × Z => train m S y.1 y.2) (bdd : ∀ m S x ζ, |train m S x ζ| ≤ M)
    (k q : Fin K) (p : (Fin K × Fin b → Z) → Fin b → ℝ) (p_meas : ∀ i, Measurable fun x => p x i)
    (p_mem : ∀ x i, c ≤ p x i ∧ p x i ≤ 1) (p_reads : ∀ i x x', (∀ j, j.1 ≠ k ∨ j = (k, i) → x j = x' j) → p x i = p x' i)
    (D : (Fin K × Fin b → Z) → (Fin b → ℝ) → Finset (Fin b)) (hD : ∀ x t, D x t = univ.filter fun i => t i ≤ p x i)
    (new : (Fin K × Fin b → Z) → (Fin b → ℝ) → Z → ℝ)
    (hnew : ∀ x t, new x t = train q (univ.filter fun j => j.1 ≠ q ∧ ¬(j.1 = k ∧ j.2 ∈ D x t)) x)
    (err : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ)
    (herr : ∀ y, err y = (∑ i ∈ D y.1 y.2, new y.1 y.2 (y.1 (k, i)) / p y.1 i) / b - ∫ ζ, new y.1 y.2 ζ ∂P)
    (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ)))
    (hμ : μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Integrable (fun y => err y ^ 2) μ ∧ ∫ y, err y ^ 2 ∂μ ≤ 4 * M ^ 2 / (b * c) := by
  let A : CVNet.CVArray Z K b := BlkB.ofLearner train reads meas
  have hM : ∀ x m B ζ, |A.φ x m B ζ| ≤ M := fun x m B ζ => bdd m _ x ζ
  let r : BlkB.Rule Z K b k c :=
    { p := p
      meas := p_meas
      pos := hc
      ge := fun x i => (p_mem x i).1
      le_one := fun x i => (p_mem x i).2
      upd := fun i j hj x z => p_reads j _ _ fun l hl => by
        refine Function.update_of_ne ?_ _ _
        rintro rfl
        exact hl.elim (fun h => h rfl) fun h => hj (Prod.mk.inj h).2.symm }
  have hF := BlkB.unseen_new A hM q k
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  let G : (Fin K × Fin b → Z) → Finset (Fin b) → ℝ := fun x D => BlkB.gap r A P (fun _ _ => 0) q x D
  have hG : ∀ D, CVNet.BM fun x => G x D := fun D => BlkB.bm_gap r A P hM (fun _ => CVNet.BM.const 0) q D
  have e : ∀ y, err y = G y.1 (pick (r.p y.1) y.2) := fun y => by
    have h1 : pick (r.p y.1) y.2 = D y.1 y.2 := (hD y.1 y.2).symm
    have h2 : new y.1 y.2 = A.φ y.1 q ((D y.1 y.2).map (emb k)) := by rw [hnew]; exact (BlkB.ofLearner_group reads meas q k _ _).symm
    rw [herr, h1, h2]
    show _ = (∑ _i : Fin b, (0 : ℝ)) / b + (∑ i ∈ D y.1 y.2, (back A y.1 q k (D y.1 y.2) i - 0) / p y.1 i) / b
      - A.risk P y.1 q ((D y.1 y.2).map (emb k))
    simp only [Finset.sum_const_zero, zero_div, zero_add, sub_zero]
    rfl
  have hμ' : μ = (CVNet.sampleLaw K b P).prod (dice b) := hμ
  simp only [e, hμ']
  have hG2 : ∀ D, CVNet.BM fun x => G x D ^ 2 := fun D => (hG D).pow 2
  refine ⟨(BlkB.bm_group r hG2).integrable, ?_⟩
  rw [BlkB.integral_group r P hG2]
  have b1 : CVNet.BM fun x => Ex (r.p x) (fun D => ((∑ i ∈ D, BlkB.excess P (BlkB.new A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2) :=
    r.bm_Ex fun D => ((CVNet.BM.sum _ fun i _ => BlkB.bm_term r P hF D i).div_const _).pow 2
  have h1 : ∀ x, Ex (r.p x) (fun D => G x D ^ 2)
      ≤ 2 * Ex (r.p x) (fun D => ((∑ i ∈ D, BlkB.excess P (BlkB.new A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2)
        + 2 * M ^ 2 / (b * c) := by
    intro x
    have p0 : ∀ i, 0 ≤ r.p x i := fun i => (r.p_pos x i).le
    have h2 := BlkB.Ex_wavg_sq_le (p := r.p x) (a := fun _ => 1) (M := 1) hb hc (r.ge x) (r.le_one x) (fun _ => by simp)
    have h4 : ∀ D, G x D ^ 2 ≤ 2 * ((∑ i ∈ D, BlkB.excess P (BlkB.new A q k D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2
        + 2 * M ^ 2 * (BlkB.wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b) ^ 2 := by
      intro D
      have h5 := abs_le.mp (A.abs_risk_le P hM x q (D.map (emb k)))
      have h6 := sq_le_sq' h5.1 h5.2
      have h8 : BlkB.wavg (r.p x) (fun _ => (0 : ℝ)) D - (∑ _i : Fin b, (0 : ℝ)) / b = 0 := by simp [BlkB.wavg]
      show BlkB.gap r A P (fun _ _ => 0) q x D ^ 2 ≤ _
      rw [BlkB.gap_eq r A P hb _ q x D, h8, sub_zero]
      generalize (∑ i ∈ D, BlkB.excess P (BlkB.new A q k D) (k, i) x * (r.p x i)⁻¹) / (b : ℝ) = u
      generalize BlkB.wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b = v
      generalize A.risk P x q (D.map (emb k)) = R at h6
      have h7 : (R * v) ^ 2 ≤ M ^ 2 * v ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h6 (sq_nonneg v)
      nlinarith [sq_nonneg (u - R * v)]
    refine (EchoFit.Ex_mono p0 (r.le_one x) h4).trans ?_
    rw [EchoFit.Ex_add, EchoFit.Ex_const_mul, EchoFit.Ex_const_mul]
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * M ^ 2)
    have e : 2 * M ^ 2 / (b * c) = 2 * M ^ 2 * (1 ^ 2 / (b * c)) := by ring
    rw [e]
    linarith
  have h9 := BlkB.integral_group_sq_le r P hF (BlkB.integral_new_sq_le A P hM q k) hb
  refine (integral_mono (r.bm_Ex hG2).integrable ((b1.const_mul 2).add (CVNet.BM.const _)).integrable h1).trans ?_
  rw [integral_add (b1.const_mul 2).integrable (CVNet.BM.const _).integrable, integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have e : 4 * M ^ 2 / (b * c) = 2 * (M ^ 2 / (b * c)) + 2 * M ^ 2 / (b * c) := by ring
  rw [e]
  linarith

/-- **The deleted points are a fair control group.** One `K`-fold run is completed. The point `i` of fold `k` with held-out loss
`old x i` is deleted with probability `p x i = h / ((1 + s) b) (1 + s old / M)`, and the model of fold `q` is trained once more
without the group `D` of deleted points. The average old loss of fold `k`, plus the average difference between the new and the old
losses on `D` with weights `1 / p`, estimates the true risk of the new model with mean square error at most
`9 (1 + s) / (1 - s) M² / h`. If the loss functions of the new model and of the old model of fold `k` always differ by at most `ρ` in
mean square, the error is also at most `6 (1 + s) / (1 - s) ρ / h + 3 M² / b`. -/
theorem deleted_points_are_a_fair_control_group {Z : Type u} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {K b h : ℕ}
    (hh : 0 < h) (hhb : h ≤ b) {s M : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hM0 : 0 < M)
    (train : Fin K → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (reads : ∀ m S x x', (∀ i ∈ S, x i = x' i) → train m S x = train m S x')
    (meas : ∀ m S, Measurable fun y : (Fin K × Fin b → Z) × Z => train m S y.1 y.2) (bdd : ∀ m S x ζ, |train m S x ζ| ≤ M)
    (k q : Fin K) (old p : (Fin K × Fin b → Z) → Fin b → ℝ)
    (hold : ∀ x i, old x i = train k (univ.filter fun j => j.1 ≠ k) x (x (k, i)))
    (hp : ∀ x i, p x i = h / ((1 + s) * b) * (1 + s * old x i / M))
    (D : (Fin K × Fin b → Z) → (Fin b → ℝ) → Finset (Fin b)) (hD : ∀ x t, D x t = univ.filter fun i => t i ≤ p x i)
    (new : (Fin K × Fin b → Z) → (Fin b → ℝ) → Z → ℝ)
    (hnew : ∀ x t, new x t = train q (univ.filter fun j => j.1 ≠ q ∧ ¬(j.1 = k ∧ j.2 ∈ D x t)) x)
    (err : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ)
    (herr : ∀ y, err y = (∑ i, old y.1 i) / b + (∑ i ∈ D y.1 y.2, (new y.1 y.2 (y.1 (k, i)) - old y.1 i) / p y.1 i) / b
      - ∫ ζ, new y.1 y.2 ζ ∂P)
    (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ)))
    (hμ : μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Integrable (fun y => err y ^ 2) μ ∧ ∫ y, err y ^ 2 ∂μ ≤ 9 * (1 + s) / (1 - s) * M ^ 2 / h ∧
      ∀ ρ : ℝ, (∀ (E : Finset (Fin b)) x, ∫ ζ, (train q (univ.filter fun j => j.1 ≠ q ∧ ¬(j.1 = k ∧ j.2 ∈ E)) x ζ
          - train k (univ.filter fun j => j.1 ≠ k) x ζ) ^ 2 ∂P ≤ ρ) →
        ∫ y, err y ^ 2 ∂μ ≤ 6 * (1 + s) / (1 - s) * ρ / h + 3 * M ^ 2 / b := by
  let A : CVNet.CVArray Z K b := BlkB.ofLearner train reads meas
  have hM : ∀ x m B ζ, |A.φ x m B ζ| ≤ M := fun x m B ζ => bdd m _ x ζ
  let r := BlkB.linRule A hs0 hs1 hM0 hM hh hhb k
  have e0 : ∀ x i, A.loss x (k, i) ∅ = old x i := fun x i => by
    rw [hold]; exact congrFun (BlkB.ofLearner_empty reads meas k x) _
  have e1 : ∀ x, r.p x = p x := fun x => funext fun i => by
    show base s b h + slope s M b h * A.loss x (k, i) ∅ = p x i
    rw [e0, hp]; unfold slope base; ring
  let G : (Fin K × Fin b → Z) → Finset (Fin b) → ℝ := fun x D => control A P s M h k q x D
  have hG2 : ∀ D, CVNet.BM fun x => G x D ^ 2 := fun D => (BlkB.bm_gap r A P hM (fun i => A.bm_loss hM (k, i) ∅) q D).pow 2
  have e : ∀ y, err y = G y.1 (pick (r.p y.1) y.2) := fun y => by
    have h1 : pick (r.p y.1) y.2 = D y.1 y.2 := by rw [e1]; exact (hD y.1 y.2).symm
    have h2 : new y.1 y.2 = A.φ y.1 q ((D y.1 y.2).map (emb k)) := by rw [hnew]; exact (BlkB.ofLearner_group reads meas q k _ _).symm
    have h3 : ∀ i, incls A s M h k y.1 i = p y.1 i := fun i => congrFun (e1 y.1) i
    rw [herr, h1, h2]
    show _ = (∑ i, A.loss y.1 (k, i) ∅) / b
      + (∑ i ∈ D y.1 y.2, (back A y.1 q k (D y.1 y.2) i - A.loss y.1 (k, i) ∅) / incls A s M h k y.1 i) / b
      - A.risk P y.1 q ((D y.1 y.2).map (emb k))
    simp only [e0, h3]
    rfl
  have hμ' : μ = (CVNet.sampleLaw K b P).prod (dice b) := hμ
  have e2 : ∫ y, err y ^ 2 ∂μ = ∫ x, Ex (incls A s M h k x) (fun D => control A P s M h k q x D ^ 2) ∂CVNet.sampleLaw K b P := by
    simp only [e, hμ']
    exact BlkB.integral_group r P hG2
  refine ⟨?_, ?_, fun ρ hρ => ?_⟩
  · simp only [e, hμ']
    exact (BlkB.bm_group r hG2).integrable
  · rw [e2]; exact integral_control_sq_le hs0 hs1 P A hM0 hM hh hhb k q
  · rw [e2]
    refine integral_control_sq_le_of_close hs0 hs1 P A hM0 hM hh hhb k q fun E x => ?_
    have h1 : A.φ x q (E.map (emb k)) = train q (univ.filter fun j => j.1 ≠ q ∧ ¬(j.1 = k ∧ j.2 ∈ E)) x :=
      BlkB.ofLearner_group reads meas q k E x
    have h2 : A.φ x k ∅ = train k (univ.filter fun j => j.1 ≠ k) x := BlkB.ofLearner_empty reads meas k x
    rw [h1, h2]
    exact hρ E x

end OneFit
