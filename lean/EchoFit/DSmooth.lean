import CVNet.AnyLearner.SmoothTraining
import EchoFit.DEqual
/-! # Smooth training keeps its deletion tables bounded after any number of deletions

`DeletionTablesUpTo` asks for the bounds of the tables after up to `m` points have been removed. For a smooth model trained by
finitely many large-batch steps they hold for every `m`: removing the points of `B` first is the same as training with the
weights of `B` set to zero, and the constants do not look at the weights. -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u v

/-- **Pointwise bounds of order `1/n` and `1/n²`, uniform over the removed sets with at most `m` points, give the interface.** -/
noncomputable def DeletionTablesUpTo.ofPointwise {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b}
    {P : Measure Z} {A₀ c₀ c : ℝ} (m : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hc : 1 ≤ c) (bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀)
    (h1 : ∀ (x : CVNet.Pt K b → Z) (p j : CVNet.Pt K b) (B : Finset (CVNet.Pt K b)), p.1 ≠ j.1 → B.card ≤ m →
      |A.loss x p B - A.loss x p (insert j B)| ≤ c / ((K : ℝ) * b))
    (h2 : ∀ (x : CVNet.Pt K b → Z) (p q r : CVNet.Pt K b) (B : Finset (CVNet.Pt K b)), q.1 ≠ p.1 → r.1 ≠ p.1 → r ≠ q →
      B.card ≤ m → |A.loss x p B - A.loss x p (insert q B) - A.loss x p (insert r B) + A.loss x p (insert r (insert q B))|
        ≤ c / ((K : ℝ) * b) ^ 2)
    (nondeg : c₀ ≤ A.s2 P) :
    DeletionTablesUpTo A P A₀ c₀ 0 (c * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) m := by
  have hn4 := CVNet.four_le_size hK hb
  have hlog := CVNet.one_le_log_exp_mul_size hK hb
  have hs1 : 1 ≤ √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := Real.one_le_sqrt.mpr hlog
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hbn : (b : ℝ) ≤ (K : ℝ) * b := le_mul_of_one_le_left hb0 hK1
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  set ℓ := c * √(Real.log (Real.exp 1 * n)) with hℓ
  have hcℓ : c ≤ ℓ := le_mul_of_one_le_right (by linarith) hs1
  have hc2 : c ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by linarith) hcℓ 2
  have hfil : ∀ (s : Finset (CVNet.Pt K b)), (s.card : ℝ) ≤ n := by
    intro s
    have h : (s.card : ℝ) ≤ (Fintype.card (CVNet.Pt K b) : ℝ) := by exact_mod_cast Finset.card_le_univ s
    rwa [CVNet.NormalApprox.card_pt] at h
  exact
    { good := Set.univ
      measurable_good := MeasurableSet.univ
      bdd := bdd
      prob := by simp
      entry := fun x _ p j B hpj hB => by
        refine (h1 x p j B hpj hB).trans ?_
        have hsn : 1 ≤ √n := Real.one_le_sqrt.mpr (by linarith)
        rw [div_le_div_iff₀ hn0 (by linarith)]
        have h3 : √n ≤ n := by nlinarith [Real.sq_sqrt hn0.le]
        exact mul_le_mul hcℓ h3 (by linarith) (by linarith)
      first := fun x _ k B hB a => by
        set V := ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), a r ^ 2 with hV
        have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h3 : ∀ i ∈ (univ : Finset (Fin b)), (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k),
            a r * (A.loss x (k, i) B - A.loss x (k, i) (insert r B))) ^ 2 ≤ V * (c ^ 2 / n) := by
          intro i _
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hV0)
          refine (Finset.sum_le_card_nsmul _ _ ((c / n) ^ 2) fun r hr => ?_).trans ?_
          · have h4 := h1 x (k, i) r B (Ne.symm (Finset.mem_filter.mp hr).2) hB
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h4 2
          · rw [nsmul_eq_mul]
            refine (mul_le_mul_of_nonneg_right (hfil _) (sq_nonneg _)).trans (le_of_eq ?_)
            field_simp
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (b : ℝ) * (V * (c ^ 2 / n)) = c ^ 2 * V * (b / n) := by ring
          _ ≤ c ^ 2 * V * 1 := mul_le_mul_of_nonneg_left ((div_le_one hn0).mpr hbn) (by positivity)
          _ ≤ ℓ ^ 2 * V := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hc2 hV0
      second := fun x _ k B hB a => by
        set V := ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), a r ^ 2 with hV
        have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h3 : ∀ i ∈ (univ : Finset (Fin b)), ∑ q ∈ univ.filter (fun q : CVNet.Pt K b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ r ≠ q), a r * (A.loss x (k, i) B
              - A.loss x (k, i) (insert q B) - A.loss x (k, i) (insert r B) + A.loss x (k, i) (insert r (insert q B)))) ^ 2
              ≤ n * (V * (c ^ 2 / n ^ 3)) := by
          intro i _
          refine (Finset.sum_le_card_nsmul _ _ (V * (c ^ 2 / n ^ 3)) fun q hq => ?_).trans ?_
          · have hq' := (Finset.mem_filter.mp hq).2
            refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_ ?_ hV0)
            · refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => sq_nonneg _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1⟩
            · refine (Finset.sum_le_card_nsmul _ _ ((c / n ^ 2) ^ 2) fun r hr => ?_).trans ?_
              · have hr' := (Finset.mem_filter.mp hr).2
                have h4 := h2 x (k, i) q r B hq' hr'.1 hr'.2 hB
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h4 2
              · rw [nsmul_eq_mul]
                refine (mul_le_mul_of_nonneg_right (hfil _) (sq_nonneg _)).trans (le_of_eq ?_)
                field_simp
            · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          · rw [nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hfil _) (by positivity)
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h5 : (b : ℝ) / n ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        calc (b : ℝ) * (n * (V * (c ^ 2 / n ^ 3))) = c ^ 2 * V * (b / n ^ 2) := by field_simp
          _ ≤ c ^ 2 * V * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ ≤ ℓ ^ 2 * V := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hc2 hV0
      one_le := hc.trans hcℓ
      log_le := by
        rw [hℓ, mul_pow, Real.sq_sqrt (by linarith)]
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hc)
      nondeg := nondeg }

namespace BlkD
variable {E : Type v} {Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
  {K b T : ℕ} {w g β γ A₀ L₁ L₂ : ℝ}

/-- The same training rule with the weights of the points of `B` set to zero. -/
def mute (S : CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) (hw : 0 ≤ w) (B : Finset (CVNet.Pt K b)) :
    CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂ :=
  { S with
    weight := fun t k p => if p ∈ B then 0 else S.weight t k p
    weight_le := fun t k p => by
      by_cases h : p ∈ B
      · simp only [h, ite_true, abs_zero]; positivity
      · simp only [h, ite_false]; exact S.weight_le t k p }

/-- Removing the points of `B` first is the same as training with their weights set to zero. -/
theorem traj_mute (S : CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) (hw : 0 ≤ w) (B : Finset (CVNet.Pt K b))
    (x : CVNet.Pt K b → Z) (k : Fin K) (B' : Finset (CVNet.Pt K b)) (t : ℕ) :
    (mute S hw B).traj x k B' t = S.traj x k (B' ∪ B) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [CVNet.SmoothTraining.traj]
    rw [ih]
    congr 1
    have e : CVNet.SmoothTraining.trainSet k (B' ∪ B) = (CVNet.SmoothTraining.trainSet k B').filter fun p => p ∉ B := by
      ext p
      simp only [CVNet.SmoothTraining.trainSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
      tauto
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p ∈ B <;> simp [h, mute]

variable [BorelSpace E] [SecondCountableTopology E]

theorem loss_mute (S : CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) (hw : 0 ≤ w) (B : Finset (CVNet.Pt K b))
    (x : CVNet.Pt K b → Z) (p : CVNet.Pt K b) (B' : Finset (CVNet.Pt K b)) :
    (mute S hw B).learner.loss x p B' = S.learner.loss x p (B' ∪ B) := by
  show S.score ((mute S hw B).traj x p.1 B' T) (x p) = S.score (S.traj x p.1 (B' ∪ B) T) (x p)
  rw [traj_mute]

/-- The second-order deletion differences of the losses are `O(1 / n²)`, whatever has been removed before. -/
theorem abs_second_le (S : CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (x : CVNet.Pt K b → Z) {p q r : CVNet.Pt K b}
    (hq : q.1 ≠ p.1) (hr : r.1 ≠ p.1) (hrq : r ≠ q) (B : Finset (CVNet.Pt K b)) :
    |S.learner.loss x p B - S.learner.loss x p (insert q B) - S.learner.loss x p (insert r B)
      + S.learner.loss x p (insert r (insert q B))| ≤ CVNet.SmoothTraining.diffConst T w g β γ L₁ L₂ / ((K : ℝ) * b) ^ 2 := by
  have h := (mute S hw B).abs_del2_le hn hw hg hβ hγ h1 h2 x hq hr hrq
  unfold CVNet.CVArray.del2 at h
  simp only [loss_mute] at h
  have e1 : (∅ : Finset (CVNet.Pt K b)) ∪ B = B := Finset.empty_union B
  have e2 : ({q} : Finset (CVNet.Pt K b)) ∪ B = insert q B := Finset.singleton_union q B
  have e3 : ({r} : Finset (CVNet.Pt K b)) ∪ B = insert r B := Finset.singleton_union r B
  have e4 : ({r, q} : Finset (CVNet.Pt K b)) ∪ B = insert r (insert q B) := by rw [Finset.insert_union, e2]
  rwa [e1, e2, e3, e4] at h

end BlkD

variable {E : Type v} {Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
  [BorelSpace E] [SecondCountableTopology E] {K b T : ℕ} {w g β γ A₀ L₁ L₂ c₀ : ℝ} {P : Measure Z}

/-- **Smooth training satisfies the interface of the two-fit theorem for every number of deletions**, with no exceptional event
and `ℓ` of order `√log (e n)`. -/
noncomputable def smoothTablesUpTo (S : CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) (m : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (nondeg : c₀ ≤ S.learner.s2 P) :
    DeletionTablesUpTo S.learner P A₀ c₀ 0
      (CVNet.SmoothTraining.diffConst T w g β γ L₁ L₂ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) m :=
  have hn : 0 < (K : ℝ) * b := by linarith [CVNet.four_le_size hK hb]
  DeletionTablesUpTo.ofPointwise m hK hb (CVNet.SmoothTraining.one_le_diffConst T w g β γ L₁ L₂)
    (fun x k B ζ => S.abs_score_le hn hw hg x k B ζ) (fun x p j B _ _ => S.abs_loss_sub_le hn hw hg hβ h1 x p j B)
    (fun x _ _ _ B hq hr hrq _ => BlkD.abs_second_le S hn hw hg hβ hγ h1 h2 x hq hr hrq B) nondeg

/-- Training weights that do not depend on the fold or on the position of a point give equal pairs of folds. -/
theorem smooth_equalPairs [IsProbabilityMeasure P] (S : CVNet.SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) {a : ℕ → ℝ}
    (ha : ∀ t k p, S.weight t k p = a t) : EqualPairs S.learner P := by
  refine equalPairs_of_foldSymmetric S.learner P fun σ x k ζ => ?_
  have h : ∀ t, S.traj (fun p => x (σ p.1, p.2)) k ∅ t = S.traj x (σ k) ∅ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [CVNet.SmoothTraining.traj, ha]
      rw [ih]
      congr 1
      have e : CVNet.SmoothTraining.trainSet (σ k) (∅ : Finset (CVNet.Pt K b))
          = (CVNet.SmoothTraining.trainSet k ∅).map (BlkD.relabel b σ).toEmbedding := by
        ext p
        simp only [CVNet.SmoothTraining.trainSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
          Finset.notMem_empty, not_false_eq_true, and_true]
        exact not_congr (Equiv.symm_apply_eq σ).symm
      rw [e, Finset.sum_map]
      rfl
  show S.score (S.traj (fun p => x (σ p.1, p.2)) k ∅ T) ζ = S.score (S.traj x (σ k) ∅ T) ζ
  rw [h]

end EchoFit
