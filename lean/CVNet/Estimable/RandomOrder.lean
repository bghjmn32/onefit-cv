import CVNet.Estimable.RandomTraining
/-! # Training that goes through the data in a uniformly random order

`F s y z` is the loss at `z` of the model which a training procedure produces from the points `y 0, …, y (s-1)` in this
order; nothing else is assumed about the procedure, in particular it may form mini-batches and make several passes. If
every model is trained on its points in a uniformly random order, and the orders of different folds are independent, the
run satisfies `SymmetricInMean` (`symmetricInMean_ordered`), so the exact identities hold
(`integral_Vhat_sub_s2_randomOrder`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

/-- One order for each training size up to `n`. -/
abbrev Orders (n : ℕ) := ∀ s : Fin (n + 1), Equiv.Perm (Fin s)

instance (s : ℕ) : MeasurableSpace (Equiv.Perm (Fin s)) := ⊤
instance (s : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin s)) := ⟨fun _ => trivial⟩

/-- The uniform law on the orders of `s` points. -/
noncomputable def uniformOrder (s : ℕ) : Measure (Equiv.Perm (Fin s)) :=
  (Fintype.card (Equiv.Perm (Fin s)) : ENNReal)⁻¹ • Measure.count

instance (s : ℕ) : IsProbabilityMeasure (uniformOrder s) := ⟨by
  unfold uniformOrder
  rw [smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

theorem integral_uniformOrder (s : ℕ) (g : Equiv.Perm (Fin s) → ℝ) :
    ∫ σ, g σ ∂uniformOrder s = (∑ σ, g σ) / Fintype.card (Equiv.Perm (Fin s)) := by
  unfold uniformOrder
  rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]

/-- Uniform orders for all training sizes. -/
noncomputable def uniformOrders (n : ℕ) : Measure (Orders n) := Measure.pi fun s => uniformOrder s

instance (n : ℕ) : IsProbabilityMeasure (uniformOrders n) := by unfold uniformOrders; infer_instance

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

theorem card_lt_of_pt (T : Finset (Pt K b)) : T.card < K * b + 1 :=
  Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))

/-- The observations with index in `T`, in the order `w`. -/
noncomputable def orderedPts (w : Orders (K * b)) (T : Finset (Pt K b)) (x : Pt K b → Z) : Fin T.card → Z :=
  (fun i => x (T.equivFin.symm i)) ∘ w ⟨_, card_lt_of_pt T⟩

/-- The `K`-fold procedure which trains every model on its points in the order `w`. -/
noncomputable def ordered (F : ∀ s : ℕ, (Fin s → Z) → Z → ℝ) (meas : ∀ s : ℕ, Measurable fun q : (Fin s → Z) × Z => F s q.1 q.2)
    (w : Orders (K * b)) : CVArray Z K b where
  φ x k B ζ := F _ (orderedPts w (GDSpec.trainPts k B) x) ζ
  reads k B B' x x' hB hx := by
    have e : GDSpec.trainPts k B = GDSpec.trainPts k B' := by
      ext p
      simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun h => not_congr (hB p h)
    have e2 : orderedPts w (GDSpec.trainPts k B) x = orderedPts w (GDSpec.trainPts k B) x' := by
      funext i
      have hp := ((GDSpec.trainPts k B).equivFin.symm (w ⟨_, card_lt_of_pt _⟩ i)).2
      have := (Finset.mem_filter.1 hp).2
      exact hx _ this.1 this.2
    have e3 : ∀ T T' : Finset (Pt K b), T = T' → F _ (orderedPts w T x') = F _ (orderedPts w T' x') := by
      rintro T _ rfl; rfl
    funext ζ
    rw [e2]
    exact congrFun (e3 _ _ e) ζ
  meas k B := (meas _).comp (g := fun q : (Fin (GDSpec.trainPts k B).card → Z) × Z => F _ q.1 q.2)
    (f := fun q : (Pt K b → Z) × Z => (orderedPts w (GDSpec.trainPts k B) q.1, q.2))
    ((Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)

/-- **Training in a uniformly random order.** On average over the order, the run is that of a symmetric learner: the loss
averaged over all orders of the training points. -/
theorem symmetricInMean_ordered (F : ∀ s : ℕ, (Fin s → Z) → Z → ℝ)
    (meas : ∀ s : ℕ, Measurable fun q : (Fin s → Z) × Z => F s q.1 q.2) {M : ℝ} (bdd : ∀ s y z, |F s y z| ≤ M) :
    ∃ A : Learner Z, SymmetricInMean (ordered (K := K) (b := b) F meas) (uniformOrders (K * b)) A ∧
      ∀ (s : ℕ) (y : Fin s → Z) (z : Z), A.loss (univ.val.map y) z
        = (∑ σ : Equiv.Perm (Fin s), F s (y ∘ σ) z) / Fintype.card (Equiv.Perm (Fin s)) := by
  obtain ⟨A, hA⟩ := Learner.exists_randomOrder F meas fun s => ⟨M, bdd s⟩
  refine ⟨A, ⟨fun k B => ?_, ⟨M, fun w x k B ζ => bdd _ _ _⟩, fun x k B ζ => ?_⟩, hA⟩
  · exact measurable_from_prod_countable_right fun w => (ordered F meas w).meas k B
  · let T := GDSpec.trainPts k B
    let s₀ : Fin (K * b + 1) := ⟨_, card_lt_of_pt T⟩
    let y : Fin T.card → Z := fun i => x (T.equivFin.symm i)
    let g : Equiv.Perm (Fin (s₀ : ℕ)) → ℝ := fun σ => F _ (y ∘ σ) ζ
    have h1 : ∫ w, (ordered F meas w).φ x k B ζ ∂uniformOrders (K * b) = ∫ σ, g σ ∂uniformOrder s₀ := by
      have h2 := (measurePreserving_eval (fun s : Fin (K * b + 1) => uniformOrder s) s₀).map_eq
      rw [← h2, integral_map (measurable_pi_apply s₀).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
      rfl
    rw [h1, integral_uniformOrder]
    show _ = A.loss (T.val.map x) ζ
    rw [← Learner.val_map_enum, hA]

/-- **The exact bias of the variance estimate when every model is trained in a uniformly random order**, whatever the
training procedure: `A` is the learner whose loss is averaged over all orders of the training points. -/
theorem integral_Vhat_sub_s2_randomOrder (F : ∀ s : ℕ, (Fin s → Z) → Z → ℝ)
    (meas : ∀ s : ℕ, Measurable fun q : (Fin s → Z) × Z => F s q.1 q.2) {M : ℝ} (bdd : ∀ s y z, |F s y z| ≤ M)
    (hK : 2 ≤ K) (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∃ A : Learner Z,
      (∀ (s : ℕ) (y : Fin s → Z) (z : Z), A.loss (univ.val.map y) z
        = (∑ σ : Equiv.Perm (Fin s), F s (y ∘ σ) z) / Fintype.card (Equiv.Perm (Fin s))) ∧
      ∀ (P : Measure Z) [IsProbabilityMeasure P],
        ∫ w, (∫ x, (withSeeds (ordered F meas) w).Vhat x ∂sampleLaw K b P - (withSeeds (ordered F meas) w).s2 P)
            ∂Measure.pi (fun _ : Fin K => uniformOrders (K * b))
          = ((K : ℝ) - 1) * b *
            (A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')
              - A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j')) := by
  obtain ⟨A, h, hA⟩ := symmetricInMean_ordered (K := K) (b := b) F meas bdd
  exact ⟨A, hA, fun P _ => h.integral_Vhat_sub_s2_randomised P hK hb hkl hi hj⟩

end CVNet
