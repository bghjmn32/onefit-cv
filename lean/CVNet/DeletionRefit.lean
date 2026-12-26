import CVNet.SeedNetworks
/-! # What a deletion refit is

The deletion estimate `V̂` retrains the model of a fold without one training point. Here the refit is written out. The refit starts from the same initial value, uses the same step sizes, decay, momentum
and the same batches; the deleted points `D` are taken out of the batch sums, and the sum is still divided by the size `|B k t|` of the original batch. So a refit is the original run with the loss of the points in
`D` replaced by zero; it is not a run on a data set of `n - |D|` points with batches and normalisation chosen anew.

* `tfVocab_refit_step`: Transformers, average cross-entropy;
* `netCE_refit_step`: tanh networks, logistic loss.

With `D = ∅` these are the training steps of `TfSgdSteps` and `NetSgdRun`. -/

open MeasureTheory Finset Function

namespace CVNet

/-- The training points of fold `k` that are left after the deletion of `D` and belong to a batch `s` of training points are the points of `s` outside `D`. -/
theorem filter_trainPts_delete {K b : ℕ} {k : Fin K} {s D : Finset (Pt K b)} (h : s ⊆ GDSpec.trainPts k ∅) : (GDSpec.trainPts k D).filter (fun p => p ∈ s) = s \ D := by
  ext p
  have h1 : p ∈ s → p.1 ≠ k := fun hp => mem_trainPts_empty.1 (h hp)
  simp only [mem_filter, mem_sdiff, GDSpec.trainPts, mem_univ, true_and]
  exact ⟨fun h2 => ⟨h2.2, h2.1.2⟩, fun h2 => ⟨⟨h1 h2.1, h2.2⟩, h2.1⟩⟩

/-- **A deletion refit of the Transformer, written out.** For a batch schedule of training points, any deleted set `D`, every fold `k` and step `t < T`: the refit starts at the same initial value, and one step is the gradient of
`|B k t|⁻¹ ∑_{s ∈ B k t \ D}` cross-entropy at the current parameters of the refit, plus weight decay on the trainable parameters, plus momentum. The divisor is the size of the original batch. -/
theorem tfVocab_refit_step (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b T : ℕ} {ρ : ℝ} (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R)
    (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) (hK : 2 ≤ K) (hb : 1 ≤ b) (hB : TrainBatches K b T ρ B)
    (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) :
    (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D 0 = init k ∧
    ∀ t < T,
      (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D (t + 1) = (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t
        - lr t • (gradient (fun θ : TfTrain c f => ((B k t).card : ℝ)⁻¹ * ∑ s ∈ B k t \ D, ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1))
              ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t)
            + wd t • (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t)
        + mom t • ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t
            - (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D (t - 1)) := by
  refine ⟨LSpec.theta_zero _ x k D, fun t ht => ?_⟩
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have h := tfVocab_sgd_step c f hR ce w₀ init lr wd mom B hL x k D t
  rw [filter_trainPts_delete (hB.subset k t ht)] at h
  exact h

/-- **A deletion refit of the tanh network, written out**: the same initial value, step sizes, decay, momentum and batches; the deleted points are taken out of the batch sum, the divisor is the size of the original batch. -/
theorem netCE_refit_step {d m H K b T : ℕ} {ρ : ℝ} (init : Fin K → Par d m H) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) (hK : 2 ≤ K) (hb : 1 ≤ b) (hB : TrainBatches K b T ρ B)
    (x : Pt K b → Smp d) (k : Fin K) (D : Finset (Pt K b)) :
    (netCE (HistHP.sgd init lr wd mom B)).theta x k D 0 = init k ∧
    ∀ t < T,
      (netCE (HistHP.sgd init lr wd mom B)).theta x k D (t + 1) = (netCE (HistHP.sgd init lr wd mom B)).theta x k D t
        - lr t • (gradient (fun θ : Par d m H => ((B k t).card : ℝ)⁻¹ * ∑ s ∈ B k t \ D, Real.log (1 + Real.exp (-(pm (x s).2 * netOut (rdL d m H (x s).1 θ)))))
              ((netCE (HistHP.sgd init lr wd mom B)).theta x k D t)
            + wd t • (netCE (HistHP.sgd init lr wd mom B)).theta x k D t)
        + mom t • ((netCE (HistHP.sgd init lr wd mom B)).theta x k D t - (netCE (HistHP.sgd init lr wd mom B)).theta x k D (t - 1)) := by
  refine ⟨LSpec.theta_zero _ x k D, fun t ht => ?_⟩
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have h1 := (netCE (HistHP.sgd init lr wd mom B)).theta_sgd lr wd mom B (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hL x k D t
  rw [filter_trainPts_delete (hB.subset k t ht)] at h1
  have h2 := gradient_avg (B k t \ D) ((B k t).card : ℝ)⁻¹ (f := fun s (θ : Par d m H) => Real.log (1 + Real.exp (-(pm (x s).2 * netOut (rdL d m H (x s).1 θ)))))
    (g := fun s => (netCE (HistHP.sgd init lr wd mom B)).pgrad t (x s) ((netCE (HistHP.sgd init lr wd mom B)).theta x k D t)) (θ := (netCE (HistHP.sgd init lr wd mom B)).theta x k D t) fun s _ => by
      have h3 : HasGradientAt (fun θ : Par d m H => logis (x s).2 (netOut (rdL d m H (x s).1 θ)))
          ((netCE (HistHP.sgd init lr wd mom B)).pgrad t (x s) ((netCE (HistHP.sgd init lr wd mom B)).theta x k D t)) ((netCE (HistHP.sgd init lr wd mom B)).theta x k D t) :=
        tg_hasGradientAt_comp (rdL d m H (x s).1) _ ((tg_temperate_loss (m := m) (H := H) (x s).2).1.differentiable (by simp) _)
      have e : (fun θ : Par d m H => logis (x s).2 (netOut (rdL d m H (x s).1 θ))) = fun θ => Real.log (1 + Real.exp (-(pm (x s).2 * netOut (rdL d m H (x s).1 θ)))) :=
        funext fun θ => logis_eq_pm _ _
      rw [e] at h3
      exact h3
  rw [h2]
  exact h1

end CVNet
