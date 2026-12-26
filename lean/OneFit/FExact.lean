import OneFit.FLogistic
/-! # Exact logistic regression as a learner

The penalised logistic loss has exactly one minimiser on every data set, and the minimiser is a continuous function of the data. So exact
logistic regression is a learner in the sense of `CVArray`, whichever solver computes it, and nothing has to be assumed about
measurability. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Module CVNet Filter Topology
open EchoFit (logisticObjective)

namespace OneFit
namespace BlkF
variable {d K b : ℕ} {w : Fin K → Pt K b → ℝ} {lam : ℝ} {k : Fin K} {B : Finset (Pt K b)}

theorem logis_nonneg (y : Bool) (f : ℝ) : 0 ≤ logis y f := by
  unfold logis lab
  cases y
  · simp only [Bool.false_eq_true, ite_false, zero_mul, sub_zero]
    exact Real.log_nonneg (by linarith [Real.exp_pos f])
  · simp only [ite_true, one_mul, sub_nonneg]
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith

theorem continuous_logis : Continuous fun q : Bool × ℝ => logis q.1 q.2 := by
  have h1 : Continuous fun q : Bool × ℝ => lab q.1 := (continuous_of_discreteTopology (f := lab)).comp continuous_fst
  unfold logis
  exact (Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_snd)) fun q =>
    (by positivity : (0 : ℝ) < 1 + Real.exp q.2).ne').sub
    (h1.mul continuous_snd)

theorem continuous_costBrier₂ (cost : ℝ) : Continuous fun q : Bool × ℝ => costBrier cost q.1 q.2 := by
  have h1 : Continuous fun q : Bool × ℝ => lab q.1 := (continuous_of_discreteTopology (f := lab)).comp continuous_fst
  have h2 : Continuous fun q : Bool × ℝ => (if q.1 then cost else 1 : ℝ) :=
    (continuous_of_discreteTopology (f := fun y : Bool => (if y then cost else 1 : ℝ))).comp continuous_fst
  unfold costBrier
  exact h2.mul (((continuous_sigmoid.comp continuous_snd).sub h1).pow 2)

theorem continuous_term (s : Pt K b) :
    Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => logis (q.1 s).2 (inner ℝ (q.1 s).1 q.2) := by
  have h0 : Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => q.1 s := (continuous_apply s).comp continuous_fst
  have h1 : Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => (q.1 s).2 := continuous_snd.comp h0
  have h2 : Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => (q.1 s).1 := continuous_fst.comp h0
  have h3 : Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => (inner ℝ (q.1 s).1 q.2 : ℝ) := h2.inner continuous_snd
  have h4 := continuous_logis.comp (h1.prodMk h3)
  simpa only [Function.comp_def] using h4

/-- The training objective is continuous in the data and the parameters. -/
theorem continuous_objective (w : Fin K → Pt K b → ℝ) (lam : ℝ) (k : Fin K) (B : Finset (Pt K b)) :
    Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => logisticObjective w lam q.1 k B q.2 := by
  have h1 : Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) =>
      ∑ s ∈ GDSpec.trainPts k B, w k s * logis (q.1 s).2 (inner ℝ (q.1 s).1 q.2) :=
    continuous_finsetSum _ fun s _ => (continuous_term s).const_mul (w k s)
  have h2 : Continuous fun q : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) => ‖q.2‖ ^ 2 := (continuous_norm.comp continuous_snd).pow 2
  have h3 := (h1.const_mul ((((K : ℝ) - 1) * b)⁻¹)).add (h2.const_mul (lam / 2))
  simp only [logisticObjective]
  exact h3

theorem continuous_objective_right (w : Fin K → Pt K b → ℝ) (lam : ℝ) (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) :
    Continuous fun θ : EuclideanSpace ℝ (Fin d) => logisticObjective w lam x k B θ := by
  have h0 : Continuous fun θ : EuclideanSpace ℝ (Fin d) => (x, θ) := continuous_const.prodMk continuous_id
  have h1 := (continuous_objective w lam k B).comp h0
  simpa only [Function.comp_def] using h1

theorem factor_nonneg (k : Fin K) : 0 ≤ (((K : ℝ) - 1) * b)⁻¹ := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Fin.pos k
  exact inv_nonneg.2 (mul_nonneg (by linarith) (Nat.cast_nonneg _))

theorem objective_ge (hw : ∀ s, 0 ≤ w k s) (x : Pt K b → Smp d) (B : Finset (Pt K b)) (θ : EuclideanSpace ℝ (Fin d)) :
    lam / 2 * ‖θ‖ ^ 2 ≤ logisticObjective w lam x k B θ := by
  unfold logisticObjective
  have h := mul_nonneg (factor_nonneg (b := b) k) (Finset.sum_nonneg fun s (_ : s ∈ GDSpec.trainPts k B) =>
    mul_nonneg (hw s) (logis_nonneg (x s).2 (inner ℝ (x s).1 θ)))
  linarith

/-- **The penalised logistic loss has a minimiser.** -/
theorem exists_minimiser (hlam : 0 < lam) (hw : ∀ s, 0 ≤ w k s) (x : Pt K b → Smp d) (B : Finset (Pt K b)) :
    ∃ θ, ∀ θ', logisticObjective w lam x k B θ ≤ logisticObjective w lam x k B θ' := by
  have h1 : Tendsto (fun θ : EuclideanSpace ℝ (Fin d) => lam / 2 * ‖θ‖ ^ 2) (cocompact _) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin d)))).const_mul_atTop (by positivity)
  exact (continuous_objective_right w lam x k B).exists_forall_le (tendsto_atTop_mono (fun θ => objective_ge hw x B θ) h1)

/-- All minimisers lie in one ball. -/
theorem minimiser_bounded (hlam : 0 < lam) (hw : ∀ s, 0 ≤ w k s) (B : Finset (Pt K b)) : ∃ R : ℝ, ∀ (x : Pt K b → Smp d)
    (θ : EuclideanSpace ℝ (Fin d)), (∀ θ', logisticObjective w lam x k B θ ≤ logisticObjective w lam x k B θ') →
      θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  obtain ⟨c, hc⟩ : ∃ c, c = (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, w k s * Real.log 2 := ⟨_, rfl⟩
  refine ⟨√(2 / lam * c), fun x θ h => ?_⟩
  have h1 := (objective_ge hw x B θ).trans (h 0)
  have h2 : logisticObjective w lam x k B 0 = c := by
    unfold logisticObjective
    rw [hc]
    simp only [inner_zero_right, norm_zero, logis, Real.exp_zero, mul_zero, sub_zero]
    norm_num
  rw [h2] at h1
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith

/-- **The minimiser is a continuous function of the data.** -/
theorem continuous_fit (hlam : 0 < lam) (hw : ∀ s, 0 ≤ w k s) {F : (Pt K b → Smp d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ x θ, logisticObjective w lam x k B (F x) ≤ logisticObjective w lam x k B θ) : Continuous F := by
  obtain ⟨R, hR⟩ := minimiser_bounded (d := d) hlam hw B
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun x' => hR x' _ (hF x')) fun θ₁ _ h => ?_
  obtain ⟨U, hU, hθ⟩ := mapClusterPt_iff_ultrafilter.1 h
  refine minimiser_unique hlam hw (fun θ => ?_) (hF x)
  have hU' : Tendsto (fun x' : Pt K b → Smp d => x') U (𝓝 x) := hU
  have h1 : Tendsto (fun x' => (x', F x')) U (𝓝 (x, θ₁)) := hU'.prodMk_nhds hθ
  have h3 : Tendsto (fun x' : Pt K b → Smp d => (x', θ)) U (𝓝 (x, θ)) := hU'.prodMk_nhds tendsto_const_nhds
  have h2 := ((continuous_objective w lam k B).tendsto (x, θ₁)).comp h1
  have h4 := ((continuous_objective w lam k B).tendsto (x, θ)).comp h3
  exact le_of_tendsto_of_tendsto' h2 h4 fun x' => hF x' θ

/-- The training objective depends on the training points only. -/
theorem objective_congr {x x' : Pt K b → Smp d} {B B' : Finset (Pt K b)} (hB : ∀ p : Pt K b, p.1 ≠ k → (p ∈ B ↔ p ∈ B'))
    (hx : ∀ p : Pt K b, p.1 ≠ k → p ∉ B → x p = x' p) (θ : EuclideanSpace ℝ (Fin d)) :
    logisticObjective w lam x k B θ = logisticObjective w lam x' k B' θ := by
  have e : GDSpec.trainPts k B' = GDSpec.trainPts k B := Finset.filter_congr fun p _ =>
    and_congr_right fun h => not_congr (hB p h).symm
  unfold logisticObjective
  rw [e]
  refine congrArg (fun t => (((K : ℝ) - 1) * b)⁻¹ * t + lam / 2 * ‖θ‖ ^ 2) (Finset.sum_congr rfl fun s hs => ?_)
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hs).2
  rw [hx s h1 h2]

end BlkF

open BlkF

/-- **Exact logistic regression with a ridge penalty is a learner.** `fit x k B` is the minimiser of the penalised logistic loss on the
training points of fold `k` without the points of `B`; the learner reports the cost-weighted Brier score. -/
noncomputable def logisticLearner {d K b : ℕ} {w : Fin K → Pt K b → ℝ} {lam : ℝ} (cost : ℝ) (hlam : 0 < lam) (hw : ∀ k s, 0 ≤ w k s)
    (fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d))
    (hfit : ∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ) : CVArray (Smp d) K b where
  φ x k B ζ := costBrier cost ζ.2 (inner ℝ ζ.1 (fit x k B))
  reads k B B' x x' hB hx := by
    have h : fit x k B = fit x' k B' := minimiser_unique (w := w) (x := x) (k := k) (B := B) hlam (hw k) (hfit x k B) fun θ => by
      rw [objective_congr hB hx, objective_congr hB hx]; exact hfit x' k B' θ
    rw [h]
  meas k B := by
    have h1 : Continuous fun x => fit x k B := continuous_fit hlam (hw k) fun x θ => hfit x k B θ
    have h2 : Continuous fun q : (Pt K b → Smp d) × Smp d => (inner ℝ q.2.1 (fit q.1 k B) : ℝ) :=
      (continuous_fst.comp continuous_snd).inner (h1.comp continuous_fst)
    have h3 : Continuous fun q : (Pt K b → Smp d) × Smp d => q.2.2 := continuous_snd.comp continuous_snd
    have h4 := (continuous_costBrier₂ cost).comp (h3.prodMk h2)
    simp only [Function.comp_def] at h4
    exact h4.measurable

/-- An exact fit exists for every data set, every fold and every set of removed points. -/
theorem exists_logistic_fit {d K b : ℕ} {w : Fin K → Pt K b → ℝ} {lam : ℝ} (hlam : 0 < lam) (hw : ∀ k s, 0 ≤ w k s) :
    ∃ fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d),
      ∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ := by
  choose fit hfit using fun (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) => exists_minimiser (lam := lam) hlam (hw k) x B
  exact ⟨fit, hfit⟩

end OneFit
