import OpenInterp.FinalI
/-! # The theorem on training to zero error once more, with every definition written out

No definition of the library occurs in the statement `open_interp_spelled`. There are `K` folds of size `b`; a sample is
`x : Fin K × Fin b → (features, label)`, features are `(x₀, x', (x_1, …, x_N))` with `N = p + p²`; `gradient` is the gradient
of Mathlib, `HasDerivWithinAt γ v (Ici 0) t` says that `γ` has the derivative `v` at `t` (one-sided at `t = 0`), and
`gaussianReal 0 1` is the standard normal law. `interp_objects` says that the objects named in the theorem exist. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## The risks are integrals of integrable functions -/

section Risks
variable {p q N : ℕ}

lemma memLp_pt (B σ : ℝ) (β : Fin p → ℝ) :
    MemLp (fun z : ℝ × ℝ × (Fin p → ℝ) => B - σ * z.2.1 - ∑ u, β u * z.2.2 u) 2 (ptLaw p) := by
  have m1 : MemLp (fun q : ℝ × (Fin p → ℝ) => B - σ * q.1 - ∑ u, β u * q.2 u) 2
      ((gaussianReal 0 1).prod (Measure.pi fun _ => signCoin)) :=
    ((memLp_const B).sub (((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst).const_mul σ)).sub
      ((memLp_coins β).comp_measurePreserving measurePreserving_snd)
  exact m1.comp_measurePreserving measurePreserving_snd

lemma integrable_loss {F : ℝ × ℝ × (Fin p → ℝ) → Feat N × ℝ} (mF : Measurable F) (a : Par N 1) (B σ : ℝ) (β : Fin p → ℝ)
    (h : ∀ z, (F z).2 - OpenPrice.predict a (F z).1 = z.1 * (B - σ * z.2.1 - ∑ u, β u * z.2.2 u)) :
    Integrable (fun s : Feat N × ℝ => (s.2 - OpenPrice.predict a s.1) ^ 2) ((ptLaw p).map F) := by
  have ms : Measurable fun s : Feat N × ℝ => (s.2 - OpenPrice.predict a s.1) ^ 2 :=
    (measurable_snd.sub ((OpenPrice.measurable_predict a).comp measurable_fst)).pow_const 2
  refine (integrable_map_measure ms.aestronglyMeasurable mF.aemeasurable).2 ((memLp_pt B σ β).integrable_sq.congr ?_)
  have h1 : ∀ᵐ z ∂ptLaw p, z.1 = 1 ∨ z.1 = -1 :=
    (Measure.quasiMeasurePreserving_fst (μ := signCoin)
      (ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => signCoin))).ae signCoin_ae
  filter_upwards [h1] with z hz
  have hz' : z.1 ^ 2 = 1 := by rcases hz with e | e <;> rw [e] <;> norm_num
  show _ = ((F z).2 - OpenPrice.predict a (F z).1) ^ 2
  rw [h z, mul_pow, hz', one_mul]

/-- On the hard family the squared loss of every model is integrable. -/
theorem integrable_popH (ν σ : ℝ) (a : Par (p + q) 1) :
    Integrable (fun s : Feat (p + q) × ℝ => (s.2 - OpenPrice.predict a s.1) ^ 2) (popH p q ν σ) :=
  integrable_loss (measurable_ptH p q ν σ) a (1 - a none * ν) σ (fun u => ∏ l, a (some (Fin.castAdd q u, l))) fun z => by
    unfold ptH dat OpenPrice.predict
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero, mul_sub, Finset.mul_sum]
    rw [show ∑ u, (∏ l, a (some (Fin.castAdd q u, l))) * (z.1 * z.2.2 u)
      = ∑ u, z.1 * ((∏ l, a (some (Fin.castAdd q u, l))) * z.2.2 u) from Finset.sum_congr rfl fun u _ => by ring]
    ring

/-- On the easy family the squared loss of every model is integrable. -/
theorem integrable_popE (m σ d : ℝ) (a : Par (p + q) 1) :
    Integrable (fun s : Feat (p + q) × ℝ => (s.2 - OpenPrice.predict a s.1) ^ 2) (popE p q m σ d) :=
  integrable_loss (measurable_ptE p q m σ d) a m σ (fun u => (∏ l, a (some (Fin.natAdd p u, l))) * d) fun z => by
    unfold ptE dat OpenPrice.predict
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, mul_sub, Finset.mul_sum]
    rw [show ∑ u, (∏ l, a (some (Fin.natAdd p u, l))) * (z.1 * (d * z.2.2 u))
      = ∑ u, z.1 * ((∏ l, a (some (Fin.natAdd p u, l))) * d * z.2.2 u) from Finset.sum_congr rfl fun u _ => by ring]
    ring

end Risks

/-! ## All fold classifiers are accurate -/

section Accuracy
variable {K b : ℕ} {π : IPrm}

open Hard in
/-- Hard family: for many features all held-out residuals stay below `1`, uniformly over bounded counts, normal numbers and
locations. -/
lemma resid_hard (h1 : SolFacts) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ R R' : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ (ϑ : ℝ) (g : Pt K b → ℝ) (ζ : Fin p → Pt K b → ℝ), |ϑ| ≤ Λ → ‖g‖ ≤ R' → Good ζ → ‖cnt ζ‖ ≤ R →
      ∀ i, (π.outH ϑ g ζ).1 i < 1 := by
  have cC : IsCompact (Metric.closedBall (0 : Typ K b → ℝ) R ×ˢ Metric.closedBall (0 : Option (Pt K b) → ℝ) (max (Λ / π.τH) R')) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have at0 : ∀ (z : (Typ K b → ℝ) × (Option (Pt K b) → ℝ)) (i : Pt K b), ∀ᶠ q : ℝ × ((Typ K b → ℝ) × (Option (Pt K b) → ℝ)) in 𝓝 (0, z),
      -(q.1 * Zh π ((q.1, q.2.1), q.2.2) (some i)) < 1 - π.lam0 K b := fun z i => by
    have h' : ContinuousAt (fun q : ℝ × ((Typ K b → ℝ) × (Option (Pt K b) → ℝ)) => (((q.1, q.2.1), q.2.2) : VH K b)) (0, z) := by
      fun_prop
    have h : ContinuousAt (fun q : VH K b => Zh π q (some i)) ((0, z.1), z.2) := (Zh_smooth hπ z.1 z.2 (some i)).continuousAt
    have h'' : ContinuousAt (fun q : ℝ × ((Typ K b → ℝ) × (Option (Pt K b) → ℝ)) => Zh π ((q.1, q.2.1), q.2.2) (some i)) (0, z) :=
      ContinuousAt.comp (g := fun q : VH K b => Zh π q (some i))
        (f := fun q : ℝ × ((Typ K b → ℝ) × (Option (Pt K b) → ℝ)) => (((q.1, q.2.1), q.2.2) : VH K b)) (x := (0, z)) h h'
    have c : ContinuousAt (fun q : ℝ × ((Typ K b → ℝ) × (Option (Pt K b) → ℝ)) => -(q.1 * Zh π ((q.1, q.2.1), q.2.2) (some i))) (0, z) :=
      (continuousAt_fst.mul h'').neg
    have v0 : -((0 : ℝ) * Zh π ((0, z.1), z.2) (some i)) < 1 - π.lam0 K b := by
      rw [zero_mul, neg_zero]; exact sub_pos.2 (lam_lt hπ hK hb)
    exact c.eventually_lt continuousAt_const v0
  have ev := cC.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun e z => ∀ i : Pt K b, -(e * Zh π ((e, z.1), z.2) (some i)) < 1 - π.lam0 K b) fun z _ => eventually_all.2 (at0 z)
  filter_upwards [eps_tendsto.eventually ev, eventually_gt_atTop 0] with p h2 hp ϑ g ζ hϑ hg hζ hc i
  have hw : π.τH * wloc π ϑ g none = ϑ := mul_div_cancel₀ _ hπ.τH_pos.ne'
  have e := outH_eq h1 hπ hK hb hp hζ (wloc π ϑ g)
  rw [hw] at e
  have e' : π.outH ϑ g ζ = π.post p (Zh π ((eps p, cnt ζ), wloc π ϑ g)) := e
  have mw : wloc π ϑ g ∈ Metric.closedBall (0 : Option (Pt K b) → ℝ) (max (Λ / π.τH) R') := by
    have m0 : 0 ≤ max (Λ / π.τH) R' := ((norm_nonneg g).trans hg).trans (le_max_right _ _)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg m0]
    rintro (_ | j)
    · refine le_trans ?_ (le_max_left _ _)
      show |ϑ / π.τH| ≤ _
      rw [abs_div, abs_of_pos hπ.τH_pos]
      exact div_le_div_of_nonneg_right hϑ hπ.τH_pos.le
    · exact ((norm_le_pi_norm g j).trans hg).trans (le_max_right _ _)
  have h3 := h2 (cnt ζ, wloc π ϑ g) ⟨mem_closedBall_zero_iff.2 hc, mw⟩ i
  rw [e']
  show π.lam0 K b - eps p * Zh π ((eps p, cnt ζ), wloc π ϑ g) (some i) < 1
  have h4 : -(eps p * Zh π ((eps p, cnt ζ), wloc π ϑ g) (some i)) < 1 - π.lam0 K b := h3
  linarith

open Hard in
/-- Hard family: held-out points are rarely on the wrong side. -/
lemma wrong_hard (h1 : SolFacts) (h2 : FlowH) (hP : PatAll K b) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ → ∀ i : Pt K b,
      (sampleLaw K b (π.PH K b p ϑ)).real {x | (x i).2 * predTab (π.om p) x i.1 i ≤ 0} ≤ δ := by
  obtain ⟨p₁, hp₁⟩ := hP (δ / 3) (by linarith)
  obtain ⟨R, hR⟩ := good_counts hP (η := δ / 3) (by linarith)
  obtain ⟨R', hR'⟩ := exists_ball (stdG (Pt K b)) (η := δ / 3) (by linarith)
  obtain ⟨p₂, hp₂⟩ := eventually_atTop.1 (hR.and (resid_hard h1 hπ hK hb Λ R R'))
  refine ⟨p₁ + p₂ + 1, fun p hp ϑ hϑ i => ?_⟩
  obtain ⟨a1, a2⟩ := hp₂ p (by omega)
  have F := famH (b := b) h1 h2 hπ hK hb (show 1 ≤ p by omega) ϑ
  have h := F.wrong (hp₁ p (by omega)) i
  have mf : Measurable fun c : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => gd c.2 ((π.outH ϑ c.1 c.2).1 : Pt K b → ℝ) := by
    have e : (fun c : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => gd c.2 ((π.outH ϑ c.1 c.2).1 : Pt K b → ℝ))
        = fun c => (gd c.2 (π.outH ϑ c.1 c.2)).1 := funext fun c => gd_fst _ _
    rw [e]; exact measurable_fst.comp F.mout
  have s : ((drawI K b p).map fun c => gd c.2 ((π.outH ϑ c.1 c.2).1 : Pt K b → ℝ)).real {v | 1 ≤ v i} ≤ δ / 3 + δ / 3 := by
    rw [map_measureReal_apply mf (measurableSet_le measurable_const (measurable_pi_apply i))]
    have sub : (fun c : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => gd c.2 ((π.outH ϑ c.1 c.2).1 : Pt K b → ℝ)) ⁻¹' {v | 1 ≤ v i}
        ⊆ (Metric.closedBall 0 R')ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ ({ζ | Good ζ} ∩ cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ := by
      rintro ⟨g, ζ⟩ hc
      by_contra hn
      rw [Set.mem_union, not_or] at hn
      have b1 : g ∈ Metric.closedBall (0 : Pt K b → ℝ) R' := by
        by_contra h'; exact hn.1 ⟨h', Set.mem_univ _⟩
      have b2 : ζ ∈ {ζ | Good ζ} ∩ cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R := by
        by_contra h'; exact hn.2 ⟨Set.mem_univ _, h'⟩
      have hc' : 1 ≤ gd ζ ((π.outH ϑ g ζ).1 : Pt K b → ℝ) i := hc
      rw [gd_good b2.1] at hc'
      exact absurd hc' (not_le.2 (a2 ϑ g ζ hϑ (mem_closedBall_zero_iff.1 b1) b2.1 (mem_closedBall_zero_iff.1 b2.2) i))
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    unfold drawI
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ]
    linarith
  exact h.trans (by linarith)

/-- **All fold classifiers are accurate** on both families for many features. -/
theorem accurate (h1 : SolFacts) (h2 : FlowH) (h3 : FlowE) (hP : PatAll K b) (hT : TabE π K b) (hπ : π.Valid K b) (hK : 2 ≤ K)
    (hb : 1 ≤ b) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      1 - ε ≤ (sampleLaw K b (π.PE K b p ϑ)).real {x | ∀ k,
        1 - ε ≤ (π.PE K b p ϑ).real {s | 0 < s.2 * OpenPrice.predict (fitInf (π.om p) (trainSet x k)) s.1}} ∧
      1 - ε ≤ (sampleLaw K b (π.PH K b p ϑ)).real {x | ∀ k,
        1 - ε ≤ (π.PH K b p ϑ).real {s | 0 < s.2 * OpenPrice.predict (fitInf (π.om p) (trainSet x k)) s.1}} := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hδ : 0 < ε ^ 2 / K := by positivity
  obtain ⟨p₁, H1⟩ := wrong_easy h1 h3 hP hT hπ hK hb Λ hδ
  obtain ⟨p₂, H2⟩ := wrong_hard h1 h2 hP hπ hK hb Λ hδ
  refine ⟨p₁ + p₂, fun p hp ϑ hϑ => ⟨?_, ?_⟩⟩
  · have : IsProbabilityMeasure (π.PE K b p ϑ) := by unfold IPrm.PE; infer_instance
    exact acc_of_table (by omega) hb _ _ hε (H1 p (by omega) ϑ hϑ)
  · have : IsProbabilityMeasure (π.PH K b p ϑ) := by unfold IPrm.PH; infer_instance
    exact acc_of_table (by omega) hb _ _ hε (H2 p (by omega) ϑ hϑ)

end Accuracy

/-! ## From the written-out equations to the definitions of the library -/

section Dictionary
variable {K b N : ℕ} {ω : ℝ} {f : Par N 1 → Feat N → ℝ} {Tr : (Pt K b → Feat N × ℝ) → Fin K → Par N 1 → ℝ}
  {γ : (Pt K b → Feat N × ℝ) → Fin K → ℝ → Par N 1} {θ : (Pt K b → Feat N × ℝ) → Fin K → Par N 1}

/-- The public starting point, coordinate by coordinate. -/
lemma start_iff {ϑ : Par N 1} :
    ϑ = start N (fun _ => ω) ↔ ϑ none = 0 ∧ ∀ u, ϑ (some (u, 0)) = 0 ∧ ϑ (some (u, 1)) = ω := by
  constructor
  · rintro rfl; exact ⟨rfl, fun u => ⟨rfl, rfl⟩⟩
  · rintro ⟨h0, h1⟩
    ext i
    rcases i with _ | ⟨u, l⟩
    · rw [h0]; rfl
    · refine Fin.cases ?_ (fun l => ?_) l
      · rw [(h1 u).1]; rfl
      · obtain rfl : l = 0 := Subsingleton.elim _ _
        exact (h1 u).2

/-- Predictor and training loss. -/
lemma dict_loss (hK : 1 ≤ K)
    (hf : ∀ (ϑ : Par N 1) (x : Feat N), f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, ϑ (some (u, 0)) * ϑ (some (u, 1)) * x.2.2 u)
    (hTr : ∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
      / (((K : ℝ) - 1) * b)) :
    f = OpenPrice.predict ∧ Tr = fun x k => OpenPrice.trainLoss (trainSet x k) := by
  have hKr : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by
    rw [Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one]
  have ef : f = OpenPrice.predict := funext fun ϑ => funext fun x => by
    rw [hf]; unfold OpenPrice.predict
    exact congrArg _ (Finset.sum_congr rfl fun u _ => congrArg (· * x.2.2 u)
      (Fin.prod_univ_two fun l : Fin 2 => ϑ (some (u, l))).symm)
  refine ⟨ef, funext fun x => funext fun k => funext fun ϑ => ?_⟩
  unfold OpenPrice.trainLoss
  rw [hTr, OpenPrice.card_trainSet', hKr, ef]
  unfold trainSet
  rw [Multiset.map_map]
  rfl

/-- Curves and models that satisfy the written-out equations of training are the gradient flows and the trained models of the
library. -/
lemma dict_fit (hγ0 : ∀ x k, γ x k 0 none = 0 ∧ ∀ u, γ x k 0 (some (u, 0)) = 0 ∧ γ x k 0 (some (u, 1)) = ω)
    (hγ : ∀ x k (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (γ x k) (-gradient (OpenPrice.trainLoss (trainSet x k)) (γ x k t)) (Set.Ici 0) t)
    (h1 : ∀ x k, (∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → Tendsto (γ x k) atTop (𝓝 (θ x k)))
    (h0 : ∀ x k, (¬ ∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → θ x k = γ x k 0) :
    (∀ x k, IsFlow ω (trainSet x k) (γ x k)) ∧ θ = fun x k => fitInf ω (trainSet x k) := by
  have fl : ∀ x k, IsFlow ω (trainSet x k) (γ x k) := fun x k => ⟨start_iff.2 (hγ0 x k), hγ x k⟩
  refine ⟨fl, funext fun x => funext fun k => ?_⟩
  by_cases h : ∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)
  · have a := (FlowAll.trained_iff (fl x k) _).2 (h1 x k h)
    exact (Fit.fitInf_eq a fun ϑ hϑ => trained_unique hϑ a).symm
  · have h' : ¬ ∃ ϑ, Trained ω (trainSet x k) ϑ := by simpa only [FlowAll.trained_iff (fl x k)] using h
    rw [h0 x k h, (fl x k).1]
    unfold fitInf
    rw [dite_eq_right h']

/-- `AllFit` says: the gradient flow of every fold converges to the trained model, and the training error there is `0`. -/
lemma allFit_flow (fl : ∀ x k, IsFlow ω (trainSet x k) (γ x k)) (x : Pt K b → Feat N × ℝ) :
    AllFit ω x ↔ ∀ k, Tendsto (γ x k) atTop (𝓝 (fitInf ω (trainSet x k))) ∧
      OpenPrice.trainLoss (trainSet x k) (fitInf ω (trainSet x k)) = 0 := by
  refine allFit_fitInf.trans (forall_congr' fun k => and_congr_left' ⟨?_, fun h => ⟨_, (FlowAll.trained_iff (fl x k) _).2 h⟩⟩)
  rintro ⟨ϑ, h⟩
  rw [Fit.fitInf_eq h fun ϑ' h' => trained_unique h' h]
  exact (FlowAll.trained_iff (fl x k) _).1 h

end Dictionary

/-- **Training to zero error, every definition written out.** `z` is the normal quantile and
`r = κ cosh((K-2)κ/(K-1)) / sinh κ`. The model has two layers and is trained by gradient flow on the average squared loss until
convergence. The analyst sees all labels and the whole table `g x k i` of the predictions of all `K` models at all `n = K b`
data points. The interval with multiplier `t` is `m x ± t √(v x / n)`, where `m x` is the average of the held-out losses and
`v x` the average of the sample variances inside the folds; its length is `2 t √(v x / n)`.

By (v) and (vi) the smallest worst-case expected length on the easy family of a set that is valid there is `W`, up to a factor
`1 ± ε`. By (iii) and (v) it is `√(1 + r) W`, up to `± ε W`, if the set has to be valid on the hard family as well. So in the limit
the price of validity on both families is exactly the factor `√(1 + r)`. -/
theorem open_interp_spelled.{w} (K : ℕ) (κ α ε z r : ℝ) (hK : 3 ≤ K) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hr : r = κ * Real.cosh (((K : ℝ) - 2) / ((K : ℝ) - 1) * κ) / Real.sinh κ) :
    ∃ (δ : ℝ) (b₀ : ℕ), 0 < δ ∧ ∀ b : ℕ, b₀ ≤ b → ∃ (Λ : ℝ) (p₀ : ℕ), 0 < Λ ∧ ∀ p : ℕ, p₀ ≤ p →
    -- the scale of a public starting point, a number `W`, and two families of laws of a pair (features, label)
    ∃ (ω W : ℝ) (PE PH : ℝ → Measure ((ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ)), 0 < ω ∧ 0 < W ∧
      -- labels are fair coins; on the hard family the base score `x₀` is independent of the label
      (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
        (PE ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map (fun s => (s.1.1, s.2)) = ((PH ϑ).map fun s => s.1.1).prod
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1))) ∧
    ∀ (f : EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)) → ℝ × ℝ × (Fin (p + p ^ 2) → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)) → ℝ)
      (γ : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → ℝ → EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)))
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)))
      (g : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → Fin K × Fin b → ℝ)
      (e : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (m v : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → ℝ),
      -- the predictor `x₀ + c x' + ∑ᵤ a_u w_u x_u`: `c` is the coordinate `none`, `a_u` is `(u, 0)`, `w_u` is `(u, 1)`
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, ϑ (some (u, 0)) * ϑ (some (u, 1)) * x.2.2 u) →
      -- training loss of fold `k`: average squared loss on the other folds
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- `γ x k`: gradient flow of this loss from the public starting point `c = 0`, `a = 0`, `w = ω`
      (∀ x k, γ x k 0 none = 0 ∧ ∀ u, γ x k 0 (some (u, 0)) = 0 ∧ γ x k 0 (some (u, 1)) = ω) →
      (∀ x k (t : ℝ), 0 ≤ t → HasDerivWithinAt (γ x k) (-gradient (Tr x k) (γ x k t)) (Set.Ici 0) t) →
      -- the trained model of fold `k` is the limit of the flow (the starting point if there is no limit)
      (∀ x k, (∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → Tendsto (γ x k) atTop (𝓝 (θ x k))) →
      (∀ x k, (¬ ∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → θ x k = γ x k 0) →
      -- all predictions of all models, held-out losses, their average, and the variance estimate
      (∀ x k i, g x k i = f (θ x k) (x i).1) → (∀ x i, e x i = ((x i).2 - g x i.1 i) ^ 2) →
      (∀ x, m x = (∑ i, e x i) / ((K : ℝ) * b)) →
      (∀ x, v x = (∑ k : Fin K, ∑ i : Fin b, (e x (k, i) - (∑ j : Fin b, e x (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))) →
      -- risk of the model of fold `k`; the target is the average of the `K` risks
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k) s.1) ^ 2 ∂P) → (∀ P x, T P x = (∑ k, R P x k) / K) →
      -- trained models, targets and the event of (0) are measurable, so every event below is; the risks are true integrals
      (Measurable θ ∧ MeasurableSet {x | ∀ k, Tendsto (γ x k) atTop (𝓝 (θ x k)) ∧ Tr x k (θ x k) = 0} ∧
        (∀ ϑ, Measurable (T (PE ϑ)) ∧ Measurable (T (PH ϑ))) ∧
        (∀ ϑ k, Measurable (fun x => (PE ϑ).real {s | 0 < s.2 * f (θ x k) s.1}) ∧
          Measurable fun x => (PH ϑ).real {s | 0 < s.2 * f (θ x k) s.1}) ∧
        ∀ ϑ a, Integrable (fun s => (s.2 - f a s.1) ^ 2) (PE ϑ) ∧ Integrable (fun s => (s.2 - f a s.1) ^ 2) (PH ϑ)) ∧
      (∀ ϑ, |ϑ| ≤ Λ →
        -- (0) with probability `≥ 1 - ε` training converges on all `K` training sets, to a model with training error `0`
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | ∀ k, Tendsto (γ x k) atTop (𝓝 (θ x k)) ∧ Tr x k (θ x k) = 0} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | ∀ k, Tendsto (γ x k) atTop (𝓝 (θ x k)) ∧ Tr x k (θ x k) = 0} ∧
        -- with probability `≥ 1 - ε` all `K` trained classifiers `sign f` have accuracy `≥ 1 - ε` at a new point
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | ∀ k, 1 - ε ≤ (PE ϑ).real {s | 0 < s.2 * f (θ x k) s.1}} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real {x | ∀ k, 1 - ε ≤ (PH ϑ).real {s | 0 < s.2 * f (θ x k) s.1}} ∧
        -- (i) the usual interval is right on the easy family, and its length is close to `W`
        |(Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))} - (1 - α)| ≤ ε ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | |2 * z * √(v x / ((K : ℝ) * b)) - W| ≤ ε * W} ∧
        -- (ii) it covers too rarely on the hard family
        |(Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))}
          - (2 * (gaussianReal 0 1).real (Set.Iic (z / √(1 + r))) - 1)| ≤ ε ∧
        -- (iv) the factor `√(1 + r)` is enough on both families, up to `ε` in the coverage
        1 - α - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ √(1 + r) * z * √(v x / ((K : ℝ) * b))} ∧
        1 - α - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ √(1 + r) * z * √(v x / ((K : ℝ) * b))} ∧
        -- (v) cut the usual interval off at the length `W`: the factor `1 + ε` is enough on the easy family, the factor
        -- `√(1 + r) + ε` on both. These intervals are never longer than `(1 + ε) W` and `(√(1 + r) + ε) W`
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ (1 + ε) * min (z * √(v x / ((K : ℝ) * b))) (W / 2)} ∧
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ (√(1 + r) + ε) * min (z * √(v x / ((K : ℝ) * b))) (W / 2)} ∧
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ (√(1 + r) + ε) * min (z * √(v x / ((K : ℝ) * b))) (W / 2)}) ∧
      -- every confidence set computed from all labels, all `K × n` predictions and an independent seed pays: (iii) if it is valid
      -- on the hard family, up to the tolerance `δ`, it has at least the expected length `(√(1 + r) - ε) W` somewhere on the easy
      -- family; (vi) if it is valid on the easy family, up to `δ`, it has at least the expected length `(1 - ε) W` there
      ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set (((Fin K × Fin b → ℝ) × (Fin K → Fin K × Fin b → ℝ) × 𝒰) × ℝ)), MeasurableSet S →
        ((∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PH ϑ).prod ν).real
            {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PH ϑ) w.1) ∈ S}) →
          ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + r) - ε) * W)
            ≤ ∫⁻ w, volume {y : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), y) ∈ S}
                ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) ∧
        ((∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν).real
            {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PE ϑ) w.1) ∈ S}) →
          ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((1 - ε) * W)
            ≤ ∫⁻ w, volume {y : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), y) ∈ S}
                ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) := by
  obtain rfl : r = rK K κ := hr
  obtain rfl := eq_zq hα hα1 hz
  obtain ⟨δ, b₀, hδ, H⟩ := open_interp_explicit.{w} K κ α ε hK hκ hα hα1 hε
  refine ⟨δ, b₀, hδ, fun b hb => ?_⟩
  obtain ⟨hb1, π, Λ, p₀, hπ, hΛ, H1⟩ := H b hb
  obtain ⟨p₁, H2⟩ := accurate solFacts flowH flowE (patAll K b) (tabE solFacts hK hb1 hπ) hπ (by omega) hb1 Λ hε
  refine ⟨Λ, p₀ + p₁, hΛ, fun p hp => ?_⟩
  obtain ⟨-, hω, hW, h1, h2, h3⟩ := H1 p (by omega)
  refine ⟨π.om p, usualW π K b p (zq (α / 2)), π.PE K b p, π.PH K b p, hω, hW, h1, ?_⟩
  intro f Tr γ θ g e m v R T hf hTr hγ0 hγ hθ hθ' hg he hm hv hR hT
  obtain ⟨rfl, rfl⟩ := dict_loss (by omega) hf hTr
  obtain ⟨fl, rfl⟩ := dict_fit hγ0 hγ hθ hθ'
  obtain rfl : g = predTab (π.om p) := funext fun x => funext fun k => funext fun i => hg x k i
  have ee : ∀ x, e x = lossTable (flowRule _ (π.om p)) x := fun x => funext fun i => he x i
  have em : ∀ x, m x = Rhat (lossTable (flowRule _ (π.om p)) x) := fun x => by rw [hm, ee]; rfl
  have ev : ∀ x, v x = Dhat (lossTable (flowRule _ (π.om p)) x) := fun x => by rw [hv]; simp only [ee]; rfl
  have eT : ∀ P, T P = Rbar (flowRule _ (π.om p)) P := fun P => funext fun x => by rw [hT]; simp only [hR]; rfl
  have w1 : ∀ (t : ℝ) (x : Pt K b → Feat (p + p ^ 2) × ℝ),
      widC (π.om p) t x / 2 = t * √(Dhat (lossTable (flowRule _ (π.om p)) x) / ((K : ℝ) * b)) := fun t x => by unfold widC; ring
  have w2 : ∀ (t : ℝ) (x : Pt K b → Feat (p + p ^ 2) × ℝ),
      widC (π.om p) t x = 2 * t * √(Dhat (lossTable (flowRule _ (π.om p)) x) / ((K : ℝ) * b)) := fun t x => by unfold widC; ring
  have w3 : ∀ (c : ℝ) (x : Pt K b → Feat (p + p ^ 2) × ℝ), c * min (widC (π.om p) (zq (α / 2)) x) (usualW π K b p (zq (α / 2))) / 2
      = c * min (zq (α / 2) * √(Dhat (lossTable (flowRule _ (π.om p)) x) / ((K : ℝ) * b))) (usualW π K b p (zq (α / 2)) / 2) :=
    fun c x => by rw [mul_div_assoc, ← w1, min_div_div_right (by norm_num)]
  have ea := fun x => allFit_flow (K := K) (b := b) fl x
  have mA := measurableSet_allFit (K := K) (b := b) (N := p + p ^ 2) (π.om p)
  simp only [ea] at mA
  simp only [em, ev, eT]
  refine ⟨⟨Measurable.of_eval fun k => (FlowAll.measurable_fit _ k).2, mA, fun ϑ => ?_, fun ϑ k => ?_, fun ϑ a =>
    ⟨integrable_popE _ _ _ _, integrable_popH _ _ _⟩⟩, fun ϑ hϑ => ?_, h3⟩
  · obtain ⟨i1, i2, -⟩ := h1 ϑ
    exact ⟨measurable_Rbar _ _, measurable_Rbar _ _⟩
  · obtain ⟨i1, i2, -⟩ := h1 ϑ
    exact ⟨measurable_acc _ _ k, measurable_acc _ _ k⟩
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, a8, a9, a10⟩ := h2 ϑ hϑ
    simp only [w1] at a3 a5 a6 a7
    simp only [w3] at a8 a9 a10
    simp only [w2] at a4
    simp only [ea] at a1 a2
    obtain ⟨c1, c2⟩ := H2 p (by omega) ϑ hϑ
    exact ⟨a1, a2, c1, c2, a3, a4, a5, a6, a7, a8, a9, a10⟩

/-- **The objects of the theorem exist**, for every number of folds, fold size, number of features and scale of the starting
point. The curves `γ x k` exist because every gradient flow of the training loss exists for all times
(`FlowAll.exists_flow`), and they are unique (`FlowAll.flow_unique`); the other equations define their left-hand sides one after
the other. -/
theorem interp_objects (K b N : ℕ) (ω : ℝ) :
    ∃ (f : EuclideanSpace ℝ (Option (Fin N × Fin 2)) → ℝ × ℝ × (Fin N → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin N × Fin 2)) → ℝ)
      (γ : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K → ℝ → EuclideanSpace ℝ (Option (Fin N × Fin 2)))
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin N × Fin 2)))
      (g : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K → Fin K × Fin b → ℝ)
      (e : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (m v : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin N → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin N → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → ℝ),
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, ϑ (some (u, 0)) * ϑ (some (u, 1)) * x.2.2 u) ∧
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) ∧
      (∀ x k, γ x k 0 none = 0 ∧ ∀ u, γ x k 0 (some (u, 0)) = 0 ∧ γ x k 0 (some (u, 1)) = ω) ∧
      (∀ x k (t : ℝ), 0 ≤ t → HasDerivWithinAt (γ x k) (-gradient (Tr x k) (γ x k t)) (Set.Ici 0) t) ∧
      (∀ x k, (∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → Tendsto (γ x k) atTop (𝓝 (θ x k))) ∧
      (∀ x k, (¬ ∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → θ x k = γ x k 0) ∧
      (∀ x k i, g x k i = f (θ x k) (x i).1) ∧ (∀ x i, e x i = ((x i).2 - g x i.1 i) ^ 2) ∧
      (∀ x, m x = (∑ i, e x i) / ((K : ℝ) * b)) ∧
      (∀ x, v x = (∑ k : Fin K, ∑ i : Fin b, (e x (k, i) - (∑ j : Fin b, e x (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))) ∧
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k) s.1) ^ 2 ∂P) ∧ ∀ P x, T P x = (∑ k, R P x k) / K := by
  classical
  let f : Par N 1 → Feat N → ℝ := fun ϑ x => x.1 + ϑ none * x.2.1 + ∑ u, ϑ (some (u, 0)) * ϑ (some (u, 1)) * x.2.2 u
  let Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) → Fin K → Par N 1 → ℝ := fun x k ϑ =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2) / (((K : ℝ) - 1) * b)
  have hex : ∀ (x : Fin K × Fin b → (ℝ × ℝ × (Fin N → ℝ)) × ℝ) (k : Fin K), ∃ γ : ℝ → Par N 1,
      (γ 0 none = 0 ∧ ∀ u, γ 0 (some (u, 0)) = 0 ∧ γ 0 (some (u, 1)) = ω) ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (-gradient (Tr x k) (γ t)) (Set.Ici 0) t := fun x k => by
    obtain ⟨γ, h1, h2⟩ := FlowAll.exists_flow ω (trainSet x k)
    have e : Tr = fun x k => OpenPrice.trainLoss (trainSet x k) := (dict_loss k.pos (fun _ _ => rfl) fun _ _ _ => rfl).2
    rw [e]
    exact ⟨γ, start_iff.1 h1, h2⟩
  choose γ g0 g1 using hex
  refine ⟨f, Tr, γ, fun x k => if h : ∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ) then h.choose else γ x k 0, _, _, _, _, _, _,
    fun _ _ => rfl, fun _ _ _ => rfl, g0, g1, fun x k h => ?_, fun x k h => ?_, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · beta_reduce; rw [dite_eq_left h]; exact h.choose_spec
  · beta_reduce; rw [dite_eq_right h]

/-! ## How large the factor is -/

/-- With `κ = K - 1` the number `r` of the theorem is at least `(K - 1) / e`: the factor `√(1 + r)` grows without bound with
the number of folds. -/
theorem rK_folds (K : ℕ) (hK : 3 ≤ K) :
    ((K : ℝ) - 1) / Real.exp 1
      ≤ ((K : ℝ) - 1) * Real.cosh (((K : ℝ) - 2) / ((K : ℝ) - 1) * ((K : ℝ) - 1)) / Real.sinh ((K : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have k1 : 0 < (K : ℝ) - 1 := by linarith
  have hs : 0 < Real.sinh ((K : ℝ) - 1) := Real.sinh_pos_iff.2 k1
  rw [div_mul_cancel₀ _ k1.ne', mul_div_assoc, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ k1.le
  rw [le_div_iff₀ hs, ← Real.exp_neg, Real.sinh_eq, Real.cosh_eq]
  have e1 : Real.exp (-1) * Real.exp ((K : ℝ) - 1) = Real.exp ((K : ℝ) - 2) := by rw [← Real.exp_add]; congr 1; ring
  have e2 := Real.exp_pos (-((K : ℝ) - 2))
  have e3 := mul_pos (Real.exp_pos (-1)) (Real.exp_pos (-((K : ℝ) - 1)))
  nlinarith

/-- Ten folds, `κ = 9`: the factor is above `2.07`. -/
theorem rK_ten_folds : (2.07 : ℝ) < √(1 + 9 * Real.cosh ((10 - 2) / (10 - 1) * 9) / Real.sinh 9) := by
  have h := rK_folds 10 (by norm_num)
  push_cast at h
  rw [show (10 : ℝ) - 1 = 9 by norm_num] at h ⊢
  have h2 : (3.31 : ℝ) ≤ 9 / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Five folds, `κ = 4`: the factor is above `1.57`. -/
theorem rK_five_folds : (1.57 : ℝ) < √(1 + 4 * Real.cosh ((5 - 2) / (5 - 1) * 4) / Real.sinh 4) := by
  have h := rK_folds 5 (by norm_num)
  push_cast at h
  rw [show (5 : ℝ) - 1 = 4 by norm_num] at h ⊢
  have h2 : (1.47 : ℝ) ≤ 4 / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

end OpenInterp
