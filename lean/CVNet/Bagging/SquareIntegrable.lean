import CVNet.Bagging.RandomForest
import CVNet.Bagging.DominatedLimit
/-! # Square integrable losses

The variance identity and the bias bound need no bound on the loss. It is enough that the loss at a new point is square integrable, for the `K` fold models and for
the models with one training point deleted (`CVArray.SqInt`). Proof: cut the loss to `[-n, n]` (`CVArray.cap`), use the statements for bounded losses, and let `n → ∞` by
dominated convergence. This holds for every learner (`CVArray.identity_of_sqInt`, `CVArray.bias_of_sqInt`) and so for every random forest (`random_forest_exact`). -/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace CVNet
universe u v w

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The same procedure with its loss cut to `[-M, M]`. -/
noncomputable def cap (A : CVArray Z K b) (M : ℝ) : CVArray Z K b where
  φ x k B ζ := max (-M) (min M (A.φ x k B ζ))
  reads k B B' x x' hB hx := by
    funext ζ
    rw [A.reads k B B' x x' hB hx]
  meas k B := measurable_const.max (measurable_const.min (A.meas k B))

/-- The loss at a new point is square integrable, for the `K` fold models and for the models with one training point deleted. -/
def SqInt (A : CVArray Z K b) (P : Measure Z) : Prop :=
  ∀ (k : Fin K) (B : Finset (Pt K b)), B.card ≤ 1 → MemLp (fun q : (Pt K b → Z) × Z => A.φ q.1 k B q.2) 2 ((sampleLaw K b P).prod P)

variable {A : CVArray Z K b} {P : Measure Z}

theorem abs_cap_le (A : CVArray Z K b) (n : ℕ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : |(A.cap n).φ x k B ζ| ≤ (n : ℝ) :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (min_le_left _ _)⟩

variable [IsProbabilityMeasure P]

/-- A sufficient condition: the loss is dominated by a square integrable function of the test point. -/
theorem sqInt_of_le {g : Z → ℝ} (hg : MemLp g 2 P) (h : ∀ x k (B : Finset (Pt K b)) ζ, |A.φ x k B ζ| ≤ g ζ) : A.SqInt P := fun k B _ =>
  (hg.comp_snd (sampleLaw K b P)).of_le (A.meas k B).aestronglyMeasurable (ae_of_all _ fun q => (h q.1 k B q.2).trans (le_abs_self _))

section Limits
variable (h : A.SqInt P)
include h

omit [IsProbabilityMeasure P] in
theorem lim_phi (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    DomLim 2 ((sampleLaw K b P).prod P) (fun n q => (A.cap n).φ q.1 k B q.2) fun q => A.φ q.1 k B q.2 where
  meas n := ((A.cap n).meas k B).aestronglyMeasurable
  lim := ae_of_all _ fun _ => tendsto_cut _
  bound := ⟨fun q => ‖A.φ q.1 k B q.2‖, (h k B hB).norm, ae_of_all _ fun _ n => abs_cut_le (Nat.cast_nonneg n) _⟩

theorem memLp_loss (p : Pt K b) {B : Finset (Pt K b)} (hB : B.card ≤ 1) : MemLp (fun x => A.loss x p B) 2 (sampleLaw K b P) := by
  have hm : Measurable fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2 := measurable_update'
  have h0 : (((sampleLaw K b P).prod P).map fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2) = sampleLaw K b P := map_update_pi P p
  rw [← h0, memLp_map_measure_iff (A.measurable_loss p B).aestronglyMeasurable hm.aemeasurable]
  refine (memLp_congr_ae (ae_of_all _ fun q => ?_)).2 (h p.1 B hB)
  show A.loss (Function.update q.1 p q.2) p B = _
  unfold loss
  rw [A.phi_update q.1 p.1 B p q.2 (Or.inl rfl), Function.update_self]

theorem lim_loss (p : Pt K b) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).loss x p B) fun x => A.loss x p B where
  meas n := ((A.cap n).measurable_loss p B).aestronglyMeasurable
  lim := ae_of_all _ fun _ => tendsto_cut _
  bound := ⟨fun x => ‖A.loss x p B‖, (memLp_loss h p hB).norm, ae_of_all _ fun _ n => abs_cut_le (Nat.cast_nonneg n) _⟩

theorem lim_risk (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).risk P x k B) fun x => A.risk P x k B := by
  have hi := (h k B hB).integrable_sq
  have hs : ∀ (A' : CVArray Z K b) x, Measurable fun ζ => A'.φ x k B ζ := fun A' x => (A'.meas k B).comp measurable_prodMk_left
  have ha : ∀ᵐ x ∂sampleLaw K b P, MemLp (fun ζ => A.φ x k B ζ) 2 P := by
    filter_upwards [hi.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq (hs A x).aestronglyMeasurable).2 hx
  refine ⟨fun n => ((A.cap n).measurable_risk P k B).aestronglyMeasurable, ?_, fun x => √(∫ ζ, A.φ x k B ζ ^ 2 ∂P), ?_, ?_⟩
  · filter_upwards [ha] with x hx
    exact tendsto_integral_of_dominated_convergence (fun ζ => ‖A.φ x k B ζ‖) (fun n => (hs (A.cap n) x).aestronglyMeasurable)
      (hx.integrable one_le_two).norm (fun n => ae_of_all _ fun ζ => abs_cut_le (Nat.cast_nonneg n) _) (ae_of_all _ fun ζ => tendsto_cut _)
  · have hI : Integrable (fun x => ∫ ζ, A.φ x k B ζ ^ 2 ∂P) (sampleLaw K b P) := hi.integral_prod_left
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hI.1)).2 (hI.congr (ae_of_all _ fun x => ?_))
    exact (Real.sq_sqrt (integral_nonneg fun ζ => sq_nonneg _)).symm
  · filter_upwards [ha] with x hx n
    exact abs_integral_le_sqrt (hx.of_le (hs (A.cap n) x).aestronglyMeasurable (ae_of_all _ fun ζ => abs_cut_le (Nat.cast_nonneg n) _)) hx.integrable_sq
      fun ζ => abs_cut_le (Nat.cast_nonneg n) _

theorem lim_J (p : Pt K b) {B : Finset (Pt K b)} (hB : B.card ≤ 1) : DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).J P x p B) fun x => A.J P x p B :=
  (lim_loss h p hB).sub (lim_risk h p.1 hB)

theorem lim_Delta (p q : Pt K b) : DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).Delta P x p q) fun x => A.Delta P x p q :=
  DomLim.ite _ fun _ => (lim_J h p (by simp)).sub (lim_J h p (by simp))

theorem lim_delTable (p q : Pt K b) : DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).delTable x p q) fun x => A.delTable x p q :=
  DomLim.ite _ fun _ => (lim_loss h p (by simp)).sub (lim_loss h p (by simp))

theorem lim_err : DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).Rhat x - (A.cap n).Rbar P x) fun x => A.Rhat x - A.Rbar P x :=
  ((DomLim.sum univ fun p _ => lim_loss h p (by simp)).div_const _).sub ((DomLim.sum univ fun k _ => lim_risk h k (by simp)).div_const _)

omit [IsProbabilityMeasure P] h in
theorem lim_Qform {μ : Measure (Pt K b → Z)} {T : ℕ → (Pt K b → Z) → Pt K b → Pt K b → ℝ} {T' : (Pt K b → Z) → Pt K b → Pt K b → ℝ}
    (hT : ∀ p q, DomLim 2 μ (fun n x => T n x p q) fun x => T' x p q) : DomLim 1 μ (fun n x => Qform (T n x)) fun x => Qform (T' x) :=
  (DomLim.sum univ fun p _ => DomLim.sum univ fun q _ => DomLim.ite _ fun _ => (hT p q).mul (hT q p)).div_const _

theorem lim_Dhat : DomLim 1 (sampleLaw K b P) (fun n x => (A.cap n).Dhat x) fun x => A.Dhat x := by
  have h1 : ∀ (k : Fin K) (i : Fin b), DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).loss x (k, i) ∅) fun x => A.loss x (k, i) ∅ := fun k i => lim_loss h (k, i) (by simp)
  have h2 : ∀ (k : Fin K) (i : Fin b), DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).loss x (k, i) ∅ - (∑ u : Fin b, (A.cap n).loss x (k, u) ∅) / b)
      fun x => A.loss x (k, i) ∅ - (∑ u : Fin b, A.loss x (k, u) ∅) / b := fun k i => (h1 k i).sub ((DomLim.sum univ fun u _ => h1 k u).div_const _)
  have h3 : ∀ k : Fin K, DomLim 1 (sampleLaw K b P)
      (fun n x => (∑ i : Fin b, ((A.cap n).loss x (k, i) ∅ - (∑ u : Fin b, (A.cap n).loss x (k, u) ∅) / b) ^ 2) / ((b : ℝ) - 1))
      fun x => (∑ i : Fin b, (A.loss x (k, i) ∅ - (∑ u : Fin b, A.loss x (k, u) ∅) / b) ^ 2) / ((b : ℝ) - 1) := fun k =>
    (DomLim.sum univ fun i _ => (h2 k i).sq).div_const _
  exact (DomLim.sum univ fun k _ => h3 k).div_const _

theorem lim_center (p q : Pt K b) :
    DomLim 2 (sampleLaw K b P) (fun n x => center ((A.cap n).delTable x) p q) fun x => center (A.delTable x) p q :=
  (lim_delTable h p q).sub ((DomLim.sum _ fun u _ => lim_delTable h (p.1, u) q).div_const _)

theorem lim_Vhat : DomLim 1 (sampleLaw K b P) (fun n x => (A.cap n).Vhat x) fun x => A.Vhat x := by
  have h1 : DomLim 1 (sampleLaw K b P) (fun n x => Qform (center ((A.cap n).delTable x))) fun x => Qform (center (A.delTable x)) := lim_Qform (lim_center h)
  exact (lim_Dhat h).add h1

theorem tendsto_s2 : Tendsto (fun n : ℕ => (A.cap n).s2 P) atTop (𝓝 (A.s2 P)) := by
  have h1 : Tendsto (fun n : ℕ => ∫ x, ((A.cap n).Rhat x - (A.cap n).Rbar P x) ^ 2 ∂sampleLaw K b P) atTop
      (𝓝 (∫ x, (A.Rhat x - A.Rbar P x) ^ 2 ∂sampleLaw K b P)) := (lim_err h).sq.tendsto
  exact h1.const_mul ((K : ℝ) * b)

theorem tendsto_condVar (k : Fin K) :
    Tendsto (fun n : ℕ => ∫ x, (A.cap n).condVar P x k ∅ ∂sampleLaw K b P) atTop (𝓝 (∫ x, A.condVar P x k ∅ ∂sampleLaw K b P)) := by
  have h1 : DomLim 2 ((sampleLaw K b P).prod P) (fun n q => (A.cap n).φ q.1 k ∅ q.2) fun q => A.φ q.1 k ∅ q.2 := lim_phi h k (by simp)
  have h2 : DomLim 2 (sampleLaw K b P) (fun n x => (A.cap n).risk P x k ∅) fun x => A.risk P x k ∅ := lim_risk h k (by simp)
  have h3 : DomLim 2 ((sampleLaw K b P).prod P) (fun n q => (A.cap n).risk P q.1 k ∅) fun q => A.risk P q.1 k ∅ := h2.comp_fst P
  have hD : DomLim 1 ((sampleLaw K b P).prod P) (fun n q => ((A.cap n).φ q.1 k ∅ q.2 - (A.cap n).risk P q.1 k ∅) ^ 2)
      fun q => (A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅) ^ 2 := (h1.sub h3).sq
  have hF : ∀ A' : CVArray Z K b, Integrable (fun q : (Pt K b → Z) × Z => (A'.φ q.1 k ∅ q.2 - A'.risk P q.1 k ∅) ^ 2) ((sampleLaw K b P).prod P) →
      ∫ q, (A'.φ q.1 k ∅ q.2 - A'.risk P q.1 k ∅) ^ 2 ∂(sampleLaw K b P).prod P = ∫ x, A'.condVar P x k ∅ ∂sampleLaw K b P := fun A' hi => by
    unfold condVar
    exact integral_prod _ hi
  rw [← hF A hD.integrable]
  exact hD.tendsto.congr fun n => hF (A.cap n) (hD.integrable_seq n)

theorem tendsto_Dn : Tendsto (fun n : ℕ => (A.cap n).Dn P) atTop (𝓝 (A.Dn P)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ k : Fin K, ∫ x, (A.cap n).condVar P x k ∅ ∂sampleLaw K b P) atTop
      (𝓝 (∑ k : Fin K, ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P)) := tendsto_finsetSum _ fun k _ => tendsto_condVar h k
  exact h1.div_const (K : ℝ)

theorem tendsto_tableEnergy : Tendsto (fun n : ℕ => (A.cap n).tableEnergy P) atTop (𝓝 (A.tableEnergy P)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, (A.cap n).delTable x p q ^ 2 ∂sampleLaw K b P) atTop
      (𝓝 (∑ p : Pt K b, ∑ q : Pt K b, ∫ x, A.delTable x p q ^ 2 ∂sampleLaw K b P)) :=
    tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => (lim_delTable h p q).sq.tendsto
  exact h1.div_const ((K : ℝ) * b)

/-- The expectations below are integrals of integrable functions. -/
theorem integrable_of_sqInt : Integrable A.Vhat (sampleLaw K b P) ∧ Integrable (fun x => (A.Rhat x - A.Rbar P x) ^ 2) (sampleLaw K b P)
    ∧ Integrable (fun x => Qform (A.Delta P x)) (sampleLaw K b P) ∧ ∀ p q, Integrable (fun x => A.delTable x p q ^ 2) (sampleLaw K b P) :=
  ⟨(lim_Vhat h).integrable, (lim_err h).sq.integrable, (lim_Qform fun p q => lim_Delta h p q).integrable, fun p q => (lim_delTable h p q).sq.integrable⟩

/-- **Exact variance identity, every learner with square integrable loss.** `s² = D + E Q(Δ)`. -/
theorem identity_of_sqInt (hK : 2 ≤ K) (hb : 1 ≤ b) : A.s2 P = A.Dn P + ∫ x, Qform (A.Delta P x) ∂sampleLaw K b P := by
  refine tendsto_nhds_unique (tendsto_s2 h) (((tendsto_Dn h).add (lim_Qform fun p q => lim_Delta h p q).tendsto).congr fun n => ?_)
  rw [← (A.cap n).Cn_eq_Delta]
  exact (s2_decomp hK hb P (A.cap n) (A.abs_cap_le n)).1.symm

/-- The within-fold sample variance is unbiased: `E D̂ = D`. -/
theorem integral_Dhat_of_sqInt (hb : 2 ≤ b) : ∫ x, A.Dhat x ∂sampleLaw K b P = A.Dn P := by
  have h1 : Tendsto (fun n : ℕ => ∫ x, (A.cap n).Dhat x ∂sampleLaw K b P) atTop (𝓝 (∫ x, A.Dhat x ∂sampleLaw K b P)) := (lim_Dhat h).tendsto
  have h2 : ∀ n : ℕ, ∫ x, (A.cap n).Dhat x ∂sampleLaw K b P = (A.cap n).Dn P := fun n => CVArray.integral_Dhat (A.cap n) P (A.abs_cap_le n) hb
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 (tendsto_Dn h)

/-- **Bias of the variance estimate, every learner with square integrable loss.** `|E V̂ - s²| ≤ h_b · n⁻¹ ∑ E d_{pq}²`. -/
theorem bias_of_sqInt (hK : 2 ≤ K) (hb : 2 ≤ b) : |∫ x, A.Vhat x ∂sampleLaw K b P - A.s2 P| ≤ looFactor b * A.tableEnergy P :=
  le_of_tendsto_of_tendsto' ((lim_Vhat h).tendsto.sub (tendsto_s2 h)).abs ((tendsto_tableEnergy h).const_mul _)
    fun n => (A.cap n).abs_integral_Vhat_sub_s2_le P (A.abs_cap_le n) hK hb

end Limits
end CVArray

/-- **Bagged learners, any number of trees, square integrable loss.** For the forests that were grown, with any fixed lists of drawn points and any rule for growing a tree: the
within-fold sample variance is unbiased, the variance identity is exact with deletions made by dropping trees, and the bias of `V̂` is at most `h_b · n⁻¹ ∑ E d_{pq}²`. -/
theorem BaggedLearner.forest_exact {Z : Type u} [MeasurableSpace Z] {K b B : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲] {ι : Type v} (T : BaggedLearner Z K b 𝒲 ι)
    (P : Measure Z) [IsProbabilityMeasure P] (S : Fin K → Fin B → 𝒲) (h : (T.run S).SqInt P) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (T.run S).Dhat x ∂sampleLaw K b P = (T.run S).Dn P ∧
    (T.run S).s2 P = (T.run S).Dn P + ∫ x, Qform ((T.run S).Delta P x) ∂sampleLaw K b P ∧
    |∫ x, (T.run S).Vhat x ∂sampleLaw K b P - (T.run S).s2 P| ≤ looFactor b * (T.run S).tableEnergy P :=
  ⟨CVArray.integral_Dhat_of_sqInt h hb, CVArray.identity_of_sqInt h hK (by omega), CVArray.bias_of_sqInt h hK hb⟩

/-- The same for the random forest with `B` trees and `m` draws with replacement per tree. -/
theorem random_forest_exact {Z : Type u} [MeasurableSpace Z] {K b B m : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {ι : Type v} (R : TreeSpec Z 𝒰 ι m ((K - 1) * b))
    (o : TrainOrder K b) (P : Measure Z) [IsProbabilityMeasure P] (S : Fin K → Fin B → (Fin m → Fin ((K - 1) * b)) × 𝒰)
    (h : ((bootstrapForest R o).run S).SqInt P) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, ((bootstrapForest R o).run S).Dhat x ∂sampleLaw K b P = ((bootstrapForest R o).run S).Dn P ∧
    ((bootstrapForest R o).run S).s2 P = ((bootstrapForest R o).run S).Dn P + ∫ x, Qform (((bootstrapForest R o).run S).Delta P x) ∂sampleLaw K b P ∧
    |∫ x, ((bootstrapForest R o).run S).Vhat x ∂sampleLaw K b P - ((bootstrapForest R o).run S).s2 P| ≤ looFactor b * ((bootstrapForest R o).run S).tableEnergy P :=
  (bootstrapForest R o).forest_exact P S h hK hb

end CVNet
