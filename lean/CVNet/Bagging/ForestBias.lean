import CVNet.Bagging.SmoothScore
/-! # The bias of the variance estimate of a forest

The trees of a run are independent, the trees of fold `k` with law `ν k`; the sample is i.i.d. and independent of the trees (`runLaw`). `forestS2` is `n E (R̂ - R̄)²` for the forests that were
trained, with `R̄` the average of their true risks. For a smooth score the bias of `V̂` is at most `h_b` times a bound that does not depend on the data law or on the rule for growing a
tree, and in which the number of trees enters through `√L / B` only (`abs_forest_bias_le`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

namespace BaggedLearner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲] {ι : Type v} (T : BaggedLearner Z K b 𝒲 ι) {B : ℕ}

/-- The law of one run: `B` independent trees in every fold, those of fold `k` with law `ν k`, and an i.i.d. sample independent of all trees. -/
noncomputable def runLaw (ν : Fin K → Measure 𝒲) (P : Measure Z) (b B : ℕ) : Measure ((Fin K → Fin B → 𝒲) × (Pt K b → Z)) :=
  (Measure.pi fun k => Measure.pi fun _ : Fin B => ν k).prod (sampleLaw K b P)

/-- `s² = E[(√n (R̂ - R̄))²]` over trees and data; `R̄` is the average true risk of the `K` forests that were trained. -/
noncomputable def forestS2 (ν : Fin K → Measure 𝒲) (P : Measure Z) (B : ℕ) : ℝ :=
  ((K : ℝ) * b) * ∫ ω, ((T.run (B := B) ω.1).Rhat ω.2 - (T.run ω.1).Rbar P ω.2) ^ 2 ∂runLaw ν P b B

/-- The mean of the variance estimate over trees and data. -/
noncomputable def meanVhat (ν : Fin K → Measure 𝒲) (P : Measure Z) (B : ℕ) : ℝ := ∫ ω, (T.run (B := B) ω.1).Vhat ω.2 ∂runLaw ν P b B

section AnyScore
variable {T} {M : ℝ} (hM : T.LossLe B M) (ν : Fin K → Measure 𝒲) [∀ k, IsProbabilityMeasure (ν k)] (P : Measure Z) [IsProbabilityMeasure P]
include hM

/-- The two expectations `E V̂` and `E (R̂ - R̄)²` are integrals of integrable functions. -/
theorem integrable_run : Integrable (fun ω => (T.run (B := B) ω.1).Vhat ω.2) (runLaw ν P b B)
    ∧ Integrable (fun ω => ((T.run (B := B) ω.1).Rhat ω.2 - (T.run ω.1).Rbar P ω.2) ^ 2) (runLaw ν P b B) :=
  have : IsProbabilityMeasure (runLaw ν P b B) := by unfold runLaw; infer_instance
  ⟨hM.seeded.bm_Vhat.integrable, ((hM.seeded.bm_error P).pow 2).integrable⟩

/-- `forestS2` is the mean, over the trees, of the variance `s²` of the run with these trees. -/
theorem forestS2_eq_integral : T.forestS2 ν P B = ∫ S, (T.run (B := B) S).s2 P ∂(Measure.pi fun k => Measure.pi fun _ : Fin B => ν k) := by
  unfold forestS2 runLaw CVArray.s2
  rw [integral_const_mul]
  congr 1
  exact integral_prod _ ((hM.seeded.bm_error P).pow 2).integrable

/-- **Bias of the variance estimate over trees and data, any score** (the zero-one loss included): `|E V̂ - s²| ≤ h_b · n⁻¹ ∑ E d̄_{pq}²`, `d̄` the average of the deletion table over the
trees. The forests of different folds are grown with independent trees. -/
theorem abs_forest_bias_le_table (hK : 2 ≤ K) (hb : 2 ≤ b) :
    |T.meanVhat ν P B - T.forestS2 ν P B| ≤ looFactor b * (hM.seeded.meanArray fun k => Measure.pi fun _ : Fin B => ν k).tableEnergy P :=
  abs_seeded_bias_le hM.seeded (fun k => Measure.pi fun _ : Fin B => ν k) P hK hb

end AnyScore

theorem card_other_folds (k : Fin K) : ((univ.filter (fun q : Pt K b => q.1 ≠ k)).card : ℝ) = ((K : ℝ) - 1) * b := by
  have e : univ.filter (fun q : Pt K b => q.1 ≠ k) = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext q; simp
  have hK : 1 ≤ K := by have := k.2; omega
  rw [e, Finset.card_product, Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one]

/-- The cost of finitely many trees in one entry of the averaged table: `c` outputs in an interval of length `w`, score constants `G₁, G₂`; a tree avoids a given training point with probability `p`. -/
noncomputable def treeCost (c w G₁ G₂ p : ℝ) (B : ℕ) : ℝ := c * w * (w * G₂ / (2 * (B * p)) + G₁ * (1 - p) ^ B)

/-- Bound for the energy of the averaged table: the infinite forest, and `L` entries of a row with the cost of finitely many trees each. -/
noncomputable def energyBound (c w G₁ G₂ p₁ p₂ L : ℝ) (B : ℕ) : ℝ := (c * w * G₁ * √((p₁ - p₂) / (4 * p₁ ^ 2)) + √L * treeCost c w G₁ G₂ p₁ B) ^ 2

/-- Minkowski's inequality with a uniform bound on the second summand. -/
theorem sum_sq_add_le {J : Type*} (s : Finset J) (a e : J → ℝ) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (ha : ∑ j ∈ s, a j ^ 2 ≤ A ^ 2) (he : ∀ j ∈ s, |e j| ≤ η) :
    ∑ j ∈ s, (a j + e j) ^ 2 ≤ (A + √(s.card : ℝ) * η) ^ 2 := by
  have h1 : ∑ j ∈ s, e j ^ 2 ≤ (√(s.card : ℝ) * η) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _j ∈ s, η ^ 2 := Finset.sum_le_sum fun j hj => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (he j hj) 2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ j ∈ s, a j * e j ≤ A * (√(s.card : ℝ) * η) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s a e).trans (mul_le_mul ha h1 (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _))
  have e3 : ∀ j, (a j + e j) ^ 2 = a j ^ 2 + 2 * (a j * e j) + e j ^ 2 := fun j => by ring
  simp only [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith

section Main
variable {T} [Fintype ι] [Nonempty ι] {lo hi G₁ G₂ p₁ p₂ M : ℝ} (hT : T.Range lo hi) (hs : SmoothScore T.score lo hi G₁ G₂)
  (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (ν : Fin K → Measure 𝒲) [∀ k, IsProbabilityMeasure (ν k)] (h : T.AvoidLaw ν p₁ p₂) (hq : p₂ ≤ p₁) (hB : 1 ≤ B) (hK : 2 ≤ K)
include hT hs hG₁ hG₂ h hq hB hK

/-- Every row of the averaged table has bounded square sum, for every sample. -/
theorem sum_sq_mean_delTable_le (hM : T.LossLe B M) (hb : 1 ≤ b) (x : Pt K b → Z) (p : Pt K b) :
    ∑ q : Pt K b, (hM.seeded.meanArray fun k => Measure.pi fun _ : Fin B => ν k).delTable x p q ^ 2
      ≤ energyBound (Fintype.card ι) (hi - lo) G₁ G₂ p₁ p₂ (((K : ℝ) - 1) * b) B := by
  have hp1 : p₁ ≤ 1 := h.le_one hK hb
  have hp := h.pos
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hw : 0 ≤ hi - lo := by
    have := hT.noTree (x p) (Classical.arbitrary ι)
    linarith [this.1, this.2]
  set d : Pt K b → ℝ := fun q => (hM.seeded.meanArray fun k => Measure.pi fun _ : Fin B => ν k).delTable x p q with hd
  set S : Finset (Pt K b) → ℝ := fun D => T.score (x p) (T.infVote ν p.1 x D (x p)) with hS
  have hp0 : ∫ w, T.avoid p.1 ∅ w ∂ν p.1 = 1 := by simp [avoid_empty]
  have e0 : |∫ s : Fin B → 𝒲, T.score (x p) (T.vote p.1 s x ∅ (x p)) ∂(Measure.pi fun _ : Fin B => ν p.1) - S ∅|
      ≤ Fintype.card ι * (G₂ * (((hi - lo) / 2) ^ 2 * (1 / B))) := by
    refine (mean_score_error ν hs hM hT hG₁ hG₂ (by rw [hp0]; linarith) x (x p)).trans (le_of_eq ?_)
    rw [hp0, sub_self, zero_pow (by omega : B ≠ 0)]
    norm_num
  have e1 : ∀ q : Pt K b, q.1 ≠ p.1 → |∫ s : Fin B → 𝒲, T.score (x p) (T.vote p.1 s x {q} (x p)) ∂(Measure.pi fun _ : Fin B => ν p.1) - S {q}|
      ≤ Fintype.card ι * (G₂ * (((hi - lo) / 2) ^ 2 * ((2 - p₁) / (B * p₁))) + G₁ * ((hi - lo) * (1 - p₁) ^ B)) := fun q hqp => by
    have h1 := mean_score_error ν hs hM hT hG₁ hG₂ (k := p.1) (D := {q}) (by rw [h.integral_one hqp]; positivity) x (x p)
    rwa [h.integral_one hqp] at h1
  have esum : Fintype.card ι * (G₂ * (((hi - lo) / 2) ^ 2 * (1 / B))) + Fintype.card ι * (G₂ * (((hi - lo) / 2) ^ 2 * ((2 - p₁) / (B * p₁))) + G₁ * ((hi - lo) * (1 - p₁) ^ B))
      = treeCost (Fintype.card ι) (hi - lo) G₁ G₂ p₁ B := by
    have e2 : 1 / (B : ℝ) + (2 - p₁) / (B * p₁) = 2 / (B * p₁) := by field_simp; ring
    unfold treeCost
    calc _ = Fintype.card ι * (G₂ * (((hi - lo) / 2) ^ 2 * (1 / (B : ℝ) + (2 - p₁) / (B * p₁))) + G₁ * ((hi - lo) * (1 - p₁) ^ B)) := by ring
      _ = _ := by rw [e2]; field_simp
  have hcost : ∀ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ p.1), |d q - (S ∅ - S {q})| ≤ treeCost (Fintype.card ι) (hi - lo) G₁ G₂ p₁ B := by
    intro q hq'
    have hqp : q.1 ≠ p.1 := (Finset.mem_filter.1 hq').2
    have e2 : d q = ∫ s : Fin B → 𝒲, T.score (x p) (T.vote p.1 s x ∅ (x p)) ∂(Measure.pi fun _ : Fin B => ν p.1)
          - ∫ s : Fin B → 𝒲, T.score (x p) (T.vote p.1 s x {q} (x p)) ∂(Measure.pi fun _ : Fin B => ν p.1) := by
      rw [hd]
      unfold CVArray.delTable
      simp only []
      rw [ite_eq_right (Ne.symm hqp)]
      rfl
    rw [e2, ← esum]
    have h0 := abs_le.1 e0
    have h1 := abs_le.1 (e1 q hqp)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hsplit : ∑ q, d q ^ 2 = ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ p.1), ((S ∅ - S {q}) + (d q - (S ∅ - S {q}))) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqp : q.1 = p.1
    · simp [hd, CVArray.delTable, hqp]
    · rw [ite_eq_left hqp, add_sub_cancel]
  have h3 := sum_sq_infVote_le hT ν hs h hq p.1 x (x p)
  have hκ : 0 ≤ (p₁ - p₂) / (4 * p₁ ^ 2) := div_nonneg (sub_nonneg.2 hq) (by positivity)
  have h4 : G₁ ^ 2 * (Fintype.card ι : ℝ) ^ 2 * (hi - lo) ^ 2 / 4 * ((p₁ - p₂) / p₁ ^ 2) = (Fintype.card ι * (hi - lo) * G₁ * √((p₁ - p₂) / (4 * p₁ ^ 2))) ^ 2 := by
    rw [mul_pow _ (√_), Real.sq_sqrt hκ]
    field_simp
  have hc0 : 0 ≤ treeCost (Fintype.card ι) (hi - lo) G₁ G₂ p₁ B := by
    have : 0 ≤ (1 - p₁) ^ B := pow_nonneg (by linarith) B
    unfold treeCost
    positivity
  rw [hsplit]
  refine (sum_sq_add_le _ (fun q => S ∅ - S {q}) (fun q => d q - (S ∅ - S {q})) (by positivity) hc0 (h3.trans (le_of_eq h4)) hcost).trans (le_of_eq ?_)
  rw [card_other_folds]
  rfl

/-- **The energy of the averaged table is bounded, whatever the rule for growing a tree and whatever the data law.** -/
theorem tableEnergy_le (hM : T.LossLe B M) (hb : 1 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] :
    (hM.seeded.meanArray fun k => Measure.pi fun _ : Fin B => ν k).tableEnergy P ≤ energyBound (Fintype.card ι) (hi - lo) G₁ G₂ p₁ p₂ (((K : ℝ) - 1) * b) B := by
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have h1 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h2 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  set A := hM.seeded.meanArray fun k => Measure.pi fun _ : Fin B => ν k with hA
  have hAM := hM.seeded.meanArray_bdd fun k => Measure.pi fun _ : Fin B => ν k
  set E := energyBound (Fintype.card ι) (hi - lo) G₁ G₂ p₁ p₂ (((K : ℝ) - 1) * b) B with hE
  unfold CVArray.tableEnergy
  rw [div_le_iff₀ hn]
  have h1 : ∀ p : Pt K b, ∑ q : Pt K b, ∫ x, A.delTable x p q ^ 2 ∂sampleLaw K b P ≤ E := fun p => by
    have b1 : ∀ q : Pt K b, BM fun x => A.delTable x p q ^ 2 := fun q => (A.bm_delTable hAM p q).pow 2
    rw [← integral_finsetSum _ fun q _ => (b1 q).integrable]
    refine (integral_mono (BM.sum _ fun q _ => b1 q).integrable (BM.const E).integrable fun x => sum_sq_mean_delTable_le hT hs hG₁ hG₂ ν h hq hB hK hM hb x p).trans ?_
    simp
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_comm]

/-- **Bias of the variance estimate of a forest, for every rule for growing a tree.** Trees with outputs in `[lo, hi]`, a score with a first-order expansion on this range, a drawing scheme with avoidance
probabilities `p₂ ≤ p₁²`: with `w = hi - lo`, `c` outputs and `L = (K - 1) b`,
`|E V̂ - s²| ≤ h_b (c w G₁ √((p₁ - p₂)/(4 p₁²)) + √L · c w (w G₂/(2 B p₁) + G₁ (1 - p₁)^B))²`. The data law and the rule do not enter. -/
theorem abs_forest_bias_le (hM : T.LossLe B M) (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] :
    |T.meanVhat ν P B - T.forestS2 ν P B| ≤ looFactor b * energyBound (Fintype.card ι) (hi - lo) G₁ G₂ p₁ p₂ (((K : ℝ) - 1) * b) B := by
  exact (abs_forest_bias_le_table hM ν P hK hb).trans (mul_le_mul_of_nonneg_left (tableEnergy_le hT hs hG₁ hG₂ ν h hq hB hK hM (by omega) P) (looFactor_le (K := K) (by omega) hb).1)

end Main
end BaggedLearner
end CVNet
