import BW.Link
/-! # Averages over the prior -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma measurable_Rbar (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) :
    Measurable (Rbar (ellB β) P : (Pt K b → 𝒵) → ℝ) := by
  unfold Rbar
  exact (Finset.measurable_fun_sum _ fun k _ => (measurable_pi_apply k).comp mr).div_const _

lemma coll_j : (sampleLaw K b (unf M)) {j | ¬ Function.Injective j} ≤ ENNReal.ofReal (((K * b : ℕ) : ℝ) ^ 2 / M) := by
  have h := coll (ι := Pt K b) (M := M)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

lemma dev_sq (hb : 0 < b) (hβ : MeasB K b β) {j : Pt K b → Fin M} (hj : Function.Injective j) (k : Fin K) :
    ∫ Z, (rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k) ^ 2 ∂(Measure.pi fun _ : Fin M => P)
      ≤ 4 * (K * b) / M := risk_conc P hb k (hβ (some k)) hj

lemma measurable_dev (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    (j : Pt K b → Fin M) (k : Fin K) :
    Measurable fun Z : Fin M → 𝒵 => rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k :=
  ((Measurable.of_discrete (f := fun B : Md K → Fin M → Bool => rskB j B k)).comp (measurable_bZ hβ j)).sub
    ((measurable_pi_apply k).comp (mr.comp (measurable_pull j)))

lemma rskB_mem (j : Pt K b → Fin M) (B : Md K → Fin M → Bool) (k : Fin K) : 0 ≤ rskB j B k ∧ rskB j B k ≤ 1 := by
  unfold rskB
  constructor
  · exact integral_nonneg fun i => rb_nonneg _ _ _ _
  · calc ∫ i, rb j B (some k) i ∂unf M ≤ ∫ _i, (1 : ℝ) ∂unf M :=
          integral_mono (Integrable.of_finite) (integrable_const _) fun i => rb_le _ _ _ _
      _ = 1 := by simp

lemma dev_le (j : Pt K b → Fin M) (Z : Fin M → 𝒵) (k : Fin K) :
    |rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k| ≤ 1 := by
  have a1 := rskB_mem j (bZ β Z j) k
  have a2 := risk_mem (β := β) P (fun t => Z (j t)) k
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma RmJ_dev (hK : 0 < K) (j : Pt K b → Fin M) (Z : Fin M → 𝒵) :
    |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|
      ≤ ∑ k, |rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k| := by
  have K0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold RmJ Rbar
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)]
  refine (div_le_self (abs_nonneg _) K0).trans (Finset.abs_sum_le_sum_abs _ _)

lemma dev_prob (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {j : Pt K b → Fin M} (hj : Function.Injective j)
    {t : ℝ} (t0 : 0 < t) :
    (Measure.pi fun _ : Fin M => P) {Z | t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|}
      ≤ ENNReal.ofReal (4 * K ^ 3 * b / M / t ^ 2) := by
  let d : Fin K → (Fin M → 𝒵) → ℝ := fun k Z => rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k
  have md : ∀ k, Measurable (d k) := fun k => measurable_dev P hβ mr j k
  have dB : ∀ k Z, |d k Z| ≤ 1 := fun k Z => dev_le P j Z k
  let S : (Fin M → 𝒵) → ℝ := fun Z => K * ∑ k, d k Z ^ 2
  have i1 : ∀ k, Integrable (fun Z => d k Z ^ 2) (Measure.pi fun _ : Fin M => P) := fun k =>
    intB ((md k).pow_const 2) (B := 1) fun Z => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (dB k Z)
  have iS : Integrable S (Measure.pi fun _ : Fin M => P) := (integrable_finsetSum _ fun k _ => i1 k).const_mul _
  have S0 : ∀ Z, 0 ≤ S Z := fun Z => by positivity
  have mean : ∫ Z, S Z ∂(Measure.pi fun _ : Fin M => P) ≤ 4 * K ^ 3 * b / M := by
    simp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => i1 k]
    calc (K : ℝ) * ∑ k, ∫ Z, d k Z ^ 2 ∂(Measure.pi fun _ : Fin M => P)
        ≤ K * ∑ _k : Fin K, (4 * (K * b) / M : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => dev_sq P hb hβ hj k) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have sub : {Z : Fin M → 𝒵 | t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|} ⊆ {Z | t ^ 2 ≤ S Z} := by
    intro Z hZ
    have h1 : t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))| := hZ
    have h2 := h1.le.trans (RmJ_dev P hK j Z)
    show t ^ 2 ≤ S Z
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K))) (f := fun k => |d k Z|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h3
    exact (pow_le_pow_left₀ t0.le h2 2).trans h3
  have mk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall S0) iS (t ^ 2)
  refine (measure_mono sub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact mk.trans mean

theorem gen_avg (hb : 0 < b) (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    {F F' : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞} (mF : Measurable F) (mF' : Measurable F') (F1 : ∀ x, F x ≤ 1) {t δ : ℝ}
    (hF : ∀ x r r', |r - r'| ≤ t → F (x, r) ≤ F' (x, r'))
    (hδ : ∀ j : Pt K b → Fin M, Function.Injective j → (Measure.pi fun _ : Fin M => P)
      {Z | t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|} ≤ ENNReal.ofReal δ) :
    ∫⁻ ω, ∫⁻ q, F ((obs (bbR β ω) q.1, q.2), Rbar (err01 (bbR β ω)) (popB ω) q.1) ∂((sampleLaw K b (popB ω)).prod ν) ∂LamO M H P
      ≤ ∫⁻ q, F' (fake (lossTable (ellB β) q.1, q.2), Rbar (ellB β) P q.1) ∂((sampleLaw K b P).prod (sdLaw' K b M H ν))
        + (ENNReal.ofReal δ + ENNReal.ofReal (epsH K M H) + ENNReal.ofReal (((K * b : ℕ) : ℝ) ^ 2 / M)) := by
  have mR := measurable_Rbar P mr
  let Ψ : OS K b M H → ℝ → ℝ≥0∞ := fun o r => ∫⁻ u, F ((o, u), r) ∂ν
  let Ψ' : OS K b M H → ℝ → ℝ≥0∞ := fun o r => ∫⁻ u, F' ((o, u), r) ∂ν
  have mk : ∀ G : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞, Measurable G → ∀ o, Measurable fun r => ∫⁻ u, G ((o, u), r) ∂ν := fun G hG o => by
    have : Measurable fun w : ℝ × 𝒰 => G ((o, w.2), w.1) := hG.comp (by fun_prop)
    exact this.lintegral_prod_right'
  have Ψ1 : ∀ o r, Ψ o r ≤ 1 := fun o r => (lintegral_mono fun u => F1 _).trans (by simp)
  have hΨ : ∀ o r r', |r - r'| ≤ t → Ψ o r ≤ Ψ' o r' := fun o r r' h => lintegral_mono fun u => hF _ r r' h
  have e1 : ∀ ω : Om M H 𝒵, ∫⁻ q, F ((obs (bbR β ω) q.1, q.2), Rbar (err01 (bbR β ω)) (popB ω) q.1) ∂((sampleLaw K b (popB ω)).prod ν)
      = ∫⁻ j, Ψ (ObsJ β ω j) (RmJ β ω.1 j) ∂sampleLaw K b (unf M) := fun ω => member_lint ν ω mF
  rw [lintegral_congr e1, base_lint (M := M) (H := H) ν hβ P mR mF']
  have jm : Measurable fun q : OS K b M H × ℝ => Ψ q.1 q.2 := measurable_from_prod_countable_right (mk F mF)
  have m2 : Measurable fun w : Om M H 𝒵 × (Pt K b → Fin M) => Ψ (ObsJ β w.1 w.2) (RmJ β w.1.1 w.2) :=
    measurable_from_prod_countable_left fun j =>
      jm.comp ((measurable_ObsJ hβ j).prodMk ((measurable_RmJ hβ j).comp measurable_fst))
  have sw := lintegral_lintegral_swap (μ := LamO M H P) (ν := sampleLaw K b (unf M))
    (f := fun ω j => Ψ (ObsJ β ω j) (RmJ β ω.1 j)) m2.aemeasurable
  rw [sw]
  let bad : Set (Pt K b → Fin M) := {j | ¬ Function.Injective j}
  have step : ∀ j : Pt K b → Fin M, ∫⁻ ω, Ψ (ObsJ β ω j) (RmJ β ω.1 j) ∂LamO M H P
      ≤ (∫⁻ s, ∫⁻ y, Ψ' (ObsI j (tauB β s) y) (Rbar (ellB β) P s) ∂sdLaw K M H ∂sampleLaw K b P)
        + (ENNReal.ofReal δ + ENNReal.ofReal (epsH K M H) + bad.indicator 1 j) := fun j => by
    by_cases hj : Function.Injective j
    · refine (real_le P hb hβ hj (mk F mF) (mk F' mF') Ψ1 hΨ mR).trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      exact (add_le_add (hδ j hj) le_rfl).trans le_self_add
    · refine le_trans ?_ (le_add_self.trans le_add_self)
      rw [indicator_of_mem (show j ∈ bad from hj)]
      calc _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂LamO M H P := lintegral_mono fun ω => Ψ1 _ _
        _ = _ := by simp
  refine (lintegral_mono step).trans ?_
  rw [lintegral_add_right _ Measurable.of_discrete, lintegral_add_right _ Measurable.of_discrete, lintegral_const, measure_univ,
    mul_one, lintegral_indicator_one MeasurableSet.of_discrete]
  exact add_le_add le_rfl (add_le_add le_rfl coll_j)

lemma cover_lint (ω : Om M H 𝒵) {lo hi : OS K b M H × 𝒰 → ℝ} (hl : Measurable lo) (hh : Measurable hi) :
    bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi)
      = ∫⁻ q, (Reg lo hi).indicator (1 : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞) ((obs (bbR β ω) q.1, q.2),
          Rbar (err01 (bbR β ω)) (popB ω) q.1) ∂((sampleLaw K b (popB ω)).prod ν) := by
  unfold bbCover
  have mS : MeasurableSet {q : (Pt K b → Xin M H × Bool) × 𝒰 |
      ((obs (bbR β ω) q.1, q.2), Rbar (lossOf (bbR β ω) ev01) (popB ω) q.1) ∈ Reg lo hi} := by
    have m1 : Measurable fun d : Pt K b → Xin M H × Bool => obs (bbR β ω) d := Measurable.of_discrete
    have m2 : Measurable fun d : Pt K b → Xin M H × Bool => Rbar (lossOf (bbR β ω) ev01) (popB ω) d := Measurable.of_discrete
    exact (((m1.comp measurable_fst).prodMk measurable_snd).prodMk (m2.comp measurable_fst)) (measurableSet_Reg hl hh)
  rw [← lintegral_indicator_one mS]
  rfl

lemma measurable_tableB (hβ : MeasB K b β) : Measurable (lossTable (ellB β) : (Pt K b → 𝒵) → Pt K b → ℝ) :=
  Measurable.of_eval fun t => measurable_bit.comp ((hβ (some t.1)).comp (measurable_id.prodMk (measurable_pi_apply t)))

lemma base_cover_lint (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    {lo hi : OS K b M H × 𝒰 → ℝ} (hl : Measurable lo) (hh : Measurable hi) :
    ∫⁻ q, (Reg lo hi).indicator (1 : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞) (fake (lossTable (ellB β) q.1, q.2), Rbar (ellB β) P q.1)
        ∂((sampleLaw K b P).prod (sdLaw' K b M H ν))
      = ENNReal.ofReal (coverage K b (ellB β) P (sdLaw' K b M H ν) (Reg (fun x => lo (fake x)) (fun x => hi (fake x)))) := by
  unfold coverage
  rw [ofReal_measureReal]
  have mS : MeasurableSet {q : (Pt K b → 𝒵) × Sd' K b M H 𝒰 | ((lossTable (ellB β) q.1, q.2), Rbar (ellB β) P q.1)
      ∈ Reg (fun x => lo (fake x)) (fun x => hi (fake x))} := by
    have : Measurable fun q : (Pt K b → 𝒵) × Sd' K b M H 𝒰 => ((lossTable (ellB β) q.1, q.2), Rbar (ellB β) P q.1) :=
      (((measurable_tableB hβ).comp measurable_fst).prodMk measurable_snd).prodMk ((measurable_Rbar P mr).comp measurable_fst)
    exact this (measurableSet_Reg (hl.comp measurable_fake) (hh.comp measurable_fake))
  rw [← lintegral_indicator_one mS]
  rfl

theorem cover_avg (hb : 0 < b) (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    {lo hi : OS K b M H × 𝒰 → ℝ} (hl : Measurable lo) (hh : Measurable hi) {t δ : ℝ}
    (hδ : ∀ j : Pt K b → Fin M, Function.Injective j → (Measure.pi fun _ : Fin M => P)
      {Z | t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|} ≤ ENNReal.ofReal δ) :
    ∫⁻ ω, bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi) ∂LamO M H P
      ≤ ENNReal.ofReal (coverage K b (ellB β) P (sdLaw' K b M H ν)
          (Reg (fun x => lo (fake x) - t) (fun x => hi (fake x) + t)))
        + (ENNReal.ofReal δ + ENNReal.ofReal (epsH K M H) + ENNReal.ofReal (((K * b : ℕ) : ℝ) ^ 2 / M)) := by
  have hl' : Measurable fun x => lo x - t := hl.sub_const t
  have hh' : Measurable fun x => hi x + t := hh.add_const t
  rw [lintegral_congr fun ω => cover_lint ν ω hl hh, ← base_cover_lint ν P hβ mr hl' hh']
  refine gen_avg ν P hb hβ mr (measurable_one.indicator (measurableSet_Reg hl hh))
    (measurable_one.indicator (measurableSet_Reg hl' hh')) (fun x => indicator_le_self' (fun _ _ => zero_le_one) x) ?_ hδ
  intro x r r' h
  by_cases hx : (x, r) ∈ Reg lo hi
  · have a := abs_le.1 h
    have h3 : lo x ≤ r := hx.1
    have h4 : r ≤ hi x := hx.2
    have h2 : (x, r') ∈ Reg (fun x => lo x - t) (fun x => hi x + t) :=
      ⟨by show lo x - t ≤ r'; linarith [a.2], by show r' ≤ hi x + t; linarith [a.1]⟩
    rw [indicator_of_mem hx, indicator_of_mem h2]
    exact le_rfl
  · rw [indicator_of_notMem hx]; exact zero_le

theorem width_avg (hb : 0 < b) (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    {w : OS K b M H × 𝒰 → ℝ≥0∞} (mw : Measurable w) (w1 : ∀ x, w x ≤ 1) :
    ∫⁻ q, w (fake (lossTable (ellB β) q.1, q.2)) ∂((sampleLaw K b P).prod (sdLaw' K b M H ν))
      ≤ ∫⁻ ω, ∫⁻ q, w (obs (bbR β ω) q.1, q.2) ∂((sampleLaw K b (popB ω)).prod ν) ∂LamO M H P
        + (ENNReal.ofReal (epsH K M H) + ENNReal.ofReal (((K * b : ℕ) : ℝ) ^ 2 / M)) := by
  have mR := measurable_Rbar P mr
  let F : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞ := fun x => w x.1
  have mF : Measurable F := mw.comp measurable_fst
  let Φ : OS K b M H → ℝ≥0∞ := fun o => ∫⁻ u, w (o, u) ∂ν
  have Φ1 : ∀ o, Φ o ≤ 1 := fun o => (lintegral_mono fun u => w1 _).trans (by simp)
  rw [base_lint (M := M) (H := H) ν hβ P mR mF]
  have e1 : ∀ ω : Om M H 𝒵, ∫⁻ q, w (obs (bbR β ω) q.1, q.2) ∂((sampleLaw K b (popB ω)).prod ν)
      = ∫⁻ j, Φ (ObsJ β ω j) ∂sampleLaw K b (unf M) := fun ω => member_lint ν ω mF
  simp_rw [e1]
  have m2 : Measurable fun w' : Om M H 𝒵 × (Pt K b → Fin M) => Φ (ObsJ β w'.1 w'.2) :=
    measurable_from_prod_countable_left fun j => (Measurable.of_discrete (f := Φ)).comp (measurable_ObsJ hβ j)
  have sw := lintegral_lintegral_swap (μ := LamO M H P) (ν := sampleLaw K b (unf M))
    (f := fun ω j => Φ (ObsJ β ω j)) m2.aemeasurable
  rw [sw]
  let bad : Set (Pt K b → Fin M) := {j | ¬ Function.Injective j}
  have step : ∀ j : Pt K b → Fin M, ∫⁻ s, ∫⁻ y, Φ (ObsI j (tauB β s) y) ∂sdLaw K M H ∂sampleLaw K b P
      ≤ ∫⁻ ω, Φ (ObsJ β ω j) ∂LamO M H P + (ENNReal.ofReal (epsH K M H) + bad.indicator 1 j) := fun j => by
    by_cases hj : Function.Injective j
    · refine (ideal_le P hb hβ hj Φ1).trans (add_le_add le_rfl le_self_add)
    · refine le_trans ?_ (le_add_self.trans le_add_self)
      rw [indicator_of_mem (show j ∈ bad from hj)]
      calc _ ≤ ∫⁻ _s, ∫⁻ _y, (1 : ℝ≥0∞) ∂sdLaw K M H ∂sampleLaw K b P := lintegral_mono fun s => lintegral_mono fun y => Φ1 _
        _ = _ := by simp
  refine (lintegral_mono step).trans ?_
  rw [lintegral_add_right _ Measurable.of_discrete, lintegral_add_right _ Measurable.of_discrete, lintegral_const, measure_univ,
    mul_one, lintegral_indicator_one MeasurableSet.of_discrete]
  exact add_le_add le_rfl (add_le_add le_rfl coll_j)

end
end PriceOfTable.BW
