import Reciprocity.Readings
/-! # Removing rows from a training set

The mean squared difference between a model and the model trained without `n - c` of its rows is at least `ov n n - ov n c`: among all
functions of the remaining rows, the partial mean over the removed rows is the closest one. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

attribute [local irreducible] gl

/-! ## Removing rows -/
section Drop

/-- No function of `w` is closer to `Φ` than the partial mean of `Φ`. -/
lemma drop_ge {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {μ : Measure W} {ρ : Measure V} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {Φ : W × V → ℝ} (m : Measurable Φ) (h2 : MemLp Φ 2 (μ.prod ρ)) {ψ : W → ℝ} (hψ : MemLp ψ 2 μ) :
    ∫ q, Φ q ^ 2 ∂μ.prod ρ - ∫ w, (∫ v, Φ (w, v) ∂ρ) ^ 2 ∂μ ≤ ∫ q, (Φ q - ψ q.1) ^ 2 ∂μ.prod ρ := by
  have M2 : MemLp (fun w => ∫ v, Φ (w, v) ∂ρ) 2 μ := Ladder.memLp_integral_right m h2
  have f : MeasurePreserving (Prod.fst : W × V → W) (μ.prod ρ) μ := measurePreserving_fst
  have ψ1 : MemLp (fun q : W × V => ψ q.1) 2 (μ.prod ρ) := hψ.comp_measurePreserving f
  have e1 : ∫ q : W × V, Φ q * ψ q.1 ∂μ.prod ρ = ∫ w, (∫ v, Φ (w, v) ∂ρ) * ψ w ∂μ := by
    rw [integral_prod _ (Ladder.int_mul h2 ψ1)]
    simp only [integral_mul_const]
  have e2 : ∫ q : W × V, ψ q.1 ^ 2 ∂μ.prod ρ = ∫ w, ψ w ^ 2 ∂μ := Ladder.mp_integral f hψ.integrable_sq.aestronglyMeasurable
  have e3 : ∫ q : W × V, (Φ q - ψ q.1) ^ 2 ∂μ.prod ρ
      = ∫ q, Φ q ^ 2 ∂μ.prod ρ + ∫ w, ψ w ^ 2 ∂μ + (-2) * ∫ w, (∫ v, Φ (w, v) ∂ρ) * ψ w ∂μ := by
    rw [← e1, ← e2, ← integral_const_mul,
      ← Ladder.integral_comb3 h2.integrable_sq ψ1.integrable_sq ((Ladder.int_mul h2 ψ1).const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
  have e4 : ∫ w, ((∫ v, Φ (w, v) ∂ρ) - ψ w) ^ 2 ∂μ
      = ∫ w, (∫ v, Φ (w, v) ∂ρ) ^ 2 ∂μ + ∫ w, ψ w ^ 2 ∂μ + (-2) * ∫ w, (∫ v, Φ (w, v) ∂ρ) * ψ w ∂μ := by
    rw [← integral_const_mul, ← Ladder.integral_comb3 M2.integrable_sq hψ.integrable_sq ((Ladder.int_mul M2 hψ).const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
  have e5 : 0 ≤ ∫ w, ((∫ v, Φ (w, v) ∂ρ) - ψ w) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
  linarith

variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {T : 𝒰 → Multiset Z → Z → ℝ} {n c : ℕ} {A A' : Finset ι}

/-- The sample seen as the seed, the fresh row, the remaining rows, and the removed rows. -/
lemma cut_map {r : ℕ} (hA' : A'.card = c) (hG : (A \ A').card = r) :
    ∃ m : (ι → Z) × (𝒰 × Z) → (𝒰 × Z × (Fin c → Z)) × (Fin r → Z),
      MeasurePreserving m ((Measure.pi fun _ : ι => P).prod (ν.prod P))
        ((ν.prod (P.prod (Measure.pi fun _ : Fin c => P))).prod (Measure.pi fun _ : Fin r => P)) ∧
      ∀ w, (m w).1.1 = w.2.1 ∧ (m w).1.2.1 = w.2.2 ∧ rows (m w).1.2.2 = A'.val.map w.1 ∧ rows (m w).2 = (A \ A').val.map w.1 := by
  have cut := mp_two P (enum_injective A' hA') (enum_injective (A \ A') hG)
    fun k l e => (Finset.mem_sdiff.1 (enum_mem _ hG l)).2 (e ▸ enum_mem A' hA' k)
  let ρ₁ : Measure (Fin c → Z) := Measure.pi fun _ => P
  let ρ₂ : Measure (Fin r → Z) := Measure.pi fun _ => P
  have a1 := (measurePreserving_prodAssoc (ν.prod P) ρ₁ ρ₂).symm MeasurableEquiv.prodAssoc
  have a2 := (measurePreserving_prodAssoc ν P ρ₁).prod (MeasurePreserving.id ρ₂)
  exact ⟨_, (a2.comp (a1.comp Measure.measurePreserving_swap)).comp (cut.prod (MeasurePreserving.id (ν.prod P))),
    fun w => ⟨rfl, rfl, rows_enum A' hA' w.1, rows_enum _ hG w.1⟩⟩

/-- The centred loss with the fresh row in front of the training rows. -/
lemma SqAt.gsq_swap (h : SqAt T P ν n) : MemLp (fun w : 𝒰 × Z × (Fin n → Z) => gl T P w.1 (rows w.2.2) w.2.1) 2
    (ν.prod (P.prod (Measure.pi fun _ : Fin n => P))) := by
  have mp : MeasurePreserving (fun w : 𝒰 × Z × (Fin n → Z) => (w.1, (w.2.2, w.2.1)))
      (ν.prod (P.prod (Measure.pi fun _ : Fin n => P))) (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  have e : (fun w : 𝒰 × Z × (Fin n → Z) => gl T P w.1 (rows w.2.2) w.2.1)
      = (fun q : 𝒰 × (Fin n → Z) × Z => gl T P q.1 (rows q.2.1) q.2.2) ∘ (fun w => (w.1, (w.2.2, w.2.1))) := rfl
  rw [e]
  exact h.gsq.comp_measurePreserving mp

/-- A model and the model that is trained without some of the rows. -/
theorem drop_sq (h : SqAt T P ν n) (h' : SqAt T P ν c) (hA : A.card = n) (hA' : A'.card = c) (hs : A' ⊆ A) :
    ov T P ν n n - ov T P ν n c
      ≤ ∫ w, (fresh T P A w - fresh T P A' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  have hc : c ≤ n := by rw [← hA, ← hA']; exact Finset.card_le_card hs
  have hG : (A \ A').card = n - c := by rw [Finset.card_sdiff_of_subset hs, hA, hA']
  obtain ⟨m, mp, hm⟩ := cut_map (P := P) (ν := ν) hA' hG
  obtain ⟨b1, b2⟩ := h.block (Nat.add_sub_cancel' hc)
  have ψ2 := h'.gsq_swap
  have q1 := (ov_eq_sq h hc).2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (𝒰 × Z × (Fin c → Z)) × (Fin (n - c) → Z) → ℝ,
    ∀ q, Φ q = gl T P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝒰 × Z × (Fin c → Z) → ℝ, ∀ w, ψ w = gl T P w.1 (rows w.2.2) w.2.1 := ⟨_, fun _ => rfl⟩
  rw [show (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin (n - c) → Z) => gl T P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1) = Φ from
    funext fun q => (hΦ q).symm] at b1 b2
  rw [show (fun w : 𝒰 × Z × (Fin c → Z) => gl T P w.1 (rows w.2.2) w.2.1) = ψ from funext fun q => (hψ q).symm] at ψ2
  have q2 : ov T P ν n c = ∫ w, (∫ t, Φ (w, t) ∂Measure.pi fun _ => P) ^ 2 ∂ν.prod (P.prod (Measure.pi fun _ => P)) := by
    rw [q1]; simp only [hΦ]
  have e1 : ∀ w, Φ (m w) = fresh T P A w := fun w => by
    obtain ⟨h1, h2, h3, h4⟩ := hm w
    rw [hΦ, h1, h2, h3, h4, ← map_split hs]; rfl
  have e2 : ∀ w, ψ (m w).1 = fresh T P A' w := fun w => by
    obtain ⟨h1, h2, h3, -⟩ := hm w
    rw [hψ, h1, h2, h3]; rfl
  have ψ3 : MemLp (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin (n - c) → Z) => ψ q.1) 2
      ((ν.prod (P.prod (Measure.pi fun _ => P))).prod (Measure.pi fun _ => P)) := ψ2.comp_measurePreserving measurePreserving_fst
  have k1 : ∫ q, Φ q ^ 2 ∂(ν.prod (P.prod (Measure.pi fun _ => P))).prod (Measure.pi fun _ => P) = ov T P ν n n := by
    rw [← fresh_sq h hA, ← Ladder.mp_integral mp b2.integrable_sq.aestronglyMeasurable]
    simp only [e1]
  have k2 : ∫ q, (Φ q - ψ q.1) ^ 2 ∂(ν.prod (P.prod (Measure.pi fun _ => P))).prod (Measure.pi fun _ => P)
      = ∫ w, (fresh T P A w - fresh T P A' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
    have b3 : MemLp (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin (n - c) → Z) => Φ q - ψ q.1) 2
      ((ν.prod (P.prod (Measure.pi fun _ => P))).prod (Measure.pi fun _ => P)) := b2.sub ψ3
    rw [← Ladder.mp_integral mp b3.integrable_sq.aestronglyMeasurable]
    simp only [e1, e2]
  rw [q2, ← k1, ← k2]
  exact drop_ge b1 b2 ψ2

end Drop

end Reciprocity
