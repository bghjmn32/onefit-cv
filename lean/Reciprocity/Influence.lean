import Reciprocity.Learner
/-! # What one training row does to the loss at another row

`pull₀ n c u s z w` is the mean centred loss at the row `z` of a model trained on the rows `s`, the row `w` and further random rows,
`n` rows in total; `pull` is the same minus its mean over `w`. Its second moment is one increment of the overlap curve, and the mean
of `pull z w * pull w z` is the covariance of two held-out losses whose rows are in each other's training sets. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

/-! ## Centring a function of two independent rows -/
section Center
variable {Ω₀ Z : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Z] {μ : Measure Ω₀} {P : Measure Z} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure P]

lemma mp_first : MeasurePreserving (fun q : Ω₀ × (Z × Z) => (q.1, q.2.1)) (μ.prod (P.prod P)) (μ.prod P) :=
  (MeasurePreserving.id μ).prod measurePreserving_fst

lemma mp_second : MeasurePreserving (fun q : Ω₀ × (Z × Z) => (q.1, q.2.2)) (μ.prod (P.prod P)) (μ.prod P) :=
  (MeasurePreserving.id μ).prod measurePreserving_snd

lemma mp_flip : MeasurePreserving (fun q : Ω₀ × (Z × Z) => (q.1, (q.2.2, q.2.1))) (μ.prod (P.prod P)) (μ.prod (P.prod P)) :=
  (MeasurePreserving.id μ).prod Measure.measurePreserving_swap

omit [IsProbabilityMeasure μ] in
lemma mp_in : MeasurePreserving (fun q : (Ω₀ × Z) × Z => (q.1.1, (q.1.2, q.2))) ((μ.prod P).prod P) (μ.prod (P.prod P)) :=
  measurePreserving_prodAssoc μ P P

lemma mp_in' : MeasurePreserving (fun q : (Ω₀ × Z) × Z => (q.1.1, (q.2, q.1.2))) ((μ.prod P).prod P) (μ.prod (P.prod P)) :=
  mp_flip.comp mp_in

variable {H : Ω₀ × (Z × Z) → ℝ}

/-- Centring in the second row changes neither the mean of `H(z,w) H(w,z)` nor, apart from the partial mean, the second moment. -/
theorem center_second (mH : Measurable H) (h2 : MemLp H 2 (μ.prod (P.prod P)))
    (h0 : ∀ᵐ q ∂μ.prod P, ∫ z, H (q.1, (z, q.2)) ∂P = 0) {H' : Ω₀ × (Z × Z) → ℝ}
    (hH' : ∀ q, H' q = H q - ∫ w, H (q.1, (q.2.1, w)) ∂P) :
    MemLp H' 2 (μ.prod (P.prod P)) ∧
    ∫ q, H' q * H' (q.1, (q.2.2, q.2.1)) ∂μ.prod (P.prod P) = ∫ q, H q * H (q.1, (q.2.2, q.2.1)) ∂μ.prod (P.prod P) ∧
    ∫ q, H' q ^ 2 ∂μ.prod (P.prod P)
      = ∫ q, H q ^ 2 ∂μ.prod (P.prod P) - ∫ q, (∫ w, H (q.1, (q.2, w)) ∂P) ^ 2 ∂μ.prod P := by
  let M : Ω₀ × Z → ℝ := fun q => ∫ w, H (q.1, (q.2, w)) ∂P
  have M2 : MemLp M 2 (μ.prod P) :=
    Ladder.memLp_integral_right (mH.comp (mp_in (μ := μ) (P := P)).measurable) (h2.comp_measurePreserving (mp_in (μ := μ) (P := P)))
  have A1 : MemLp (fun q : Ω₀ × (Z × Z) => M (q.1, q.2.1)) 2 (μ.prod (P.prod P)) := M2.comp_measurePreserving mp_first
  have A2 : MemLp (fun q : Ω₀ × (Z × Z) => M (q.1, q.2.2)) 2 (μ.prod (P.prod P)) := M2.comp_measurePreserving mp_second
  have Hf : MemLp (fun q : Ω₀ × (Z × Z) => H (q.1, (q.2.2, q.2.1))) 2 (μ.prod (P.prod P)) := h2.comp_measurePreserving mp_flip
  have eH : H' = fun q => H q - M (q.1, q.2.1) := funext hH'
  -- the mean of `H(z,w) M(w)` vanishes: integrate over `z` first
  have z2 : ∫ q : Ω₀ × (Z × Z), H q * M (q.1, q.2.2) ∂μ.prod (P.prod P) = 0 := by
    have i := Ladder.int_mul h2 A2
    have i' : Integrable (fun a : (Ω₀ × Z) × Z => H (a.1.1, (a.2, a.1.2)) * M (a.1.1, a.1.2)) ((μ.prod P).prod P) :=
      mp_in'.integrable_comp_of_integrable i
    rw [← Ladder.mp_integral mp_in' i.aestronglyMeasurable]
    show ∫ a : (Ω₀ × Z) × Z, H (a.1.1, (a.2, a.1.2)) * M (a.1.1, a.1.2) ∂(μ.prod P).prod P = 0
    rw [integral_prod _ i']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with q hq
    show ∫ z, H (q.1, (z, q.2)) * M (q.1, q.2) ∂P = 0
    rw [integral_mul_const, hq, zero_mul]
  have z3 : ∫ q : Ω₀ × (Z × Z), M (q.1, q.2.1) * H (q.1, (q.2.2, q.2.1)) ∂μ.prod (P.prod P) = 0 := by
    have i := Ladder.int_mul h2 A2
    rw [← z2, ← Ladder.mp_integral mp_flip i.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => mul_comm _ _)
  have z4 : ∫ q : Ω₀ × (Z × Z), M (q.1, q.2.1) * M (q.1, q.2.2) ∂μ.prod (P.prod P) = 0 := by
    rw [integral_prod _ (Ladder.int_mul A1 A2)]
    refine integral_eq_zero_of_ae ?_
    have h0' : ∀ᵐ ω ∂μ, ∀ᵐ w ∂P, ∫ z, H (ω, (z, w)) ∂P = 0 := Measure.ae_ae_of_ae_prod h0
    filter_upwards [h0', (h2.integrable one_le_two).prod_right_ae] with ω h3 h4
    show ∫ q : Z × Z, M (ω, q.1) * M (ω, q.2) ∂P.prod P = 0
    rw [integral_prod_mul (fun z => M (ω, z)) fun z => M (ω, z)]
    have h5 : ∫ z, M (ω, z) ∂P = 0 := by
      show ∫ z, ∫ w, H (ω, (z, w)) ∂P ∂P = 0
      rw [integral_integral_swap h4]
      exact integral_eq_zero_of_ae h3
    rw [h5, zero_mul]
  -- the mean of `H(z,w) M(z)` is the second moment of `M`
  have z5 : ∫ q : Ω₀ × (Z × Z), H q * M (q.1, q.2.1) ∂μ.prod (P.prod P) = ∫ q, M q ^ 2 ∂μ.prod P := by
    have i := Ladder.int_mul h2 A1
    have i' : Integrable (fun a : (Ω₀ × Z) × Z => H (a.1.1, (a.1.2, a.2)) * M (a.1.1, a.1.2)) ((μ.prod P).prod P) :=
      mp_in.integrable_comp_of_integrable i
    rw [← Ladder.mp_integral mp_in i.aestronglyMeasurable]
    show ∫ a : (Ω₀ × Z) × Z, H (a.1.1, (a.1.2, a.2)) * M (a.1.1, a.1.2) ∂(μ.prod P).prod P = _
    rw [integral_prod _ i']
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    show ∫ w, H (q.1, (q.2, w)) * M (q.1, q.2) ∂P = M q ^ 2
    rw [integral_mul_const, sq]
  have z6 : ∫ q : Ω₀ × (Z × Z), M (q.1, q.2.1) ^ 2 ∂μ.prod (P.prod P) = ∫ q, M q ^ 2 ∂μ.prod P :=
    Ladder.mp_integral mp_first M2.integrable_sq.aestronglyMeasurable
  refine ⟨by rw [eH]; exact h2.sub A1, ?_, ?_⟩
  · have e : ∀ q : Ω₀ × (Z × Z), H' q * H' (q.1, (q.2.2, q.2.1)) = H q * H (q.1, (q.2.2, q.2.1)) - H q * M (q.1, q.2.2)
        - M (q.1, q.2.1) * H (q.1, (q.2.2, q.2.1)) + M (q.1, q.2.1) * M (q.1, q.2.2) := fun q => by
      simp only [eH]; ring
    simp only [e]
    rw [Ladder.integral_comb4 (Ladder.int_mul h2 Hf) (Ladder.int_mul h2 A2) (Ladder.int_mul A1 Hf) (Ladder.int_mul A1 A2), z2, z3, z4]
    ring
  · have e : ∀ q : Ω₀ × (Z × Z), H' q ^ 2 = H q ^ 2 + M (q.1, q.2.1) ^ 2 + (-2) * (H q * M (q.1, q.2.1)) := fun q => by
      simp only [eH]; ring
    simp only [e]
    rw [Ladder.integral_comb3 h2.integrable_sq A1.integrable_sq ((Ladder.int_mul h2 A1).const_mul _), integral_const_mul, z5, z6]
    ring

end Center

/-! ## The pull of a training row -/
section Pull
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]

/-- Mean centred loss at `z` given the seed `u`, the training rows `s` and the training row `w`; `n` training rows in total. -/
noncomputable def pull₀ (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (n c : ℕ) (u : 𝒰) (s : Fin c → Z) (z w : Z) : ℝ :=
  ∫ r : Fin (n - (c + 1)) → Z, gl T P u (rows s + {w} + rows r) z ∂Measure.pi fun _ => P

/-- The pull of the training row `w` on the loss at `z`: `pull₀` minus its mean over `w`. -/
noncomputable def pull (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (n c : ℕ) (u : 𝒰) (s : Fin c → Z) (z w : Z) : ℝ :=
  pull₀ T P n c u s z w - ∫ w', pull₀ T P n c u s z w' ∂P

/-- The law of a seed and `c` rows, and of two more rows. -/
noncomputable abbrev pairLaw (P : Measure Z) (ν : Measure 𝒰) (c : ℕ) : Measure ((𝒰 × (Fin c → Z)) × (Z × Z)) :=
  (ν.prod (Measure.pi fun _ : Fin c => P)).prod (P.prod P)

/-- The mean of the product of the two mutual pulls. -/
noncomputable def recip (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) (n c : ℕ) : ℝ :=
  ∫ q, pull T P n c q.1.1 q.1.2 q.2.1 q.2.2 * pull T P n c q.1.1 q.1.2 q.2.2 q.2.1 ∂pairLaw P ν c

end Pull

end Reciprocity
