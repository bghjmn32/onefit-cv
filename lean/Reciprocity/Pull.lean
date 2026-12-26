import Reciprocity.Influence
/-! # Size and reciprocity of the pull of one training row

The second moment of the pull is one increment of the overlap curve; two held-out rows that lie in each other's training sets have
covariance `recip`, which is at most that increment. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Facts
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n c : ℕ}

lemma mp_attach {Ψ : (Fin c → Z) × Z → (Fin (c + 1) → Z)}
    (hΨ : MeasurePreserving Ψ ((Measure.pi fun _ => P).prod P) (Measure.pi fun _ => P)) :
    MeasurePreserving (fun q : (𝒰 × (Fin c → Z)) × (Z × Z) => (q.1.1, (q.2.1, Ψ (q.1.2, q.2.2)))) (pairLaw P ν c)
      (ν.prod (P.prod (Measure.pi fun _ : Fin (c + 1) => P))) :=
  ((MeasurePreserving.id ν).prod (((MeasurePreserving.id P).prod hΨ).comp (mp_left_comm (Measure.pi fun _ : Fin c => P) P P))).comp
    (measurePreserving_prodAssoc ν (Measure.pi fun _ : Fin c => P) (P.prod P))

/-- The integrand of `pull₀`. -/
lemma SqAt.integrand (h : SqAt T P ν n) (hc : c + 1 ≤ n) :
    Measurable (fun q : ((𝒰 × (Fin c → Z)) × (Z × Z)) × (Fin (n - (c + 1)) → Z) =>
      gl T P q.1.1.1 (rows q.1.1.2 + {q.1.2.2} + rows q.2) q.1.2.1) ∧
    MemLp (fun q : ((𝒰 × (Fin c → Z)) × (Z × Z)) × (Fin (n - (c + 1)) → Z) =>
      gl T P q.1.1.1 (rows q.1.1.2 + {q.1.2.2} + rows q.2) q.1.2.1) 2 ((pairLaw P ν c).prod (Measure.pi fun _ => P)) := by
  obtain ⟨Ψ, m1, m2⟩ := glue_row P (rfl : c + 1 = c + 1)
  obtain ⟨b1, b2⟩ := h.block (Nat.add_sub_cancel' hc)
  have mp := (mp_attach (ν := ν) m1).prod (MeasurePreserving.id (Measure.pi fun _ : Fin (n - (c + 1)) => P))
  have e : (fun q : ((𝒰 × (Fin c → Z)) × (Z × Z)) × (Fin (n - (c + 1)) → Z) =>
        gl T P q.1.1.1 (rows q.1.1.2 + {q.1.2.2} + rows q.2) q.1.2.1)
      = (fun q : (𝒰 × Z × (Fin (c + 1) → Z)) × (Fin (n - (c + 1)) → Z) => gl T P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1)
        ∘ (Prod.map (fun q : (𝒰 × (Fin c → Z)) × (Z × Z) => (q.1.1, (q.2.1, Ψ (q.1.2, q.2.2)))) id) := by
    funext q
    show _ = gl T P q.1.1.1 (rows (Ψ (q.1.1.2, q.1.2.2)) + rows q.2) q.1.2.1
    rw [m2]
  rw [e]
  exact ⟨b1.comp mp.measurable, b2.comp_measurePreserving mp⟩

/-- `pull₀` is square integrable and its second moment is the curve at `c + 1`. -/
lemma pull₀_sq (h : SqAt T P ν n) (hc : c + 1 ≤ n) :
    Measurable (fun q : (𝒰 × (Fin c → Z)) × (Z × Z) => pull₀ T P n c q.1.1 q.1.2 q.2.1 q.2.2) ∧
    MemLp (fun q : (𝒰 × (Fin c → Z)) × (Z × Z) => pull₀ T P n c q.1.1 q.1.2 q.2.1 q.2.2) 2 (pairLaw P ν c) ∧
    ∫ q, pull₀ T P n c q.1.1 q.1.2 q.2.1 q.2.2 ^ 2 ∂pairLaw P ν c = ov T P ν n (c + 1) := by
  obtain ⟨i1, i2⟩ := h.integrand hc
  refine ⟨(i1.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin (n - (c + 1)) => P)).measurable,
    Ladder.memLp_integral_right i1 i2, ?_⟩
  obtain ⟨Ψ, m1, m2⟩ := glue_row P (rfl : c + 1 = c + 1)
  obtain ⟨b1, b2⟩ := h.block (Nat.add_sub_cancel' hc)
  have F2 := (Ladder.memLp_integral_right b1 b2).integrable_sq
  rw [(ov_eq_sq h hc).2, ← Ladder.mp_integral (mp_attach (ν := ν) m1) F2.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show pull₀ T P n c q.1.1 q.1.2 q.2.1 q.2.2 ^ 2
    = (∫ t : Fin (n - (c + 1)) → Z, gl T P q.1.1 (rows (Ψ (q.1.2, q.2.2)) + rows t) q.2.1 ∂Measure.pi fun _ => P) ^ 2
  rw [m2]; rfl

/-- `pull₀` has mean zero over the scored row. -/
lemma pull₀_mean (h : SqAt T P ν n) (hc : c + 1 ≤ n) :
    ∀ᵐ q : (𝒰 × (Fin c → Z)) × Z ∂(ν.prod (Measure.pi fun _ => P)).prod P, ∫ z, pull₀ T P n c q.1.1 q.1.2 z q.2 ∂P = 0 := by
  let ρ : Measure (Fin (n - (c + 1)) → Z) := Measure.pi fun _ => P
  have a := (measurePreserving_prodAssoc ((ν.prod (Measure.pi fun _ : Fin c => P)).prod P) P ρ).symm MeasurableEquiv.prodAssoc
  have mp := ((mp_in' (μ := ν.prod (Measure.pi fun _ : Fin c => P)) (P := P)).prod (MeasurePreserving.id ρ)).comp a
  have i := ((h.integrand hc).2.comp_measurePreserving mp).integrable one_le_two
  filter_upwards [i.prod_right_ae] with q hq
  have hq' : Integrable (Function.uncurry fun (z : Z) (r : Fin (n - (c + 1)) → Z) =>
      gl T P q.1.1 (rows q.1.2 + {q.2} + rows r) z) (P.prod ρ) := hq
  show ∫ z, ∫ r, gl T P q.1.1 (rows q.1.2 + {q.2} + rows r) z ∂ρ ∂P = 0
  rw [integral_integral_swap hq']
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun r => gl_mean _ _)

/-- The mean of `pull₀` over the training row has second moment the curve at `c`. -/
lemma pull₀_partial (h : SqAt T P ν n) (hc : c + 1 ≤ n) :
    ∫ q : (𝒰 × (Fin c → Z)) × Z, (∫ w, pull₀ T P n c q.1.1 q.1.2 q.2 w ∂P) ^ 2 ∂(ν.prod (Measure.pi fun _ => P)).prod P
      = ov T P ν n c := by
  obtain ⟨Ψ, m1, m2⟩ := row_glue P (show n - (c + 1) + 1 = n - c by omega)
  obtain ⟨b1, b2⟩ := h.block (Nat.add_sub_cancel' (show c ≤ n by omega))
  have F2 := (Ladder.memLp_integral_right b1 b2).integrable_sq
  have mp : MeasurePreserving (fun q : (𝒰 × (Fin c → Z)) × Z => (q.1.1, (q.2, q.1.2)))
      ((ν.prod (Measure.pi fun _ => P)).prod P) (ν.prod (P.prod (Measure.pi fun _ : Fin c => P))) :=
    ((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc ν _ P)
  rw [(ov_eq_sq h (show c ≤ n by omega)).2, ← Ladder.mp_integral mp F2.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [mp.quasiMeasurePreserving.ae (b2.integrable one_le_two).prod_right_ae] with q hq
  have hq' : Integrable (fun t : Fin (n - c) → Z => gl T P q.1.1 (rows q.1.2 + rows t) q.2) (Measure.pi fun _ => P) := hq
  show (∫ w, ∫ r : Fin (n - (c + 1)) → Z, gl T P q.1.1 (rows q.1.2 + {w} + rows r) q.2 ∂(Measure.pi fun _ => P) ∂P) ^ 2
    = (∫ t : Fin (n - c) → Z, gl T P q.1.1 (rows q.1.2 + rows t) q.2 ∂Measure.pi fun _ => P) ^ 2
  have i2 : Integrable (fun p : Z × (Fin (n - (c + 1)) → Z) => gl T P q.1.1 (rows q.1.2 + rows (Ψ p)) q.2)
      (P.prod (Measure.pi fun _ => P)) := m1.integrable_comp_of_integrable hq'
  rw [← Ladder.mp_integral m1 hq'.aestronglyMeasurable]
  show _ = (∫ p : Z × (Fin (n - (c + 1)) → Z), gl T P q.1.1 (rows q.1.2 + rows (Ψ p)) q.2 ∂P.prod (Measure.pi fun _ => P)) ^ 2
  rw [integral_prod _ i2]
  simp only [m2, add_assoc]

/-- The pull: square integrable, second moment one increment of the curve, and the reciprocal product. -/
theorem pull_facts (h : SqAt T P ν n) (hc : c + 1 ≤ n) :
    MemLp (fun q : (𝒰 × (Fin c → Z)) × (Z × Z) => pull T P n c q.1.1 q.1.2 q.2.1 q.2.2) 2 (pairLaw P ν c) ∧
    recip T P ν n c = ∫ q, pull₀ T P n c q.1.1 q.1.2 q.2.1 q.2.2 * pull₀ T P n c q.1.1 q.1.2 q.2.2 q.2.1 ∂pairLaw P ν c ∧
    ∫ q, pull T P n c q.1.1 q.1.2 q.2.1 q.2.2 ^ 2 ∂pairLaw P ν c = ov T P ν n (c + 1) - ov T P ν n c := by
  obtain ⟨p1, p2, p3⟩ := pull₀_sq h hc
  obtain ⟨c1, c2, c3⟩ := center_second p1 p2 (pull₀_mean h hc)
    (H' := fun q => pull T P n c q.1.1 q.1.2 q.2.1 q.2.2) fun q => rfl
  exact ⟨c1, c2, by rw [c3, p3, pull₀_partial h hc]⟩

/-- Size bounds reciprocity. -/
theorem abs_recip_le (h : SqAt T P ν n) (hc : c + 1 ≤ n) : |recip T P ν n c| ≤ ov T P ν n (c + 1) - ov T P ν n c := by
  obtain ⟨c1, -, c3⟩ := pull_facts h hc
  have c1' := c1.comp_measurePreserving (mp_flip (μ := ν.prod (Measure.pi fun _ : Fin c => P)) (P := P))
  have e : ∫ q, pull T P n c q.1.1 q.1.2 q.2.2 q.2.1 ^ 2 ∂pairLaw P ν c = ov T P ν n (c + 1) - ov T P ν n c := by
    rw [← c3]
    exact Ladder.mp_integral (mp_flip (μ := ν.prod (Measure.pi fun _ : Fin c => P)) (P := P)) c1.integrable_sq.aestronglyMeasurable
  have i2 : Integrable (fun q : (𝒰 × (Fin c → Z)) × (Z × Z) => pull T P n c q.1.1 q.1.2 q.2.2 q.2.1 ^ 2) (pairLaw P ν c) :=
    c1'.integrable_sq
  calc |recip T P ν n c| ≤ ∫ q, |pull T P n c q.1.1 q.1.2 q.2.1 q.2.2 * pull T P n c q.1.1 q.1.2 q.2.2 q.2.1| ∂pairLaw P ν c :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q, (2⁻¹ * pull T P n c q.1.1 q.1.2 q.2.1 q.2.2 ^ 2 + 2⁻¹ * pull T P n c q.1.1 q.1.2 q.2.2 q.2.1 ^ 2) ∂pairLaw P ν c := by
        refine integral_mono (Ladder.int_mul c1 c1').abs ((c1.integrable_sq.const_mul _).add (i2.const_mul _)) fun q => ?_
        show |_ * _| ≤ _
        rw [abs_mul]
        nlinarith [sq_nonneg (|pull T P n c q.1.1 q.1.2 q.2.1 q.2.2| - |pull T P n c q.1.1 q.1.2 q.2.2 q.2.1|),
          sq_abs (pull T P n c q.1.1 q.1.2 q.2.1 q.2.2), sq_abs (pull T P n c q.1.1 q.1.2 q.2.2 q.2.1)]
    _ = _ := by
        rw [integral_add (c1.integrable_sq.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, c3, e]; ring

end Facts

end Reciprocity
