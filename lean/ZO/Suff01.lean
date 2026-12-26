import ZO.Params
/-! # Lower bounds for coverage -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

section side
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]
  {p θ τ ε δ εN η : ℝ} {v : ℝ≥0} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ζ : Ξ → Pt K b → ℝ} {L : Ξ → ℝ}

lemma measurable_Rhat : Measurable (Rhat (K := K) (b := b)) := by unfold Rhat; fun_prop

theorem cov_side (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 0 < b) (p0 : 0 ≤ p) (hθ : 0 < θ)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hη : 0 < η) (hsm : θ * (b * p * δ * K) ≤ η / 3)
    (_two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (mℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (mR : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (tv : TVLe (fullLaw K b ℓ P) ((Q.prod (smoLaw K b)).map fun w => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) εN) {w : ℝ}
    (hw : η ≤ θ * (K * b) * w) :
    (gaussianReal 0 v).real (Icc (-(θ * (K * b) * w - η)) (θ * (K * b) * w - η))
      ≤ (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ w}
        + (ε + (K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2) + εN) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : 0 < θ * (K * b) := by positivity
  set y := θ * (K * b) * w - η with hy
  have y0 : 0 ≤ y := by rw [hy]; linarith
  have mO : Measurable fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2) :=
    (measurable_eTab h.meas δ).prodMk ((measurable_rTab δ p).comp measurable_snd)
  let S : Set (TR K b) := {o | |Rhat o.1 - avg o.2| ≤ w}
  have mS : MeasurableSet S :=
    measurableSet_le ((measurable_Rhat.comp measurable_fst).sub (measurable_avg.comp measurable_snd)).abs measurable_const
  let G : Set (Ξ × Smo K b) := {w | clash δ (ζ w.1) w.2 ∨
        η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1|}
  have hG := close_prob h hK hb p0 hθ.le d0 d1 hη hsm
  have t0 : 0 ≤ τ := le_trans (integral_nonneg fun _ => sq_nonneg _) h.near
  have hG' : (Q.prod (smoLaw K b)).real G ≤ K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hG
  have c1 := h.clt' (-y) y (by linarith)
  have c2 : Q.real {ξ | L ξ ∈ Icc (-y) y} = (Q.prod (smoLaw K b)).real {w | L w.1 ∈ Icc (-y) y} := by
    have mp : MeasurePreserving (Prod.fst : Ξ × Smo K b → Ξ) (Q.prod (smoLaw K b)) Q := measurePreserving_fst
    have := mp.measure_preimage (s := {ξ | L ξ ∈ Icc (-y) y}) (h.measL measurableSet_Icc).nullMeasurableSet
    exact congrArg ENNReal.toReal this.symm
  have c3 : (Q.prod (smoLaw K b)).real {w | L w.1 ∈ Icc (-y) y}
      ≤ (Q.prod (smoLaw K b)).real ((fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S)
        + (Q.prod (smoLaw K b)).real G := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases g : ω ∈ G
    · exact Or.inr g
    · refine Or.inl ?_
      have g' : |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ ω.1) ω.2)) - avg (rTab δ p ω.2)) - L ω.1| ≤ η :=
        not_lt.1 fun hh => g (Or.inr hh)
      have hω' : |L ω.1| ≤ y := abs_le.2 hω
      show |Rhat (eTab δ (ζ ω.1) ω.2) - avg (rTab δ p ω.2)| ≤ w
      rw [Rhat_eq (eTab_01 (h.two ω.1) ω.2)]
      set d := hatN K b (Nct (eTab δ (ζ ω.1) ω.2)) - avg (rTab δ p ω.2) with hd
      have h1 : |θ * (K * b) * d| ≤ θ * (K * b) * w := by
        have := abs_sub_abs_le_abs_sub (θ * (K * b) * d) (L ω.1)
        rw [hy] at hω'; linarith
      rw [abs_mul, abs_of_pos hs] at h1
      exact le_of_mul_le_mul_left h1 hs
  have c4 : (Q.prod (smoLaw K b)).real ((fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S)
      = ((Q.prod (smoLaw K b)).map fun w => (eTab δ (ζ w.1) w.2, rTab δ p w.2)).real S :=
    (map_measureReal_apply mO mS).symm
  have c5 := (abs_le.1 (tv S mS)).1
  have c6 : (fullLaw K b ℓ P).real S = (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ w} := by
    unfold fullLaw
    rw [map_measureReal_apply (mℓ.prodMk mR) mS]
    rfl
  rw [c4] at c3
  rw [c6] at c5
  rw [c2] at c1
  linarith

end side

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {q δ θ η s ε εN : ℝ} {c : ℕ} {v : ℝ≥0} {ℓ : Rule Z} {P₀ P₁ : Measure Z}
  [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

theorem cov_hard (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) {w : ℝ} (hw : η ≤ θ * (K * b) * w) :
    (gaussianReal 0 v).real (Icc (-(θ * (K * b) * w - η)) (θ * (K * b) * w - η))
      ≤ (sampleLaw K b P₁).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₁ x| ≤ w} + (errT K b q δ θ η s ε + εN) := by
  have p0 := pp_nonneg (K := K) (b := b) h.q0 h.q1
  have hK0 : 0 < K := by have := h.hK; omega
  have tv := r.tv1
  rw [idLaw_true] at tv
  have := cov_side h.hard hK0 h.hb p0 h.θ0 h.d0.le h.d1 h.η0 h.hsm r.two r.meas r.risk1 tv hw
  refine this.trans ?_
  have := h.d0; have := h.s0; have := h.ε0
  have x1 : 0 ≤ K * (s + 1) / (δ * (b + 1)) := by positivity
  have x2 : 0 ≤ K * b * δ * pp K b q := by positivity
  unfold errT
  linarith

theorem cov_easy (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) {w : ℝ} (hw : η ≤ θ * (K * b) * w) :
    (gaussianReal 0 1).real (Icc (-(θ * (K * b) * w - η)) (θ * (K * b) * w - η))
      ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ w} + (errT K b q δ θ η s ε + εN) := by
  have p0 := pp_nonneg (K := K) (b := b) h.q0 h.q1
  have hK0 : 0 < K := by have := h.hK; omega
  have tv := r.tv0
  rw [idLaw_false] at tv
  have := cov_side h.easy hK0 h.hb p0 h.θ0 h.d0.le h.d1 h.η0 h.hsm r.two r.meas r.risk0 tv hw
  refine this.trans ?_
  have := h.d0; have := h.s0; have := h.ε0
  have x1 : 0 ≤ K * (s + 1) / (δ * (b + 1)) := by positivity
  have x2 : 0 ≤ K * b * δ * pp K b q := by positivity
  have x3 : 0 ≤ 9 * (θ ^ 2 * K ^ 2 * b * (mm K b * q) ^ 2) / η ^ 2 := by positivity
  have x4 : (9 : ℝ) * 0 / η ^ 2 = 0 := by simp
  unfold errT
  rw [x4]
  linarith

end

end PriceOfTable.ZO
