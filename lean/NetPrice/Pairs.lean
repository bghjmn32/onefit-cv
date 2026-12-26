import NetPrice.Mix
/-! # Measure-theoretic tools for the upper bound -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open CVNet
universe u

theorem cs2 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) {a b : ℝ≥0∞} (h1 : ∫⁻ x, f x ^ 2 ∂μ ≤ a) (h2 : ∫⁻ x, g x ^ 2 ∂μ ≤ b) :
    ∫⁻ x, f x * g x ∂μ ≤ (a * b) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num)))

theorem ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal √x = ENNReal.ofReal x ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]

theorem ofReal_abs_int_le {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ) :
    ENNReal.ofReal |∫ x, f x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
  have h := eNorm_integral_le_lintegral_eNorm (μ := μ) f
  simpa only [Real.eNorm_eq_ofReal_abs] using h

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]

theorem mp_eval (q : Pt K b) : MeasurePreserving (fun x : Pt K b → Z => x q) (sampleLaw K b P) P := by
  unfold sampleLaw; exact measurePreserving_eval (fun _ : Pt K b => P) q

theorem mp_pc (c : Prop) [Decidable c] :
    MeasurePreserving (fun w : Z × Z => if c then w.2 else w.1) (P.prod P) P := by
  by_cases h : c
  · simp only [h, ite_true]; exact measurePreserving_snd
  · simp only [h, ite_false]; exact measurePreserving_fst

theorem one_pt (q : Pt K b) {g : Z → ℝ} (hg : Measurable g) {Y : (Pt K b → Z) → ℝ≥0∞}
    (hY : ∀ x, ENNReal.ofReal |g (x q)| ≤ Y x) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, Y x ^ 2 ∂sampleLaw K b P ≤ ENNReal.ofReal B) :
    Integrable (fun z => g z ^ 2) P ∧ ∫ z, g z ^ 2 ∂P ≤ B := by
  have m : Measurable fun z => ENNReal.ofReal (g z ^ 2) := (hg.pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂P ≤ ENNReal.ofReal B := by
    rw [← (mp_eval (K := K) (b := b) P q).lintegral_comp m]
    refine (lintegral_mono fun x => ?_).trans h
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    exact pow_le_pow_left (hY x) 2
  have h0 : ∀ z, 0 ≤ g z ^ 2 := fun z => sq_nonneg _
  refine ⟨⟨(hg.pow_const 2).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
    exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) (hg.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB h1

theorem lint_up2 (q : Pt K b) {H : (Pt K b → Z) × (Pt K b → Z) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, ∫⁻ w : Z × Z, H (Function.update p.1 q w.1, Function.update p.2 q w.2) ∂(P.prod P)
        ∂((sampleLaw K b P).prod (sampleLaw K b P))
      = ∫⁻ p, H p ∂((sampleLaw K b P).prod (sampleLaw K b P)) := by
  have h := mp_up (K := K) (b := b) P q
  rw [← h.lintegral_comp hH]
  exact (lintegral_prod (fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) =>
    H (Function.update r.1.1 q r.2.1, Function.update r.1.2 q r.2.2)) (hH.comp h.measurable).aemeasurable).symm

theorem lint_pair {i j : Pt K b} (hij : i ≠ j) (A S : Finset (Pt K b)) {H : Z × Z → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), H (mix A p.1 p.2 i, mix S p.1 p.2 j)
        ∂((sampleLaw K b P).prod (sampleLaw K b P))
      = ∫⁻ z', ∫⁻ z, H (z, z') ∂P ∂P := by
  have m1 : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => mix A p.1 p.2 i :=
    (measurable_pi_apply i).comp (measurable_mix A)
  have m2 : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => mix S p.1 p.2 j :=
    (measurable_pi_apply j).comp (measurable_mix S)
  have mG : Measurable fun t : Z => ∫⁻ z, H (z, t) ∂P := hH.lintegral_prod_left'
  rw [← lint_up2 P i (H := fun p => H (mix A p.1 p.2 i, mix S p.1 p.2 j)) (hH.comp (m1.prodMk m2))]
  have e : ∀ p : (Pt K b → Z) × (Pt K b → Z),
      ∫⁻ w : Z × Z, H (mix A (Function.update p.1 i w.1) (Function.update p.2 i w.2) i,
        mix S (Function.update p.1 i w.1) (Function.update p.2 i w.2) j) ∂(P.prod P)
        = ∫⁻ z, H (z, mix S p.1 p.2 j) ∂P := by
    intro p
    have e1 : ∀ w : Z × Z, H (mix A (Function.update p.1 i w.1) (Function.update p.2 i w.2) i,
        mix S (Function.update p.1 i w.1) (Function.update p.2 i w.2) j)
        = H (if i ∈ A then w.2 else w.1, mix S p.1 p.2 j) := by
      intro w
      rw [mix_update, mix_update, Function.update_self, Function.update_of_ne hij.symm]
    simp only [e1]
    exact (mp_pc P (i ∈ A)).lintegral_comp (f := fun z => H (z, mix S p.1 p.2 j))
      (hH.comp (measurable_id.prodMk measurable_const))
  simp only [e]
  rw [(mp_mix P S).lintegral_comp (f := fun x : Pt K b → Z => ∫⁻ z, H (z, x j) ∂P)
    (mG.comp (measurable_pi_apply j))]
  exact (mp_eval (K := K) (b := b) P j).lintegral_comp mG

theorem outer_main {i j : Pt K b} (hij : i ≠ j) (A S : Finset (Pt K b)) {Y Y' : (Pt K b → Z) → ℝ≥0∞}
    (m : Measurable Y) (m' : Measurable Y') {H : Z × Z → ℝ≥0∞} (hH : Measurable H) {B B' BK : ℝ≥0∞}
    (h : ∫⁻ x, Y x ^ 4 ∂sampleLaw K b P ≤ B) (h' : ∫⁻ x, Y' x ^ 4 ∂sampleLaw K b P ≤ B')
    (hK : ∫⁻ z', ∫⁻ z, H (z, z') ∂P ∂P ≤ BK) :
    ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), (Y (mix A p.1 p.2) * Y' (mix S p.1 p.2))
        * H (mix A p.1 p.2 i, mix S p.1 p.2 j) ^ (1 / 2 : ℝ) ∂((sampleLaw K b P).prod (sampleLaw K b P))
      ≤ ((B * B') ^ (1 / 2 : ℝ) * BK) ^ (1 / 2 : ℝ) := by
  have cA : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => Y (mix A p.1 p.2) := m.comp (measurable_mix A)
  have cS : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => Y' (mix S p.1 p.2) := m'.comp (measurable_mix S)
  have cH : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => H (mix A p.1 p.2 i, mix S p.1 p.2 j) :=
    hH.comp (((measurable_pi_apply i).comp (measurable_mix A)).prodMk
      ((measurable_pi_apply j).comp (measurable_mix S)))
  have e4 : ∀ t : ℝ≥0∞, (t ^ 2) ^ 2 = t ^ 4 := fun t => by rw [← pow_mul]
  have g1 : ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), (Y (mix A p.1 p.2) * Y' (mix S p.1 p.2)) ^ 2
      ∂((sampleLaw K b P).prod (sampleLaw K b P)) ≤ (B * B') ^ (1 / 2 : ℝ) := by
    have e : ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), (Y (mix A p.1 p.2) * Y' (mix S p.1 p.2)) ^ 2
        ∂((sampleLaw K b P).prod (sampleLaw K b P))
        = ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), Y (mix A p.1 p.2) ^ 2 * Y' (mix S p.1 p.2) ^ 2
          ∂((sampleLaw K b P).prod (sampleLaw K b P)) := lintegral_congr fun p => mul_pow _ _ _
    rw [e]
    refine cs2 (cA.pow_const 2) (cS.pow_const 2) ?_ ?_
    · refine le_trans (le_of_eq ?_) h
      rw [← (mp_mix P A).lintegral_comp (f := fun x => Y x ^ 4) (m.pow_const 4)]
      exact lintegral_congr fun p => e4 _
    · refine le_trans (le_of_eq ?_) h'
      rw [← (mp_mix P S).lintegral_comp (f := fun x => Y' x ^ 4) (m'.pow_const 4)]
      exact lintegral_congr fun p => e4 _
  have g2 : ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), (H (mix A p.1 p.2 i, mix S p.1 p.2 j) ^ (1 / 2 : ℝ)) ^ 2
      ∂((sampleLaw K b P).prod (sampleLaw K b P)) ≤ BK := by
    refine le_trans (le_of_eq ?_) hK
    rw [← lint_pair P hij A S hH]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  exact cs2 (cA.mul cS) (cH.pow_const _) g1 g2

theorem outer_prod (A S : Finset (Pt K b)) {Y Y' : (Pt K b → Z) → ℝ≥0∞} (m : Measurable Y) (m' : Measurable Y')
    {B B' : ℝ≥0∞} (h : ∫⁻ x, Y x ^ 2 ∂sampleLaw K b P ≤ B) (h' : ∫⁻ x, Y' x ^ 2 ∂sampleLaw K b P ≤ B') :
    ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), Y (mix A p.1 p.2) * Y' (mix S p.1 p.2)
        ∂((sampleLaw K b P).prod (sampleLaw K b P)) ≤ (B * B') ^ (1 / 2 : ℝ) := by
  refine cs2 (m.comp (measurable_mix A)) (m'.comp (measurable_mix S)) ?_ ?_
  · exact (le_of_eq ((mp_mix P A).lintegral_comp (f := fun x => Y x ^ 2) (m.pow_const _))).trans h
  · exact (le_of_eq ((mp_mix P S).lintegral_comp (f := fun x => Y' x ^ 2) (m'.pow_const _))).trans h'

theorem outer_rem (q : Pt K b) (A S : Finset (Pt K b)) {Y2 Y2' Y3 Y3' : (Pt K b → Z) → ℝ≥0∞}
    (m2 : Measurable Y2) (m2' : Measurable Y2') (m3 : Measurable Y3) (m3' : Measurable Y3')
    {B2 B2' B3 B3' : ℝ≥0∞}
    (i2 : ∫⁻ x, Y2 x ^ 2 ∂sampleLaw K b P ≤ B2) (i2' : ∫⁻ x, Y2' x ^ 2 ∂sampleLaw K b P ≤ B2')
    (i3 : ∫⁻ x, Y3 x ^ 2 ∂sampleLaw K b P ≤ B3) (i3' : ∫⁻ x, Y3' x ^ 2 ∂sampleLaw K b P ≤ B3') :
    ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), ∫⁻ w : Z × Z,
        (Y3 (Function.update (mix A p.1 p.2) q (if q ∈ A then w.2 else w.1))
            * Y2' (Function.update (mix S p.1 p.2) q (if q ∈ S then w.2 else w.1))
          + Y2 (Function.update (mix A p.1 p.2) q (if q ∈ A then w.2 else w.1))
            * Y3' (Function.update (mix S p.1 p.2) q (if q ∈ S then w.2 else w.1))) ∂(P.prod P)
        ∂((sampleLaw K b P).prod (sampleLaw K b P))
      ≤ (B3 * B2') ^ (1 / 2 : ℝ) + (B2 * B3') ^ (1 / 2 : ℝ) := by
  have mR1 : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => Y3 (mix A p.1 p.2) * Y2' (mix S p.1 p.2) :=
    (m3.comp (measurable_mix A)).mul (m2'.comp (measurable_mix S))
  have mR2 : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => Y2 (mix A p.1 p.2) * Y3' (mix S p.1 p.2) :=
    (m2.comp (measurable_mix A)).mul (m3'.comp (measurable_mix S))
  have e := lint_up2 P q (H := fun p : (Pt K b → Z) × (Pt K b → Z) => Y3 (mix A p.1 p.2) * Y2' (mix S p.1 p.2)
      + Y2 (mix A p.1 p.2) * Y3' (mix S p.1 p.2)) (mR1.add mR2)
  simp only [mix_update] at e
  rw [e, lintegral_add_left mR1]
  exact add_le_add (outer_prod P A S m3 m2' i3 i2') (outer_prod P A S m2 m3' i2 i3')

theorem outer_all {i j : Pt K b} (hij : i ≠ j) (q : Pt K b) (A S : Finset (Pt K b))
    {Y1 Y1' Y2 Y2' Y3 Y3' : (Pt K b → Z) → ℝ≥0∞} (m1 : Measurable Y1) (m1' : Measurable Y1')
    (m2 : Measurable Y2) (m2' : Measurable Y2') (m3 : Measurable Y3) (m3' : Measurable Y3')
    (H : Z × Z → ℝ≥0∞) (hH : Measurable H) {B1 B1' B2 B2' B3 B3' BK : ℝ≥0∞}
    (i1 : ∫⁻ x, Y1 x ^ 4 ∂sampleLaw K b P ≤ B1) (i1' : ∫⁻ x, Y1' x ^ 4 ∂sampleLaw K b P ≤ B1')
    (i2 : ∫⁻ x, Y2 x ^ 2 ∂sampleLaw K b P ≤ B2) (i2' : ∫⁻ x, Y2' x ^ 2 ∂sampleLaw K b P ≤ B2')
    (i3 : ∫⁻ x, Y3 x ^ 2 ∂sampleLaw K b P ≤ B3) (i3' : ∫⁻ x, Y3' x ^ 2 ∂sampleLaw K b P ≤ B3')
    (iK : ∫⁻ z', ∫⁻ z, H (z, z') ∂P ∂P ≤ BK) :
    ∫⁻ p : (Pt K b → Z) × (Pt K b → Z), ((Y1 (mix A p.1 p.2) * Y1' (mix S p.1 p.2))
          * H (mix A p.1 p.2 i, mix S p.1 p.2 j) ^ (1 / 2 : ℝ)
        + ∫⁻ w : Z × Z, (Y3 (Function.update (mix A p.1 p.2) q (if q ∈ A then w.2 else w.1))
              * Y2' (Function.update (mix S p.1 p.2) q (if q ∈ S then w.2 else w.1))
            + Y2 (Function.update (mix A p.1 p.2) q (if q ∈ A then w.2 else w.1))
              * Y3' (Function.update (mix S p.1 p.2) q (if q ∈ S then w.2 else w.1))) ∂(P.prod P))
        ∂((sampleLaw K b P).prod (sampleLaw K b P))
      ≤ ((B1 * B1') ^ (1 / 2 : ℝ) * BK) ^ (1 / 2 : ℝ) + ((B3 * B2') ^ (1 / 2 : ℝ) + (B2 * B3') ^ (1 / 2 : ℝ)) := by
  have cH : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => H (mix A p.1 p.2 i, mix S p.1 p.2 j) :=
    hH.comp (((measurable_pi_apply i).comp (measurable_mix A)).prodMk
      ((measurable_pi_apply j).comp (measurable_mix S)))
  have c1 : Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => (Y1 (mix A p.1 p.2) * Y1' (mix S p.1 p.2))
      * H (mix A p.1 p.2 i, mix S p.1 p.2 j) ^ (1 / 2 : ℝ) :=
    ((m1.comp (measurable_mix A)).mul (m1'.comp (measurable_mix S))).mul (cH.pow_const _)
  rw [lintegral_add_left c1]
  exact add_le_add (outer_main P hij A S m1 m1' hH i1 i1' iK) (outer_rem P q A S m2 m2' m3 m3' i2 i2' i3 i3')

end
end NetPrice
