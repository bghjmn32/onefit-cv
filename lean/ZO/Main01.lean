import ZO.Transfer
import ZO.Ideal2
import ZO.Sym
/-! # The main inequality for the misclassification loss -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

lemma vol_Ibig {K b : ℕ} {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) (A B : (Fin K → ℕ) → ℝ) (N : Fin K → ℕ) :
    volume (Ibig K b θ η A B N) ≤ ENNReal.ofReal (θ * (K * b)) * ENNReal.ofReal (B N - A N) + ENNReal.ofReal (2 * η) := by
  by_cases h : A N ≤ B N
  · rw [Ibig_of_le h, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (sub_nonneg.2 h)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · rw [Ibig_of_not h]; simp

lemma idLaw_true {K b : ℕ} (q p δ : ℝ) : idLaw K b true q p δ
    = ((swLaw (Tup K b)).prod (smoLaw K b)).map fun w => (eTab δ (zHard K b q w.1) w.2, rTab δ p w.2) := by
  have mp : MeasurePreserving (fun w : (Tup K b → ℝ) × (Pt K b → ℝ) × Smo K b => (w.1, w.2.2)) (idBase K b)
      ((swLaw (Tup K b)).prod (smoLaw K b)) := by
    refine ⟨measurable_fst.prodMk (measurable_snd.comp measurable_snd), ?_⟩
    have h := Measure.map_prod_map (swLaw (Tup K b)) ((swLaw (Pt K b)).prod (smoLaw K b)) measurable_id
      (measurable_snd (α := Pt K b → ℝ) (β := Smo K b))
    rw [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h.symm
  have m : Measurable fun w : (Tup K b → ℝ) × Smo K b => (eTab δ (zHard K b q w.1) w.2, rTab δ p w.2) :=
    (measurable_eTab measurable_zHard δ).prodMk ((measurable_rTab δ p).comp measurable_snd)
  rw [← mp.map_eq, Measure.map_map m mp.measurable]
  unfold idLaw
  congr 1

lemma idLaw_false {K b : ℕ} (q p δ : ℝ) : idLaw K b false q p δ
    = ((swLaw (Pt K b)).prod (smoLaw K b)).map fun w => (eTab δ (zEasy K b p w.1) w.2, rTab δ p w.2) := by
  have mp : MeasurePreserving (fun w : (Tup K b → ℝ) × (Pt K b → ℝ) × Smo K b => w.2) (idBase K b)
      ((swLaw (Pt K b)).prod (smoLaw K b)) := measurePreserving_snd
  have m : Measurable fun w : (Pt K b → ℝ) × Smo K b => (eTab δ (zEasy K b p w.1) w.2, rTab δ p w.2) :=
    (measurable_eTab measurable_zEasy δ).prodMk ((measurable_rTab δ p).comp measurable_snd)
  rw [← mp.map_eq, Measure.map_map m mp.measurable]
  unfold idLaw
  congr 1

/-- All parameters and the conditions the errors have to meet, collected in one place. -/
structure Par (K b : ℕ) (q δ θ η s ε : ℝ) (c : ℕ) (v : ℝ≥0) : Prop where
  hK : 2 ≤ K
  hb : 0 < b
  q0 : 0 ≤ q
  q1 : q ≤ 1
  d0 : 0 < δ
  d1 : δ ≤ 1
  θ0 : 0 < θ
  η0 : 0 < η
  s0 : 0 < s
  ε0 : 0 ≤ ε
  hsm : θ * (b * pp K b q * δ * K) ≤ η / 3
  hps : b * pp K b q ≤ s ^ 2
  hc : |b * pp K b q - c| ≤ 1
  hv : v ≠ 0
  hard : Base K b (pp K b q) θ (θ ^ 2 * K ^ 2 * b * (mm K b * q) ^ 2) ε v (swLaw (Tup K b)) (zHard K b q)
    (wsum (sw q) q θ mult)
  easy : Base K b (pp K b q) θ 0 ε 1 (swLaw (Pt K b)) (zEasy K b (pp K b q))
    (wsum (sw (pp K b q)) (pp K b q) θ fun _ => 1)

/-- The total error in the ideal world (without the `2εN` between the actual problem and the
ideal one). -/
noncomputable def errT (K b : ℕ) (q δ θ η s ε : ℝ) : ℝ :=
  ((K * b * δ * pp K b q + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * (θ ^ 2 * K ^ 2 * b * (mm K b * q) ^ 2) / η ^ 2)
    + K * (s + 1) / (δ * (b + 1)) + ε) + (K * b * δ * pp K b q + K * (s + 1) / (δ * (b + 1)))

section
variable {K b : ℕ} {q δ θ η s ε : ℝ} {c : ℕ} {v : ℝ≥0}

lemma errT_nonneg (h : Par K b q δ θ η s ε c v) : 0 ≤ errT K b q δ θ η s ε := by
  have := pp_nonneg (K := K) (b := b) h.q0 h.q1
  have := h.d0; have := h.s0; have := h.ε0
  unfold errT; positivity

theorem ideal_compare (h : Par K b q δ θ η s ε c v) (A B : (Fin K → ℕ) → ℝ) :
    (idLaw K b true q (pp K b q) δ) {o | A (Nct o.1) ≤ avg o.2 ∧ avg o.2 ≤ B (Nct o.1)}
      ≤ ∫⁻ o, gaussianReal 0 v (Ibig K b θ η A B (Nct o.1)) ∂idLaw K b false q (pp K b q) δ
        + ENNReal.ofReal (errT K b q δ θ η s ε) := by
  have p0 := pp_nonneg (K := K) (b := b) h.q0 h.q1
  have m1 : Measurable fun w : (Tup K b → ℝ) × Smo K b => (eTab δ (zHard K b q w.1) w.2, rTab δ (pp K b q) w.2) :=
    (measurable_eTab measurable_zHard δ).prodMk ((measurable_rTab δ _).comp measurable_snd)
  have m0 : Measurable fun w : (Pt K b → ℝ) × Smo K b => (eTab δ (zEasy K b (pp K b q) w.1) w.2, rTab δ (pp K b q) w.2) :=
    (measurable_eTab measurable_zEasy δ).prodMk ((measurable_rTab δ _).comp measurable_snd)
  have mN : Measurable fun o : TR K b => Nct o.1 := measurable_Nct.comp measurable_fst
  have mA : Measurable fun o : TR K b => A (Nct o.1) := (Measurable.of_discrete (f := A)).comp mN
  have mB : Measurable fun o : TR K b => B (Nct o.1) := (Measurable.of_discrete (f := B)).comp mN
  have mr : Measurable fun o : TR K b => avg o.2 := measurable_avg.comp measurable_snd
  have mS : MeasurableSet {o : TR K b | A (Nct o.1) ≤ avg o.2 ∧ avg o.2 ≤ B (Nct o.1)} :=
    (measurableSet_le mA mr).inter (measurableSet_le mr mB)
  have mf : Measurable fun o : TR K b => gaussianReal 0 v (Ibig K b θ η A B (Nct o.1)) :=
    (Measurable.of_discrete (f := fun N => gaussianReal 0 v (Ibig K b θ η A B N))).comp mN
  rw [idLaw_true, idLaw_false, Measure.map_apply m1 mS, lintegral_map mf m0]
  have hK0 : 0 < K := by have := h.hK; omega
  have c1 := cover_le h.hard hK0 h.hb p0 h.θ0 h.d0 h.d1 h.η0 h.hsm h.s0 h.hps h.hc h.ε0 A B
  have c2 := easy_ge h.easy p0 h.d0 h.d1 h.s0 h.hps h.hc (f := fun N => gaussianReal 0 v (Ibig K b θ η A B N))
    fun N => prob_le_one
  refine c1.trans ((add_le_add c2 le_rfl).trans (le_of_eq ?_))
  have := h.d0; have := h.s0; have := h.ε0
  unfold errT
  rw [ENNReal.ofReal_add (p := (K * b * δ * pp K b q + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2
      + 9 * (θ ^ 2 * K ^ 2 * b * (mm K b * q) ^ 2) / η ^ 2) + K * (s + 1) / (δ * (b + 1)) + ε)
      (by positivity) (by positivity)]
  rw [add_assoc, add_comm (ENNReal.ofReal (K * b * δ * pp K b q + K * (s + 1) / (δ * (b + 1))))]

variable {Z : Type*} [MeasurableSpace Z] {ℓ : Rule Z} {P₀ P₁ : Measure Z} [IsProbabilityMeasure P₀]
  [IsProbabilityMeasure P₁] {εN : ℝ}

/-- Closeness of a pair of populations to the ideal laws, together with measurability. -/
structure Real2 (K b : ℕ) (q δ εN : ℝ) (ℓ : Rule Z) (P₀ P₁ : Measure Z) : Prop where
  meas : Measurable (lossTable (K := K) (b := b) ℓ)
  two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1
  risk0 : Measurable (foldRisk (K := K) (b := b) ℓ P₀)
  risk1 : Measurable (foldRisk (K := K) (b := b) ℓ P₁)
  tv0 : TVLe (fullLaw K b ℓ P₀) (idLaw K b false q (pp K b q) δ) εN
  tv1 : TVLe (fullLaw K b ℓ P₁) (idLaw K b true q (pp K b q) δ) εN

lemma Rbar_avg (P : Measure Z) (x : Pt K b → Z) : Rbar ℓ P x = avg (foldRisk ℓ P x) := rfl

lemma real_compare (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) (A B : (Fin K → ℕ) → ℝ) :
    (sampleLaw K b P₁) {x | A (Nct (lossTable ℓ x)) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (Nct (lossTable ℓ x))}
      ≤ ∫⁻ x, gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
        + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN) := by
  have m1 : Measurable fun x : Pt K b → Z => (lossTable ℓ x, foldRisk ℓ P₁ x) := r.meas.prodMk r.risk1
  have m0 : Measurable fun x : Pt K b → Z => (lossTable ℓ x, foldRisk ℓ P₀ x) := r.meas.prodMk r.risk0
  have i1 : IsProbabilityMeasure (fullLaw K b ℓ P₁) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have i0 : IsProbabilityMeasure (fullLaw K b ℓ P₀) := (Measure.isProbabilityMeasure_map_iff m0.aemeasurable).2 inferInstance
  have mN : Measurable fun o : TR K b => Nct o.1 := measurable_Nct.comp measurable_fst
  have mA : Measurable fun o : TR K b => A (Nct o.1) := (Measurable.of_discrete (f := A)).comp mN
  have mB : Measurable fun o : TR K b => B (Nct o.1) := (Measurable.of_discrete (f := B)).comp mN
  have mr : Measurable fun o : TR K b => avg o.2 := measurable_avg.comp measurable_snd
  have mS : MeasurableSet {o : TR K b | A (Nct o.1) ≤ avg o.2 ∧ avg o.2 ≤ B (Nct o.1)} :=
    (measurableSet_le mA mr).inter (measurableSet_le mr mB)
  have mf : Measurable fun o : TR K b => gaussianReal 0 v (Ibig K b θ η A B (Nct o.1)) :=
    (Measurable.of_discrete (f := fun N => gaussianReal 0 v (Ibig K b θ η A B N))).comp mN
  have e1 : (sampleLaw K b P₁) {x | A (Nct (lossTable ℓ x)) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (Nct (lossTable ℓ x))}
      = (fullLaw K b ℓ P₁) {o | A (Nct o.1) ≤ avg o.2 ∧ avg o.2 ≤ B (Nct o.1)} := by
    rw [fullLaw, Measure.map_apply m1 mS]; rfl
  have e0 : ∫⁻ x, gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
      = ∫⁻ o, gaussianReal 0 v (Ibig K b θ η A B (Nct o.1)) ∂fullLaw K b ℓ P₀ := by
    rw [fullLaw, lintegral_map mf m0]
  rw [e1, e0]
  have t1 := tvLe_apply r.tv1 mS
  have t2 := ideal_compare h A B
  have t3 := r.tv0.symm.lintegral_le mf fun o => prob_le_one
  have n0 := r.tv0.nonneg
  have n1 := errT_nonneg h
  refine t1.trans ((add_le_add (t2.trans (add_le_add t3 le_rfl)) le_rfl).trans (le_of_eq ?_))
  rw [show errT K b q δ θ η s ε + 2 * εN = εN + (errT K b q δ θ η s ε + εN) by ring,
    ENNReal.ofReal_add n0 (by positivity), ENNReal.ofReal_add n1 n0]
  ring

lemma real_bathtub (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) (A B : (Fin K → ℕ) → ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    (sampleLaw K b P₁) {x | A (Nct (lossTable ℓ x)) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (Nct (lossTable ℓ x))}
        + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
      ≤ gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN)
        + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * ∫⁻ x, ENNReal.ofReal (B (Nct (lossTable ℓ x)) - A (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
            + ENNReal.ofReal (2 * η)) := by
  have mN : Measurable fun x : Pt K b → Z => Nct (lossTable ℓ x) := measurable_Nct.comp r.meas
  have mg : Measurable fun x : Pt K b → Z => gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) :=
    (Measurable.of_discrete (f := fun N => gaussianReal 0 v (Ibig K b θ η A B N))).comp mN
  have mw : Measurable fun x : Pt K b → Z => ENNReal.ofReal (B (Nct (lossTable ℓ x)) - A (Nct (lossTable ℓ x))) :=
    (Measurable.of_discrete (f := fun N => ENNReal.ofReal (B N - A N))).comp mN
  have key : ∫⁻ x, gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
        + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
      ≤ gaussianReal 0 v (Icc (-(L / 2)) (L / 2))
        + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * ∫⁻ x, ENNReal.ofReal (B (Nct (lossTable ℓ x)) - A (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
            + ENNReal.ofReal (2 * η)) := by
    calc ∫⁻ x, gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
          + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
        = ∫⁻ x, (gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x)))
            + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L) ∂sampleLaw K b P₀ := by
          rw [lintegral_add_left mg]; simp
      _ ≤ ∫⁻ x, (gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
            * ENNReal.ofReal (B (Nct (lossTable ℓ x)) - A (Nct (lossTable ℓ x))) + ENNReal.ofReal (2 * η))) ∂sampleLaw K b P₀ := by
          refine lintegral_mono fun x => ?_
          refine (bathtub h.hv hL (measurableSet_Ibig A B _)).trans ?_
          gcongr
          exact vol_Ibig h.θ0.le h.η0.le A B _
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ ((mw.const_mul _).add_const _),
            lintegral_add_right _ measurable_const, lintegral_const_mul _ mw]
          simp
  calc _ ≤ (∫⁻ x, gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
        + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN)) + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L :=
        add_le_add (real_compare h r A B) le_rfl
    _ = (∫⁻ x, gaussianReal 0 v (Ibig K b θ η A B (Nct (lossTable ℓ x))) ∂sampleLaw K b P₀
        + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L) + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN) := by ring
    _ ≤ _ := (add_le_add key le_rfl).trans (le_of_eq (by ring))

lemma real_table (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) {A B : (Pt K b → ℝ) → ℝ}
    (hA : Measurable A) (hB : Measurable B) {L : ℝ} (hL : 0 ≤ L) :
    (sampleLaw K b P₁) {x | A (lossTable ℓ x) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (lossTable ℓ x)}
        + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
      ≤ gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN)
        + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * ∫⁻ x, ENNReal.ofReal (B (lossTable ℓ x) - A (lossTable ℓ x)) ∂sampleLaw K b P₀
            + ENNReal.ofReal (2 * η)) := by
  have mR1 : Measurable (Rbar (K := K) (b := b) ℓ P₁) := measurable_avg.comp r.risk1
  have mR0 : Measurable (Rbar (K := K) (b := b) ℓ P₀) := measurable_avg.comp r.risk0
  set n₀ : ℝ≥0∞ := (Fintype.card (Shuf K b) : ℝ≥0∞) with hn₀
  have n0 : n₀ ≠ 0 := by rw [hn₀]; exact_mod_cast Fintype.card_ne_zero
  have nt : n₀ ≠ ∞ := ENNReal.natCast_ne_top _
  have mS : MeasurableSet {o : (Pt K b → ℝ) × ℝ | A o.1 ≤ o.2 ∧ o.2 ≤ B o.1} :=
    (measurableSet_le (hA.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hB.comp measurable_fst))
  have s1 := symm_avg ℓ P₁ r.meas (fun x i => r.two _ _) mR1 (F := {o : (Pt K b → ℝ) × ℝ | A o.1 ≤ o.2 ∧ o.2 ≤ B o.1}.indicator 1)
    (measurable_one.indicator mS)
  have s0 := symm_avg ℓ P₀ r.meas (fun x i => r.two _ _) mR0 (F := fun o => ENNReal.ofReal (B o.1 - A o.1))
    (ENNReal.measurable_ofReal.comp ((hB.comp measurable_fst).sub (hA.comp measurable_fst)))
  have e1 : ∫⁻ x, {o : (Pt K b → ℝ) × ℝ | A o.1 ≤ o.2 ∧ o.2 ≤ B o.1}.indicator (1 : (Pt K b → ℝ) × ℝ → ℝ≥0∞)
        (lossTable ℓ x, Rbar ℓ P₁ x) ∂sampleLaw K b P₁
      = (sampleLaw K b P₁) {x | A (lossTable ℓ x) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (lossTable ℓ x)} := by
    exact lintegral_indicator_one (μ := sampleLaw K b P₁) ((r.meas.prodMk mR1) mS)
  have mstd : ∀ σ : Shuf K b, Measurable fun x : Pt K b → Z => ((std (Nct (lossTable ℓ x)) ∘ act σ : Pt K b → ℝ), Rbar ℓ P₁ x) :=
    fun σ => Measurable.prodMk ((Measurable.of_discrete (f := fun N : Fin K → ℕ => (std N ∘ act σ : Pt K b → ℝ))).comp
      (measurable_Nct.comp r.meas)) mR1
  have e2 : ∀ σ : Shuf K b, ∫⁻ x, {o : (Pt K b → ℝ) × ℝ | A o.1 ≤ o.2 ∧ o.2 ≤ B o.1}.indicator (1 : (Pt K b → ℝ) × ℝ → ℝ≥0∞)
        (std (Nct (lossTable ℓ x)) ∘ act σ, Rbar ℓ P₁ x) ∂sampleLaw K b P₁
      = (sampleLaw K b P₁) {x | A (std (Nct (lossTable ℓ x)) ∘ act σ) ≤ Rbar ℓ P₁ x
          ∧ Rbar ℓ P₁ x ≤ B (std (Nct (lossTable ℓ x)) ∘ act σ)} := fun σ => by
    exact lintegral_indicator_one (μ := sampleLaw K b P₁) (mstd σ mS)
  rw [e1] at s1
  simp_rw [e2] at s1
  dsimp only at s0
  have each : ∀ σ : Shuf K b, (sampleLaw K b P₁) {x | A (std (Nct (lossTable ℓ x)) ∘ act σ) ≤ Rbar ℓ P₁ x
          ∧ Rbar ℓ P₁ x ≤ B (std (Nct (lossTable ℓ x)) ∘ act σ)} + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
      ≤ gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN)
        + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * ∫⁻ x, ENNReal.ofReal (B (std (Nct (lossTable ℓ x)) ∘ act σ) - A (std (Nct (lossTable ℓ x)) ∘ act σ)) ∂sampleLaw K b P₀
            + ENNReal.ofReal (2 * η)) := fun σ =>
    real_bathtub h r (fun N => A (std N ∘ act σ)) (fun N => B (std N ∘ act σ)) hL
  have tot := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Shuf K b))) => each σ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at tot
  rw [← s1, ← s0] at tot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn₀] at tot
  refine (ENNReal.mul_le_mul_iff_right n0 nt).1 (le_trans (le_of_eq ?_) (tot.trans (le_of_eq ?_)))
  · ring
  · ring

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem main_ineq (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {A B : (Pt K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B) {L : ℝ} (hL : 0 ≤ L) :
    ENNReal.ofReal (coverage K b ℓ P₁ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1}) + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
      ≤ gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN)
        + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * meanWidth K b ℓ P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} + ENNReal.ofReal (2 * η)) := by
  have mR1 : Measurable (Rbar (K := K) (b := b) ℓ P₁) := measurable_avg.comp r.risk1
  have mAx : Measurable fun w : (Pt K b → Z) × 𝒰 => A (lossTable ℓ w.1, w.2) := hA.comp ((r.meas.comp measurable_fst).prodMk measurable_snd)
  have mBx : Measurable fun w : (Pt K b → Z) × 𝒰 => B (lossTable ℓ w.1, w.2) := hB.comp ((r.meas.comp measurable_fst).prodMk measurable_snd)
  have mRx : Measurable fun w : (Pt K b → Z) × 𝒰 => Rbar ℓ P₁ w.1 := mR1.comp measurable_fst
  have mS : MeasurableSet {w : (Pt K b → Z) × 𝒰 | A (lossTable ℓ w.1, w.2) ≤ Rbar ℓ P₁ w.1 ∧ Rbar ℓ P₁ w.1 ≤ B (lossTable ℓ w.1, w.2)} :=
    (measurableSet_le mAx mRx).inter (measurableSet_le mRx mBx)
  have ec : ENNReal.ofReal (coverage K b ℓ P₁ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1})
      = ∫⁻ u, (sampleLaw K b P₁) {x | A (lossTable ℓ x, u) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (lossTable ℓ x, u)} ∂ν := by
    unfold coverage
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact Measure.prod_apply_symm mS
  have mW : Measurable fun w : (Pt K b → Z) × 𝒰 => ENNReal.ofReal (B (lossTable ℓ w.1, w.2) - A (lossTable ℓ w.1, w.2)) :=
    ENNReal.measurable_ofReal.comp (mBx.sub mAx)
  have ew : meanWidth K b ℓ P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1}
      = ∫⁻ u, ∫⁻ x, ENNReal.ofReal (B (lossTable ℓ x, u) - A (lossTable ℓ x, u)) ∂sampleLaw K b P₀ ∂ν := by
    unfold meanWidth
    rw [← lintegral_prod_symm _ mW.aemeasurable]
    exact lintegral_congr fun w => volume_band (A (lossTable ℓ w.1, w.2)) (B (lossTable ℓ w.1, w.2))
  have mc : Measurable fun u => (sampleLaw K b P₁) {x | A (lossTable ℓ x, u) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (lossTable ℓ x, u)} :=
    measurable_measure_prodMk_right mS
  have mw : Measurable fun u => ∫⁻ x, ENNReal.ofReal (B (lossTable ℓ x, u) - A (lossTable ℓ x, u)) ∂sampleLaw K b P₀ :=
    mW.lintegral_prod_left'
  rw [ec, ew]
  calc _ = ∫⁻ u, ((sampleLaw K b P₁) {x | A (lossTable ℓ x, u) ≤ Rbar ℓ P₁ x ∧ Rbar ℓ P₁ x ≤ B (lossTable ℓ x, u)}
          + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L) ∂ν := by rw [lintegral_add_left mc]; simp
    _ ≤ ∫⁻ u, (gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) + ENNReal.ofReal (errT K b q δ θ η s ε + 2 * εN)
        + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * ∫⁻ x, ENNReal.ofReal (B (lossTable ℓ x, u) - A (lossTable ℓ x, u)) ∂sampleLaw K b P₀
            + ENNReal.ofReal (2 * η))) ∂ν :=
        lintegral_mono fun u => real_table h r (hA.comp (measurable_id.prodMk measurable_const))
          (hB.comp (measurable_id.prodMk measurable_const)) hL
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ ((mw.const_mul _).add_const _),
          lintegral_add_left (mw.const_mul _), lintegral_const_mul _ mw]
        simp

theorem width_01 (h : Par K b q δ θ η s ε c v) (r : Real2 K b q δ εN ℓ P₀ P₁) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {A B : (Pt K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B) {α : ℝ} (hα : 0 < α)
    (hβ : α + (errT K b q δ θ η s ε + 2 * εN) < 1)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1}) :
    ENNReal.ofReal (2 * √v * zq ((α + (errT K b q δ θ η s ε + 2 * εN)) / 2))
      ≤ ENNReal.ofReal (θ * (K * b)) * meanWidth K b ℓ P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} + ENNReal.ofReal (2 * η) := by
  set err := errT K b q δ θ η s ε + 2 * εN with herr
  have e0 : 0 ≤ err := by have := errT_nonneg h; have := r.tv0.nonneg; positivity
  set β := (α + err) / 2 with hβd
  have b0 : 0 < β := by positivity
  have b1 : β < 1 / 2 := by rw [hβd]; linarith
  have z0 : 0 < zq β := zq_pos_iff.2 ⟨b0, b1⟩
  set L := 2 * √(v : ℝ) * zq β with hL
  have L0 : 0 ≤ L := by positivity
  have m := main_ineq h r ν hA hB L0
  have half : L / 2 = √(v : ℝ) * zq β := by rw [hL]; ring
  have gm : gaussianReal 0 v (Icc (-(L / 2)) (L / 2)) = ENNReal.ofReal (1 - 2 * β) := by
    rw [half]; exact gauss_central_mass h.hv b0 b1
  have pdf0 : gaussianPDF 0 v (L / 2) ≠ 0 := by
    have := gaussianPDF_pos 0 h.hv (L / 2)
    exact this.ne'
  have pdft : gaussianPDF 0 v (L / 2) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [gm, ← ENNReal.ofReal_add (by linarith) e0] at m
  have e1 : 1 - 2 * β + err = 1 - α := by rw [hβd]; ring
  rw [e1] at m
  have m2 : ENNReal.ofReal (1 - α) + gaussianPDF 0 v (L / 2) * ENNReal.ofReal L
      ≤ ENNReal.ofReal (1 - α) + gaussianPDF 0 v (L / 2) * (ENNReal.ofReal (θ * (K * b))
          * meanWidth K b ℓ P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} + ENNReal.ofReal (2 * η)) :=
    (add_le_add (ENNReal.ofReal_le_ofReal hcov) le_rfl).trans m
  have m3 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 m2
  exact (ENNReal.mul_le_mul_iff_right pdf0 pdft).1 m3

end

end PriceOfTable.ZO
