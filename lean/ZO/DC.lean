import ZO.Transfer
import ZO.Ideal
/-! # `D` and `C` in the ideal world -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

lemma tv_integral {α : Type*} [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (h : TVLe P Q ε) {f : α → ℝ} (hf : Measurable f) (h1P : ∀ᵐ x ∂P, |f x| ≤ 1) (h1Q : ∀ᵐ x ∂Q, |f x| ≤ 1) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ 2 * ε := by
  let c : ℝ → ℝ := fun r => max (-1) (min 1 r)
  have mc : Measurable fun x => c (f x) := by simp only [c]; fun_prop
  have cb : ∀ r, -1 ≤ c r ∧ c r ≤ 1 := fun r => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have ce : ∀ r, |r| ≤ 1 → c r = r := fun r hr => by
    simp only [c]; rw [min_eq_right (abs_le.1 hr).2, max_eq_right (abs_le.1 hr).1]
  have key : ∀ (μ : Measure α) [IsProbabilityMeasure μ], (∀ᵐ x ∂μ, |f x| ≤ 1) →
      ENNReal.ofReal ((∫ x, f x ∂μ + 1) / 2) = ∫⁻ x, ENNReal.ofReal ((c (f x) + 1) / 2) ∂μ
        ∧ 0 ≤ (∫ x, f x ∂μ + 1) / 2 := fun μ _ hμ => by
    have ic : Integrable (fun x => c (f x)) μ := Integrable.of_bound mc.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_le]; exact cb _)
    have ee : ∫ x, f x ∂μ = ∫ x, c (f x) ∂μ := integral_congr_ae (hμ.mono fun x hx => (ce _ hx).symm)
    have i2 : Integrable (fun x => (c (f x) + 1) / 2) μ := (ic.add (integrable_const _)).div_const _
    have e2 : ∫ x, (c (f x) + 1) / 2 ∂μ = (∫ x, f x ∂μ + 1) / 2 := by
      rw [integral_div, integral_add ic (integrable_const _), ee]; simp
    have nn : ∀ x, 0 ≤ (c (f x) + 1) / 2 := fun x => by linarith [(cb (f x)).1]
    rw [← e2]
    exact ⟨ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall nn), integral_nonneg nn⟩
  have mg : Measurable fun x => ENNReal.ofReal ((c (f x) + 1) / 2) := ENNReal.measurable_ofReal.comp ((mc.add_const _).div_const _)
  have g1 : ∀ x, ENNReal.ofReal ((c (f x) + 1) / 2) ≤ 1 := fun x => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [(cb (f x)).2])
  obtain ⟨kP, nP⟩ := key P h1P
  obtain ⟨kQ, nQ⟩ := key Q h1Q
  have a := h.lintegral_le mg g1
  have b := h.symm.lintegral_le mg g1
  rw [← kP, ← kQ, ← ENNReal.ofReal_add nQ h.nonneg, ENNReal.ofReal_le_ofReal_iff (add_nonneg nQ h.nonneg)] at a
  rw [← kP, ← kQ, ← ENNReal.ofReal_add nP h.nonneg, ENNReal.ofReal_le_ofReal_iff (add_nonneg nP h.nonneg)] at b
  rw [abs_le]; constructor <;> linarith

section real
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

/-- A function of a table and risks in two entries. -/
def jj {K b : ℕ} (o : TR K b) (i : Pt K b) : ℝ := o.1 i - o.2 i.1

lemma measurable_jj (i : Pt K b) : Measurable fun o : TR K b => jj o i := by
  unfold jj
  exact ((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i.1).comp measurable_snd)

lemma Dn_full (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (hR : Measurable (foldRisk (K := K) (b := b) ℓ P)) :
    Dn K b ℓ P = (∑ i : Pt K b, ∫ o, jj o i ^ 2 ∂fullLaw K b ℓ P) / ((K : ℝ) * b) := by
  unfold Dn
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fullLaw, integral_map (hℓ.prodMk hR).aemeasurable ((measurable_jj i).pow_const 2).aestronglyMeasurable]
  rfl

lemma Cn_full (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (hR : Measurable (foldRisk (K := K) (b := b) ℓ P)) :
    Cn K b ℓ P = (∑ i : Pt K b, ∑ j : Pt K b, if i.1 = j.1 then 0 else ∫ o, jj o i * jj o j ∂fullLaw K b ℓ P)
      / ((K : ℝ) * b) := by
  unfold Cn
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · have := integral_map (μ := sampleLaw K b P) (φ := fun x => (lossTable ℓ x, foldRisk ℓ P x)) (hℓ.prodMk hR).aemeasurable
      (f := fun o : TR K b => jj o i * jj o j) ((measurable_jj i).mul (measurable_jj j)).aestronglyMeasurable
    exact this.symm

end real

section ideal
variable {K b : ℕ} {p θ τ ε δ : ℝ} {v : ℝ≥0} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ζ : Ξ → Pt K b → ℝ} {L : Ξ → ℝ}

/-- The centred errors in the ideal world. -/
noncomputable def jI (δ p : ℝ) (ζ : Ξ → Pt K b → ℝ) (w : Ξ × Smo K b) (i : Pt K b) : ℝ :=
  eTab δ (ζ w.1) w.2 i - rTab δ p w.2 i.1

lemma rTab_mem (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) {υ : Smo K b} {t : Fin K}
    (hu : 0 ≤ (υ t).1 ∧ (υ t).1 ≤ 1) : p ≤ rTab δ p υ t ∧ rTab δ p υ t ≤ p + δ ∧ rTab δ p υ t ≤ 1 := by
  have h2 : 0 ≤ δ * (υ t).1 := mul_nonneg d0 hu.1
  have h3 : δ * (υ t).1 ≤ δ := by nlinarith [hu.2]
  unfold rTab
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma jI_abs (h : Base K b p θ τ ε v Q ζ L) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    ∀ᵐ w ∂Q.prod (smoLaw K b), ∀ i, |jI δ p ζ w i| ≤ 1 := by
  filter_upwards [ae_smo' (Q := Q) (K := K) (b := b)] with w hw i
  obtain ⟨r0, _, r1⟩ := rTab_mem (K := K) (b := b) p0 p1 d0 d1 (hw i.1)
  unfold jI
  rcases eTab_01 (δ := δ) (h.two w.1) w.2 i with e | e <;> rw [e, abs_le] <;> constructor <;> linarith

lemma measurable_jI (h : Base K b p θ τ ε v Q ζ L) (i : Pt K b) : Measurable fun w => jI δ p ζ w i := by
  unfold jI
  exact ((measurable_pi_apply i).comp (measurable_eTab h.meas δ)).sub
    ((measurable_pi_apply i.1).comp ((measurable_rTab δ p).comp measurable_snd))

lemma jI_sq (h : Base K b p θ τ ε v Q ζ L) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (i : Pt K b) :
    |∫ w, jI δ p ζ w i ^ 2 ∂Q.prod (smoLaw K b) - p| ≤ δ + 2 * (p + δ) ^ 2 := by
  have mζ : Measurable fun ξ => ζ ξ i := (measurable_pi_apply i).comp h.meas
  have iζ : Integrable (fun ξ => ζ ξ i) Q := integrable_two mζ fun ξ => h.two ξ i
  have mE : Measurable fun w : Ξ × Smo K b => eTab δ (ζ w.1) w.2 i := (measurable_pi_apply i).comp (measurable_eTab h.meas δ)
  have iE : Integrable (fun w : Ξ × Smo K b => eTab δ (ζ w.1) w.2 i) (Q.prod (smoLaw K b)) :=
    integrable_two mE fun w => eTab_01 (h.two w.1) w.2 i
  have iζ' : Integrable (fun w : Ξ × Smo K b => ζ w.1 i) (Q.prod (smoLaw K b)) := iζ.comp_fst _
  have mζ' : ∫ w, ζ w.1 i ∂Q.prod (smoLaw K b) = p := by
    rw [integral_fun_fst (fun ξ => ζ ξ i)]; simp [h.mean i]
  let H : Set (Smo K b) := {υ | (υ i.1).2 i.2 ≤ δ * (υ i.1).1}
  have mH : MeasurableSet H := by
    have m1 : Measurable fun υ : Smo K b => υ i.1 := measurable_pi_apply i.1
    exact m1 (measurableSet_hit i.2)
  have vH : (smoLaw K b).real H ≤ δ := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal d0 ?_
    have e : H = (fun υ : Smo K b => υ i.1) ⁻¹' {w | w.2 i.2 ≤ δ * w.1} := rfl
    rw [e, (ev_fold i.1).measure_preimage (measurableSet_hit i.2).nullMeasurableSet]
    exact prob_hit d0 i.2
  have iH : Integrable (fun w : Ξ × Smo K b => H.indicator (1 : Smo K b → ℝ) w.2) (Q.prod (smoLaw K b)) :=
    Integrable.comp_snd ((integrable_const (1 : ℝ)).indicator mH) Q
  have mH' : ∫ w, H.indicator (1 : Smo K b → ℝ) w.2 ∂Q.prod (smoLaw K b) ≤ δ := by
    rw [integral_fun_snd (fun υ => H.indicator (1 : Smo K b → ℝ) υ), integral_indicator_one mH]; simpa using vH
  have lo : ∀ w : Ξ × Smo K b, ζ w.1 i ≤ eTab δ (ζ w.1) w.2 i := fun w => by
    unfold eTab; split_ifs
    · rcases h.two w.1 i with e | e <;> rw [e]; norm_num
    · exact le_rfl
  have hi : ∀ w : Ξ × Smo K b, eTab δ (ζ w.1) w.2 i ≤ H.indicator (1 : Smo K b → ℝ) w.2 + ζ w.1 i := fun w => by
    unfold eTab
    by_cases c : (w.2 i.1).2 i.2 ≤ δ * (w.2 i.1).1
    · rw [ite_eq_left c, indicator_of_mem (show w.2 ∈ H from c)]
      rcases h.two w.1 i with e | e <;> rw [e] <;> simp
    · rw [ite_eq_right c, indicator_of_notMem (show w.2 ∉ H from c), zero_add]
  have E0 : p ≤ ∫ w, eTab δ (ζ w.1) w.2 i ∂Q.prod (smoLaw K b) := by rw [← mζ']; exact integral_mono iζ' iE lo
  have E1 : ∫ w, eTab δ (ζ w.1) w.2 i ∂Q.prod (smoLaw K b) ≤ δ + p := by
    refine (integral_mono iE (iH.add iζ') hi).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add iH iζ', mζ']; linarith
  have iJ : Integrable (fun w => jI δ p ζ w i ^ 2) (Q.prod (smoLaw K b)) := by
    refine Integrable.of_bound ((measurable_jI h i).pow_const 2).aestronglyMeasurable 1 ((jI_abs h p0 p1 d0 d1).mono fun w hw => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hw i)
  set r := p + δ with hr
  have r0 : 0 ≤ r := by positivity
  have lb : ∀ᵐ w ∂Q.prod (smoLaw K b), (1 - 2 * r) * eTab δ (ζ w.1) w.2 i ≤ jI δ p ζ w i ^ 2 := by
    filter_upwards [ae_smo' (Q := Q) (K := K) (b := b)] with w hw
    obtain ⟨a0, a1, _⟩ := rTab_mem (K := K) (b := b) p0 p1 d0 d1 (hw i.1)
    unfold jI
    rcases eTab_01 (δ := δ) (h.two w.1) w.2 i with e | e <;> rw [e] <;> nlinarith
  have ub : ∀ᵐ w ∂Q.prod (smoLaw K b), jI δ p ζ w i ^ 2 ≤ eTab δ (ζ w.1) w.2 i + r ^ 2 := by
    filter_upwards [ae_smo' (Q := Q) (K := K) (b := b)] with w hw
    obtain ⟨a0, a1, a2⟩ := rTab_mem (K := K) (b := b) p0 p1 d0 d1 (hw i.1)
    unfold jI
    rcases eTab_01 (δ := δ) (h.two w.1) w.2 i with e | e <;> rw [e] <;> nlinarith
  have l1 := integral_mono_ae (iE.const_mul (1 - 2 * r)) iJ lb
  have u1 := integral_mono_ae iJ (iE.add (integrable_const (r ^ 2))) ub
  rw [integral_const_mul] at l1
  simp only [Pi.add_apply] at u1
  rw [integral_add iE (integrable_const _)] at u1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at u1
  set E := ∫ w, eTab δ (ζ w.1) w.2 i ∂Q.prod (smoLaw K b) with hE
  rw [abs_le]
  constructor
  · have : (1 - 2 * r) * E = E - 2 * (r * E) := by ring
    have : r * E ≤ r * r := mul_le_mul_of_nonneg_left (by linarith) r0
    nlinarith
  · nlinarith [sq_nonneg r]

lemma jI_cov (h : Base K b p θ τ ε v Q ζ L) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) {i j : Pt K b}
    (hij : i.1 ≠ j.1) :
    ∫ w, jI δ p ζ w i * jI δ p ζ w j ∂Q.prod (smoLaw K b)
      = (1 - δ / 2) ^ 2 * ∫ ξ, (ζ ξ i - p) * (ζ ξ j - p) ∂Q := by
  have iJ : Integrable (fun w => jI δ p ζ w i * jI δ p ζ w j) (Q.prod (smoLaw K b)) := by
    refine Integrable.of_bound ((measurable_jI h i).mul (measurable_jI h j)).aestronglyMeasurable 1
      ((jI_abs h p0 p1 d0 d1).mono fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hw i) (hw j) (abs_nonneg _) zero_le_one).trans (by norm_num)
  rw [integral_prod _ iJ]
  let g : ℝ → Fin b → ℝ × (Fin b → ℝ) → ℝ := fun z k w => (if w.2 k ≤ δ * w.1 then 1 else z) - (δ * w.1 + (1 - δ * w.1) * p)
  have mg : ∀ z k, Measurable (g z k) := fun z k => by
    have m2 : Measurable fun w : ℝ × (Fin b → ℝ) => (δ * w.1 + (1 - δ * w.1) * p) := by fun_prop
    exact (Measurable.ite (measurableSet_hit k) measurable_const measurable_const).sub m2
  have inner : ∀ ξ, ∫ υ, jI δ p ζ (ξ, υ) i * jI δ p ζ (ξ, υ) j ∂smoLaw K b
      = ((1 - δ / 2) * (ζ ξ i - p)) * ((1 - δ / 2) * (ζ ξ j - p)) := fun ξ => by
    have ind : iIndepFun (fun (t : Fin K) (υ : Smo K b) => υ t) (smoLaw K b) :=
      iIndepFun_pi (X := fun _ s => s) fun t => aemeasurable_id
    have h2 := (ind.indepFun hij).comp (mg (ζ ξ i) i.2) (mg (ζ ξ j) j.2)
    have h3 := h2.integral_fun_mul_eq_mul_integral ((mg _ _).comp (measurable_pi_apply i.1)).aestronglyMeasurable
      ((mg _ _).comp (measurable_pi_apply j.1)).aestronglyMeasurable
    have one : ∀ (z : ℝ) (k : Pt K b), ∫ υ : Smo K b, g z k.2 (υ k.1) ∂smoLaw K b = (1 - δ / 2) * (z - p) := fun z k => by
      have := integral_map (μ := smoLaw K b) (φ := fun υ : Smo K b => υ k.1) (measurable_pi_apply k.1).aemeasurable
        (f := g z k.2) (mg z k.2).aestronglyMeasurable
      rw [(ev_fold k.1).map_eq] at this
      rw [← this]; exact fold_mean d0 d1 p z k.2
    rw [← one (ζ ξ i) i, ← one (ζ ξ j) j]
    exact h3
  rw [integral_congr_ae (Eventually.of_forall inner), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)

end ideal

end PriceOfTable.ZO
