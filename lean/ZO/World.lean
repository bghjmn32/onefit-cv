import PriceLean.Class
import ZO.Flat
import ZO.Moments01
/-! # The ideal world: base errors and random smoothing -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- The random numbers used for smoothing. -/
abbrev Smo (K b : ℕ) := Fin K → ℝ × (Fin b → ℝ)

/-- The error table. -/
noncomputable def eTab {K b : ℕ} (δ : ℝ) (z : Pt K b → ℝ) (υ : Smo K b) : Pt K b → ℝ := fun i =>
  if (υ i.1).2 i.2 ≤ δ * (υ i.1).1 then 1 else z i

/-- The fold risks. -/
noncomputable def rTab {K b : ℕ} (δ p : ℝ) (υ : Smo K b) : Fin K → ℝ := fun t =>
  δ * (υ t).1 + (1 - δ * (υ t).1) * p

/-- Average of the fold risks. -/
noncomputable def avg {K : ℕ} (R : Fin K → ℝ) : ℝ := (∑ t, R t) / K

/-- Number of errors in every fold of a table. -/
noncomputable def Nct {K b : ℕ} (T : Pt K b → ℝ) : Fin K → ℕ := fun t => ∑ i, if T (t, i) = 1 then 1 else 0

/-- Computes `R̂` from the numbers of errors in the folds. -/
noncomputable def hatN (K b : ℕ) (N : Fin K → ℕ) : ℝ := (∑ t, (N t : ℝ)) / ((K : ℝ) * b)

section basic
variable {K b : ℕ}

lemma measurable_eTab {Ξ : Type*} [MeasurableSpace Ξ] {ζ : Ξ → Pt K b → ℝ} (hζ : Measurable ζ) (δ : ℝ) :
    Measurable fun w : Ξ × Smo K b => eTab δ (ζ w.1) w.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold eTab
  refine Measurable.ite (measurableSet_le ?_ ?_) measurable_const ?_
  · fun_prop
  · fun_prop
  · exact (measurable_pi_apply i).comp (hζ.comp measurable_fst)

lemma measurable_rTab (δ p : ℝ) : Measurable (rTab (K := K) (b := b) δ p) := by
  refine Measurable.of_eval fun t => ?_
  unfold rTab; fun_prop

lemma measurable_avg : Measurable (avg (K := K)) := by unfold avg; fun_prop

lemma measurable_Nct : Measurable (Nct (K := K) (b := b)) := by
  refine Measurable.of_eval fun t => ?_
  unfold Nct
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply (t, i)))
    measurable_const measurable_const

lemma cast_Nct {T : Pt K b → ℝ} (h : ∀ i, T i = 0 ∨ T i = 1) (t : Fin K) : (Nct T t : ℝ) = ∑ i, T (t, i) := by
  unfold Nct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h (t, i) with h | h <;> simp [h]

lemma Rhat_eq {T : Pt K b → ℝ} (h : ∀ i, T i = 0 ∨ T i = 1) : Rhat T = hatN K b (Nct T) := by
  unfold Rhat hatN
  rw [Fintype.sum_prod_type]
  simp_rw [cast_Nct h]

lemma eTab_01 {δ : ℝ} {z : Pt K b → ℝ} (h : ∀ i, z i = 0 ∨ z i = 1) (υ : Smo K b) (i : Pt K b) :
    eTab δ z υ i = 0 ∨ eTab δ z υ i = 1 := by
  unfold eTab; split_ifs
  · exact Or.inr rfl
  · exact h i

/-- A clash: some point is an error both of the smoothing term and of the base layer. -/
def clash {K b : ℕ} (δ : ℝ) (z : Pt K b → ℝ) (υ : Smo K b) : Prop :=
  ∃ i : Pt K b, (υ i.1).2 i.2 ≤ δ * (υ i.1).1 ∧ z i = 1

lemma Nct_eTab {δ : ℝ} {z : Pt K b → ℝ} {υ : Smo K b} (h : ¬ clash δ z υ) :
    Nct (eTab δ z υ) = fun t => Mct δ υ t + Nct z t := by
  funext t
  unfold Nct Mct smo cnt eTab
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : (υ t).2 i ≤ δ * (υ t).1
  · have : z (t, i) ≠ 1 := fun hz => h ⟨(t, i), a, hz⟩
    simp [a, this]
  · simp [a]

end basic

lemma integral_unif_id : ∫ u, u ∂unif = 1 / 2 := by
  rw [integral_unif]; simp

lemma unif_real_le {s : ℝ} (s0 : 0 ≤ s) : unif.real (Iic s) ≤ s := by
  by_cases h : s ≤ 1
  · exact (unif_Iic s0 h).le
  · exact measureReal_le_one.trans (not_le.1 h).le

section fold
variable {b : ℕ} {δ : ℝ}

lemma measurableSet_hit (i : Fin b) : MeasurableSet {w : ℝ × (Fin b → ℝ) | w.2 i ≤ δ * w.1} :=
  measurableSet_le (by fun_prop) (by fun_prop)

lemma prob_hit (d0 : 0 ≤ δ) (i : Fin b) : foldLaw b {w | w.2 i ≤ δ * w.1} ≤ ENNReal.ofReal δ := by
  have sub : foldLaw b {w | w.2 i ≤ δ * w.1} ≤ foldLaw b (univ ×ˢ {v | v i ≤ δ}) := by
    refine measure_mono_ae ?_
    have h : ∀ᵐ w ∂foldLaw b, w.1 ≤ 1 := by
      have := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := Measure.pi fun _ : Fin b => unif)).ae ae_unif
      exact this.mono fun w hw => hw.2
    filter_upwards [h] with w hw hw'
    refine ⟨mem_univ _, ?_⟩
    have h1 : w.2 i ≤ δ * w.1 := hw'
    show w.2 i ≤ δ
    nlinarith
  refine sub.trans ?_
  rw [foldLaw, Measure.prod_prod, measure_univ, one_mul]
  have e : {v : Fin b → ℝ | v i ≤ δ} = (fun v => v i) ⁻¹' Iic δ := rfl
  rw [e, (measurePreserving_eval (fun _ : Fin b => unif) i).measure_preimage measurableSet_Iic.nullMeasurableSet]
  rw [← ENNReal.ofReal_toReal (measure_ne_top unif (Iic δ))]
  exact ENNReal.ofReal_le_ofReal (unif_real_le d0)

lemma measurable_ind (s : ℝ) : Measurable fun v : ℝ => if v ≤ s then (1 : ℝ) else 0 :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma integral_ind {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : ∫ v, (if v ≤ s then (1 : ℝ) else 0) ∂unif = s := by
  have : (fun v : ℝ => if v ≤ s then (1 : ℝ) else 0) = (Iic s).indicator 1 := by
    funext v; simp [indicator_apply]
  rw [this, integral_indicator_one measurableSet_Iic, unif_Iic s0 s1]

lemma smo_sq (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    ∫ w, ((smo b δ w : ℝ) - b * (δ * w.1)) ^ 2 ∂foldLaw b ≤ b * δ := by
  have ms : Measurable fun w : ℝ × (Fin b → ℝ) => (smo b δ w : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (measurable_smo b δ)
  have mf : Measurable fun w : ℝ × (Fin b → ℝ) => ((smo b δ w : ℝ) - b * (δ * w.1)) ^ 2 := by fun_prop
  have bd : ∀ᵐ w ∂foldLaw b, ‖((smo b δ w : ℝ) - b * (δ * w.1)) ^ 2‖ ≤ (2 * b : ℝ) ^ 2 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := Measure.pi fun _ : Fin b => unif)).ae ae_unif
    filter_upwards [this] with w hw
    have h1 : (smo b δ w : ℝ) ≤ b := by
      unfold smo cnt
      push_cast
      calc ∑ i : Fin b, (if w.2 i ≤ δ * w.1 then (1 : ℝ) else 0) ≤ ∑ _i : Fin b, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = b := by simp
    have h0 : (0 : ℝ) ≤ smo b δ w := Nat.cast_nonneg _
    have h2 : 0 ≤ δ * w.1 := mul_nonneg d0 hw.1
    have h3 : δ * w.1 ≤ 1 := (mul_le_mul d1 hw.2 hw.1 zero_le_one).trans (by norm_num)
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have h4 : (b : ℝ) * (δ * w.1) ≤ b := by nlinarith
    have h5 : 0 ≤ (b : ℝ) * (δ * w.1) := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have : |(smo b δ w : ℝ) - b * (δ * w.1)| ≤ 2 * b := by rw [abs_le]; constructor <;> linarith
    gcongr
  have i : Integrable (fun w => ((smo b δ w : ℝ) - b * (δ * w.1)) ^ 2) (foldLaw b) :=
    Integrable.of_bound mf.aestronglyMeasurable _ bd
  rw [foldLaw] at i ⊢
  rw [integral_prod _ i]
  have e : ∀ᵐ u ∂unif, ∫ v, ((smo b δ (u, v) : ℝ) - b * (δ * u)) ^ 2 ∂(Measure.pi fun _ : Fin b => unif) ≤ b * δ := by
    filter_upwards [ae_unif] with u hu
    have s0 : 0 ≤ δ * u := mul_nonneg d0 hu.1
    have s1 : δ * u ≤ δ := by nlinarith [hu.2]
    have h := var_tot (P := unif) (ι := Fin b) (measurable_ind (δ * u)) (fun v => by split_ifs <;> simp)
      (integral_ind s0 (s1.trans d1)) Finset.univ
    have e2 : ∀ v : Fin b → ℝ, (smo b δ (u, v) : ℝ) = tot (fun v => if v ≤ δ * u then (1 : ℝ) else 0) Finset.univ v :=
      fun v => by unfold smo cnt tot; push_cast; rfl
    simp_rw [e2]
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have : δ * u * (1 - δ * u) ≤ δ := by nlinarith
    gcongr
  calc ∫ u, ∫ v, ((smo b δ (u, v) : ℝ) - b * (δ * (u, v).1)) ^ 2 ∂(Measure.pi fun _ : Fin b => unif) ∂unif
      ≤ ∫ _u, (b * δ : ℝ) ∂unif := integral_mono_ae i.integral_prod_left (integrable_const _) e
    _ = b * δ := by simp

lemma fold_mean (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (p z : ℝ) (i : Fin b) :
    ∫ w, ((if w.2 i ≤ δ * w.1 then 1 else z) - (δ * w.1 + (1 - δ * w.1) * p)) ∂foldLaw b
      = (1 - δ / 2) * (z - p) := by
  have mf : Measurable fun w : ℝ × (Fin b → ℝ) =>
      ((if w.2 i ≤ δ * w.1 then 1 else z) - (δ * w.1 + (1 - δ * w.1) * p)) := by
    have m2 : Measurable fun w : ℝ × (Fin b → ℝ) => (δ * w.1 + (1 - δ * w.1) * p) := by fun_prop
    exact (Measurable.ite (measurableSet_hit i) measurable_const measurable_const).sub m2
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := Measure.pi fun _ : Fin b => unif)).ae ae_unif
  have bd : ∀ᵐ w ∂foldLaw b, ‖((if w.2 i ≤ δ * w.1 then 1 else z) - (δ * w.1 + (1 - δ * w.1) * p))‖
      ≤ (1 + |z|) + (1 + |p|) := by
    filter_upwards [hfst] with w hw
    have h2 : 0 ≤ δ * w.1 := mul_nonneg d0 hw.1
    have h3 : δ * w.1 ≤ 1 := (mul_le_mul d1 hw.2 hw.1 zero_le_one).trans (by norm_num)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · simp
      · rw [Real.norm_eq_abs]; linarith
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_of_nonneg h2]; exact h3
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ * w.1)]
        calc (1 - δ * w.1) * |p| ≤ 1 * |p| := by gcongr; linarith
          _ = |p| := one_mul _
  have ii : Integrable (fun w : ℝ × (Fin b → ℝ) =>
      ((if w.2 i ≤ δ * w.1 then 1 else z) - (δ * w.1 + (1 - δ * w.1) * p))) (foldLaw b) :=
    Integrable.of_bound mf.aestronglyMeasurable _ bd
  rw [foldLaw] at ii ⊢
  rw [integral_prod _ ii]
  have e : ∀ᵐ u ∂unif, ∫ v, ((if v i ≤ δ * u then 1 else z) - (δ * u + (1 - δ * u) * p)) ∂(Measure.pi fun _ : Fin b => unif)
      = (1 - δ * u) * (z - p) := by
    filter_upwards [ae_unif] with u hu
    have s0 : 0 ≤ δ * u := mul_nonneg d0 hu.1
    have s1 : δ * u ≤ 1 := (mul_le_mul d1 hu.2 hu.1 zero_le_one).trans (by norm_num)
    have ic := integral_coord (P := unif) (ι := Fin b) (measurable_ind (δ * u)) (fun v => by split_ifs <;> simp)
      (integral_ind s0 s1) i
    have ig := integrable_coord (P := unif) (ι := Fin b) (measurable_ind (δ * u)) (fun v => by split_ifs <;> simp)
      (integral_ind s0 s1) i
    have e2 : ∀ v : Fin b → ℝ, ((if v i ≤ δ * u then 1 else z) - (δ * u + (1 - δ * u) * p))
        = (1 - z) * (if v i ≤ δ * u then (1 : ℝ) else 0) + 0 * (if v i ≤ δ * u then (1 : ℝ) else 0)
          + 0 * (if v i ≤ δ * u then (1 : ℝ) else 0) + (z - (δ * u + (1 - δ * u) * p)) := fun v => by
      split_ifs <;> ring
    simp_rw [e2]
    rw [integral_lin3 ig ig ig, ic]; ring
  rw [integral_congr_ae e, integral_mul_const]
  have iu : Integrable (fun u : ℝ => u) unif := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_unif] with u hu
    rw [Real.norm_of_nonneg hu.1]; exact hu.2
  rw [integral_sub (integrable_const _) (iu.const_mul _), integral_const_mul, integral_unif_id,
    integral_const, probReal_univ]
  simp only [smul_eq_mul]; ring

end fold

end PriceOfTable.ZO
