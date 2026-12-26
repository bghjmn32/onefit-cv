import PriceLean.Inj
import PriceLean.TV
import PriceLean.Mix
import ZO.Moments01
/-! # Hiding a given pattern among uniform random patterns -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- The uniform law on `Fin M`. -/
noncomputable abbrev unf (M : ℕ) : Measure (Fin M) := uniformOn (univ : Set (Fin M))

instance {M : ℕ} [NeZero M] : IsProbabilityMeasure (unf M) := isProbabilityMeasure_uniformOn finite_univ univ_nonempty

lemma unf_real {M : ℕ} (x : Fin M) : (unf M).real {x} = (M : ℝ)⁻¹ := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp

lemma unf_integral {M : ℕ} [NeZero M] (f : Fin M → ℝ) : ∫ x, f x ∂unf M = (∑ x, f x) / M := by
  rw [integral_fintype .of_finite]
  simp_rw [unf_real, smul_eq_mul, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

lemma mean_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (mX : Measurable X)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) {V : ℝ} (hV : 0 < V) (h : ∫ ω, X ω ^ 2 ∂μ ≤ V) : ∫ ω, |X ω| ∂μ ≤ √V := by
  have s0 : 0 < √V := Real.sqrt_pos.2 hV
  have ss : √V * √V = V := Real.mul_self_sqrt hV.le
  have i2 : Integrable (fun ω => X ω ^ 2) μ :=
    Integrable.of_bound (mX.pow_const 2).aestronglyMeasurable (B ^ 2) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2)
  have i1 : Integrable (fun ω => |X ω|) μ :=
    Integrable.of_bound (measurable_norm.comp mX).aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]; exact hB ω)
  have pt : ∀ ω, |X ω| ≤ √V / 2 + X ω ^ 2 * (2 * √V)⁻¹ := fun ω => by
    have : 0 ≤ (|X ω| - √V) ^ 2 * (2 * √V)⁻¹ := by positivity
    have e : (|X ω| - √V) ^ 2 * (2 * √V)⁻¹ = X ω ^ 2 * (2 * √V)⁻¹ + √V / 2 - |X ω| := by
      rw [← sq_abs (X ω)]; field_simp; ring
    linarith
  calc ∫ ω, |X ω| ∂μ ≤ ∫ ω, (√V / 2 + X ω ^ 2 * (2 * √V)⁻¹) ∂μ :=
        integral_mono i1 ((integrable_const _).add (i2.mul_const _)) pt
    _ = √V / 2 + (∫ ω, X ω ^ 2 ∂μ) * (2 * √V)⁻¹ := by
        rw [integral_add (integrable_const _) (i2.mul_const _), integral_mul_const]; simp
    _ ≤ √V / 2 + V * (2 * √V)⁻¹ := by gcongr
    _ = √V := by
        rw [mul_inv, ← mul_assoc]
        have : V * 2⁻¹ * (√V)⁻¹ = √V / 2 := by
          rw [← ss, show √(√V * √V) = √V by rw [ss]]; field_simp
        linarith

lemma update_mp_ne {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] (R : Measure β) [IsProbabilityMeasure R] (p : ι) :
    MeasurePreserving (fun q : (ι → β) × β => Function.update q.1 p q.2)
      ((Measure.pi P).prod R) (Measure.pi (Function.update P p R)) := by
  have hR : ∀ i, IsProbabilityMeasure (Function.update P p R i) := fun i => by
    by_cases h : i = p
    · subst h; simpa using ‹IsProbabilityMeasure R›
    · simpa [h] using ‹∀ i, IsProbabilityMeasure (P i)› i
  have m : Measurable fun q : (ι → β) × β => Function.update q.1 p q.2 := measurable_update'
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi hs)]
  have e : (fun q : (ι → β) × β => Function.update q.1 p q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s p univ)) ×ˢ (s p) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h p⟩
      by_cases hi : i = p
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = p
      · subst hi; simpa using h2
      · simpa [hi] using h1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
    ← Finset.prod_erase_mul (Finset.univ) (fun i => Function.update P p R i (s i)) (Finset.mem_univ p)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [(Finset.mem_erase.1 hi).1]

lemma tvLe_pi_step {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] (P : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] (R : Measure β) [IsProbabilityMeasure R] (p : ι) {ε : ℝ} (h : TVLe (P p) R ε) :
    TVLe (Measure.pi P) (Measure.pi (Function.update P p R)) ε := by
  have hR : ∀ i, IsProbabilityMeasure (Function.update P p R i) := fun i => by
    by_cases h : i = p
    · subst h; simpa using ‹IsProbabilityMeasure R›
    · simpa [h] using ‹∀ i, IsProbabilityMeasure (P i)› i
  have h1 := (update_mp_ne P (P p) p).map_eq
  rw [Function.update_eq_self] at h1
  have h2 := (update_mp_ne P R p).map_eq
  rw [← h1, ← h2]
  have m : Measurable fun q : (ι → β) × β => Function.update q.1 p q.2 := measurable_update'
  refine TVLe.map ?_ m
  have h3 := TVLe.map (h.prod_right (Measure.pi P)) measurable_swap
  rwa [Measure.prod_swap, Measure.prod_swap] at h3

theorem tvLe_pi {ι β : Type*} [Fintype ι] [MeasurableSpace β] (P Q : ι → Measure β)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] {ε : ℝ} (h : ∀ i, TVLe (P i) (Q i) ε) :
    TVLe (Measure.pi P) (Measure.pi Q) (Fintype.card ι * ε) := by
  classical
  have key : ∀ B : Finset ι, TVLe (Measure.pi P) (Measure.pi fun i => if i ∈ B then Q i else P i) (B.card * ε) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false, Finset.card_empty, Nat.cast_zero, zero_mul]
               exact TVLe.refl _ le_rfl
    | insert a B ha ih =>
      have inst : ∀ i, IsProbabilityMeasure (if i ∈ B then Q i else P i) := fun i => by split_ifs <;> infer_instance
      have s := tvLe_pi_step (fun i => if i ∈ B then Q i else P i) (Q a) a (ε := ε) (by simpa [ha] using h a)
      have e : Function.update (fun i => if i ∈ B then Q i else P i) a (Q a) = fun i => if i ∈ insert a B then Q i else P i := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [e] at s
      refine (ih.trans s).mono (le_of_eq ?_)
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
  have := key Finset.univ
  simpa using this

section plant
variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C] (ρ : Measure C) [IsProbabilityMeasure ρ]

/-- The likelihood ratio: `1/ρ{c}` if the pattern is exactly `c`, and 0 otherwise. -/
noncomputable def lr [DecidableEq C] (c x : C) : ℝ := if x = c then (ρ.real {c})⁻¹ else 0

variable {ρ}
lemma measurable_lr [DecidableEq C] (c : C) : Measurable (lr ρ c) := by
  unfold lr
  exact Measurable.ite (measurableSet_singleton c) measurable_const measurable_const

lemma lr_mean [DecidableEq C] {c : C} (hc : 0 < ρ.real {c}) : ∫ x, lr ρ c x ∂ρ = 1 := by
  have e : lr ρ c = ({c} : Set C).indicator fun _ => (ρ.real {c})⁻¹ := by
    funext x; unfold lr; by_cases h : x = c <;> simp [h]
  rw [e, integral_indicator_const _ (measurableSet_singleton c), smul_eq_mul, mul_inv_cancel₀ hc.ne']

lemma lr_sq [DecidableEq C] {c : C} (hc : 0 < ρ.real {c}) : ∫ x, lr ρ c x ^ 2 ∂ρ = (ρ.real {c})⁻¹ := by
  have e : (fun x => lr ρ c x ^ 2) = ({c} : Set C).indicator fun _ => (ρ.real {c})⁻¹ ^ 2 := by
    funext x; unfold lr; by_cases h : x = c <;> simp [h]
  rw [e, integral_indicator_const _ (measurableSet_singleton c), smul_eq_mul]
  field_simp

lemma lr_nonneg [DecidableEq C] (c x : C) : 0 ≤ lr ρ c x := by unfold lr; split_ifs <;> positivity

lemma lr_le [DecidableEq C] (c x : C) : lr ρ c x ≤ (ρ.real {c})⁻¹ := by
  unfold lr; split_ifs
  · exact le_rfl
  · positivity

variable (ρ) in
lemma plant_one [DecidableEq C] {H : ℕ} {c : C} (hc : 0 < ρ.real {c}) (h : Fin H) {f : (Fin H → C) → ℝ} (mf : Measurable f)
    (hf : ∀ u, |f u| ≤ 1) :
    ∫ u, f (Function.update u h c) ∂(Measure.pi fun _ : Fin H => ρ) = ∫ u, lr ρ c (u h) * f u ∂(Measure.pi fun _ : Fin H => ρ) := by
  have mp := update_mp' (ι := Fin H) ρ h
  have ml : Measurable fun u : Fin H → C => lr ρ c (u h) * f u := ((measurable_lr c).comp (measurable_pi_apply h)).mul mf
  have bd : ∀ u : Fin H → C, ‖lr ρ c (u h) * f u‖ ≤ (ρ.real {c})⁻¹ := fun u => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lr_nonneg _ _)]
    exact (mul_le_mul (lr_le _ _) (hf u) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have e1 : ∫ u, lr ρ c (u h) * f u ∂(Measure.pi fun _ : Fin H => ρ)
      = ∫ q, lr ρ c (Function.update q.1 h q.2 h) * f (Function.update q.1 h q.2) ∂((Measure.pi fun _ : Fin H => ρ).prod ρ) := by
    conv_lhs => rw [← mp.map_eq]
    exact integral_map mp.measurable.aemeasurable ml.aestronglyMeasurable
  have iG : Integrable (fun q : (Fin H → C) × C => lr ρ c (Function.update q.1 h q.2 h) * f (Function.update q.1 h q.2))
      ((Measure.pi fun _ : Fin H => ρ).prod ρ) :=
    Integrable.of_bound (ml.comp mp.measurable).aestronglyMeasurable _ (Filter.Eventually.of_forall fun q => bd _)
  rw [e1, integral_prod _ iG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Function.update_self]
  have e2 : ∀ a, lr ρ c a * f (Function.update u h a) = lr ρ c a * f (Function.update u h c) := fun a => by
    by_cases ha : a = c
    · rw [ha]
    · unfold lr; rw [ite_eq_right ha, zero_mul, zero_mul]
  simp_rw [e2]
  rw [integral_mul_const, lr_mean hc, one_mul]

theorem plant_tv {H : ℕ} [NeZero H] {c : C} (hc : 0 < ρ.real {c}) :
    TVLe (((unf H).prod (Measure.pi fun _ : Fin H => ρ)).map fun w => Function.update w.2 w.1 c)
      (Measure.pi fun _ : Fin H => ρ) √((ρ.real {c})⁻¹ / H) := by
  classical
  have H0 : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  have mU : Measurable fun w : Fin H × (Fin H → C) => Function.update w.2 w.1 c :=
    measurable_from_prod_countable_right fun h => by
      show Measurable fun u : Fin H → C => Function.update u h c
      exact measurable_update_left
  have hP : IsProbabilityMeasure (((unf H).prod (Measure.pi fun _ : Fin H => ρ)).map fun w => Function.update w.2 w.1 c) :=
    (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
  refine tvLe_of_one_sided fun S hS => ?_
  set π := Measure.pi fun _ : Fin H => ρ with hπ
  let f : (Fin H → C) → ℝ := S.indicator fun _ => 1
  have mf : Measurable f := measurable_const.indicator hS
  have f01 : ∀ u, |f u| ≤ 1 := fun u => by simp only [f, indicator]; split_ifs <;> simp
  have f0 : ∀ u, 0 ≤ f u := fun u => by simp only [f, indicator]; split_ifs <;> simp
  let g : Fin H → (Fin H → C) → ℝ := fun h u => lr ρ c (u h) - 1
  have mg : ∀ h, Measurable (g h) := fun h => ((measurable_lr c).comp (measurable_pi_apply h)).sub measurable_const
  have gB : ∀ h u, |g h u| ≤ (ρ.real {c})⁻¹ := fun h u => by
    have a1 := lr_nonneg (ρ := ρ) c (u h)
    have a2 := lr_le (ρ := ρ) c (u h)
    have a3 : 1 ≤ (ρ.real {c})⁻¹ := one_le_inv_iff₀.2 ⟨hc, measureReal_le_one⟩
    simp only [g]; rw [abs_le]; constructor <;> linarith
  have mlr1 : Measurable fun x : C => lr ρ c x - 1 := (measurable_lr c).sub measurable_const
  have il : Integrable (lr ρ c) ρ := Integrable.of_bound (measurable_lr c).aestronglyMeasurable (ρ.real {c})⁻¹
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (lr_nonneg _ _)]; exact lr_le _ _)
  have il2 : Integrable (fun x => lr ρ c x ^ 2) ρ :=
    Integrable.of_bound ((measurable_lr c).pow_const 2).aestronglyMeasurable ((ρ.real {c})⁻¹ ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (lr_nonneg _ _)]
        exact pow_le_pow_left₀ (lr_nonneg _ _) (lr_le _ _) 2)
  have ev : ∀ (F : C → ℝ) (h : Fin H), Measurable F → ∫ u, F (u h) ∂π = ∫ x, F x ∂ρ := fun F h mF => by
    have := (measurePreserving_eval (fun _ : Fin H => ρ) h).map_eq
    rw [← this]
    exact (integral_map (measurable_pi_apply h).aemeasurable mF.aestronglyMeasurable).symm
  have m0 : ∫ x, (lr ρ c x - 1) ∂ρ = 0 := by
    rw [integral_sub il (integrable_const _), lr_mean hc]; simp
  have orth : ∀ h ∈ (Finset.univ : Finset (Fin H)), ∀ h' ∈ (Finset.univ : Finset (Fin H)), h ≠ h' → ∫ u, g h u * g h' u ∂π = 0 := by
    intro h _ h' _ hh
    have ind : IndepFun (fun u : Fin H → C => u h) (fun u : Fin H → C => u h') π :=
      (iIndepFun_pi (μ := fun _ : Fin H => ρ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hh
    have := (ind.comp mlr1 mlr1).integral_fun_mul_eq_mul_integral (mlr1.comp (measurable_pi_apply h)).aestronglyMeasurable
      (mlr1.comp (measurable_pi_apply h')).aestronglyMeasurable
    have e1 : ∫ u, ((fun x => lr ρ c x - 1) ∘ fun u : Fin H → C => u h) u ∂π = 0 := by
      rw [← m0]; exact ev (fun x => lr ρ c x - 1) h mlr1
    rw [e1, zero_mul] at this
    exact this
  have one : ∀ h : Fin H, ∫ u, g h u ^ 2 ∂π ≤ (ρ.real {c})⁻¹ := fun h => by
    have e1 : ∫ u, g h u ^ 2 ∂π = ∫ x, (lr ρ c x - 1) ^ 2 ∂ρ := ev (fun x => (lr ρ c x - 1) ^ 2) h (mlr1.pow_const 2)
    have e2 : ∫ x, (lr ρ c x - 1) ^ 2 ∂ρ = (ρ.real {c})⁻¹ - 1 := by
      have : ∀ x, (lr ρ c x - 1) ^ 2 = lr ρ c x ^ 2 - (2 * lr ρ c x - 1) := fun x => by ring
      simp_rw [this]
      have i3 : Integrable (fun x => 2 * lr ρ c x) ρ := il.const_mul 2
      have i4 : Integrable (fun x => 2 * lr ρ c x - 1) ρ := i3.sub (integrable_const _)
      rw [integral_sub il2 i4, integral_sub i3 (integrable_const _), integral_const_mul, lr_mean hc, lr_sq hc]
      simp; ring
    rw [e1, e2]; linarith
  let A : (Fin H → C) → ℝ := fun u => (∑ h, g h u) / H
  have mA : Measurable A := (Finset.measurable_fun_sum _ fun h _ => mg h).div_const _
  have AB : ∀ u, |A u| ≤ (ρ.real {c})⁻¹ := fun u => by
    simp only [A]
    rw [abs_div, abs_of_pos H0, div_le_iff₀ H0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun h _ => gB h u).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have A2 : ∫ u, A u ^ 2 ∂π ≤ (ρ.real {c})⁻¹ / H := by
    have e : ∀ u, A u ^ 2 = (∑ h, g h u) ^ 2 * ((H : ℝ) ^ 2)⁻¹ := fun u => by simp only [A]; rw [div_pow, div_eq_mul_inv]
    simp_rw [e]
    rw [integral_mul_const, sq_sum_orth Finset.univ g mg gB orth]
    calc (∑ h, ∫ u, g h u ^ 2 ∂π) * ((H : ℝ) ^ 2)⁻¹ ≤ (∑ _h : Fin H, (ρ.real {c})⁻¹) * ((H : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun h _ => one h) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have pos : 0 < (ρ.real {c})⁻¹ / H := by positivity
  have L1 := mean_abs_le mA AB pos A2
  have ifu : Integrable f π := Integrable.of_bound mf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => f01 u)
  have iAf : Integrable (fun u => A u * f u) π := Integrable.of_bound (mA.mul mf).aestronglyMeasurable (ρ.real {c})⁻¹
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (AB u) (f01 u) (abs_nonneg _) (by positivity)).trans (by rw [mul_one]))
  have e1 : (((unf H).prod π).map fun w => Function.update w.2 w.1 c).real S = ∫ u, f u ∂π + ∫ u, A u * f u ∂π := by
    have a1 : (((unf H).prod π).map fun w => Function.update w.2 w.1 c).real S
        = ∫ w, f (Function.update w.2 w.1 c) ∂((unf H).prod π) := by
      rw [← integral_indicator_one hS]
      exact integral_map mU.aemeasurable mf.aestronglyMeasurable
    have iU : Integrable (fun w : Fin H × (Fin H → C) => f (Function.update w.2 w.1 c)) ((unf H).prod π) :=
      Integrable.of_bound (mf.comp mU).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => f01 _)
    rw [a1, integral_prod _ iU, unf_integral]
    have pl : ∀ h : Fin H, ∫ u, f (Function.update (h, u).2 (h, u).1 c) ∂π = ∫ u, lr ρ c (u h) * f u ∂π := fun h =>
      plant_one ρ hc h mf f01
    rw [Finset.sum_congr rfl fun h _ => pl h]
    have ig : ∀ h : Fin H, Integrable (fun u => lr ρ c (u h) * f u) π := fun h =>
      Integrable.of_bound (((measurable_lr c).comp (measurable_pi_apply h)).mul mf).aestronglyMeasurable (ρ.real {c})⁻¹
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lr_nonneg _ _)]
          exact (mul_le_mul (lr_le _ _) (f01 u) (abs_nonneg _) (by positivity)).trans (by rw [mul_one]))
    rw [← integral_finsetSum _ fun h _ => ig h, ← integral_div, ← integral_add ifu iAf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [A, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    field_simp; ring
  have e2 : π.real S = ∫ u, f u ∂π := (integral_indicator_one hS).symm
  have e3 : ∫ u, A u * f u ∂π ≤ ∫ u, |A u| ∂π := by
    refine integral_mono iAf (Integrable.of_bound (measurable_norm.comp mA).aestronglyMeasurable (ρ.real {c})⁻¹
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_abs]; exact AB u)) fun u => ?_
    calc A u * f u ≤ |A u| * f u := mul_le_mul_of_nonneg_right (le_abs_self _) (f0 u)
      _ ≤ |A u| * 1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (f01 u)) (abs_nonneg _)
      _ = |A u| := mul_one _
  rw [e1, e2]; linarith

end plant
end PriceOfTable.BW
