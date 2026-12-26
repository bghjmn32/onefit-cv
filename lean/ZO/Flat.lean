import PriceLean.Shift
/-! # Binomial counts with a random success rate -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

/-- `E g(Bin(n,s))`, defined by recursion on `n`. -/
noncomputable def Bern : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, g, _ => g 0
  | n + 1, g, s => (1 - s) * Bern n g s + s * Bern n (fun k => g (k + 1)) s

lemma bern_sub (n : ℕ) (g h : ℕ → ℝ) (s : ℝ) : Bern n (fun k => g k - h k) s = Bern n g s - Bern n h s := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    simp only [Bern]
    rw [ih g h, ih (fun k => g (k + 1)) fun k => h (k + 1)]; ring

lemma bern_deriv (n : ℕ) (g : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (Bern (n + 1) g) ((n + 1) * Bern n (fun k => g (k + 1) - g k) s) s := by
  induction n generalizing g with
  | zero =>
    have h : HasDerivAt (fun s : ℝ => (1 - s) * g 0 + s * g 1) ((-1) * g 0 + 1 * g 1) s :=
      (((hasDerivAt_id s).const_sub 1).mul_const _).add ((hasDerivAt_id s).mul_const _)
    refine (h.congr_deriv ?_)
    simp only [Bern, Nat.cast_zero]; ring
  | succ n ih =>
    have h1 := ih g
    have h2 := ih fun k => g (k + 1)
    have h : HasDerivAt (fun s : ℝ => (1 - s) * Bern (n + 1) g s + s * Bern (n + 1) (fun k => g (k + 1)) s)
        (((-1) * Bern (n + 1) g s + (1 - s) * ((n + 1) * Bern n (fun k => g (k + 1) - g k) s))
          + (1 * Bern (n + 1) (fun k => g (k + 1)) s
            + s * ((n + 1) * Bern n (fun k => g (k + 1 + 1) - g (k + 1)) s))) s :=
      (((hasDerivAt_id s).const_sub 1).mul h1).add ((hasDerivAt_id s).mul h2)
    refine h.congr_deriv ?_
    have e1 : Bern (n + 1) (fun k => g (k + 1) - g k) s
        = (1 - s) * Bern n (fun k => g (k + 1) - g k) s
          + s * Bern n (fun k => g (k + 1 + 1) - g (k + 1)) s := rfl
    have e2 := bern_sub (n + 1) (fun k => g (k + 1)) g s
    push_cast
    linear_combination (-(n + 1 : ℝ)) * e1 - e2

lemma bern_zero (n : ℕ) (g : ℕ → ℝ) : Bern n g 0 = g 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [Bern, ih]

lemma bern_mem (n : ℕ) {g : ℕ → ℝ} (h0 : ∀ k, 0 ≤ g k) (h1 : ∀ k, g k ≤ 1) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 ≤ Bern n g s ∧ Bern n g s ≤ 1 := by
  induction n generalizing g with
  | zero => exact ⟨h0 0, h1 0⟩
  | succ n ih =>
    obtain ⟨a0, a1⟩ := ih h0 h1
    obtain ⟨b0, b1⟩ := ih (fun k => h0 (k + 1)) fun k => h1 (k + 1)
    simp only [Bern]
    have : 0 ≤ 1 - s := by linarith
    constructor
    · positivity
    · nlinarith

lemma continuous_bern (n : ℕ) (g : ℕ → ℝ) : Continuous (Bern n g) := by
  induction n generalizing g with
  | zero => exact continuous_const
  | succ n ih =>
    have := ih g; have := ih fun k => g (k + 1)
    show Continuous fun s => (1 - s) * Bern n g s + s * Bern n (fun k => g (k + 1)) s
    fun_prop

lemma integral_bern_diff (n : ℕ) {g : ℕ → ℝ} (h0 : ∀ k, 0 ≤ g k) (h1 : ∀ k, g k ≤ 1) {δ : ℝ} (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1) : |∫ s in (0 : ℝ)..δ, Bern n (fun k => g (k + 1) - g k) s| ≤ 1 / (n + 1) := by
  have h : ∫ s in (0 : ℝ)..δ, (n + 1 : ℝ) * Bern n (fun k => g (k + 1) - g k) s = Bern (n + 1) g δ - Bern (n + 1) g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => bern_deriv n g s)
      ((continuous_const.mul (continuous_bern n _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, bern_zero] at h
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have e : ∫ s in (0 : ℝ)..δ, Bern n (fun k => g (k + 1) - g k) s = (Bern (n + 1) g δ - g 0) / (n + 1) := by
    rw [eq_div_iff n0.ne', ← h]; ring
  rw [e, abs_div, abs_of_pos n0]
  gcongr
  obtain ⟨a, c⟩ := bern_mem (n + 1) h0 h1 d0 d1
  rw [abs_le]; constructor <;> linarith [h0 0, h1 0]

/-- The uniform law on `[0,1)`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma unif_Iic {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : unif.real (Iic s) = s := by
  rw [unif, measureReal_restrict_apply measurableSet_Iic, measureReal_def]
  rcases eq_or_lt_of_le s1 with h | h
  · have : Iic s ∩ Ico 0 1 = Ico (0 : ℝ) 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ico]; constructor
      · exact fun h => h.2
      · exact fun h' => ⟨by linarith [h'.2], h'⟩
    rw [this]; simp [h]
  · have : Iic s ∩ Ico 0 1 = Icc (0 : ℝ) s := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]; constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h' => ⟨h'.2, h'.1, by linarith [h'.2]⟩
    rw [this, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal s0]

lemma unif_Iio {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : unif.real (Iio s) = s := by
  rw [unif, measureReal_restrict_apply measurableSet_Iio, measureReal_def]
  have : Iio s ∩ Ico 0 1 = Ico (0 : ℝ) s := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ico]; constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h' => ⟨h'.2, h'.1, by linarith [h'.2]⟩
  rw [this, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal s0]

lemma integral_unif (f : ℝ → ℝ) : ∫ x, f x ∂unif = ∫ x in (0 : ℝ)..1, f x := by
  rw [unif, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

/-- The number of entries of `v` that are at most `s`. -/
noncomputable def cnt {n : ℕ} (v : Fin n → ℝ) (s : ℝ) : ℕ := ∑ i, if v i ≤ s then 1 else 0

lemma measurable_cnt (n : ℕ) : Measurable fun q : ℝ × (Fin n → ℝ) => cnt q.2 q.1 := by
  unfold cnt
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
    measurable_const measurable_const

lemma integral_cnt (n : ℕ) (g : ℕ → ℝ) (hg : ∃ M, ∀ k, |g k| ≤ M) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∫ v, g (cnt v s) ∂(Measure.pi fun _ : Fin n => unif) = Bern n g s := by
  induction n generalizing g with
  | zero => simp [cnt, Bern]
  | succ n ih =>
    obtain ⟨M, hM⟩ := hg
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif) 0
    have mc : ∀ m, Measurable fun v : Fin m → ℝ => cnt v s := fun m =>
      (measurable_cnt m).comp (measurable_const.prodMk measurable_id)
    have mg : Measurable g := .of_discrete
    let G : ℝ × (Fin n → ℝ) → ℝ := fun w => g ((if w.1 ≤ s then 1 else 0) + cnt w.2 s)
    have mG : Measurable G := by
      refine mg.comp (Measurable.add ?_ ((mc n).comp measurable_snd))
      exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const measurable_const
    have e : ∀ v : Fin (n + 1) → ℝ, g (cnt v s) = G (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 v) := fun v => by
      simp only [G, cnt, Fin.sum_univ_succ]
      rfl
    have iG : Integrable G (unif.prod (Measure.pi fun _ : Fin n => unif)) :=
      Integrable.of_bound mG.aestronglyMeasurable M (Filter.Eventually.of_forall fun w => hM _)
    simp_rw [e]
    rw [mp.integral_comp', integral_prod _ iG]
    have inner : ∀ x : ℝ, ∫ w, G (x, w) ∂(Measure.pi fun _ : Fin n => unif)
        = Bern n g s + (Iic s).indicator (fun _ => Bern n (fun k => g (k + 1)) s - Bern n g s) x := fun x => by
      by_cases h : x ≤ s
      · rw [indicator_of_mem (show x ∈ Iic s from h)]
        simp only [G, h, ite_true]
        have := ih (fun k => g (k + 1)) ⟨M, fun k => hM _⟩
        rw [add_sub_cancel, ← this]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [add_comm 1])
      · rw [indicator_of_notMem (show x ∉ Iic s from h)]
        simp only [G, h, ite_false, zero_add, add_zero]
        exact ih g ⟨M, hM⟩
    simp_rw [inner]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iic),
      integral_indicator_const _ measurableSet_Iic, unif_Iic s0 s1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Bern]
    ring

/-- The smoothing count of one fold, `#{i : v_i ≤ δ·u}`. -/
noncomputable def smo (b : ℕ) (δ : ℝ) (w : ℝ × (Fin b → ℝ)) : ℕ := cnt w.2 (δ * w.1)

lemma measurable_smo (b : ℕ) (δ : ℝ) : Measurable (smo b δ) :=
  (measurable_cnt b).comp ((measurable_fst.const_mul δ).prodMk measurable_snd)

/-- The random numbers of one fold: `u` and the `b` numbers `v_i`, all independent and uniform. -/
noncomputable def foldLaw (b : ℕ) : Measure (ℝ × (Fin b → ℝ)) := unif.prod (Measure.pi fun _ => unif)

instance (b : ℕ) : IsProbabilityMeasure (foldLaw b) := by unfold foldLaw; infer_instance

lemma ae_unif : ∀ᵐ u ∂unif, 0 ≤ u ∧ u ≤ 1 := by
  rw [unif, ae_restrict_iff' measurableSet_Ico]
  exact Filter.Eventually.of_forall fun u hu => ⟨hu.1, hu.2.le⟩

lemma integral_smo (b : ℕ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (g : ℕ → ℝ) (hg : ∃ M, ∀ k, |g k| ≤ M) :
    ∫ w, g (smo b δ w) ∂foldLaw b = δ⁻¹ * ∫ s in (0 : ℝ)..δ, Bern b g s := by
  obtain ⟨M, hM⟩ := hg
  have mg : Measurable g := .of_discrete
  have i : Integrable (fun w => g (smo b δ w)) (foldLaw b) :=
    Integrable.of_bound (mg.comp (measurable_smo b δ)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun w => hM _)
  rw [foldLaw] at i ⊢
  rw [integral_prod _ i]
  have e : ∀ᵐ u ∂unif, ∫ v, g (smo b δ (u, v)) ∂(Measure.pi fun _ : Fin b => unif) = Bern b g (δ * u) := by
    filter_upwards [ae_unif] with u hu
    exact integral_cnt b g ⟨M, hM⟩ (mul_nonneg d0.le hu.1)
      ((mul_le_mul d1 hu.2 hu.1 zero_le_one).trans (by norm_num))
  rw [integral_congr_ae e, integral_unif, intervalIntegral.integral_comp_mul_left (fun s => Bern b g s) d0.ne']
  simp

lemma smo_shift_one (b : ℕ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) :
    TVLe ((foldLaw b).map fun w => smo b δ w + 1) ((foldLaw b).map (smo b δ)) (1 / (δ * (b + 1))) := by
  classical
  intro S hS
  have ms := measurable_smo b δ
  let g : ℕ → ℝ := S.indicator fun _ => 1
  have g0 : ∀ k, 0 ≤ g k := fun k => indicator_nonneg (fun _ _ => zero_le_one) k
  have g1 : ∀ k, g k ≤ 1 := fun k => indicator_le_self' (fun _ _ => zero_le_one) k |>.trans (by simp)
  have gb : ∀ k, |g k| ≤ 1 := fun k => by rw [abs_of_nonneg (g0 k)]; exact g1 k
  have ex : ∀ {f : ℝ × (Fin b → ℝ) → ℕ}, Measurable f → ((foldLaw b).map f).real S = ∫ w, g (f w) ∂foldLaw b := fun {f} hf => by
    rw [map_measureReal_apply hf hS, ← integral_indicator_one (hf hS)]; rfl
  rw [ex (ms.add_const 1), ex ms, integral_smo b d0 d1 (fun k => g (k + 1)) ⟨1, fun k => gb _⟩,
    integral_smo b d0 d1 g ⟨1, gb⟩, ← mul_sub,
    ← intervalIntegral.integral_sub ((continuous_bern _ _).intervalIntegrable _ _)
      ((continuous_bern _ _).intervalIntegrable _ _)]
  simp_rw [← bern_sub]
  rw [abs_mul, abs_of_pos (inv_pos.2 d0)]
  have h := integral_bern_diff b g0 g1 d0.le d1
  calc δ⁻¹ * |∫ s in (0 : ℝ)..δ, Bern b (fun k => g (k + 1) - g k) s| ≤ δ⁻¹ * (1 / (b + 1)) := by gcongr
    _ = _ := by field_simp

lemma smo_shift (b : ℕ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (h : ℕ) :
    TVLe ((foldLaw b).map fun w => smo b δ w + h) ((foldLaw b).map (smo b δ)) (h / (δ * (b + 1))) := by
  have ms := measurable_smo b δ
  induction h with
  | zero => simpa using TVLe.refl ((foldLaw b).map (smo b δ)) le_rfl
  | succ h ih =>
    have a := (smo_shift_one b d0 d1).map (f := fun k : ℕ => k + h) .of_discrete
    rw [Measure.map_map .of_discrete (ms.add_const 1), Measure.map_map .of_discrete ms] at a
    have e : ((fun k : ℕ => k + h) ∘ fun w => smo b δ w + 1) = fun w => smo b δ w + (h + 1) := by
      funext w; simp only [Function.comp]; ring
    have e' : ((fun k : ℕ => k + h) ∘ smo b δ) = fun w => smo b δ w + h := rfl
    rw [e, e'] at a
    refine (a.trans ih).mono (le_of_eq ?_)
    push_cast; ring

lemma smo_shift_two (b : ℕ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (h h' : ℕ) :
    TVLe ((foldLaw b).map fun w => smo b δ w + h) ((foldLaw b).map fun w => smo b δ w + h')
      (|(h : ℝ) - h'| / (δ * (b + 1))) := by
  have ms := measurable_smo b δ
  have key : ∀ a c : ℕ, a ≤ c → TVLe ((foldLaw b).map fun w => smo b δ w + c)
      ((foldLaw b).map fun w => smo b δ w + a) (((c : ℝ) - a) / (δ * (b + 1))) := fun a c hac => by
    have t := (smo_shift b d0 d1 (c - a)).map (f := fun k : ℕ => k + a) .of_discrete
    rw [Measure.map_map .of_discrete (ms.add_const _), Measure.map_map .of_discrete ms] at t
    have e : ((fun k : ℕ => k + a) ∘ fun w => smo b δ w + (c - a)) = fun w => smo b δ w + c := by
      funext w; simp only [Function.comp]; omega
    have e' : ((fun k : ℕ => k + a) ∘ smo b δ) = fun w => smo b δ w + a := rfl
    rw [e, e', Nat.cast_sub hac] at t
    exact t
  rcases le_total h h' with hh | hh
  · have := (key h h' hh).symm
    rwa [abs_sub_comm, abs_of_nonneg (by have : (h : ℝ) ≤ h' := by exact_mod_cast hh
                                         linarith)]
  · have := key h' h hh
    rwa [abs_of_nonneg (by have : (h' : ℝ) ≤ h := by exact_mod_cast hh
                           linarith)]

/-- The random numbers of the `K` folds. -/
noncomputable def smoLaw (K b : ℕ) : Measure (Fin K → ℝ × (Fin b → ℝ)) := Measure.pi fun _ => foldLaw b

instance (K b : ℕ) : IsProbabilityMeasure (smoLaw K b) := by unfold smoLaw; infer_instance

/-- The smoothing counts of the folds. -/
noncomputable def Mct {K b : ℕ} (δ : ℝ) (υ : Fin K → ℝ × (Fin b → ℝ)) : Fin K → ℕ := fun t => smo b δ (υ t)

lemma measurable_Mct {K b : ℕ} (δ : ℝ) : Measurable (Mct (K := K) (b := b) δ) := by
  unfold Mct
  exact Measurable.of_eval fun t => (measurable_smo b δ).comp (measurable_pi_apply t)

theorem flat (K b : ℕ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (h h' : Fin K → ℕ) :
    TVLe ((smoLaw K b).map fun υ t => Mct δ υ t + h t) ((smoLaw K b).map fun υ t => Mct δ υ t + h' t)
      (∑ t, |(h t : ℝ) - h' t| / (δ * (b + 1))) := by
  have ms := measurable_smo b δ
  have e : ∀ h : Fin K → ℕ, (smoLaw K b).map (fun υ t => Mct δ υ t + h t)
      = Measure.pi fun t => (foldLaw b).map fun w => smo b δ w + h t := fun h => by
    have inst : ∀ t, IsProbabilityMeasure ((foldLaw b).map fun w => smo b δ w + h t) := fun t =>
      (Measure.isProbabilityMeasure_map_iff (ms.add_const _).aemeasurable).2 inferInstance
    rw [smoLaw, ← Measure.pi_map_pi (f := fun t w => smo b δ w + h t) (fun t => (ms.add_const _).aemeasurable)]
    rfl
  have inst : ∀ (h : Fin K → ℕ) t, IsProbabilityMeasure ((foldLaw b).map fun w => smo b δ w + h t) := fun h t =>
    (Measure.isProbabilityMeasure_map_iff (ms.add_const _).aemeasurable).2 inferInstance
  rw [e, e]
  exact TVLe.pi_sum _ _ fun t => smo_shift_two b d0 d1 (h t) (h' t)

end PriceOfTable.ZO
