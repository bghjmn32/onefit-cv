import PriceLean.Exact
/-! # Widened intervals -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- A method that reads only the loss table: for every fold size a measurable confidence set,
possibly with an independent seed. The method sees the fold size and the loss table, not the rule
nor the population. -/
structure TableOnly (K : ℕ) where
  seed : ℕ → Type
  mSeed : ∀ b, MeasurableSpace (seed b)
  law : ∀ b, @Measure (seed b) (mSeed b)
  probLaw : ∀ b, @IsProbabilityMeasure (seed b) (mSeed b) (law b)
  region : ∀ b, Set (((Pt K b → ℝ) × seed b) × ℝ)
  meas : ∀ b, @MeasurableSet _ (@Prod.instMeasurableSpace _ _
    (@Prod.instMeasurableSpace _ _ inferInstance (mSeed b)) inferInstance) (region b)

attribute [instance] TableOnly.mSeed TableOnly.probLaw

section Defs
variable {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] {K b : ℕ}

/-- Coverage when the table `T` and the target `R` live on `(Ω, μ)` and the method has an
independent seed `u ~ ν`. -/
noncomputable def covOn (μ : Measure Ω) (T : Ω → Pt K b → ℝ) (R : Ω → ℝ) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ := (μ.prod ν).real {q | ((T q.1, q.2), R q.1) ∈ C}

/-- Expected width. -/
noncomputable def widthOn (μ : Measure Ω) (T : Ω → Pt K b → ℝ) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ := ∫⁻ q, volume {r : ℝ | ((T q.1, q.2), r) ∈ C} ∂(μ.prod ν)

lemma coverage_eq_covOn {Z : Type*} [MeasurableSpace Z] (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) :
    coverage K b ℓ P ν C = covOn (sampleLaw K b P) (lossTable ℓ) (Rbar ℓ P) ν C := rfl

lemma meanWidth_eq_widthOn {Z : Type*} [MeasurableSpace Z] (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) :
    meanWidth K b ℓ P ν C = widthOn (sampleLaw K b P) (lossTable ℓ) ν C := rfl

lemma covOn_dirac (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Pt K b → ℝ) (R : Ω → ℝ)
    (S : Set ((Pt K b → ℝ) × ℝ)) :
    covOn μ T R (Measure.dirac ()) {y : ((Pt K b → ℝ) × Unit) × ℝ | (y.1.1, y.2) ∈ S}
      = μ.real {x | (T x, R x) ∈ S} := by
  unfold covOn
  have e : {q : Ω × Unit | ((T q.1, q.2), R q.1) ∈ {y : ((Pt K b → ℝ) × Unit) × ℝ | (y.1.1, y.2) ∈ S}}
      = {x | (T x, R x) ∈ S} ×ˢ (univ : Set Unit) := by
    ext q; simp
  rw [e, measureReal_prod_prod]; simp

end Defs

/-- The interval `R̂ ± √(1+μ_{K,b})·z_{α/2}√(D̂/n)`, i.e. the `D̂` interval widened by the factor
`√(1+μ_{K,b})`, as a method that reads only the table. -/
noncomputable def widened (K : ℕ) (α : ℝ) : TableOnly K where
  seed _ := Unit
  mSeed _ := inferInstance
  law _ := Measure.dirac ()
  probLaw _ := inferInstance
  region b := {y | (y.1.1, y.2) ∈ {u : (Pt K b → ℝ) × ℝ | |Rhat u.1 - u.2|
    ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat u.1) / 2)}}
  meas b := by
    have m1 : Measurable fun u : (Pt K b → ℝ) × ℝ => |Rhat u.1 - u.2| :=
      ((measurable_Rhat.comp measurable_fst).sub measurable_snd).abs
    have m2 : Measurable fun u : (Pt K b → ℝ) × ℝ =>
        √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat u.1) / 2) := by
      unfold plainWidth
      exact ((((measurable_Dhat.comp measurable_fst).div_const _).sqrt.const_mul _).div_const _).const_mul _
    have m3 : Measurable fun y : ((Pt K b → ℝ) × Unit) × ℝ => (y.1.1, y.2) := by fun_prop
    exact m3 (measurableSet_le m1 m2)

lemma widened_cover_step {K b : ℕ} {α s lam D S n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hs1 : s < 1)
    (hn : 0 < n) (hl : 0 ≤ lam) (hS : S ≤ lam ^ 2 * D) (T : Pt K b → ℝ) (r : ℝ)
    (h1 : |r| ≤ zq (α / 2) * √(1 - s) * √(S / n)) (h2 : |Dhat T - D| ≤ s * D) :
    |r| ≤ lam * (plainWidth n α (Dhat T) / 2) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h3 : (1 - s) * D ≤ Dhat T := by have := (abs_le.1 h2).1; linarith
  have h4 : √(1 - s) * √(S / n) ≤ lam * √(Dhat T / n) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 - s)]
    have e : lam * √(Dhat T / n) = √(lam ^ 2 * (Dhat T / n)) := by
      rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hl]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have a1 : (1 - s) * S ≤ lam ^ 2 * Dhat T := by
      calc (1 - s) * S ≤ (1 - s) * (lam ^ 2 * D) := mul_le_mul_of_nonneg_left hS (by linarith)
        _ = lam ^ 2 * ((1 - s) * D) := by ring
        _ ≤ lam ^ 2 * Dhat T := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right a1 hn.le
  calc |r| ≤ zq (α / 2) * (√(1 - s) * √(S / n)) := by rw [← mul_assoc]; exact h1
    _ ≤ zq (α / 2) * (lam * √(Dhat T / n)) := mul_le_mul_of_nonneg_left h4 hz.le
    _ = lam * (plainWidth n α (Dhat T) / 2) := by unfold plainWidth; ring

theorem widened_valid_abs {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {b : ℕ → ℕ}
    (hb : ∀ m, 1 ≤ b m) {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    (prob : ∀ m, IsProbabilityMeasure (μ m)) {T : ∀ m, Ω m → Pt K (b m) → ℝ} {R : ∀ m, Ω m → ℝ}
    {D S : ℕ → ℝ} (cap : ∀ m, S m ≤ (1 + mu K (b m)) * D m)
    (consistent : ∀ s : ℝ, 0 < s →
      Tendsto (fun m => (μ m).real {x | s * D m < |Dhat (T m x) - D m|}) atTop (𝓝 0))
    (normal : ∀ t : ℝ, Tendsto (fun m => (μ m).real
      {x | Rhat (T m x) - R m x ≤ t * √(S m / ((K : ℝ) * b m))}) atTop (𝓝 (Phi t))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, 1 - α - η
      ≤ covOn (μ m) (T m) (R m) ((widened K α).law (b m)) ((widened K α).region (b m)) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  have hc : Tendsto (fun s : ℝ => Phi (zq (α / 2) * √(1 - s))) (𝓝[>] 0) (𝓝 (1 - α / 2)) := by
    have : Continuous fun s : ℝ => Phi (zq (α / 2) * √(1 - s)) := Phi_continuous.comp (by fun_prop)
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hPz] using this
  have ev1 := hc.eventually (lt_mem_nhds (by linarith : 1 - α / 2 - η / 8 < 1 - α / 2))
  have ev2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, hs, hs0, hs1⟩ := (ev1.and ev2).exists
  set t := zq (α / 2) * √(1 - s) with ht
  have hneg : Phi (-t) = 1 - Phi t := Phi_neg t
  have e1 := (normal t).eventually (lt_mem_nhds (by linarith : Phi t - η / 8 < Phi t))
  have e2 := (normal (-t)).eventually (gt_mem_nhds (by linarith : Phi (-t) < Phi (-t) + η / 8))
  have e3 := (consistent s hs0).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))
  filter_upwards [e1, e2, e3] with m a1 a2 a3
  have := prob m
  have hμ := mu_pos hK (hb m)
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b m := by exact_mod_cast hb m
  have hn : (0 : ℝ) < (K : ℝ) * b m := by positivity
  show 1 - α - η ≤ covOn (μ m) (T m) (R m) (Measure.dirac ()) _
  have ecov := covOn_dirac (μ m) (T m) (R m) {u : (Pt K (b m) → ℝ) × ℝ | |Rhat u.1 - u.2|
    ≤ √(1 + mu K (b m)) * (plainWidth ((K : ℝ) * b m) α (Dhat u.1) / 2)}
  refine le_trans ?_ ecov.ge
  set σ := √(S m / ((K : ℝ) * b m)) with hσ
  let err : Ω m → ℝ := fun x => Rhat (T m x) - R m x
  let G : Set (Ω m) := {x | (T m x, R m x) ∈
    {u : (Pt K (b m) → ℝ) × ℝ | |Rhat u.1 - u.2|
      ≤ √(1 + mu K (b m)) * (plainWidth ((K : ℝ) * b m) α (Dhat u.1) / 2)}}
  let B : Set (Ω m) := {x | s * D m < |Dhat (T m x) - D m|}
  have hS : S m ≤ √(1 + mu K (b m)) ^ 2 * D m := by
    rw [Real.sq_sqrt (by linarith)]; exact cap m
  have sub : {x | err x ≤ t * σ} ⊆ (G ∪ B) ∪ {x | err x ≤ -t * σ} := fun x hx => by
    by_contra hno
    have hx' : err x ≤ t * σ := hx
    have n1 : x ∉ G := fun hh => hno (Or.inl (Or.inl hh))
    have n2 : ¬ s * D m < |Dhat (T m x) - D m| := fun hh => hno (Or.inl (Or.inr hh))
    have n3 : ¬ err x ≤ -t * σ := fun hh => hno (Or.inr hh)
    refine n1 (widened_cover_step hα hα1 hs1 hn (Real.sqrt_nonneg _) hS
      (T m x) (err x) (abs_le.2 ⟨?_, hx'⟩) (not_lt.1 n2))
    have := not_le.1 n3
    rw [neg_mul] at this
    exact this.le
  have u1 : (μ m).real {x | err x ≤ t * σ} ≤ (μ m).real G + (μ m).real B + (μ m).real {x | err x ≤ -t * σ} :=
    (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
  have b1 : Phi t - η / 8 < (μ m).real {x | err x ≤ t * σ} := a1
  have b2 : (μ m).real {x | err x ≤ -t * σ} < Phi (-t) + η / 8 := a2
  have b3 : (μ m).real B < η / 8 := a3
  show 1 - α - η ≤ (μ m).real G
  have hs' : 1 - α / 2 - η / 8 < Phi t := hs
  linarith

section Width
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K b : ℕ}

theorem widened_width_abs (hb : 2 ≤ b) {T : Ω → Pt K b → ℝ} (mT : Measurable T) {D : ℝ}
    (hi : Integrable (fun x => Dhat (T x)) μ) (hm : ∫ x, Dhat (T x) ∂μ = D) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    widthOn μ T ((widened K α).law b) ((widened K α).region b)
      ≤ ENNReal.ofReal (√(1 + mu K b) * plainWidth ((K : ℝ) * b) α D) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have nD : ∀ x, 0 ≤ Dhat (T x) := fun x => Dhat_nonneg (by omega) _
  have hD : 0 ≤ D := by rw [← hm]; exact integral_nonneg nD
  have vol : ∀ T : Pt K b → ℝ, volume {r : ℝ | |Rhat T - r|
      ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat T) / 2)}
      = ENNReal.ofReal (√(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat T)) := fun T => by
    set w := √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat T) / 2) with hw
    have : {r : ℝ | |Rhat T - r| ≤ w} = Icc (Rhat T - w) (Rhat T + w) := by
      ext r
      simp only [mem_ofPred_eq, mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Icc]; congr 1; rw [hw]; ring
  have nn : ∀ x, 0 ≤ √(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat (T x)) :=
    fun x => by unfold plainWidth; positivity
  have mw : Measurable fun x => √(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat (T x)) := by
    unfold plainWidth
    exact ((((measurable_Dhat.comp mT).div_const _).sqrt.const_mul _)).const_mul _
  have mX : Measurable fun x => √(Dhat (T x)) := (measurable_Dhat.comp mT).sqrt
  have s2 : MemLp (fun x => √(Dhat (T x))) 2 μ := by
    rw [memLp_two_iff_integrable_sq mX.aestronglyMeasurable]
    simpa only [Real.sq_sqrt (nD _)] using hi
  have hv := variance_nonneg (fun x => √(Dhat (T x))) μ
  rw [variance_eq_sub s2] at hv
  simp only [Pi.pow_apply, Real.sq_sqrt (nD _), hm] at hv
  have key : ∫ x, √(Dhat (T x)) ∂μ ≤ √D := (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have e0 : ∀ D : ℝ, 0 ≤ D → plainWidth ((K : ℝ) * b) α D = 2 * zq (α / 2) / √((K : ℝ) * b) * √D :=
    fun D hD => by unfold plainWidth; rw [Real.sqrt_div hD]; ring
  have iw : Integrable (fun x => √(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat (T x))) μ := by
    simp only [e0 _ (nD _)]
    exact ((s2.integrable (by norm_num)).const_mul _).const_mul _
  have e : widthOn μ T ((widened K α).law b) ((widened K α).region b)
      = ∫⁻ x, ENNReal.ofReal (√(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat (T x))) ∂μ := by
    show ∫⁻ q : Ω × Unit, volume {r : ℝ | |Rhat (T q.1) - r|
      ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat (T q.1)) / 2)} ∂(μ.prod (Measure.dirac ())) = _
    simp only [vol]
    have mq : Measurable fun q : Ω × Unit =>
        ENNReal.ofReal (√(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat (T q.1))) :=
      mw.ennreal_ofReal.comp measurable_fst
    rw [lintegral_prod _ mq.aemeasurable]
    simp
  rw [e, ← ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [e0 _ (nD _), e0 _ hD]
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (by positivity)) (Real.sqrt_nonneg _)

lemma Dhat_shift (hb : 1 ≤ b) (J : Pt K b → ℝ) (r : Fin K → ℝ) :
    Dhat (fun p => J p + r p.1) = (∑ k : Fin K, (∑ i : Fin b, J (k, i) * J (k, i)
      - (∑ i : Fin b, ∑ j : Fin b, J (k, i) * J (k, j)) / b)) / ((K : ℝ) * (b - 1)) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold Dhat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : (∑ j : Fin b, (J (k, j) + r k)) / b = (∑ j, J (k, j)) / b + r k := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  show ∑ i : Fin b, (J (k, i) + r k - (∑ j : Fin b, (J (k, j) + r k)) / b) ^ 2 = _
  rw [e2, ← Finset.sum_mul_sum]
  have e3 : ∀ i, (J (k, i) + r k - ((∑ j, J (k, j)) / b + r k)) ^ 2
      = J (k, i) * J (k, i) - 2 * ((∑ j, J (k, j)) / b) * J (k, i) + ((∑ j, J (k, j)) / b) ^ 2 :=
    fun i => by ring
  simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
theorem mean_Dhat_abs (hK : 1 ≤ K) (hb : 2 ≤ b) {J : Pt K b → Ω → ℝ} (r : Fin K → Ω → ℝ)
    (hJ : ∀ p, MemLp (J p) 2 μ)
    (h0 : ∀ p q : Pt K b, p ≠ q → p.1 = q.1 → ∫ x, J p x * J q x ∂μ = 0) :
    Integrable (fun x => Dhat fun p => J p x + r p.1 x) μ ∧
    ∫ x, Dhat (fun p => J p x + r p.1 x) ∂μ = (∑ p, ∫ x, J p x ^ 2 ∂μ) / ((K : ℝ) * b) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hb2 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hint : ∀ p q : Pt K b, Integrable (fun x => J p x * J q x) μ := fun p q => (hJ p).integrable_mul (hJ q)
  have ex : ∀ x, Dhat (fun p => J p x + r p.1 x) = (∑ k : Fin K, (∑ i : Fin b, J (k, i) x * J (k, i) x
      - (∑ i : Fin b, ∑ j : Fin b, J (k, i) x * J (k, j) x) / b)) / ((K : ℝ) * (b - 1)) := fun x =>
    Dhat_shift (by omega) (fun p => J p x) fun k => r k x
  simp only [ex]
  have i1 : ∀ k : Fin K, Integrable (fun x => ∑ i : Fin b, J (k, i) x * J (k, i) x) μ := fun k =>
    integrable_finsetSum _ fun i _ => hint _ _
  have i2 : ∀ k : Fin K, Integrable (fun x => (∑ i : Fin b, ∑ j : Fin b, J (k, i) x * J (k, j) x) / b) μ :=
    fun k => (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _).div_const _
  have i3 : ∀ k : Fin K, Integrable (fun x => ∑ i : Fin b, J (k, i) x * J (k, i) x
      - (∑ i : Fin b, ∑ j : Fin b, J (k, i) x * J (k, j) x) / b) μ := fun k => (i1 k).sub (i2 k)
  refine ⟨(integrable_finsetSum _ fun k _ => i3 k).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => i3 k]
  have e : ∀ k : Fin K, ∫ x, (∑ i : Fin b, J (k, i) x * J (k, i) x
      - (∑ i : Fin b, ∑ j : Fin b, J (k, i) x * J (k, j) x) / b) ∂μ
      = (((b : ℝ) - 1) / b) * ∑ i : Fin b, ∫ x, J (k, i) x ^ 2 ∂μ := fun k => by
    rw [integral_sub (i1 k) (i2 k), integral_div, integral_finsetSum _ fun i _ => hint _ _,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _]
    have e1 : ∀ i : Fin b, ∫ x, J (k, i) x * J (k, i) x ∂μ = ∫ x, J (k, i) x ^ 2 ∂μ := fun i => by
      simp only [pow_two]
    have e2 : ∀ i : Fin b, ∫ x, ∑ j : Fin b, J (k, i) x * J (k, j) x ∂μ = ∫ x, J (k, i) x ^ 2 ∂μ := fun i => by
      rw [integral_finsetSum _ fun j _ => hint _ _, Finset.sum_eq_single i]
      · exact e1 i
      · intro j _ hj
        exact h0 _ _ (fun hh => hj (congrArg Prod.snd hh).symm) rfl
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [e1, e2]
    field_simp
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum,
    ← Fintype.sum_prod_type (f := fun p : Fin K × Fin b => ∫ x, J p x ^ 2 ∂μ)]
  field_simp

end Width

end PriceOfTable
