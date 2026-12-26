import ZO.Side01
/-! # The asymptotic price for the misclassification loss is exactly `√(1+μ_K)` -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- An interval method that reads only the loss table: for every fold size a pair of measurable
endpoints, possibly with an independent seed. The endpoints depend on the fold size, the loss
table and the seed only. -/
structure TableInterval (K : ℕ) where
  seed : ℕ → Type
  mSeed : ∀ b, MeasurableSpace (seed b)
  law : ∀ b, @Measure (seed b) (mSeed b)
  probLaw : ∀ b, @IsProbabilityMeasure (seed b) (mSeed b) (law b)
  lo : ∀ b, (Pt K b → ℝ) × seed b → ℝ
  hi : ∀ b, (Pt K b → ℝ) × seed b → ℝ
  mlo : ∀ b, @Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (mSeed b)) inferInstance (lo b)
  mhi : ∀ b, @Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (mSeed b)) inferInstance (hi b)

attribute [instance] TableInterval.mSeed TableInterval.probLaw

/-- The interval as a set of (table, seed, value of the target). -/
def TableInterval.region {K : ℕ} (M : TableInterval K) (b : ℕ) : Set (((Pt K b → ℝ) × M.seed b) × ℝ) :=
  {x | M.lo b x.1 ≤ x.2 ∧ x.2 ≤ M.hi b x.1}

/-- A sequence of classification problems (misclassification loss) belongs to the class "blind to
the split, `D̂` consistent, normal limit". -/
abbrev InClass01 (K : ℕ) (b : ℕ → ℕ) {X : ℕ → Type} [∀ m, MeasurableSpace (X m)] (f : ∀ m, Clf (X m))
    (P : ∀ m, Measure (X m × Bool)) : Prop := InClass K b (fun m => err01 (f m)) P

/-- Asymptotic validity on all sequences of classification problems: the lower limit of the
coverage is at least `1-α`. -/
def TableInterval.Valid {K : ℕ} (M : TableInterval K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (X : ℕ → Type) (_ : ∀ m, MeasurableSpace (X m)) (f : ∀ m, Clf (X m))
    (P : ∀ m, Measure (X m × Bool)), InClass01 K b f P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverage K (b m) (err01 (f m)) (P m) (M.law (b m)) (M.region (b m))

/-- On all sequences of classification problems, the upper limit of expected width divided by the
textbook width `2z_{α/2}√(D/n)` is at most `c`. -/
def TableInterval.CostLe {K : ℕ} (M : TableInterval K) (α c : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (X : ℕ → Type) (_ : ∀ m, MeasurableSpace (X m)) (f : ∀ m, Clf (X m))
    (P : ∀ m, Measure (X m × Bool)), InClass01 K b f P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (err01 (f m)) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((c + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (err01 (f m)) (P m)))

/-- The same, with widths counted only on sequences with `C/D → 0`, on which the textbook
interval is asymptotically valid. -/
def TableInterval.CostLeEasy {K : ℕ} (M : TableInterval K) (α c : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (X : ℕ → Type) (_ : ∀ m, MeasurableSpace (X m)) (f : ∀ m, Clf (X m))
    (P : ∀ m, Measure (X m × Bool)), InClass01 K b f P →
      Tendsto (fun m => Cn K (b m) (err01 (f m)) (P m) / Dn K (b m) (err01 (f m)) (P m)) atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (err01 (f m)) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((c + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (err01 (f m)) (P m)))

lemma TableInterval.CostLe.easy {K : ℕ} {M : TableInterval K} {α c : ℝ} (h : M.CostLe α c) : M.CostLeEasy α c :=
  fun b X mX f P hc _ => h b X mX f P hc

theorem sequences_01 {K : ℕ} (hK : 2 ≤ K) :
    ∃ (b : ℕ → ℕ) (X : ℕ → Type) (_ : ∀ m, MeasurableSpace (X m)) (f : ∀ m, Clf (X m)) (P₀ P₁ : ∀ m, Measure (X m × Bool)),
      InClass01 K b f P₀ ∧ InClass01 K b f P₁ ∧
      Tendsto (fun m => Cn K (b m) (err01 (f m)) (P₀ m) / Dn K (b m) (err01 (f m)) (P₀ m)) atTop (𝓝 0) ∧
      Tendsto (fun m => Cn K (b m) (err01 (f m)) (P₁ m) / Dn K (b m) (err01 (f m)) (P₁ m)) atTop (𝓝 (muLim K)) ∧
      ∀ α η : ℝ, 0 < α → α < 1 → 0 < η → ∀ᶠ m in atTop, TablePrice K (b m) α η (f m) (P₀ m) (P₁ m) := by
  have hv := vH_coe hK
  have hμ := muLim_pos hK
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ((side_ev hK (show (0 : ℝ) < 1 / 2 by norm_num)).and (eventually_ge_atTop 2))
  let b : ℕ → ℕ := fun m => b₀ + m
  have size : Tendsto b atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_left m b₀) tendsto_id
  have ge : ∀ m, b₀ ≤ b m := fun m => Nat.le_add_right _ _
  have two : ∀ m, 2 ≤ b m := fun m => (hb₀ (b m) (ge m)).2
  have pos : ∀ m, 0 < b m := fun m => by have := two m; omega
  have hN : ∀ m, NeZero ((K * b m) ^ 4) := fun m =>
    ⟨pow_ne_zero _ (Nat.mul_ne_zero (by omega) (pos m).ne')⟩
  let f : ∀ m, Clf (Inp ((K * b m) ^ 4)) := fun m =>
    clf K ((K * b m) ^ 4) (qq K (b m)) (pp K (b m) (qq K (b m))) (del (b m))
  have r : ∀ m, Real2 K (b m) (qq K (b m)) (del (b m)) (epsN K (b m)) (err01 (f m)) (pop ((K * b m) ^ 4) false)
      (pop ((K * b m) ^ 4) true) := fun m =>
    real2_wrap hK (pos m) (qq_nonneg K _) (qq_le_one K _) (del_pos (pos m)).le (del_le_one (pos m))
  have so := fun m => (hb₀ (b m) (ge m)).1 (err01 (f m)) (pop ((K * b m) ^ 4) false) (pop ((K * b m) ^ 4) true) (r m)
  have side : ∀ κ : ℝ, 0 < κ → ∀ᶠ m in atTop, SideOK K (b m) 1 κ (err01 (f m)) (pop ((K * b m) ^ 4) false)
      ∧ SideOK K (b m) (vH K) κ (err01 (f m)) (pop ((K * b m) ^ 4) true) := fun κ k0 => by
    filter_upwards [size.eventually (side_ev hK k0)] with m hm
    exact hm _ _ _ (r m)
  have lp : ∀ m, 0 < lam (b m) := fun m => lam_pos (pos m)
  have c0 : InClass01 K b f fun m => pop ((K * b m) ^ 4) false :=
    inClass_of_side hK one_ne_zero size two (fun m => inferInstance) (fun m => (r m).meas) (fun m => (r m).two)
      (fun m => by have := (abs_le.1 (so m).1.dn).1; linarith [lp m])
      (fun m => by
        have := (abs_le.1 (so m).1.sn).1
        have e : ((1 : ℝ≥0) : ℝ) = 1 := rfl
        rw [e] at this; linarith [lp m])
      (fun κ k0 => (side κ k0).mono fun m h => h.1)
  have c1 : InClass01 K b f fun m => pop ((K * b m) ^ 4) true :=
    inClass_of_side hK (vH_ne hK) size two (fun m => inferInstance) (fun m => (r m).meas) (fun m => (r m).two)
      (fun m => by have := (abs_le.1 (so m).2.dn).1; linarith [lp m])
      (fun m => by
        have := (abs_le.1 (so m).2.sn).1
        rw [hv] at this
        have := mul_pos hμ (lp m)
        linarith [lp m])
      (fun κ k0 => (side κ k0).mono fun m h => h.2)
  have price : ∀ α η : ℝ, 0 < α → α < 1 → 0 < η → ∀ᶠ m in atTop,
      TablePrice K (b m) α η (f m) (pop ((K * b m) ^ 4) false) (pop ((K * b m) ^ 4) true) := fun α η h1 h2 h3 => by
    filter_upwards [size.eventually (price_of_real2 hK h1 h2 h3)] with m hm
    exact hm _ _ _ (r m)
  refine ⟨b, fun m => Inp ((K * b m) ^ 4), fun m => inferInstance, f, fun m => pop ((K * b m) ^ 4) false,
    fun m => pop ((K * b m) ^ 4) true, c0, c1, ?_, ?_, price⟩
  · refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [price (1 / 2) (e / 2) (by norm_num) (by norm_num) (by positivity)] with m h
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos h.D_pos₀, div_lt_iff₀ h.D_pos₀]
    exact lt_of_le_of_lt h.C_easy (mul_lt_mul_of_pos_right (by linarith) h.D_pos₀)
  · refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [price (1 / 2) (e / 4) (by norm_num) (by norm_num) (by positivity),
      Metric.tendsto_nhds.1 ((mu_tendsto hK).comp size) (e / 4) (by positivity)] with m h hm
    rw [Real.dist_eq] at hm ⊢
    have e1 : Cn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true) / Dn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true)
        - mu K (b m) = (Cn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true)
          - mu K (b m) * Dn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true))
          / Dn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true) := by
      have := h.D_pos₁.ne'; field_simp
    have h1 : |Cn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true) / Dn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true)
        - mu K (b m)| ≤ e / 4 := by
      rw [e1, abs_div, abs_of_pos h.D_pos₁, div_le_iff₀ h.D_pos₁]; exact h.C_hard
    have tri := abs_sub_le (Cn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true)
      / Dn K (b m) (err01 (f m)) (pop ((K * b m) ^ 4) true)) (mu K (b m)) (muLim K)
    simp only [Function.comp_apply] at hm
    linarith

theorem cost_lower_01 {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : TableInterval K) {c : ℝ}
    (hV : M.Valid α) (hC : M.CostLeEasy α c) : √(1 + muLim K) ≤ c := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hμ := muLim_pos hK
  have z0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨b, X, mX, f, P₀, P₁, c0, c1, easy, -, price⟩ := sequences_01 hK
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = √(1 + muLim K) := ⟨_, rfl⟩
  rw [← hΛ] at hlt
  have Λ0 : 0 < Λ := by rw [hΛ]; exact Real.sqrt_pos.2 (by linarith)
  obtain ⟨η, η0, η1, η2, hη⟩ : ∃ η > 0, α + η < 1 ∧ η < Λ ∧ (c + η) * zq (α / 2) < (Λ - η) * zq ((α + η) / 2) := by
    have cz : ContinuousAt (fun η : ℝ => (Λ - η) * zq ((α + η) / 2) - (c + η) * zq (α / 2)) 0 := by
      have h1 : ContinuousAt zq ((α + 0) / 2) := zq_continuousAt (by linarith) (by linarith)
      have h2 : ContinuousAt (fun η : ℝ => zq ((α + η) / 2)) 0 :=
        ContinuousAt.comp (f := fun η : ℝ => (α + η) / 2) (g := zq) h1 (by fun_prop)
      have h3 : ContinuousAt (fun η : ℝ => Λ - η) 0 := by fun_prop
      have h4 : ContinuousAt (fun η : ℝ => (c + η) * zq (α / 2)) 0 := by fun_prop
      exact (h3.mul h2).sub h4
    have F0 : 0 < (Λ - 0) * zq ((α + 0) / 2) - (c + 0) * zq (α / 2) := by
      rw [sub_zero, add_zero, add_zero, ← sub_mul]; exact mul_pos (by linarith) z0
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (cz.eventually (lt_mem_nhds F0))
    have hα2 : 0 < 1 - α := by linarith
    refine ⟨min (ρ / 2) (min ((1 - α) / 2) (Λ / 2)), by positivity, ?_, ?_, ?_⟩
    · have := (min_le_right (ρ / 2) (min ((1 - α) / 2) (Λ / 2))).trans (min_le_left _ _); linarith
    · have := (min_le_right (ρ / 2) (min ((1 - α) / 2) (Λ / 2))).trans (min_le_right _ _); linarith
    · have p : 0 < min (ρ / 2) (min ((1 - α) / 2) (Λ / 2)) := by positivity
      have d : dist (min (ρ / 2) (min ((1 - α) / 2) (Λ / 2))) 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos p]
        have := min_le_left (ρ / 2) (min ((1 - α) / 2) (Λ / 2)); linarith
      have := hρ d
      linarith
  have ev1 := hV b X mX f P₁ c1 η η0
  have ev2 := hC b X mX f P₀ c0 easy η η0
  have ev3 := price (α + η) η (by linarith) η1 η0
  obtain ⟨m, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
  have low := h3.lower (M.seed (b m)) (M.law (b m)) (M.lo (b m)) (M.hi (b m)) (M.mlo (b m)) (M.mhi (b m))
    (by have : 1 - (α + η) = 1 - α - η := by ring
        rw [this]; exact h1)
  have up := low.trans h2
  have hb : 0 < b m := by have := c0.two m; omega
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have b0 : (0 : ℝ) < b m := by exact_mod_cast hb
  have sD : 0 < √(Dn K (b m) (err01 (f m)) (P₀ m) / (K * b m)) :=
    Real.sqrt_pos.2 (div_pos h3.D_pos₀ (by positivity))
  have z1 : 0 < zq ((α + η) / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have mle : Λ ≤ √(1 + mu K (b m)) := by
    rw [hΛ]; exact Real.sqrt_le_sqrt (by linarith [muLim_le_mu hK hb])
  have lt : (c + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (err01 (f m)) (P₀ m))
      < (√(1 + mu K (b m)) - η) * (2 * zq ((α + η) / 2) * √(Dn K (b m) (err01 (f m)) (P₀ m) / (K * b m))) := by
    unfold plainWidth
    have a1 : (Λ - η) * zq ((α + η) / 2) ≤ (√(1 + mu K (b m)) - η) * zq ((α + η) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) z1.le
    have a2 := mul_lt_mul_of_pos_right (hη.trans_le a1) (show 0 < 2 * √(Dn K (b m) (err01 (f m)) (P₀ m) / (K * b m)) by positivity)
    linarith
  have posR : 0 < (√(1 + mu K (b m)) - η) * (2 * zq ((α + η) / 2) * √(Dn K (b m) (err01 (f m)) (P₀ m) / (K * b m))) :=
    mul_pos (by linarith) (by positivity)
  exact absurd up (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff posR).2 lt))

/-- The `D̂` interval widened by the factor `√(1+μ_{K,b})`, written as an interval method. -/
noncomputable def widenedI (K : ℕ) (α : ℝ) : TableInterval K where
  seed _ := Unit
  mSeed _ := inferInstance
  law _ := Measure.dirac ()
  probLaw _ := inferInstance
  lo b x := Rhat x.1 - √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1) / 2)
  hi b x := Rhat x.1 + √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1) / 2)
  mlo b := by
    have m1 : Measurable fun x : (Pt K b → ℝ) × Unit => Rhat x.1 := measurable_Rhat.comp measurable_fst
    have m2 : Measurable fun x : (Pt K b → ℝ) × Unit => √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1) / 2) := by
      unfold plainWidth
      exact ((((measurable_Dhat.comp measurable_fst).div_const _).sqrt.const_mul _).div_const _).const_mul _
    exact m1.sub m2
  mhi b := by
    have m1 : Measurable fun x : (Pt K b → ℝ) × Unit => Rhat x.1 := measurable_Rhat.comp measurable_fst
    have m2 : Measurable fun x : (Pt K b → ℝ) × Unit => √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1) / 2) := by
      unfold plainWidth
      exact ((((measurable_Dhat.comp measurable_fst).div_const _).sqrt.const_mul _).div_const _).const_mul _
    exact m1.add m2

lemma widenedI_region (K : ℕ) (α : ℝ) (b : ℕ) : (widenedI K α).region b = (widened K α).region b := by
  ext x
  show (Rhat x.1.1 - √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1.1) / 2) ≤ x.2
      ∧ x.2 ≤ Rhat x.1.1 + √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1.1) / 2))
    ↔ |Rhat x.1.1 - x.2| ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat x.1.1) / 2)
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem widenedI_valid {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : (widenedI K α).Valid α := by
  intro b X mX f P h η hη
  filter_upwards [widened_valid hK hα hα1 b (fun m => X m × Bool) (fun m => inferInstance) (fun m => err01 (f m)) P h η hη]
    with m hm
  rw [widenedI_region]; exact hm

theorem widenedI_cost {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (widenedI K α).CostLe α √(1 + muLim K) := by
  intro b X mX f P h η hη
  filter_upwards [widened_cost hK hα hα1 b (fun m => X m × Bool) (fun m => inferInstance) (fun m => err01 (f m)) P h η hη]
    with m hm
  rw [widenedI_region]; exact hm

/-- For the misclassification loss, the least asymptotic cost among interval methods that read
only the loss table and are asymptotically valid on all sequences of classification problems is
exactly `√(1+μ_K)`, and it is attained; the number is the same whether widths are counted on all
sequences or only on those with `C/D → 0`. -/
theorem price_exact_01 {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {c : ℝ | ∃ M : TableInterval K, M.Valid α ∧ M.CostLe α c} √(1 + muLim K) ∧
    IsLeast {c : ℝ | ∃ M : TableInterval K, M.Valid α ∧ M.CostLeEasy α c} √(1 + muLim K) :=
  ⟨⟨⟨_, widenedI_valid hK hα hα1, widenedI_cost hK hα hα1⟩, fun _ ⟨M, hV, hC⟩ => cost_lower_01 hK hα hα1 M hV hC.easy⟩,
    ⟨⟨_, widenedI_valid hK hα hα1, (widenedI_cost hK hα hα1).easy⟩, fun _ ⟨M, hV, hC⟩ => cost_lower_01 hK hα hα1 M hV hC⟩⟩

end PriceOfTable.ZO
