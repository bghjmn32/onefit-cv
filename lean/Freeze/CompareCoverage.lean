import Freeze.CompareMain
/-! # Coverage by comparison with a reference learner: the theorem -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {F : Fitted Z K b}
  {A : CVArray Z K b} {G : Set (Pt K b → Z)} {N : Fin K → Set (Pt K b → Z)} {D : (Pt K b → Z) → Pt K b → Pt K b → ℝ}
  {A₀ c₀ Cω ℓ ϱ ε₁ : ℝ}

/-- Distance allowed between the two studentized statistics. -/
noncomputable def shift (K b : ℕ) (A₀ ϱ : ℝ) : ℝ :=
  (K * (2 * ϱ * √(b * Real.log (Real.exp 1 * ((K : ℝ) * b)))) + 2 * |A₀|) / √((K : ℝ) * b)

omit [IsProbabilityMeasure P] in
theorem Close.shift_le (H : Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (hϱ : 0 ≤ ϱ) :
    shift K b A₀ ϱ ≤ (2 * K + 2 * |A₀|) * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hs := Real.sqrt_pos.mpr hn
  have hℓ := H.one_le
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := by linarith
  obtain ⟨f1, -, -, -⟩ := size_facts hK hb hℓ Cω
  have hu : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by positivity
  have hv : 0 ≤ ℓ ^ 2 * ϱ := by positivity
  have hL := H.log_le
  unfold shift
  set L := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hLd
  have g1 : √(b * L) ≤ √((K : ℝ) * b) * ℓ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn.le]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    calc (b : ℝ) * L ≤ b * ℓ ^ 2 := mul_le_mul_of_nonneg_left hL hb0
      _ ≤ (K : ℝ) * b * ℓ ^ 2 := by gcongr; nlinarith
  have g2 : ϱ * ℓ ≤ ℓ ^ 2 * ϱ := by nlinarith [mul_nonneg hϱ hℓ0]
  calc (K * (2 * ϱ * √(b * L)) + 2 * |A₀|) / √((K : ℝ) * b)
      ≤ (K * (2 * ϱ * (√((K : ℝ) * b) * ℓ)) + 2 * |A₀|) / √((K : ℝ) * b) := by gcongr
    _ = 2 * K * (ϱ * ℓ) + 2 * |A₀| * (1 / √((K : ℝ) * b)) := by field_simp
    _ ≤ 2 * K * (ℓ ^ 2 * ϱ) + 2 * |A₀| * (ℓ ^ 4 / √((K : ℝ) * b)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hK0 hu, mul_nonneg (abs_nonneg A₀) hv]

/-- The studentized statistic of the learner in use, with the variance estimate of the reference learner. -/
theorem Close.coverage_centre (H : Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (hc : 0 < c₀) (hϱ : 0 < ϱ)
    {ε ε' : ℝ} (hcov : ∀ z α : ℝ, IsTwoSided z α → |A.cover P z - (1 - α)| ≤ ε)
    (hsm : (sampleLaw K b P).real {x | A.Vhat x < c₀ / 2} ≤ ε') {z α : ℝ} (hz : IsTwoSided z α) :
    |(sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(A.Vhat x)} - (1 - α)| ≤ ε + ε' + (Cω / ((K : ℝ) * b) ^ 8
      + K * (ε₁ + 2 * Real.exp (-(2 * Real.log (Real.exp 1 * ((K : ℝ) * b)))) + (K : ℝ) * b * (Cω / ((K : ℝ) * b) ^ 8)))
      + shift K b A₀ ϱ / √(c₀ / 2) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hr := Real.sqrt_pos.mpr (by positivity : 0 < c₀ / 2)
  have hF' : ∀ x k ζ, |F.f x k ζ| ≤ |A₀| := fun x k ζ => (H.bddF x k ζ).trans (le_abs_self _)
  have hA' : ∀ x k B ζ, |A.φ x k B ζ| ≤ |A₀| := fun x k B ζ => (H.bddA x k B ζ).trans (le_abs_self _)
  have hc1 := (F.gap A).prob_stat_gt P hK hb (M := 2 * |A₀|) (by positivity) hϱ H.gap_le H.measG H.measN H.refillN H.probG
    H.probN (fun x hx k hk i => H.loss x hx k hk i)
  refine coverage_perturb_centre (sampleLaw K b P) (F := fun x => √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x))
    (φ := shift K b A₀ ϱ) (div_nonneg ?_ hr.le) (le_of_eq (div_mul_cancel₀ _ hr.ne').symm) hcov hsm ?_ hz
  · unfold shift; positivity
  · have e : ∀ x, F.stat P x - √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) = (F.gap A).stat P x := fun x =>
      (F.stat_gap A P hF' hA' x).symm
    simp only [e]
    exact hc1

/-- The two variance readings are close with high probability. -/
theorem Close.prob_reading (H : Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (hϱ : 0 ≤ ϱ)
    (hϱ1 : ϱ ≤ 1) (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hT : T.good = G) :
    (sampleLaw K b P).real {x | (16 * |A₀| + 12) * (ℓ ^ 2 * ϱ) < |F.Dhat x + Qform (center (D x)) - A.Vhat x|}
      ≤ Cω / ((K : ℝ) * b) ^ 8 + K * ε₁ := by
  have hsub : {x | (16 * |A₀| + 12) * (ℓ ^ 2 * ϱ) < |F.Dhat x + Qform (center (D x)) - A.Vhat x|}
      ⊆ Gᶜ ∪ ⋃ k ∈ (univ : Finset (Fin K)), (N k)ᶜ := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hNx : ∀ k, x ∈ N k := fun k => by
      by_contra hk
      exact hnot.2 (Set.mem_biUnion (Finset.mem_univ k) hk)
    exact absurd (H.abs_reading_sub_le hK hb hϱ hϱ1 T hT (not_not.mp hnot.1) hNx) (not_le.mpr hx)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add H.probG ?_))
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ε₁ fun k _ => H.probN k).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

/-- The comparison when `ϱ` is positive. -/
theorem compare_coverage_pos (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (F : Fitted Z K b)
      (A : CVArray Z K b) (G : Set (Pt K b → Z)) (N : Fin K → Set (Pt K b → Z))
      (D : (Pt K b → Z) → Pt K b → Pt K b → ℝ) (ℓ ϱ ε₁ : ℝ), 2 ≤ b → 0 < ϱ → Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁ →
      ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x + Qform (center (D x)))} - (1 - α)|
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) := by
  obtain ⟨C₁, h10, h1⟩ := any_learner_interval.{u} K hK A₀ c₀ Cω hc
  obtain ⟨C₂, h20, h2⟩ := any_learner_small_variance.{u} K hK A₀ c₀ Cω hc
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hM0 : 0 ≤ |A₀| := abs_nonneg _
  have hW0 : 0 ≤ |Cω| := abs_nonneg _
  set q := 1 + 4 * |A₀| ^ 2 * (|Cω| + 1) with hq
  have hq0 : 0 < q := by positivity
  set κ := min 1 (c₀ / (6 * K * q)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : K * (κ * q) ≤ c₀ / 6 := by
    calc K * (κ * q) ≤ K * (c₀ / (6 * K * q) * q) := by gcongr; exact min_le_right _ _
      _ = c₀ / 6 := by field_simp
  have hr := Real.sqrt_pos.mpr (by positivity : 0 < c₀ / 2)
  have hc1 : 0 ≤ (2 * K + 2 * |A₀|) / √(c₀ / 2) := by positivity
  have hc2 : 0 ≤ 4 / c₀ * (16 * |A₀| + 12) := by positivity
  have hrest : 0 ≤ C₁ + 2 * C₂ + 2 * |Cω| + K * (4 + |Cω|) + (2 * K + 2 * |A₀|) / √(c₀ / 2)
    + 4 / c₀ * (16 * |A₀| + 12) := by positivity
  refine ⟨C₁ + 2 * C₂ + 2 * |Cω| + K * (4 + |Cω|) + (2 * K + 2 * |A₀|) / √(c₀ / 2) + 4 / c₀ * (16 * |A₀| + 12) + 1 / κ,
    by positivity, ?_⟩
  intro Z _ P _ b F A G N D ℓ ϱ ε₁ hb hϱ H z α hz
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hs := Real.sqrt_pos.mpr hn
  have hℓ := H.one_le
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hε : 0 ≤ ε₁ := measureReal_nonneg.trans (H.probN ⟨0, by omega⟩)
  obtain ⟨f1, f2, f3, f4⟩ := size_facts hK hb hℓ Cω
  have hu : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by positivity
  have hv : 0 ≤ ℓ ^ 2 * ϱ := by positivity
  have hϱv : ϱ ≤ ℓ ^ 2 * ϱ := le_mul_of_one_le_left hϱ.le (one_le_pow₀ hℓ)
  rcases le_or_gt κ (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) with hbig | hsm
  · -- the bound is at least one
    have p1 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have p2 : 0 ≤ (sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x + Qform (center (D x)))} := measureReal_nonneg
    have p3 : (sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x + Qform (center (D x)))} ≤ 1 := measureReal_le_one
    have h3 : 1 ≤ 1 / κ * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ0, one_mul]; exact hbig
    have h4 := mul_nonneg hrest (by positivity : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁)
    rw [add_mul]
    refine le_trans ?_ (h3.trans (le_add_of_nonneg_left h4))
    rw [abs_le]; constructor <;> linarith [p1.1, p1.2]
  · have hϱκ : ϱ ≤ κ := by linarith
    have hεκ : ε₁ ≤ κ := by linarith
    have huκ : ℓ ^ 4 / √((K : ℝ) * b) ≤ κ := by linarith
    have hsmall : K * (ϱ ^ 2 + (2 * |A₀|) ^ 2 * (Cω / ((K : ℝ) * b) ^ 8 + ε₁)) ≤ c₀ / 6 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hK0.le) hκ2
      have g1 : ϱ ^ 2 ≤ κ := by nlinarith
      have g2 : Cω / ((K : ℝ) * b) ^ 8 ≤ |Cω| * κ := f3.trans (mul_le_mul_of_nonneg_left huκ hW0)
      calc ϱ ^ 2 + (2 * |A₀|) ^ 2 * (Cω / ((K : ℝ) * b) ^ 8 + ε₁) ≤ κ + (2 * |A₀|) ^ 2 * (|Cω| * κ + κ) := by gcongr
        _ = κ * q := by rw [hq]; ring
    obtain ⟨T, hTG⟩ := H.tables (H.nondeg_ref hK hb hsmall)
    have hsmA := h2 Z P b A ℓ hb T
    have step1 := fun (z α : ℝ) (hz : IsTwoSided z α) => H.coverage_centre hK hb hc hϱ (h1 Z P b A ℓ hb T) hsmA hz
    have step2 := coverage_perturb (sampleLaw K b P) (F := fun x => F.stat P x) hc
      (by positivity : 0 ≤ (16 * |A₀| + 12) * (ℓ ^ 2 * ϱ)) step1 hsmA
      (H.prob_reading hK hb hϱ.le (hϱκ.trans hκ1) T hTG) hz
    refine step2.trans ?_
    have g1 : shift K b A₀ ϱ / √(c₀ / 2)
        ≤ (2 * K + 2 * |A₀|) / √(c₀ / 2) * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (H.shift_le hK hb hϱ.le) hr.le
    refine le_trans (le_of_eq ?_) (compare_sum_le hK0.le h10 h20 hW0 hc1 hc2 (by positivity : 0 ≤ 1 / κ) hu hv hε f2 f3 f4 g1)
    rw [mul_div_assoc, mul_assoc (4 / c₀)]

/-- **Coverage by comparison with a reference learner.** -/
theorem compare_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (F : Fitted Z K b)
      (A : CVArray Z K b) (G : Set (Pt K b → Z)) (N : Fin K → Set (Pt K b → Z))
      (D : (Pt K b → Z) → Pt K b → Pt K b → ℝ) (ℓ ϱ ε₁ : ℝ), 2 ≤ b → 0 ≤ ϱ → Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁ →
      ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x + Qform (center (D x)))} - (1 - α)|
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) := by
  obtain ⟨C, hC0, hC⟩ := compare_coverage_pos.{u} K hK A₀ c₀ Cω hc
  refine ⟨2 * C, by positivity, ?_⟩
  intro Z _ P _ b F A G N D ℓ ϱ ε₁ hb hϱ H z α hz
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn
  have hℓ := H.one_le
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hε : 0 ≤ ε₁ := measureReal_nonneg.trans (H.probN ⟨0, by omega⟩)
  have hi : 0 < 1 / ((K : ℝ) * b) := by positivity
  have hle : ϱ ≤ ϱ + 1 / ((K : ℝ) * b) := by linarith
  have H' : Close P F A G N D A₀ c₀ Cω ℓ (ϱ + 1 / ((K : ℝ) * b)) ε₁ :=
    { H with
      loss := fun x hx k hk i => (H.loss x hx k hk i).trans hle
      table := fun x hx hN p q hpq => (H.table x hx hN p q hpq).trans (by gcongr) }
  refine (hC Z P b F A G N D ℓ _ ε₁ hb (by linarith) H' z α hz).trans ?_
  have h1 : ℓ ^ 2 * (1 / ((K : ℝ) * b)) ≤ ℓ ^ 4 / √((K : ℝ) * b) := by
    have h2 : √((K : ℝ) * b) ≤ (K : ℝ) * b := by rw [Real.sqrt_le_left hn.le]; nlinarith
    calc ℓ ^ 2 * (1 / ((K : ℝ) * b)) = ℓ ^ 2 / ((K : ℝ) * b) := by ring
      _ ≤ ℓ ^ 4 / √((K : ℝ) * b) := div_le_div₀ (by positivity) (pow_le_pow_right₀ hℓ (by norm_num)) hs h2
  have hv : 0 ≤ ℓ ^ 2 * ϱ := by positivity
  have h3 : ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * (ϱ + 1 / ((K : ℝ) * b)) + ε₁
      ≤ 2 * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) := by rw [mul_add]; linarith
  calc _ ≤ C * (2 * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁)) := mul_le_mul_of_nonneg_left h3 hC0
    _ = _ := by ring

end Freeze
