import OneFit.ACrude
/-! # The mean error of the reading for good data

For data with bounded tables the mean over the uniform numbers of the error of the reading is split into six parts: the spread of
the average over the random group, the centred average, the error of the signal, two deterministic comparisons and the error of
the control group. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm pairTarget DeletionTablesUpTo MeanClose)

namespace OneFit
namespace BlkA

universe u

section Event
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Good and bad data.** On an event the mean over the random numbers is at most `G`; outside the error is at most `M`. -/
theorem meanClose_of_event {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure Y} [IsProbabilityMeasure Q] {Ĉ : X × Y → ℝ}
    {c M B : ℝ} (mC : Measurable Ĉ) (hM : ∀ s, |Ĉ s - c| ≤ M) {Ω : Set X} (mΩ : MeasurableSet Ω) {G : X → ℝ}
    (bG : CVNet.BM G) (hG0 : ∀ x, 0 ≤ G x) (hG : ∀ x ∈ Ω, ∫ t, |Ĉ (x, t) - c| ∂Q ≤ G x)
    (hB : ∫ x, G x ∂μ + M * μ.real Ωᶜ ≤ B) : MeanClose μ Q Ĉ c B := by
  have bF : CVNet.BM fun s : X × Y => |Ĉ s - c| := ⟨(mC.sub_const c).abs, M, fun s => by rw [abs_abs]; exact hM s⟩
  set I : X → ℝ := Ωᶜ.indicator fun _ => (1 : ℝ) with hI
  have bI : CVNet.BM fun x => M * I x := (EchoFit.bm_ind mΩ.compl).const_mul M
  refine ⟨bF, ?_⟩
  rw [integral_prod _ bF.integrable]
  have inner : ∀ x, ∫ t, |Ĉ (x, t) - c| ∂Q ≤ G x + M * I x := by
    intro x
    by_cases h1 : x ∈ Ω
    · have h2 : I x = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h1) _
      rw [h2, mul_zero, add_zero]; exact hG x h1
    · have h2 : I x = 1 := Set.indicator_of_mem h1 _
      have b3 : CVNet.BM fun t => |Ĉ (x, t) - c| :=
        ⟨bF.1.comp measurable_prodMk_left, M, fun t => by rw [abs_abs]; exact hM (x, t)⟩
      refine (integral_mono b3.integrable (CVNet.BM.const M).integrable fun t => hM (x, t)).trans ?_
      rw [h2]
      simp only [integral_const, probReal_univ, one_smul, mul_one]
      linarith [hG0 x]
  refine (integral_mono bF.integrable.integral_prod_left (bG.add bI).integrable inner).trans (le_trans (le_of_eq ?_) hB)
  rw [integral_add bG.integrable bI.integrable, integral_const_mul]
  have eI : ∫ x, I x ∂μ = μ.real Ωᶜ := integral_indicator_one mΩ.compl
  rw [eI]

end Event

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

/-- The average over fold `q` of the centred means with probabilities that do not depend on the held-out point. -/
noncomputable def centredMean (P : Measure Z) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) : ℝ :=
  (∑ j, Ex (inclsOff A s M h k q x j) (fun D => crossJ A P x q k D j)) / b

/-- Mean square of the error of the control group, for fixed data. -/
noncomputable def controlSq (P : Measure Z) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) : ℝ :=
  Ex (incls A s M h k x) fun D => control A P s M h k q x D ^ 2

variable {A} {P : Measure Z} {h : ℕ} {s A₀ ℓ : ℝ}

/-- The signal: replacing the probabilities by those that do not depend on the held-out point changes the average by the product
of the two tables. -/
theorem signal_le (hs0 : 0 < s) (hA : 0 < A₀) (hh : 0 < h) (hK : 1 ≤ K) (hbd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) {CS : ℝ}
    (hS : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ φ Ψ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) →
      Tame Ψ (2 * A₀) ℓ (2 * h) → ∀ a g : ℝ, 0 < g → (∀ i, 0 ≤ a + g * φ ∅ i ∧ a + g * φ ∅ i ≤ (h : ℝ) / b) →
      (∀ j i, 0 ≤ a + g * φ {j} i ∧ a + g * φ {j} i ≤ (h : ℝ) / b) →
      |(∑ j, (Ex (fun i => a + g * φ ∅ i) (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j))) / g
          + ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j| ≤ CS * (ℓ ^ 2 * h + b * g * ℓ ^ 3)) (hs1 : s < 1)
    (W : Wide b h ℓ) {k q : Fin K} {x : CVNet.Pt K b → Z} (Tφ : Tame (cross A x k q) A₀ ℓ (2 * h))
    (TΨ : Tame (crossJ A P x q k) (2 * A₀) ℓ (2 * h)) :
    |-(((K : ℝ) - 1) / slope s A₀ b h) * (Ex (incls A s A₀ h k x) (fun D => (∑ j, crossJ A P x q k D j) / b)
        - centredMean A P s A₀ h k q x) - ((K : ℝ) - 1) / b * tilt (cross A x k q) (crossJ A P x q k)|
      ≤ ((K : ℝ) - 1) / b * (CS * (ℓ ^ 2 * h + b * slope s A₀ b h * ℓ ^ 3)) := by
  have hb : 0 < b := W.pos
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hγ := slope_pos (b := b) (h := h) hs0 hA hb hh
  have hπ := base_pos (b := b) (h := h) hs0 hb hh
  have hr : ∀ B i, 0 ≤ base s b h + slope s A₀ b h * cross A x k q B i
      ∧ base s b h + slope s A₀ b h * cross A x k q B i ≤ (h : ℝ) / b := fun B i => by
    have h1 := incl_mem (b := b) (h := h) hs0 hA hb (hbd x k (B.map (emb q)) (x (k, i)))
    exact ⟨(mul_nonneg (by linarith) hπ.le).trans h1.1, h1.2⟩
  have H := hS b h ℓ W (cross A x k q) (crossJ A P x q k) Tφ TΨ (base s b h) (slope s A₀ b h) hγ (fun i => hr ∅ i)
    (fun j i => hr {j} i)
  rw [← incls_eq A s A₀ h k q x] at H
  have e : -(((K : ℝ) - 1) / slope s A₀ b h) * (Ex (incls A s A₀ h k x) (fun D => (∑ j, crossJ A P x q k D j) / b)
        - centredMean A P s A₀ h k q x) - ((K : ℝ) - 1) / b * tilt (cross A x k q) (crossJ A P x q k)
      = -(((K : ℝ) - 1) / b * ((∑ j, (Ex (incls A s A₀ h k x) (fun D => crossJ A P x q k D j)
          - Ex (fun i => base s b h + slope s A₀ b h * cross A x k q {j} i) (fun D => crossJ A P x q k D j))) / slope s A₀ b h
          + ∑ j, ∑ i, d1 (cross A x k q) ∅ j i * d1 (crossJ A P x q k) ∅ i j)) := by
    unfold centredMean tilt
    rw [EchoFit.Ex_div_const, EchoFit.Ex_sum, Finset.sum_sub_distrib]
    simp only [inclsOff_eq]
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((K : ℝ) - 1) / b)]
  exact mul_le_mul_of_nonneg_left H (by positivity)

/-- **The mean error for good data.** -/
theorem inner_le [IsProbabilityMeasure P] (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hh : 0 < h) (hhb : h ≤ b) (hK : 1 ≤ K)
    (hℓ : 0 ≤ ℓ) (hbd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) {CN CS : ℝ} (hCN : 0 ≤ CN)
    (hN : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ (2 * A₀) ℓ (2 * h) →
      ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
      Ex p (fun D => ((∑ j, Φ D j) / b - Ex p (fun D' => (∑ j, Φ D' j) / b)) ^ 2) ≤ CN * ℓ ^ 2 * h / (b : ℝ) ^ 2)
    (hS : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ φ Ψ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) →
      Tame Ψ (2 * A₀) ℓ (2 * h) → ∀ a g : ℝ, 0 < g → (∀ i, 0 ≤ a + g * φ ∅ i ∧ a + g * φ ∅ i ≤ (h : ℝ) / b) →
      (∀ j i, 0 ≤ a + g * φ {j} i ∧ a + g * φ {j} i ≤ (h : ℝ) / b) →
      |(∑ j, (Ex (fun i => a + g * φ ∅ i) (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j))) / g
          + ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j| ≤ CS * (ℓ ^ 2 * h + b * g * ℓ ^ 3))
    (W : Wide b h (3 * ℓ)) {k q : Fin K} {x : CVNet.Pt K b → Z} (Tφ : Tame (cross A x k q) A₀ ℓ (2 * h))
    (Tχ : Tame (cross A x q k) A₀ ℓ (2 * h)) (TΨ : Tame (crossJ A P x q k) (2 * A₀) (3 * ℓ) (2 * h)) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ t, |Cone A s A₀ h k q x t - c| ∂dice b
      ≤ ((K : ℝ) - 1) / slope s A₀ b h * ((CN + 1) * (3 * ℓ) * √(h : ℝ) / b)
        + ((K : ℝ) - 1) / slope s A₀ b h * |centredMean A P s A₀ h k q x|
        + ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * slope s A₀ b h * (3 * ℓ) ^ 3))
        + 6 * ((K : ℝ) - 1) * ℓ ^ 2 / b
        + |pairForm K (cross A x k q) (cross A x q k) - c|
        + ((K : ℝ) - 1) / slope s A₀ b h * ((u + controlSq A P s A₀ h k q x / u) / 2) := by
  have hb : 0 < b := W.pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hγ := slope_pos (b := b) (h := h) hs0 hA hb hh
  have hπ := base_pos (b := b) (h := h) hs0 hb hh
  have hΓ : 0 ≤ ((K : ℝ) - 1) / slope s A₀ b h := div_nonneg hK' hγ.le
  set p := incls A s A₀ h k x with hp
  have hr : (h : ℝ) / b ≤ 1 := by rw [div_le_one hb']; exact_mod_cast hhb
  have hpm : ∀ i, 0 ≤ p i ∧ p i ≤ (h : ℝ) / b := fun i => by
    have h1 := incl_mem (b := b) (h := h) hs0 hA hb (hbd x k ∅ (x (k, i)))
    exact ⟨(mul_nonneg (by linarith) hπ.le).trans h1.1, h1.2⟩
  have p0 : ∀ i, 0 ≤ p i := fun i => (hpm i).1
  have p1 : ∀ i, p i ≤ 1 := fun i => (hpm i).2.trans hr
  set Wd : Finset (Fin b) → ℝ := fun D => (∑ j, crossJ A P x q k D j) / b with hWd
  set ct : Finset (Fin b) → ℝ := fun D => control A P s A₀ h k q x D with hct
  set Γ : ℝ := ((K : ℝ) - 1) / slope s A₀ b h with hΓd
  have e1 : ∫ t, |Cone A s A₀ h k q x t - c| ∂dice b = Ex p fun D => |-Γ * (Wd D - ct D) - c| := by
    rw [← EchoFit.integral_pick p0 p1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show |Cone A s A₀ h k q x t - c| = _
    rw [Cone_eq A P hb]
  have n1 : Ex p (fun D => |Wd D - Ex p Wd|) ≤ (CN + 1) * (3 * ℓ) * √(h : ℝ) / b := by
    refine (EchoFit.Ex_abs_le_sqrt p0 p1 _).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    refine (hN b h (3 * ℓ) W _ TΨ p p0 fun i => (hpm i).2).trans ?_
    have e : ((CN + 1) * (3 * ℓ) * √(h : ℝ) / b) ^ 2 = (CN + 1) ^ 2 * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hh'.le]
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hh'.le)
      (sq_nonneg _)
    nlinarith
  have n2 : Ex p (fun D => |ct D|) ≤ (u + controlSq A P s A₀ h k q x / u) / 2 := by
    have h1 : ∀ D, |ct D| ≤ u / 2 + ct D ^ 2 * (1 / (2 * u)) := fun D => by
      have h2 : 0 ≤ (|ct D| - u) ^ 2 / (2 * u) := by positivity
      have h3 : (|ct D| - u) ^ 2 / (2 * u) = u / 2 + ct D ^ 2 * (1 / (2 * u)) - |ct D| := by
        rw [sub_sq, sq_abs]; field_simp; ring
      linarith
    refine (EchoFit.Ex_mono p0 p1 h1).trans (le_of_eq ?_)
    rw [EchoFit.Ex_add, EchoFit.Ex_const, EchoFit.Ex_mul_const]
    show u / 2 + controlSq A P s A₀ h k q x * (1 / (2 * u)) = _
    field_simp
  have n3 := signal_le hs0 hA hh hK hbd hS hs1 W (tame_mono Tφ hℓ (by linarith)) TΨ
  have n4 := tilt_sub_pairForm_le hK hb Tφ Tχ TΨ (d1_crossJ A P x q k)
  rw [e1]
  set M₁ := centredMean A P s A₀ h k q x with hM₁
  set Q₁ := ((K : ℝ) - 1) / b * tilt (cross A x k q) (crossJ A P x q k) with hQ₁
  set pf := pairForm K (cross A x k q) (cross A x q k) with hpf
  have h5 : Ex p (fun D => |-Γ * (Wd D - ct D) - c|) ≤ Γ * Ex p (fun D => |Wd D - Ex p Wd|) + Γ * |M₁|
      + |-Γ * (Ex p Wd - M₁) - Q₁| + |Q₁ - pf| + |pf - c| + Γ * Ex p (fun D => |ct D|) := by
    refine (EchoFit.Ex_mono p0 p1 fun D => split_le (EW := Ex p Wd) (M₁ := M₁) (Q₁ := Q₁) (pf := pf) hΓ).trans (le_of_eq ?_)
    rw [EchoFit.Ex_add, EchoFit.Ex_add, EchoFit.Ex_add, EchoFit.Ex_add, EchoFit.Ex_add, EchoFit.Ex_const_mul,
      EchoFit.Ex_const_mul, EchoFit.Ex_const, EchoFit.Ex_const, EchoFit.Ex_const, EchoFit.Ex_const, EchoFit.Ex_const_mul]
  refine h5.trans ?_
  have m1 := mul_le_mul_of_nonneg_left n1 hΓ
  have m2 := mul_le_mul_of_nonneg_left n2 hΓ
  linarith

end Learner

end BlkA
end OneFit
