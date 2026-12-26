import BB.Affine
/-! # Normalised losses and losses in `[0,1]` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- Clips to `[-H,H]` and maps linearly into `[0,1]`. -/
noncomputable def clamp01 (H x : ℝ) : ℝ := (2 * H)⁻¹ * max (-H) (min H x) + 1 / 2

lemma clamp01_mem {H : ℝ} (hH : 0 < H) (x : ℝ) : clamp01 H x ∈ Icc (0 : ℝ) 1 := by
  have h1 : -H ≤ max (-H) (min H x) := le_max_left _ _
  have h2 : max (-H) (min H x) ≤ H := max_le (by linarith) (min_le_left _ _)
  have h3 : (2 * H)⁻¹ * (-H) = -(1 / 2) := by field_simp
  have h4 : (2 * H)⁻¹ * H = 1 / 2 := by field_simp
  have h5 : 0 < (2 * H)⁻¹ := by positivity
  unfold clamp01
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 h5.le]
  · linarith [mul_le_mul_of_nonneg_left h2 h5.le]

lemma clamp01_eq {H x : ℝ} (h : |x| ≤ H) : clamp01 H x = (2 * H)⁻¹ * x + 1 / 2 := by
  have := abs_le.1 h
  unfold clamp01
  rw [min_eq_right this.2, max_eq_right this.1]

lemma measurable_clamp01 (H : ℝ) : Measurable (clamp01 H) := by unfold clamp01; fun_prop

universe u

theorem blackbox_price (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (α η : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) :
    ∃ (N : ℕ) (Y O : Type) (_ : MeasurableSpace Y) (_ : MeasurableSpace O) (ev : O → Y → ℝ)
      (Easy Hard : Set (BBRule (Fin N) Y O × Measure (Fin N × Y))),
      StandardBorelSpace Y ∧ StandardBorelSpace O ∧ Measurable (Function.uncurry ev) ∧
      Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - 1| ≤ η
        ∧ |Cn K b (lossOf M.1 ev) M.2| ≤ η) ∧
      (∀ M ∈ Hard, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - 1| ≤ η
        ∧ |Cn K b (lossOf M.1 ev) M.2 - mu K b| ≤ η) ∧
      (∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)), MeasurableSet C →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K b) - η)
          * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) ≤ bbWidth M.1 M.2 ν C) ∧
      (∀ M ∈ Easy ∪ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev ((√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b)))))) ∧
      (∀ M ∈ Easy, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev ((1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b)))))) := by
  obtain ⟨N, Y, O, mY, mO, ev, Easy, Hard, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    blackbox_core K b hK hb α η hα hα1 hη
  exact ⟨N, Y, O, mY, mO, ev, Easy, Hard, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem blackbox_price_bounded (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (α η : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) :
    ∃ (N : ℕ) (Y O : Type) (_ : MeasurableSpace Y) (_ : MeasurableSpace O) (ev : O → Y → ℝ) (σ : ℝ)
      (Easy Hard : Set (BBRule (Fin N) Y O × Measure (Fin N × Y))),
      StandardBorelSpace Y ∧ StandardBorelSpace O ∧ Measurable (Function.uncurry ev) ∧
      (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧ Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
        ∧ |Cn K b (lossOf M.1 ev) M.2| ≤ η * σ ^ 2) ∧
      (∀ M ∈ Hard, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
        ∧ |Cn K b (lossOf M.1 ev) M.2 - mu K b * σ ^ 2| ≤ η * σ ^ 2) ∧
      (∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)), MeasurableSet C →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K b) - η)
          * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) ≤ bbWidth M.1 M.2 ν C) ∧
      (∀ M ∈ Easy ∪ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev (σ * ((√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) ∧
      (∀ M ∈ Easy, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev (σ * ((1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) := by
  obtain ⟨N, Y, O, mY, mO, ev, Easy, Hard, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, H, hH, hbd⟩ :=
    blackbox_core K b hK hb α η hα hα1 hη
  have hK1 : 1 ≤ K := by omega
  have ha : 0 < (2 * H)⁻¹ := by positivity
  set a := (2 * H)⁻¹ with had
  let ev' : O → Y → ℝ := fun o y => clamp01 H (ev o y)
  have aff : ∀ M ∈ Easy ∪ Hard, AffOn ev ev' M.1 M.2 a (1 / 2) := fun M hM =>
    (hbd M hM).mono fun z hz S => clamp01_eq (hz S)
  have regE : ∀ M ∈ Easy, Regular K b ev M.1 M.2 := fun M hM => (h6 M hM).1
  have regH : ∀ M ∈ Hard, Regular K b ev M.1 M.2 := fun M hM => (h7 M hM).1
  have ha2 : 0 < a ^ 2 := by positivity
  have scale : ∀ x c : ℝ, |x - c| ≤ η → |a ^ 2 * x - c * a ^ 2| ≤ η * a ^ 2 := fun x c hx => by
    rw [show a ^ 2 * x - c * a ^ 2 = a ^ 2 * (x - c) by ring, abs_mul, abs_of_pos ha2, mul_comm]
    exact mul_le_mul_of_nonneg_right hx ha2.le
  refine ⟨N, Y, O, mY, mO, ev', a, Easy, Hard, h1, h2, (measurable_clamp01 H).comp h3,
    fun o y => clamp01_mem hH _, ha, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hM
    have af := aff M (Or.inl hM)
    have R := regE M hM
    refine ⟨R.aff hK1 af, ?_, ?_⟩
    · rw [Dn_aff af R]
      simpa using scale _ 1 (h6 M hM).2.1
    · rw [Cn_aff af R]
      simpa using scale _ 0 (by simpa using (h6 M hM).2.2)
  · intro M hM
    have af := aff M (Or.inr hM)
    have R := regH M hM
    refine ⟨R.aff hK1 af, ?_, ?_⟩
    · rw [Dn_aff af R]
      simpa using scale _ 1 (h7 M hM).2.1
    · rw [Cn_aff af R]
      exact scale _ _ (h7 M hM).2.2
  · intro 𝒰 _ ν _ C hC hcov
    obtain ⟨M, hM, hw⟩ := h8 𝒰 ν (affC C a (1 / 2)) (measurableSet_affC hC _ _) fun M hM => by
      rw [← cover_aff hK1 (aff M (Or.inr hM)) (regH M hM) ν C]; exact hcov M hM
    refine ⟨M, hM, ?_⟩
    rw [width_aff ha M.1 M.2 ν C (c := 1 / 2), Dn_aff (aff M (Or.inl hM)) (regE M hM)]
    have e : √(a ^ 2 * Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b))
        = a * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)) := by
      rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    rw [e, show (√(1 + mu K b) - η) * (2 * zq (α / 2) * (a * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b))))
      = a * ((√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) by ring,
      ENNReal.ofReal_mul ha.le]
    gcongr
  · intro M hM
    have R : Regular K b ev M.1 M.2 := hM.elim (regE M) (regH M)
    rw [cover_rhatI_aff hK1 hb ha (aff M hM) R]
    exact h9 M hM
  · intro M hM
    rw [cover_rhatI_aff hK1 hb ha (aff M (Or.inl hM)) (regE M hM)]
    exact h10 M hM

end PriceOfTable.BB
