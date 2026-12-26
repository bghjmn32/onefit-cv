import BB.Mean
import BB.Circle
/-! # The lower bound for widths in the black-box setting, with explicit constants -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- `A = β² + g²`, common to the two sides. -/
noncomputable def bigA (cs μ : ℝ) : ℝ := 1 + max ((1 + cs / 2) ^ 2) ((1 + cs) ^ 2 / (1 - cs / μ))

/-- Parameters of the easy side: no higher-order interaction term. -/
noncomputable def easyP (cs μ : ℝ) : HPar :=
  ⟨1, 0, -(1 + cs / 2), √(bigA cs μ - (1 + cs / 2) ^ 2)⟩

/-- Parameters of the hard side. -/
noncomputable def hardP (cs μ : ℝ) : HPar :=
  ⟨√(1 - cs / μ), √(cs / μ), -((1 + cs) / √(1 - cs / μ)), √(bigA cs μ - (1 + cs) ^ 2 / (1 - cs / μ))⟩

section Par
variable {cs μ : ℝ}

lemma one_sub_pos (h0 : 0 ≤ cs) (h1 : cs < μ) : 0 < 1 - cs / μ := by
  have hμ : 0 < μ := lt_of_le_of_lt h0 h1
  rw [sub_pos, div_lt_one hμ]; exact h1

lemma easyP_unit : (easyP cs μ).a0 ^ 2 + (easyP cs μ).a1 ^ 2 = 1 := by simp [easyP]
lemma easyP_a1 : (easyP cs μ).a1 ^ 2 = 0 := by simp [easyP]
lemma easyP_ba : (easyP cs μ).β * (easyP cs μ).a0 = -(1 + cs / 2) := by simp [easyP]
lemma easyP_A : (easyP cs μ).β ^ 2 + (easyP cs μ).g ^ 2 = bigA cs μ := by
  have h : 0 ≤ bigA cs μ - (1 + cs / 2) ^ 2 := by
    unfold bigA; linarith [le_max_left ((1 + cs / 2) ^ 2) ((1 + cs) ^ 2 / (1 - cs / μ))]
  simp only [easyP]; rw [Real.sq_sqrt h]; ring

lemma hardP_unit (h0 : 0 ≤ cs) (h1 : cs < μ) : (hardP cs μ).a0 ^ 2 + (hardP cs μ).a1 ^ 2 = 1 := by
  have hμ : 0 < μ := lt_of_le_of_lt h0 h1
  simp only [hardP]
  rw [Real.sq_sqrt (one_sub_pos h0 h1).le, Real.sq_sqrt (by positivity)]; ring
lemma hardP_a1 (h0 : 0 ≤ cs) (h1 : cs < μ) : (hardP cs μ).a1 ^ 2 * μ = cs := by
  have hμ : 0 < μ := lt_of_le_of_lt h0 h1
  simp only [hardP]
  rw [Real.sq_sqrt (by positivity)]; field_simp
lemma hardP_ba (h0 : 0 ≤ cs) (h1 : cs < μ) : (hardP cs μ).β * (hardP cs μ).a0 = -(1 + cs) := by
  have h := (Real.sqrt_pos.2 (one_sub_pos h0 h1)).ne'
  simp only [hardP]; field_simp
lemma hardP_A (h0 : 0 ≤ cs) (h1 : cs < μ) : (hardP cs μ).β ^ 2 + (hardP cs μ).g ^ 2 = bigA cs μ := by
  have h : 0 ≤ bigA cs μ - (1 + cs) ^ 2 / (1 - cs / μ) := by
    unfold bigA; linarith [le_max_right ((1 + cs / 2) ^ 2) ((1 + cs) ^ 2 / (1 - cs / μ))]
  have h2 := one_sub_pos h0 h1
  simp only [hardP]
  rw [Real.sq_sqrt h, neg_sq, div_pow, Real.sq_sqrt h2.le]; ring

lemma gram_eq {K b N : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (h0 : 0 ≤ cs) (h1 : cs < mu K b)
    (i : Pt K b → Fin N) (hi : Function.Injective i) (p q : Pt K b) :
    tV (easyP cs (mu K b)) i p ⬝ᵥ tV (easyP cs (mu K b)) i q
      = tV (hardP cs (mu K b)) i p ⬝ᵥ tV (hardP cs (mu K b)) i q := by
  rw [tV_tV hi hK hb, tV_tV hi hK hb, easyP_unit, easyP_a1, easyP_ba, easyP_A, hardP_unit h0 h1,
    hardP_a1 h0 h1, hardP_ba h0 h1, hardP_A h0 h1]
  congr 3
  ring

lemma bigA_pos (h0 : 0 ≤ cs) : 0 < bigA cs μ := by
  unfold bigA
  have : (0 : ℝ) < (1 + cs / 2) ^ 2 := by positivity
  linarith [le_max_left ((1 + cs / 2) ^ 2) ((1 + cs) ^ 2 / (1 - cs / μ))]
end Par

lemma zq_nonneg {q : ℝ} (h : q < 1 / 2) : 0 ≤ zq q := by
  rcases lt_or_ge 0 q with h0 | h0
  · exact (zq_pos_iff.2 ⟨h0, h⟩).le
  · have : {x : ℝ | 1 - q ≤ Phi x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [Phi_lt_one x]
    rw [zq, this, Real.sInf_empty]

/-- Upper bound for the collision probability, `δ_N = n(n-1)/(2N)`. -/
noncomputable def dltN (K b N : ℕ) : ℝ := ((K * b).choose 2 : ℝ) / N

/-- On the hard side, lower bound for the conditional standard deviation of the target given the
observation: `√((1+c*)/n) - √((1+A)/N)`. -/
noncomputable def sigN (K b N : ℕ) (cs : ℝ) : ℝ :=
  √((1 + cs) / ((K : ℝ) * b)) - √((1 + bigA cs (mu K b)) / N)

variable {K b N : ℕ} [NeZero N] {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- The observation space (circle group version). -/
abbrev ObsC (K b N : ℕ) := ObsSpace K b (Fin N) (Lab N UnitAddCircle) (Out N UnitAddCircle)

/-- The prior (circle group version). -/
noncomputable abbrev priorC (N : ℕ) : Measure (Hid N UnitAddCircle) := prior N volume

theorem blackbox_avg_good (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {cs α ε : ℝ} (h0 : 0 ≤ cs)
    (h1 : cs < mu K b) (hε0 : 0 ≤ ε) (hα : α + dltN K b N + ε < 1)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set ((ObsC K b N × 𝒰) × ℝ)} (hC : MeasurableSet C)
    {E : Set (Hid N UnitAddCircle)} (hE : MeasurableSet E) (hε : (priorC N) Eᶜ ≤ ENNReal.ofReal ε)
    (hcov : ENNReal.ofReal (1 - α) ≤ ∫⁻ ω, bbCover (memR K encC θ (hardP cs (mu K b)) ω)
      (evLoss decC) (memP ω) ν C ∂priorC N) :
    ENNReal.ofReal (2 * sigN K b N cs * zq ((α + dltN K b N + ε) / 2))
      ≤ ∫⁻ ω in E, bbWidth (memR K encC θ (easyP cs (mu K b)) ω) (memP ω) ν C ∂priorC N := by
  have hz : 0 ≤ zq ((α + dltN K b N + ε) / 2) := zq_nonneg (by linarith)
  rcases le_or_gt (sigN K b N cs) 0 with hs | hs
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz)]
    exact zero_le
  have hδ0 : 0 ≤ dltN K b N := by unfold dltN; positivity
  have hsq : √((Real.toNNReal (sigN K b N cs ^ 2) : ℝ≥0) : ℝ) = sigN K b N cs := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hs.le]
  have key := avg_width (N := N) (K := K) (b := b) (volume : Measure UnitAddCircle) measurable_encC
    measurable_decC decC_encC hK hb θ (gram_eq hK hb h0 h1)
    (by rw [hardP_unit h0 h1, hardP_a1 h0 h1, hardP_ba h0 h1]; ring)
    (v₀ := Real.toNNReal (sigN K b N cs ^ 2))
    (by simpa using (pow_pos hs 2).ne')
    (by rw [hsq, hardP_unit h0 h1, hardP_a1 h0 h1, hardP_A h0 h1]; exact le_rfl)
    ν hC hE (α := α) hδ0 hε0
    (by
      refine idx_collision.trans (le_of_eq ?_)
      unfold dltN
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast])
    hε hcov
  rwa [hsq] at key

theorem blackbox_avg (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {cs α : ℝ} (h0 : 0 ≤ cs) (h1 : cs < mu K b)
    (hα : α + dltN K b N < 1) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((ObsC K b N × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : ENNReal.ofReal (1 - α) ≤ ∫⁻ ω, bbCover (memR K encC θ (hardP cs (mu K b)) ω)
      (evLoss decC) (memP ω) ν C ∂priorC N) :
    ENNReal.ofReal (2 * sigN K b N cs * zq ((α + dltN K b N) / 2))
      ≤ ∫⁻ ω, bbWidth (memR K encC θ (easyP cs (mu K b)) ω) (memP ω) ν C ∂priorC N := by
  have h := blackbox_avg_good hK hb θ h0 h1 (ε := 0) le_rfl (by linarith) ν hC MeasurableSet.univ
    (by simp) hcov
  rwa [add_zero, Measure.restrict_univ] at h

lemma exists_mem_ge {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ≥0∞} {B : ℝ≥0∞} (hB0 : B ≠ 0) (hB : B ≠ ∞)
    (h : B ≤ ∫⁻ ω in E, f ω ∂π) : ∃ ω ∈ E, B ≤ f ω := by
  by_contra hc
  push Not at hc
  have h1 : ∫⁻ ω in E, f ω ∂π ≤ B * π E := by
    calc _ ≤ ∫⁻ _ in E, B ∂π := setLIntegral_mono' hE fun ω hω => (hc ω hω).le
      _ = B * π E := setLIntegral_const _ _
  have hπ : π E ≠ 0 := fun h0 => hB0 (by
    have := h.trans h1; rw [h0, mul_zero] at this; exact le_antisymm this zero_le)
  have hfin : ∫⁻ ω in E, f ω ∂π ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (measure_ne_top _ _)) h1
  obtain ⟨x, hx, hle⟩ := exists_setLAverage_le hπ hE.nullMeasurableSet hfin
  refine absurd (hc x hx) (not_lt.2 (le_trans ?_ hle))
  rw [setLAverage_eq]
  refine h.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hπ) (Or.inl (measure_ne_top _ _))]
  exact mul_le_of_le_one_right zero_le prob_le_one

theorem blackbox_exists (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {cs α ε : ℝ} (h0 : 0 ≤ cs)
    (h1 : cs < mu K b) (hε0 : 0 ≤ ε) (hα0 : 0 < α) (hα : α + dltN K b N + ε < 1)
    (hs : 0 < sigN K b N cs)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set ((ObsC K b N × 𝒰) × ℝ)} (hC : MeasurableSet C)
    {E : Set (Hid N UnitAddCircle)} (hE : MeasurableSet E) (hε : (priorC N) Eᶜ ≤ ENNReal.ofReal ε)
    (hcov : ENNReal.ofReal (1 - α) ≤ ∫⁻ ω, bbCover (memR K encC θ (hardP cs (mu K b)) ω)
      (evLoss decC) (memP ω) ν C ∂priorC N) :
    ∃ ω ∈ E, ENNReal.ofReal (2 * sigN K b N cs * zq ((α + dltN K b N + ε) / 2))
      ≤ bbWidth (memR K encC θ (easyP cs (mu K b)) ω) (memP ω) ν C := by
  have hδ0 : 0 ≤ dltN K b N := by unfold dltN; positivity
  have hz : 0 < zq ((α + dltN K b N + ε) / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  refine exists_mem_ge hE ?_ ENNReal.ofReal_ne_top
    (blackbox_avg_good hK hb θ h0 h1 hε0 hα ν hC hE hε hcov)
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

end PriceOfTable.BB
