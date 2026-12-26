import Secret.SizeMain
/-! # The size block: the output weights have length close to one -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret

/-- If `w = V + g`, then `|w|²` is close to one as soon as `|V|²` is and `g` is small. -/
theorem len_close {ι : Type*} [Fintype ι] {w V g : ι → ℝ} (h : ∀ j, w j = V j + g j) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    |dot w w - 1| ≤ 2 * s + s⁻¹ * (dot V V - 1) ^ 2 + 2 * s⁻¹ * dot g g := by
  have q : ∀ t : ℝ, dot (fun j => t * V j + g j) (fun j => t * V j + g j) = t ^ 2 * dot V V + 2 * t * dot V g + dot g g := fun t => by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : dot w w = dot V V + 2 * dot V g + dot g g := by
    have h1 := q 1
    simp only [one_mul, one_pow, mul_one] at h1
    rw [← h1, show w = fun j => V j + g j from funext h]
  have e2 := (dot_self_nonneg fun j => s * V j + g j).trans_eq (q s)
  have e3 := (dot_self_nonneg fun j => -s * V j + g j).trans_eq (q (-s))
  have hG := dot_self_nonneg g
  rw [e1]
  generalize dot V V = X at *
  generalize dot V g = Y at *
  generalize dot g g = G at *
  have ha : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have ha1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  generalize s⁻¹ = a at *
  have ha0 : 0 ≤ a := by linarith
  have h1 : -(2 * Y) ≤ s * X + a * G := by
    have h2 := mul_nonneg ha0 e2
    have h3 : a * (s ^ 2 * X + 2 * s * Y + G) = (s * a) * (s * X) + 2 * (s * a) * Y + a * G := by ring
    rw [h3, ha] at h2; linarith
  have h2 : 2 * Y ≤ s * X + a * G := by
    have h2 := mul_nonneg ha0 e3
    have h3 : a * ((-s) ^ 2 * X + 2 * (-s) * Y + G) = (s * a) * (s * X) - 2 * (s * a) * Y + a * G := by ring
    rw [h3, ha] at h2; linarith
  have h3 : 2 * |X - 1| ≤ s + a * (X - 1) ^ 2 := by
    have h4 := mul_nonneg ha0 (sq_nonneg (|X - 1| - s))
    have h5 : a * (|X - 1| - s) ^ 2 = a * |X - 1| ^ 2 - 2 * (s * a) * |X - 1| + (s * a) * s := by ring
    rw [h5, ha, sq_abs] at h4; linarith
  have h4 : s * X ≤ s * |X - 1| + s := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (X - 1)) hs.le
    linarith
  have h5 : s * |X - 1| ≤ |X - 1| := mul_le_of_le_one_left (abs_nonneg _) hs1
  have h6 : G ≤ a * G := le_mul_of_one_le_left hG ha1
  have h7 := abs_le.1 (le_refl |X - 1|)
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2]

/-- **Size block**: averaged over hidden constants and sample, the squared length of the output
weights is close to one. -/
theorem sizeBlock : SizeBlock := by
  intro K hK ρ hρ
  set s : ℝ := min 1 (ρ / 8) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ ρ / 8 := min_le_right _ _
  refine ((drop_small_ev hK (by positivity : 0 < s * (ρ / 8))).and (size_main_ev hK (by positivity : 0 < s * (ρ / 4)))).mono ?_
  rintro e0 κ b ⟨h1, h2⟩ hard k
  have B1 : MBd ((prior K (dim K b κ)).prod (sampleLaw K b (pop 0))) (fun q => (dot (vk hard q.1 q.2 k) (vk hard q.1 q.2 k) - 1) ^ 2) (s * (ρ / 4)) :=
    ⟨((measurable_dot₂ (measurable_vk hard k) (measurable_vk hard k)).sub_const 1).pow_const 2, fun q => sq_nonneg _, by positivity, h2 hard k⟩
  have B2 : MBd ((prior K (dim K b κ)).prod (sampleLaw K b (pop 0))) (fun q => dot (gapW hard e0 κ q.1 q.2 k) (gapW hard e0 κ q.1 q.2 k)) (s * (ρ / 8)) :=
    ⟨measurable_dot₂ (measurable_gapW hard e0 κ k) (measurable_gapW hard e0 κ k), fun q => dot_self_nonneg _, by positivity, h1 hard k⟩
  have i0 : IsProbabilityMeasure (sampleLaw K b (pop (0 : Fin (dim K b κ) → ℝ))) := by unfold sampleLaw; infer_instance
  have B := ((MBd.const (μ := (prior K (dim K b κ)).prod (sampleLaw K b (pop 0))) (by positivity : 0 ≤ 2 * s)).add (B1.cmul (inv_nonneg.2 hs0.le))).add
    (B2.cmul (c := 2 * s⁻¹) (by positivity))
  refine (lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_).trans (B.le.trans (ENNReal.ofReal_le_ofReal ?_))
  · exact len_close (fun j => by unfold gapW; ring) hs0 hs1
  · have e : 2 * s + s⁻¹ * (s * (ρ / 4)) + 2 * s⁻¹ * (s * (ρ / 8)) = 2 * s + ρ / 2 := by field_simp; ring
    rw [e]; linarith

end Secret
