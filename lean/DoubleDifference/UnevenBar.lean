import DoubleDifference.UnevenTotal
/-! # The error bar for a plan that need not be balanced, in the words of the library -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAtL IsMean ov recip ownD svar)

namespace DoubleDifference

section Bar
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K R b n : ℕ} {f : Fin R → Fin n → Fin K}
  {J : Fin R → Fin n → Ω → ℝ} {X : ℝ} {Y γ : ℕ → ℝ} {e : Fin R → Fin n → Ω → ℝ} {ρ : Fin R → Fin K → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- The mean score minus the mean risk is the mean of the centred losses. -/
lemma mean_dev_any (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : FoldSize f b) (hK : (K : ℝ) ≠ 0) (hR : (R : ℝ) ≠ 0) (hb : (b : ℝ) ≠ 0)
    (hn : (n : ℝ) = K * b) (ω : Ω) :
    (∑ r, ∑ i, e r i ω) / (R * n) - (∑ r, ∑ k, ρ r k ω) / (R * K) = (∑ r, ∑ i, J r i ω) / (R * n) := by
  have s1 : ∀ r, ∑ i, ρ r (f r i) ω = b * ∑ k, ρ r k ω := fun r => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f r) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
    congr 1
    have := hf r k
    unfold te at this
    rw [this]
  simp only [he, Finset.sum_add_distrib, s1, ← Finset.mul_sum, hn]
  field_simp
  ring

/-- **The error bar for every plan with folds of one size.** Only the mean products of the centred losses are used. -/
theorem PlanProducts.total (h : PlanProducts μ f J X Y γ) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : FoldSize f b) (hK : 3 ≤ K)
    (hR : 2 ≤ R) (hb : 2 ≤ b) (hn : (n : ℝ) = K * b) (hc : ∀ r s, r ≠ s → ∀ k l, 2 ≤ (cell f r s k l).card) {C : ℝ}
    (hC : ∀ r s, r ≠ s → ∀ k l, C ≤ ((K - 1) * b : ℕ) / (b - (cell f r s k l).card) * (X - Y (cell f r s k l).card))
    (hC2 : ∀ r s, r ≠ s → ∀ k l, -C ≤ ((K - 1) * b : ℕ) / (b - (cell f r s k l).card) * (X - Y (cell f r s k l).card))
    (hC' : C = ((K - 1) * b : ℕ) * γ 0) {F D G B M V : Ω → ℝ}
    (hF : ∀ ω, F ω = √(n : ℝ) * ((∑ r, ∑ i, e r i ω) / (R * n) - (∑ r, ∑ k, ρ r k ω) / (R * K)))
    (hD : ∀ ω, D ω = (∑ r, ∑ k, svar (te f r k) fun p => e r p ω) / (R * K))
    (hG : ∀ ω, G ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, (cell f r s k l).card * svar (cell f r s k l) fun p => e r p ω - e s p ω) / (2 * n))
      / (R * (R - 1)))
    (hB : ∀ ω, B ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, ((K - 1) * b : ℕ) / (b - (cell f r s k l).card)
      * svar (cell f r s k l) fun p => e r p ω - e s p ω) / (2 * K ^ 2)) / (R * (R - 1)))
    (hM : ∀ ω, M ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, ((b - (cell f r s k l).card : ℝ) ^ 2 / (cell f r s k l).card
        * svar (cell f r s k l) (fun p => e r p ω - e s p ω)
      - undo (fun k l => (b - (cell f r s k l).card : ℝ) ^ 2) k l * (∑ k', ∑ l', pr k k' * pr l l' * cm f e r s k' l' ω) ^ 2)) / (2 * n))
      / (R * (R - 1)))
    (hV : ∀ ω, V ω = D ω - (1 - 1 / R) * G ω + B ω / R + (1 - 1 / R) * M ω) :
    Integrable V μ ∧
    ∫ ω, M ω ∂μ = (∑ r, ∑ s with s ≠ r, (∑ i, ∑ j with f r i ≠ f r j ∧ f s i ≠ f s j, ∫ ω, J r i ω * J s j ω ∂μ) / n) / (R * (R - 1)) ∧
    ∫ ω, V ω ∂μ = Var[F; μ] + (∫ ω, B ω ∂μ - C) / R ∧ 0 ≤ (∫ ω, B ω ∂μ - C) / R ∧ (∫ ω, B ω ∂μ - C) / R ≤ 2 * (∫ ω, B ω ∂μ) / R ∧
    Var[F; μ] ≤ ∫ ω, (D ω - (1 - 1 / R) * G ω + B ω / R + (1 - 1 / R) * max (M ω) 0) ∂μ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := by linarith
  have hR1 : (R : ℝ) - 1 ≠ 0 := by linarith
  have hq : (0 : ℝ) < R * (R - 1) := mul_pos (by linarith) (by linarith)
  obtain ⟨d1, d2⟩ := h.dhat he hf hR0 hK0.ne' hb
  rw [← funext hD] at d1
  simp only [← hD] at d2
  -- the differences of two rounds
  obtain ⟨SY, hSY⟩ : ∃ SY : Fin R → Fin R → ℝ, ∀ r s, SY r s = (∑ k, ∑ l, (cell f r s k l).card * Y (cell f r s k l).card) / n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ Sg : Fin R → Fin R → ℝ, ∀ r s, Sg r s = (∑ k, ∑ l, (b - (cell f r s k l).card : ℝ) ^ 2 * γ (cell f r s k l).card) / n :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨g1, g2⟩ := pairs_sum (μ := μ) (g := fun r s => X - SY r s)
    (W := fun r s ω => (∑ k, ∑ l, (cell f r s k l).card * svar (cell f r s k l) fun p => e r p ω - e s p ω) / (2 * n)) (fun r s hrs => by
      obtain ⟨w1, w2⟩ := h.within_sum he hrs (hc r s hrs) fun k l => ((cell f r s k l).card : ℝ)
      refine ⟨w1.div_const _, ?_⟩
      rw [integral_div, w2, hSY]
      have c1 : ∑ k, ∑ l, ((cell f r s k l).card : ℝ) = n := by
        have : ∀ k, ∑ l, ((cell f r s k l).card : ℝ) = b := fun k => by exact_mod_cast hf.row_sum r s k
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
      have c2 : ∑ k, ∑ l, ((cell f r s k l).card : ℝ) * (2 * (X - Y (cell f r s k l).card))
          = 2 * X * ∑ k, ∑ l, ((cell f r s k l).card : ℝ) - 2 * ∑ k, ∑ l, (cell f r s k l).card * Y (cell f r s k l).card := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [c2, c1]; field_simp) (R * (R - 1))
  rw [← funext hG] at g1
  simp only [← hG] at g2
  obtain ⟨b1, b2⟩ := pairs_sum (μ := μ)
    (g := fun r s => (∑ k, ∑ l, ((K - 1) * b : ℕ) / (b - (cell f r s k l).card) * (2 * (X - Y (cell f r s k l).card))) / (2 * K ^ 2))
    (W := fun r s ω => (∑ k, ∑ l, ((K - 1) * b : ℕ) / (b - (cell f r s k l).card) * svar (cell f r s k l) fun p => e r p ω - e s p ω) / (2 * K ^ 2))
    (fun r s hrs => by
      obtain ⟨w1, w2⟩ := h.within_sum he hrs (hc r s hrs) fun k l => ((K - 1) * b : ℕ) / (b - (cell f r s k l).card : ℝ)
      exact ⟨w1.div_const _, by rw [integral_div, w2]⟩) (R * (R - 1))
  rw [← funext hB] at b1
  simp only [← hB] at b2
  obtain ⟨m1, m2⟩ := pairs_sum (μ := μ) (g := Sg)
    (W := fun r s ω => (∑ k, ∑ l, ((b - (cell f r s k l).card : ℝ) ^ 2 / (cell f r s k l).card * svar (cell f r s k l) (fun p => e r p ω - e s p ω)
      - undo (fun k l => (b - (cell f r s k l).card : ℝ) ^ 2) k l * (∑ k', ∑ l', pr k k' * pr l l' * cm f e r s k' l' ω) ^ 2)) / (2 * n))
    (fun r s hrs => by
      obtain ⟨w1, w2⟩ := h.reading he hrs (hc r s hrs) hK fun k l => (b - (cell f r s k l).card : ℝ) ^ 2
      refine ⟨w1.div_const _, ?_⟩
      rw [integral_div, w2, hSg]; field_simp) (R * (R - 1))
  rw [← funext hM] at m1
  simp only [← hM] at m2
  have hCB : ∀ C : ℝ, (∀ r s, r ≠ s → ∀ k l, C ≤ ((K - 1) * b : ℕ) / (b - (cell f r s k l).card) * (X - Y (cell f r s k l).card)) →
      C ≤ ∫ ω, B ω ∂μ := fun C hC => by
    rw [b2, le_div_iff₀ hq, mul_comm, ← pairs_const (by omega) C]
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s hs => ?_
    have hrs : r ≠ s := Ne.symm (Finset.mem_filter.1 hs).2
    rw [le_div_iff₀ (by positivity)]
    calc C * (2 * K ^ 2) = ∑ k : Fin K, ∑ l : Fin K, 2 * C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by have := hC r s hrs k l; linarith
  have vF : Var[F; μ] = (X + C) / R
      + (1 - 1 / R) * ((∑ r, ∑ s with s ≠ r, SY r s) / (R * (R - 1)) + (∑ r, ∑ s with s ≠ r, Sg r s) / (R * (R - 1))) := by
    have eF : F = fun ω => √(n : ℝ) * ((∑ r, ∑ i, J r i ω) / (R * n)) := funext fun ω => by
      rw [hF, mean_dev_any he hf hK0.ne' hR0 hb0.ne' hn]
    rw [eF, mean_var h.memLp h.zero hn0 hR0]
    have e1 : ∀ r, ∑ s, (∑ i, ∑ j, ∫ ω, J r i ω * J s j ω ∂μ) / n = (X + C) + ∑ s with s ≠ r, (SY r s + Sg r s) := fun r => by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ r), h.own_sum hf r, ← hC', Finset.filter_ne' univ r]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [h.pair_sum hf (Ne.symm (Finset.ne_of_mem_erase hs)), hSY, hSg, add_div]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have g3 : ∫ ω, G ω ∂μ = X - (∑ r, ∑ s with s ≠ r, SY r s) / (R * (R - 1)) := by
    rw [g2]
    simp only [Finset.sum_sub_distrib]
    rw [pairs_const (by omega) X]
    field_simp
  obtain ⟨t1, t2, t3, t4⟩ := total_any hR2 d1 g1 b1 m1 d2 g3 m2 vF (hCB C hC) hV
  refine ⟨t1, ?_, t2, t3, div_le_div_of_nonneg_right (by linarith [hCB (-C) hC2]) (Nat.cast_nonneg R), t4⟩
  rw [m2]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s hs => ?_
  rw [h.apart_sum hf (Ne.symm (Finset.mem_filter.1 hs).2), hSg]

omit [MeasurableSpace Ω] in
/-- A cell leaves at least two rows of its fold out. -/
lemma FoldSize.cell_lt (hf : FoldSize f b) (hK : 2 ≤ K) {r s : Fin R} (hc : ∀ k l, 2 ≤ (cell f r s k l).card) (k l : Fin K) :
    (cell f r s k l).card + 2 ≤ b := by
  have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
  obtain ⟨l', hl⟩ := exists_ne l
  have h1 := hf.row_sum r s k
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ l)] at h1
  have h2 := Finset.single_le_sum (f := fun l => (cell f r s k l).card) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l'⟩)
  have h3 := hc k l'
  omega

end Bar

section Gap
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {K b : ℕ}

/-- The chord inequality for a cell with `c` rows. -/
lemma plan_gap (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) (hK : 2 ≤ K) {c : ℕ} (hc : c + 1 ≤ b) :
    |((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 1) * b - (b - 0))|
      ≤ ((K - 1) * b : ℕ) / (b - c) * (ownD T P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - c))) := by
  have e : (K - 1) * b - (b - 0) = (K - 2) * b := by rw [Nat.sub_zero, ← Nat.sub_one_mul]; rfl
  have g := abs_gap_le (h.mean hQ) hK (t := b - c) (by omega) (Nat.sub_le b c)
  rw [Nat.cast_sub (by omega : c ≤ b)] at g
  rw [e]
  refine g.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Reciprocity.own_mean_le h hQ) _) ?_)
  have : (c : ℝ) + 1 ≤ b := by exact_mod_cast hc
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

end Gap

end DoubleDifference
