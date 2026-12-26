import PubRecord.Fam
/-! # Largest error of the textbook interval for a difference, as a function of the correlation -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Two bounded symmetric rules whose textbook variances (within-fold variances `D`) equal their
true variances `s²`, both equal to `d`, with loss correlation `ρ`. -/
structure OwnRight (A A' : CVArray Z K b) (P : Measure Z) (d ρ : ℝ) : Prop where
  symA : SymArr A
  symB : SymArr A'
  bddA : Bdd A
  bddB : Bdd A'
  s₁ : A.s2 P = d
  s₂ : A'.s2 P = d
  d₁ : A.Dn P = d
  d₂ : A'.Dn P = d
  corr : lossCorr A A' P = ρ

lemma sub_le_mu {A A' : CVArray Z K b} (h : SymArr A) (h' : SymArr A') (hB : Bdd A) (hB' : Bdd A') (P : Measure Z)
    [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 1 ≤ b) : (A.sub A').s2 P ≤ (1 + mu K b) * (A.sub A').Dn P := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨ℓ', hℓ'⟩ := h'
  obtain ⟨M, hM⟩ := hB
  obtain ⟨M', hM'⟩ := hB'
  have hs : ∀ x k B ζ, |(A.sub A').φ x k B ζ| ≤ M + M' := fun x k B ζ =>
    (abs_sub _ _).trans (add_le_add (hM x k B ζ) (hM' x k B ζ))
  have h1 := NetPrice.Cn_le_mu_mul (A.sub A') P hs (ℓ := fun S z => ℓ S z - ℓ' S z)
    (fun x k ζ => congrArg₂ (· - ·) (hℓ x k ζ) (hℓ' x k ζ)) hK hb
  have h2 := (s2_decomp hK hb P (A.sub A') hs).1
  linarith
end

theorem own_price {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) {d ρ : ℝ} (hd : 0 < d) (hρ : -1 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (A A' : CVArray Z K b), OwnRight A A' P d ρ →
      (A.sub A').s2 P ≤ min (1 + mu K b) (2 / (1 - ρ)) * (A.sub A').Dn P) ∧
    ∃ (Z : Type) (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P) (A A' : CVArray Z K b), OwnRight A A' P d ρ ∧
      (A.sub A').s2 P = min (1 + mu K b) (2 / (1 - ρ)) * (A.sub A').Dn P := by
  have hb1 : 1 ≤ b := by omega
  have hμ := mu_pos hK hb1
  have h1ρ : 0 < 1 - ρ := by linarith
  have key : 2 / (1 - ρ) * (2 * (1 - ρ) * d) = 4 * d := by field_simp; ring
  constructor
  · intro Z _ P _ A A' h
    obtain ⟨M, hM⟩ := h.bddA
    obtain ⟨M', hM'⟩ := h.bddB
    have e3 : Dxy A A' P = ρ * d := by
      have := h.corr
      unfold lossCorr at this
      rwa [h.d₁, h.d₂, Real.sqrt_mul_self hd.le, div_eq_iff hd.ne'] at this
    have e2 : (A.sub A').Dn P = 2 * (1 - ρ) * d := by rw [Dn_sub A A' hM hM' P, h.d₁, h.d₂, e3]; ring
    have e1 : (A.sub A').s2 P = 2 * d - 2 * Sxy A A' P := by rw [s2_sub A A' P hM hM' hK hb, h.s₁, h.s₂]; ring
    have h5 := lin_s2 A A' P hM hM' hK hb 1 1
    have h6 : 0 ≤ (lin 1 1 A A').s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
    rw [h5, h.s₁, h.s₂] at h6
    rw [min_mul_of_nonneg _ _ (by rw [e2]; positivity)]
    refine le_min (sub_le_mu h.symA h.symB h.bddA h.bddB P hK hb1) ?_
    rw [e2, key, e1]; linarith
  · set m := 1 + mu K b with hm
    have hm0 : 0 < m := by linarith
    set y := max (-d) (m * ρ * d - mu K b * d) with hy
    have y1 : -d ≤ y := le_max_left _ _
    have y2 : m * ρ * d - mu K b * d ≤ y := le_max_right _ _
    have t1 : m * ρ * d ≤ m * d := by nlinarith [mul_pos hm0 hd]
    have t2 : -(m * d) ≤ m * ρ * d := by nlinarith [mul_pos hm0 hd]
    have t3 : m * d = d + mu K b * d := by rw [hm]; ring
    have t4 : 0 < mu K b * d := mul_pos hμ hd
    have y3 : y ≤ d := max_le (by linarith) (by linarith)
    have y4 : y ≤ m * ρ * d + mu K b * d := max_le (by linarith) (by linarith)
    have m1 : (!![d, ρ * d; ρ * d, d] + !![0, y - ρ * d; y - ρ * d, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      have e : (!![d, ρ * d; ρ * d, d] + !![0, y - ρ * d; y - ρ * d, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![d, y; y, d] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [e]; exact psd_two hd.le hd.le (by rw [← sq]; exact sq_le_sq' y1 y3)
    have m2 : (mu K b • !![d, ρ * d; ρ * d, d] - !![0, y - ρ * d; y - ρ * d, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      have e : (mu K b • !![d, ρ * d; ρ * d, d] - !![0, y - ρ * d; y - ρ * d, 0] : Matrix (Fin 2) (Fin 2) ℝ)
          = !![mu K b * d, m * ρ * d - y; m * ρ * d - y, mu K b * d] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hm] <;> ring
      rw [e]; exact psd_two t4.le t4.le (by rw [← sq]; exact sq_le_sq' (by linarith) (by linarith))
    obtain ⟨Z, _, P, _, A, g1, g2, g3⟩ := matrix_attained hK hb m1 m2
    have h00 := g3 0 0
    have h11 := g3 1 1
    have h01 := g3 0 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Dxy_self, Sxy_self, add_zero] at h00 h11 h01
    obtain ⟨M, hM⟩ := g2 0
    obtain ⟨M', hM'⟩ := g2 1
    refine ⟨Z, inferInstance, P, inferInstance, A 0, A 1, ⟨g1 0, g1 1, g2 0, g2 1, h00.2, h11.2, h00.1, h11.1, ?_⟩, ?_⟩
    · unfold lossCorr
      rw [h00.1, h11.1, h01.1, Real.sqrt_mul_self hd.le, mul_div_assoc, div_self hd.ne', mul_one]
    · have k3 : Sxy (A 0) (A 1) P = y := by rw [h01.2]; ring
      have e2 : ((A 0).sub (A 1)).Dn P = 2 * (1 - ρ) * d := by rw [Dn_sub (A 0) (A 1) hM hM' P, h00.1, h11.1, h01.1]; ring
      rw [s2_sub (A 0) (A 1) P hM hM' hK hb, h00.2, h11.2, k3, e2, min_mul_of_nonneg _ _ (by positivity), key]
      rcases le_total (-d) (m * ρ * d - mu K b * d) with hle | hle
      · rw [hy, max_eq_right hle, min_eq_left (by nlinarith)]
        rw [hm]; ring
      · rw [hy, max_eq_left hle, min_eq_right (by nlinarith)]; ring
end PubRecord
