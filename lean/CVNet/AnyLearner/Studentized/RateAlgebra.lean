import CVNet.AnyLearner.Studentized.SumRate
/-! # Collecting the error terms of the studentized sum -/

namespace CVNet.AnyLearner

/-- Pure algebra: from the inequality for the Kolmogorov distance `d` of the studentized sum, with
the smoothing width `4 M`, to the final rate. `dW` is the distance for the sum itself. -/
theorem collect_rate {d dW sn r ς ℓ A B K₁ K₂ κ a₁ Cs : ℝ} {k : ℕ} {hk : ℝ} (hsn : 0 < sn) (hr : 0 < r) (hrς : r ≤ ς)
    (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hB : 0 < B) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hκ : 0 ≤ κ) (ha₁ : 0 ≤ a₁)
    (hCs : 0 ≤ Cs) (hδ : sn * r ^ 2 + r ≤ 1) (hdW : dW ≤ Cs * (sn * r ^ 2 + r)) (hk1 : (k : ℝ) ≤ 3 * ℓ ^ 2)
    (_hk0 : 0 ≤ hk) (hk2 : hk ≤ ς)
    (h : d ≤ (a₁ * r + K₁ * (ℓ ^ 3 * (4 * ς ^ 2 + r ^ 2)) + K₂ * (ℓ * (4 * (3 * ς) * (4 * (sn * (A + 1) * B ^ 3 * r ^ 2) + 2 * dW)
        + 4 * k * (κ * ℓ) * (3 * ς) ^ 2 + 2 * hk * (3 * ς) + 3 * r)))
      + sn * (A + 1) * B ^ 3 * r ^ 2 * (2 + 3 * B * (1 + A ^ 2))
      + sn * (A + 1) * B ^ 3 * r ^ 2 / (4 * (sn * (A + 1) * B ^ 3 * r ^ 2))
        * (4 * (sn * (A + 1) * B ^ 3 * r ^ 2) + 2 * (B * r) + 2 * d) + 4 * (sn * (A + 1) * B ^ 3 * r ^ 2)) :
    d ≤ (2 * (a₁ + 5 * K₁ + K₂ * (9 + 108 * κ + 12 * (4 * (A + 1) * B ^ 3 + 2 * Cs))) + 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) + B)
      * (sn * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := by
  have hς : 0 < ς := hr.trans_le hrς
  have hℓ0 : 0 < ℓ := by linarith
  set M := sn * (A + 1) * B ^ 3 * r ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have h1 := solve_rate hM0 rfl h
  set δ := sn * r ^ 2 + r with hδd
  have hδ0 : 0 < δ := by positivity
  set q := sn * r ^ 2 with hq
  have hq0 : 0 < q := by positivity
  set w := ℓ ^ 4 * ς ^ 2 with hw
  have hw0 : 0 < w := by positivity
  have hrℓ : r ≤ ℓ * r := le_mul_of_one_le_left hr.le hℓ
  set C' := 4 * (A + 1) * B ^ 3 + 2 * Cs with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have p34 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have p14 : ℓ ≤ ℓ ^ 4 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have p24 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have hr2 : r ^ 2 ≤ ς ^ 2 := pow_le_pow_left₀ hr.le hrς 2
  have hς2 : 0 < ς ^ 2 := by positivity
  -- smooth part
  have b1 : K₁ * (ℓ ^ 3 * (4 * ς ^ 2 + r ^ 2)) ≤ 5 * K₁ * w := by
    calc _ ≤ K₁ * (ℓ ^ 4 * (5 * ς ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul p34 (by linarith) (by positivity) (by positivity)) hK₁
      _ = _ := by rw [hw]; ring
  -- jump part
  have b2 : ℓ * (4 * (3 * ς) * (4 * M + 2 * dW)) ≤ 6 * C' * (w + δ) := by
    have c1 : 4 * M + 2 * dW ≤ C' * δ := by
      have c2 : M ≤ (A + 1) * B ^ 3 * δ := by
        have c3 : q ≤ δ := by linarith
        calc M = (A + 1) * B ^ 3 * q := by rw [hM, hq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c3 (by positivity)
      rw [hC']; linarith
    have c4 : ℓ * ς * δ ≤ (w + δ) / 2 := by
      have c5 : 0 ≤ (ℓ * ς - δ) ^ 2 := sq_nonneg _
      have c6 : (ℓ * ς) ^ 2 ≤ w := by
        rw [mul_pow, hw]; exact mul_le_mul_of_nonneg_right p24 hς2.le
      have c7 : δ ^ 2 ≤ δ := by nlinarith
      nlinarith
    calc ℓ * (4 * (3 * ς) * (4 * M + 2 * dW)) ≤ ℓ * (4 * (3 * ς) * (C' * δ)) := by gcongr
      _ = 12 * C' * (ℓ * ς * δ) := by ring
      _ ≤ 12 * C' * ((w + δ) / 2) := mul_le_mul_of_nonneg_left c4 (by positivity)
      _ = _ := by ring
  have b3 : ℓ * (4 * k * (κ * ℓ) * (3 * ς) ^ 2) ≤ 108 * κ * w := by
    calc ℓ * (4 * k * (κ * ℓ) * (3 * ς) ^ 2) = 36 * κ * (ℓ ^ 2 * ς ^ 2) * k := by ring
      _ ≤ 36 * κ * (ℓ ^ 2 * ς ^ 2) * (3 * ℓ ^ 2) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = _ := by rw [hw]; ring
  have b4 : ℓ * (2 * hk * (3 * ς)) ≤ 6 * w := by
    calc ℓ * (2 * hk * (3 * ς)) = 6 * (ℓ * ς) * hk := by ring
      _ ≤ 6 * (ℓ * ς) * ς := mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = 6 * (ℓ * ς ^ 2) := by ring
      _ ≤ 6 * (ℓ ^ 4 * ς ^ 2) := by gcongr
  have b5 : K₂ * (ℓ * (4 * (3 * ς) * (4 * M + 2 * dW) + 4 * k * (κ * ℓ) * (3 * ς) ^ 2 + 2 * hk * (3 * ς) + 3 * r))
      ≤ K₂ * (6 * C' * (w + δ) + 108 * κ * w + 6 * w + 3 * (ℓ * r)) := by
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    linarith
  have b6 : a₁ * r ≤ a₁ * (ℓ * r) := mul_le_mul_of_nonneg_left hrℓ ha₁
  have b7 : B * r ≤ B * (ℓ * r) := mul_le_mul_of_nonneg_left hrℓ hB.le
  have hMq : 2 * M * (2 + 3 * B * (1 + A ^ 2) + 5) = 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) * q := by
    rw [hM, hq]; ring
  rw [hMq] at h1
  set E := 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hs0 : 0 < ℓ * r := by positivity
  have hKC : 0 ≤ K₂ * C' := by positivity
  have hKκ : 0 ≤ K₂ * κ := by positivity
  have hδ' : δ ≤ q + ℓ * r := by linarith
  have hKδ : K₂ * C' * δ ≤ K₂ * C' * (q + ℓ * r) := mul_le_mul_of_nonneg_left hδ' hKC
  -- every coefficient on the right is at least the one produced above
  have g1 : 0 ≤ a₁ * q := by positivity
  have g2 : 0 ≤ a₁ * w := by positivity
  have g3 : 0 ≤ K₁ * q := by positivity
  have g4 : 0 ≤ K₁ * (ℓ * r) := by positivity
  have g5 : 0 ≤ K₂ * q := by positivity
  have g6 : 0 ≤ K₂ * (ℓ * r) := by positivity
  have g7 : 0 ≤ K₂ * w := by positivity
  have g8 : 0 ≤ K₂ * κ * q := by positivity
  have g9 : 0 ≤ K₂ * κ * (ℓ * r) := by positivity
  have g10 : 0 ≤ K₂ * C' * w := by positivity
  have g11 : 0 ≤ K₂ * C' * q := by positivity
  have g12 : 0 ≤ K₂ * C' * (ℓ * r) := by positivity
  have g13 : 0 ≤ E * (ℓ * r) := by positivity
  have g14 : 0 ≤ E * w := by positivity
  have g15 : 0 ≤ B * q := by positivity
  have g16 : 0 ≤ B * w := by positivity
  have e1 : (2 * (a₁ + 5 * K₁ + K₂ * (9 + 108 * κ + 12 * C')) + E + B) * (q + ℓ * r + w)
      = 2 * (a₁ * q) + 2 * (a₁ * (ℓ * r)) + 2 * (a₁ * w) + 10 * (K₁ * q) + 10 * (K₁ * (ℓ * r)) + 10 * (K₁ * w)
        + 18 * (K₂ * q) + 18 * (K₂ * (ℓ * r)) + 18 * (K₂ * w) + 216 * (K₂ * κ * q) + 216 * (K₂ * κ * (ℓ * r)) + 216 * (K₂ * κ * w)
        + 24 * (K₂ * C' * q) + 24 * (K₂ * C' * (ℓ * r)) + 24 * (K₂ * C' * w) + E * q + E * (ℓ * r) + E * w + B * q + B * (ℓ * r) + B * w := by ring
  rw [e1]
  have e2 : K₂ * (6 * C' * (w + δ) + 108 * κ * w + 6 * w + 3 * (ℓ * r))
      = 6 * (K₂ * C' * w) + 6 * (K₂ * C' * δ) + 108 * (K₂ * κ * w) + 6 * (K₂ * w) + 3 * (K₂ * (ℓ * r)) := by ring
  rw [e2] at b5
  linarith

end CVNet.AnyLearner
