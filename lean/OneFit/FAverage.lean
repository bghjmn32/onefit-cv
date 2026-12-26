import OneFit.FRounds
/-! # The mean error of the average of several readings

For good data the average of `m` readings differs from its mean over the random numbers by the noise, which falls like `m^{-1/2}`, and
the mean consists of the centred average, the error of the signal, two deterministic comparisons and the average of the error of the
control group. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm pairTarget DeletionTablesUpTo EqualPairs MeanClose Reads cQ)
open OneFit.BlkA (Sizes centredMean controlSq crudeC crudeC_nonneg tilt)

namespace OneFit

universe u

namespace BlkF

/-! ### Good data -/

section Inner
variable {Z : Type u} [MeasurableSpace Z] {K b h m : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {s A₀ ℓ : ℝ}

/-- **The mean error of the average for good data.** -/
theorem rounds_inner_le [IsProbabilityMeasure P] (hm : 0 < m) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hh : 0 < h) (hhb : h ≤ b)
    (hK : 1 ≤ K) (hℓ : 0 ≤ ℓ) (hbd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) {CN CS : ℝ}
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
    ∫ t, |(∑ r : Fin m, Cone A s A₀ h k q x (t r)) / m - c| ∂(Measure.pi fun _ : Fin m => dice b)
      ≤ (u + 2 * (((K : ℝ) - 1) / slope s A₀ b h) ^ 2 * (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 + controlSq A P s A₀ h k q x) / m / u) / 2
        + (((K : ℝ) - 1) / slope s A₀ b h * |centredMean A P s A₀ h k q x|
          + ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * slope s A₀ b h * (3 * ℓ) ^ 3))
          + 6 * ((K : ℝ) - 1) * ℓ ^ 2 / b
          + |pairForm K (cross A x k q) (cross A x q k) - c|
          + ((K : ℝ) - 1) / slope s A₀ b h * |controlMean A P s A₀ h k q x|) := by
  have hb : 0 < b := W.pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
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
  set φ : Finset (Fin b) → ℝ := fun D => -Γ * (Wd D - ct D) with hφ
  have ef : ∀ t, Cone A s A₀ h k q x t = φ (pick p t) := fun t => Cone_eq A P hb s A₀ h k q x t
  have bf : CVNet.BM fun t => Cone A s A₀ h k q x t := by simp only [ef]; exact EchoFit.bm_pick φ
  have i1 : ∫ t, Cone A s A₀ h k q x t ∂dice b = Ex p φ := by simp only [ef]; exact EchoFit.integral_pick p0 p1 φ
  have i2 : ∫ t, (Cone A s A₀ h k q x t - Ex p φ) ^ 2 ∂dice b = Ex p fun D => (φ D - Ex p φ) ^ 2 := by
    simp only [ef]; exact EchoFit.integral_pick p0 p1 fun D => (φ D - Ex p φ) ^ 2
  have e1 : Ex p φ = -Γ * (Ex p Wd - Ex p ct) := by rw [hφ, EchoFit.Ex_const_mul, EchoFit.Ex_sub]
  have hc2 : Ex p (fun D => (ct D - Ex p ct) ^ 2) ≤ controlSq A P s A₀ h k q x := by
    have h1 := EchoFit.Ex_sq_eq p ct 0
    simp only [sub_zero] at h1
    have h2 : controlSq A P s A₀ h k q x = Ex p fun D => ct D ^ 2 := rfl
    rw [h2, h1]; linarith [sq_nonneg (Ex p ct)]
  have v1 : Ex p (fun D => (φ D - Ex p φ) ^ 2)
      ≤ 2 * Γ ^ 2 * (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 + controlSq A P s A₀ h k q x) := by
    have h1 : ∀ D, (φ D - Ex p φ) ^ 2 ≤ 2 * Γ ^ 2 * (Wd D - Ex p Wd) ^ 2 + 2 * Γ ^ 2 * (ct D - Ex p ct) ^ 2 := fun D => by
      rw [e1]
      have e : φ D - -Γ * (Ex p Wd - Ex p ct) = -Γ * ((Wd D - Ex p Wd) - (ct D - Ex p ct)) := by rw [hφ]; ring
      rw [e, mul_pow, neg_sq]
      have h2 := sq_nonneg ((Wd D - Ex p Wd) + (ct D - Ex p ct))
      have h3 := mul_nonneg (sq_nonneg Γ) h2
      linarith
    refine (EchoFit.Ex_mono p0 p1 h1).trans ?_
    rw [EchoFit.Ex_add, EchoFit.Ex_const_mul, EchoFit.Ex_const_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (hN b h (3 * ℓ) W _ TΨ p p0 fun i => (hpm i).2) (by positivity))
      (mul_le_mul_of_nonneg_left hc2 (by positivity))
  have H := integral_copies_le (Q := dice b) hm bf c hu
  rw [i1, i2] at H
  refine H.trans (add_le_add ?_ ?_)
  · have h1 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right v1 hm'.le) hu.le
    linarith
  · have n3 := BlkA.signal_le hs0 hA hh hK hbd hS hs1 W (BlkA.tame_mono Tφ hℓ (by linarith)) TΨ
    have n4 := BlkA.tilt_sub_pairForm_le hK hb Tφ Tχ TΨ (BlkA.d1_crossJ A P x q k)
    have h5 := BlkA.split_le (W := Ex p Wd) (EW := Ex p Wd) (M₁ := centredMean A P s A₀ h k q x)
      (Q₁ := ((K : ℝ) - 1) / b * tilt (cross A x k q) (crossJ A P x q k)) (pf := pairForm K (cross A x k q) (cross A x q k)) (c := c)
      (ct := Ex p ct) hΓ
    rw [sub_self, abs_zero, mul_zero, zero_add, ← e1] at h5
    refine h5.trans ?_
    have e : controlMean A P s A₀ h k q x = Ex p ct := rfl
    rw [e]
    linarith

end Inner

/-! ### Integration over the data -/

section Scalar
variable {K b h m : ℕ} {ℓ : ℝ} (S : Sizes K b h ℓ)
include S

/-- The mean square of the centred part against the rate. -/
theorem rounds_centred {CC CT g₀ PB : ℝ} (hCC : 0 ≤ CC) (hP : PB ≤ CT / ((K : ℝ) * b) ^ 4) (hCT : 0 ≤ CT) :
    CC * (1 / b + (g₀ * ((h : ℝ) / b)) ^ 2 * (3 * ℓ) ^ 4 / b + (g₀ * ((h : ℝ) / b)) ^ 4 * (3 * ℓ) ^ 6 + PB)
      ≤ CC * (1 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 + CT) * (rateRounds K b h m ℓ * ((h : ℝ) / b)) ^ 2 := by
  have hb := S.b_pos
  have hh := S.h_pos
  have hn := S.n_pos
  have a1' := k1' (m := m) S
  have a2' := k2 (m := m) S
  have a3' := k3 (m := m) S
  have a7' := k7 (m := m) S
  set ρ := rateRounds K b h m ℓ with hρ
  set y : ℝ := (h : ℝ) / b with hy
  have hy0 : 0 < y := div_pos hh hb
  have a1 : 1 / (b : ℝ) ≤ ρ ^ 2 * y ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hh.le) a1' 2
    rw [div_pow, Real.sq_sqrt hb.le] at h1
    calc 1 / (b : ℝ) = (b : ℝ) / (h : ℝ) ^ 2 * y ^ 2 := by rw [hy]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have a2 : ℓ ^ 4 / b ≤ (K : ℝ) ^ 2 * ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (sq_nonneg ℓ) (Real.sqrt_nonneg _)) a2' 2
    rw [div_pow, Real.sq_sqrt hb.le, mul_pow] at h1
    calc ℓ ^ 4 / (b : ℝ) = (ℓ ^ 2) ^ 2 / b := by ring
      _ ≤ _ := h1
  have a3 : y ^ 2 * ℓ ^ 6 ≤ (K : ℝ) ^ 2 * ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (mul_nonneg (pow_nonneg S.ℓ_pos.le 3) hh.le) hb.le) a3' 2
    rw [mul_pow] at h1
    calc y ^ 2 * ℓ ^ 6 = (ℓ ^ 3 * h / b) ^ 2 := by rw [hy]; ring
      _ ≤ _ := h1
  have a4 : 1 / ((K : ℝ) * b) ^ 4 ≤ ρ ^ 2 * y ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) a7' 2
    have h2 : 1 / ((K : ℝ) * b) ≤ y := by
      rw [hy, div_le_div_iff₀ hn hb, one_mul]
      calc (b : ℝ) ≤ (K : ℝ) * b := S.b_le_n
        _ ≤ h * ((K : ℝ) * b) := le_mul_of_one_le_left hn.le S.h_ge
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    calc 1 / ((K : ℝ) * b) ^ 4 = (1 / ((K : ℝ) * b)) ^ 2 * (1 / ((K : ℝ) * b)) ^ 2 := by rw [← pow_add, one_div_pow]
      _ ≤ _ := mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg _)
  have b1 : PB ≤ CT * (ρ ^ 2 * y ^ 2) := by
    refine hP.trans ?_
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left a4 hCT
  have b2 : (g₀ * y) ^ 2 * (3 * ℓ) ^ 4 / b ≤ 81 * g₀ ^ 2 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2) := by
    calc (g₀ * y) ^ 2 * (3 * ℓ) ^ 4 / b = 81 * g₀ ^ 2 * y ^ 2 * (ℓ ^ 4 / b) := by ring
      _ ≤ 81 * g₀ ^ 2 * y ^ 2 * ((K : ℝ) ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  have b3 : (g₀ * y) ^ 4 * (3 * ℓ) ^ 6 ≤ 729 * g₀ ^ 4 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2) := by
    calc (g₀ * y) ^ 4 * (3 * ℓ) ^ 6 = 729 * g₀ ^ 4 * y ^ 2 * (y ^ 2 * ℓ ^ 6) := by ring
      _ ≤ 729 * g₀ ^ 4 * y ^ 2 * ((K : ℝ) ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = _ := by ring
  calc _ ≤ CC * (ρ ^ 2 * y ^ 2 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2) + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2)
        + CT * (ρ ^ 2 * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a1 b2) b3) b1) hCC
    _ = _ := by ring

/-- The error of the signal against the rate. -/
theorem rounds_signal {CS g₀ : ℝ} (hCS : 0 ≤ CS) (hg : 0 ≤ g₀) :
    ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * (g₀ * ((h : ℝ) / b)) * (3 * ℓ) ^ 3))
      ≤ ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K * rateRounds K b h m ℓ := by
  have hb := S.b_pos
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith [S.Kr]
  have e : ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * (g₀ * ((h : ℝ) / b)) * (3 * ℓ) ^ 3))
      = ((K : ℝ) - 1) * CS * (9 * (ℓ ^ 2 * h / b) + 27 * g₀ * (ℓ ^ 3 * h / b)) := by field_simp; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (k3 (m := m) S) (by positivity : 0 ≤ 27 * g₀)
  have h2 := k3' (m := m) S
  calc _ ≤ ((K : ℝ) - 1) * CS * (9 * (K * rateRounds K b h m ℓ) + 27 * g₀ * (K * rateRounds K b h m ℓ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The contribution of the bad data against the rate. -/
theorem rounds_bad {C₅ C₆ CT PB : ℝ} (h5 : 0 ≤ C₅) (h6 : 0 ≤ C₆) (hCT : 0 ≤ CT) (hP : PB ≤ CT / ((K : ℝ) * b) ^ 4) :
    (C₅ * ((b : ℝ) / h) ^ 2 + C₆) * PB ≤ (C₅ + C₆) * CT * rateRounds K b h m ℓ := by
  have hn := S.n_pos
  have a7 := k7 (m := m) S
  set n : ℝ := (K : ℝ) * b with hnd
  have hn1 : 1 ≤ n := by linarith [S.b_le_n, S.br]
  have h1 : ((b : ℝ) / h) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ S.ratio_pos.le S.ratio_le 2
  have h2 : C₅ * ((b : ℝ) / h) ^ 2 + C₆ ≤ (C₅ + C₆) * n ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 h5
    have h4 : C₆ ≤ C₆ * n ^ 2 := le_mul_of_one_le_right h6 (one_le_pow₀ hn1)
    linarith
  have h7 : 1 / n ^ 2 ≤ rateRounds K b h m ℓ :=
    (one_div_le_one_div_of_le hn (by nlinarith : n ≤ n ^ 2)).trans a7
  calc _ ≤ (C₅ * ((b : ℝ) / h) ^ 2 + C₆) * (CT / n ^ 4) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (C₅ + C₆) * n ^ 2 * (CT / n ^ 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (C₅ + C₆) * CT * (1 / n ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

/-- The noise of the average against the rate. -/
theorem rounds_spread (hm : 0 < m) {G₀ CN CA V : ℝ} (hG : 0 < G₀) (hN : 0 ≤ CN) (hCA : 0 ≤ CA) (hV : V ≤ CA / h) :
    ∃ u : ℝ, 0 < u ∧ (u + 2 * (G₀ * ((b : ℝ) / h)) ^ 2 * (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 + V) / m / u) / 2
      ≤ G₀ * (1 + 18 * CN + 2 * CA) * rateRounds K b h m ℓ := by
  have hb := S.b_pos
  have hh := S.h_pos
  have hs := S.sqrt_h_pos
  have hℓ := S.ℓ_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm'
  have n1 := rounds_noise (m := m) S
  have n2 := k4 (m := m) S
  set Γ : ℝ := G₀ * ((b : ℝ) / h) with hΓ
  have hΓ0 : 0 < Γ := by positivity
  set w : ℝ := 1 / (√(h : ℝ) * √(m : ℝ)) + ℓ * √(h : ℝ) / b with hw
  have w1 : 0 ≤ 1 / (√(h : ℝ) * √(m : ℝ)) := by positivity
  have w2 : 0 ≤ ℓ * √(h : ℝ) / b := by positivity
  have hw0 : 0 < w := by positivity
  refine ⟨Γ * w, by positivity, ?_⟩
  have x1 : (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 + V) / m ≤ (9 * CN + CA) * w ^ 2 := by
    have y1 : CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 / m ≤ 9 * CN * w ^ 2 := by
      have z1 : (ℓ * √(h : ℝ) / b) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ w2 (by rw [hw]; linarith) 2
      have z2 : CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 = 9 * CN * (ℓ * √(h : ℝ) / b) ^ 2 := by
        rw [div_pow, mul_pow ℓ, Real.sq_sqrt hh.le]; ring
      exact (div_le_self (by positivity) hm1).trans (z2 ▸ mul_le_mul_of_nonneg_left z1 (by positivity))
    have y2 : V / m ≤ CA * w ^ 2 := by
      have z1 : (1 / (√(h : ℝ) * √(m : ℝ))) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ w1 (by rw [hw]; linarith) 2
      have z2 : CA / h / m = CA * (1 / (√(h : ℝ) * √(m : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hm'.le]; field_simp
      exact (div_le_div_of_nonneg_right hV hm'.le).trans (z2 ▸ mul_le_mul_of_nonneg_left z1 hCA)
    rw [add_div]; linarith
  have x2 : 2 * Γ ^ 2 * (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 + V) / m / (Γ * w) ≤ 2 * (9 * CN + CA) * (Γ * w) := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ 2 * Γ ^ 2)
    calc _ = 2 * Γ ^ 2 * ((CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 + V) / m) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have x3 : Γ * w ≤ 2 * G₀ * rateRounds K b h m ℓ := by
    have e : Γ * w = G₀ * (b / (h * √(h : ℝ) * √(m : ℝ)) + ℓ / √(h : ℝ)) := by
      have e2 : ℓ / √(h : ℝ) = ℓ * √(h : ℝ) / h := by
        rw [div_eq_div_iff hs.ne' hh.ne', mul_assoc, Real.mul_self_sqrt hh.le]
      rw [hΓ, hw, e2]; field_simp
    have h1 : (b : ℝ) / (h * √(h : ℝ) * √(m : ℝ)) ≤ (K : ℝ) * b / (h * √(h : ℝ) * √(m : ℝ)) :=
      div_le_div_of_nonneg_right S.b_le_n (by positivity)
    rw [e]
    have := mul_le_mul_of_nonneg_left (add_le_add (h1.trans n1) n2) hG.le
    linarith
  have x4 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ 1 / 2 + (9 * CN + CA))
  linarith

end Scalar

end BlkF
end OneFit
