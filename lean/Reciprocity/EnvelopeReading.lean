import Mathlib
/-! # The variance reading of a level envelope

`K`-fold cross-validation with one more fit gives two readings: `Dhat`, the pooled within-fold sample variance of the held-out losses, and
`Ghat`, half the sample variance of the loss change of the new model. The envelope reading is `Dhat * (1 + ψ (Ghat / Dhat))`, where `ψ t = A (1 - t)`
for `t ≤ 1` and `ψ t` is the top value of `A` for `t > 1`. This file uses three properties of `A` on `[0,1]`: it is concave, it does not increase, and
it vanishes at `1`. The first theorem compares the reading with the variance sample by sample, the second one in the mean. Both statements use
nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

namespace Level

/-- What the proofs use of `ψ`: on `[0, ∞)` it does not decrease, it lies above its chords from the origin, and it is between `0` and `mu`. -/
structure Rise (ψ : ℝ → ℝ) (mu : ℝ) : Prop where
  mono : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t
  star : ∀ w t, 0 ≤ w → w ≤ 1 → 0 ≤ t → w * ψ t ≤ ψ (w * t)
  zero : ψ 0 = 0
  top : ∀ t, 0 ≤ t → ψ t ≤ mu

/-- A concave function on `[0,1]` that does not increase and vanishes at `1`, read from the right end. -/
theorem rise_of_concave {A ψ : ℝ → ℝ} {mu : ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA' : AntitoneOn A (Set.Icc 0 1))
    (hA1 : A 1 = 0) (hmu : A 0 = mu) (hψ : ∀ t, ψ t = if t ≤ 1 then A (1 - t) else mu) : Rise ψ mu := by
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : ∀ t, t ≤ 1 → ψ t = A (1 - t) := fun t ht => by rw [hψ, ite_eq_left ht]
  have e2 : ∀ t, 1 < t → ψ t = mu := fun t ht => by rw [hψ, ite_eq_right ht.not_ge]
  have mem : ∀ t, 0 ≤ t → t ≤ 1 → 1 - t ∈ Set.Icc (0 : ℝ) 1 := fun t h0 h1 => ⟨by linarith, by linarith⟩
  have mu0 : 0 ≤ mu := by linarith [hA' m0 m1 zero_le_one]
  -- the chord from the point `1`
  have ch : ∀ w u, 0 ≤ w → w ≤ 1 → u ∈ Set.Icc (0 : ℝ) 1 → w * A u ≤ A (1 - w * (1 - u)) := fun w u h0 h1 hu => by
    have := hA.2 hu m1 h0 (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul, hA1, mul_zero, add_zero, mul_one] at this
    rwa [show w * u + (1 - w) = 1 - w * (1 - u) by ring] at this
  have top : ∀ t, 0 ≤ t → ψ t ≤ mu := fun t h0 => by
    rcases le_or_gt t 1 with h | h
    · rw [e1 t h, ← hmu]; exact hA' m0 (mem t h0 h) (mem t h0 h).1
    · rw [e2 t h]
  refine ⟨fun s t hs hst => ?_, fun w t h0 h1 ht => ?_, by rw [e1 0 zero_le_one, sub_zero, hA1], top⟩
  · rcases le_or_gt t 1 with h | h
    · rw [e1 s (hst.trans h), e1 t h]
      exact hA' (mem t (hs.trans hst) h) (mem s hs (hst.trans h)) (by linarith)
    · rw [e2 t h]; exact top s hs
  · rcases le_or_gt t 1 with h | h
    · rw [e1 t h, e1 (w * t) (by nlinarith)]
      have := ch w (1 - t) h0 h1 (mem t ht h)
      rwa [show 1 - w * (1 - (1 - t)) = 1 - w * t by ring] at this
    · rcases le_or_gt (w * t) 1 with h' | h'
      · rw [e2 t h, e1 _ h']
        have := ch (w * t) 0 (mul_nonneg h0 ht) h' m0
        rw [sub_zero, mul_one, hmu] at this
        exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 h.le) mu0) this
      · rw [e2 t h, e2 _ h']; exact mul_le_of_le_one_left mu0 h1

variable {ψ : ℝ → ℝ} {mu D G s2 Dhat Ghat : ℝ}

lemma Rise.nonneg (h : Rise ψ mu) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t := h.zero ▸ h.mono 0 t le_rfl ht

lemma min_eq_sub (X Y : ℝ) : min X Y = Y - max (Y - X) 0 := by
  rcases le_total X Y with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), sub_zero]

/-- The reading is at least `D (Y + ψ₀ min (X, Y))`. -/
lemma Rise.reading_ge (h : Rise ψ mu) (hD : 0 < D) (hG : 0 < G) (hDh : 0 ≤ Dhat) (hGh : 0 ≤ Ghat) :
    D * (Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) ≤ Dhat * (1 + ψ (Ghat / Dhat)) := by
  have p0 : 0 ≤ ψ (G / D) := h.nonneg (div_pos hG hD).le
  rcases hDh.eq_or_lt with h0 | h0
  · subst h0
    rw [zero_div, zero_mul, min_eq_right (div_nonneg hGh hG.le), mul_zero, add_zero, mul_zero]
  · have key : ψ (G / D) * min (Ghat / G) (Dhat / D) ≤ Dhat / D * ψ (Ghat / Dhat) := by
      have y0 : 0 < Dhat / D := div_pos h0 hD
      rcases le_total (Dhat / D) (Ghat / G) with c | c
      · rw [min_eq_right c, mul_comm]
        refine mul_le_mul_of_nonneg_left (h.mono _ _ (div_pos hG hD).le ?_) y0.le
        rw [div_le_div_iff₀ hD hG] at c
        rw [div_le_div_iff₀ hD h0]; linarith
      · rw [min_eq_left c]
        have w1 : Ghat / G / (Dhat / D) ≤ 1 := (div_le_one y0).2 c
        have w0 : 0 ≤ Ghat / G / (Dhat / D) := div_nonneg (div_nonneg hGh hG.le) y0.le
        have := h.star _ (G / D) w0 w1 (div_pos hG hD).le
        rw [show Ghat / G / (Dhat / D) * (G / D) = Ghat / Dhat by field_simp] at this
        calc ψ (G / D) * (Ghat / G) = Dhat / D * (Ghat / G / (Dhat / D) * ψ (G / D)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this y0.le
    calc D * (Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) ≤ D * (Dhat / D + Dhat / D * ψ (Ghat / Dhat)) :=
          mul_le_mul_of_nonneg_left (by linarith) hD.le
      _ = _ := by field_simp

/-- The reading against the variance, without dividing. -/
lemma Rise.reading_ge_var (h : Rise ψ mu) (hD : 0 < D) (hG : 0 < G) (hpop : s2 ≤ D * (1 + ψ (G / D)))
    (hDh : 0 ≤ Dhat) (hGh : 0 ≤ Ghat) :
    s2 * (Dhat / D - ψ (G / D) / (1 + ψ (G / D)) * max (Dhat / D - Ghat / G) 0) ≤ Dhat * (1 + ψ (Ghat / Dhat)) := by
  have p0 : 0 ≤ ψ (G / D) := h.nonneg (div_pos hG hD).le
  have p1 : 0 < 1 + ψ (G / D) := by linarith
  have e : Dhat / D - ψ (G / D) / (1 + ψ (G / D)) * max (Dhat / D - Ghat / G) 0
      = (Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) / (1 + ψ (G / D)) := by
    rw [min_eq_sub]; field_simp; ring
  have n0 : 0 ≤ (Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) / (1 + ψ (G / D)) :=
    div_nonneg (add_nonneg (div_nonneg hDh hD.le) (mul_nonneg p0 (le_min (div_nonneg hGh hG.le) (div_nonneg hDh hD.le)))) p1.le
  rw [e]
  calc s2 * ((Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) / (1 + ψ (G / D)))
      ≤ D * (1 + ψ (G / D)) * ((Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) / (1 + ψ (G / D))) :=
        mul_le_mul_of_nonneg_right hpop n0
    _ = D * (Dhat / D + ψ (G / D) * min (Ghat / G) (Dhat / D)) := by field_simp
    _ ≤ _ := h.reading_ge hD hG hDh hGh

/-- `a / (1 + a)` does not decrease. -/
lemma share_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

end Level

/-- **The envelope reading against the variance, sample by sample.** Let `A` be concave on `[0,1]`, not increasing, with `A 1 = 0` and top value
`mu = A 0`, and let `ψ t = A (1 - t)` for `t ≤ 1` and `ψ t = mu` for `t > 1`. Let `D`, `G` and `s2` be positive numbers with
`s2 ≤ D (1 + ψ (G / D))`, the population bound. Then for all readings `Dhat, Ghat ≥ 0`, with `X = Ghat / G`, `Y = Dhat / D` and
`V = Dhat (1 + ψ (Ghat / Dhat))` (which is `0` when `Dhat = 0`), `V / s2 ≥ Y - lam0 (Y - X)₊ ≥ Y - lam (Y - X)₊ ≥ min (X, Y)`, where
`lam0 = ψ (G / D) / (1 + ψ (G / D))` and `lam = mu / (1 + mu)`. In the library: `Level.rise_of_concave`, `Level.Rise.reading_ge_var`. -/
theorem envelope_reading_ratio (A ψ : ℝ → ℝ) (mu : ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA' : AntitoneOn A (Set.Icc 0 1))
    (hA1 : A 1 = 0) (hmu : A 0 = mu) (hψ : ∀ t, ψ t = if t ≤ 1 then A (1 - t) else mu)
    (D G s2 : ℝ) (hD : 0 < D) (hG : 0 < G) (hs2 : 0 < s2) (hpop : s2 ≤ D * (1 + ψ (G / D)))
    (lam0 lam : ℝ) (hlam0 : lam0 = ψ (G / D) / (1 + ψ (G / D))) (hlam : lam = mu / (1 + mu))
    (Dhat Ghat V X Y : ℝ) (hDhat : 0 ≤ Dhat) (hGhat : 0 ≤ Ghat) (hV : V = Dhat * (1 + ψ (Ghat / Dhat)))
    (hX : X = Ghat / G) (hY : Y = Dhat / D) :
    Y - lam0 * max (Y - X) 0 ≤ V / s2 ∧ Y - lam * max (Y - X) 0 ≤ Y - lam0 * max (Y - X) 0 ∧
      min X Y ≤ Y - lam * max (Y - X) 0 := by
  have h := Level.rise_of_concave hA hA' hA1 hmu hψ
  have t0 : 0 ≤ G / D := (div_pos hG hD).le
  have mu0 : 0 ≤ mu := (h.nonneg t0).trans (h.top _ t0)
  have M0 : 0 ≤ max (Y - X) 0 := le_max_right _ _
  subst hV hX hY hlam0 hlam
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hs2, mul_comm]
    exact h.reading_ge_var hD hG hpop hDhat hGhat
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Level.share_le (h.nonneg t0) (h.top _ t0)) M0) _
  · rw [Level.min_eq_sub]
    exact sub_le_sub_left (mul_le_of_le_one_left M0 ((div_le_one (by linarith)).2 (by linarith))) _

/-- **The mean of the envelope reading, from the population bound.** `A`, `ψ` and `mu` are as in `envelope_reading_ratio`. On any probability
space let `Dhat, Ghat ≥ 0` be integrable with means `D` and `G`, and let `s2 ≥ 0` satisfy the population bound `s2 ≤ D (1 + ψ (G / D))`. Then the
reading `V = Dhat (1 + ψ (Ghat / Dhat))` is integrable and its mean is at least `s2 (1 - lam0 E (Y - X)₊)`, hence at least `s2 (1 - lam E (Y -
X)₊)`, with `X = Ghat / G` and `Y = Dhat / D`. If `G = 0` the mean is at least `s2`. If `D` and `G` are positive, then `E (Y - X)₊ = E |Y - X| /
2`, which is at most half the standard deviation of `Y - X` when `Y - X` is square integrable. No law of large numbers and no normality is used.
In the library: `Level.Rise.reading_ge_var`. -/
theorem envelope_reading_mean_of_bound {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A ψ : ℝ → ℝ) (mu : ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA' : AntitoneOn A (Set.Icc 0 1))
    (hA1 : A 1 = 0) (hmu : A 0 = mu) (hψ : ∀ t, ψ t = if t ≤ 1 then A (1 - t) else mu)
    (Dhat Ghat V X Y : Ω → ℝ) (hDi : Integrable Dhat Q) (hGi : Integrable Ghat Q) (hDhat : ∀ ω, 0 ≤ Dhat ω) (hGhat : ∀ ω, 0 ≤ Ghat ω)
    (D G s2 : ℝ) (hD : D = ∫ ω, Dhat ω ∂Q) (hG : G = ∫ ω, Ghat ω ∂Q) (hs2 : 0 ≤ s2) (hpop : s2 ≤ D * (1 + ψ (G / D)))
    (lam0 lam : ℝ) (hlam0 : lam0 = ψ (G / D) / (1 + ψ (G / D))) (hlam : lam = mu / (1 + mu))
    (hV : ∀ ω, V ω = Dhat ω * (1 + ψ (Ghat ω / Dhat ω))) (hX : ∀ ω, X ω = Ghat ω / G) (hY : ∀ ω, Y ω = Dhat ω / D) :
    Integrable V Q ∧
    s2 * (1 - lam0 * ∫ ω, max (Y ω - X ω) 0 ∂Q) ≤ ∫ ω, V ω ∂Q ∧
    s2 * (1 - lam * ∫ ω, max (Y ω - X ω) 0 ∂Q) ≤ ∫ ω, V ω ∂Q ∧
    (G = 0 → s2 ≤ ∫ ω, V ω ∂Q) ∧
    (0 < D → 0 < G → ∫ ω, max (Y ω - X ω) 0 ∂Q = (∫ ω, |Y ω - X ω| ∂Q) / 2) ∧
    (0 < D → 0 < G → MemLp (fun ω => Y ω - X ω) 2 Q →
      ∫ ω, max (Y ω - X ω) 0 ∂Q ≤ √(Var[fun ω => Y ω - X ω; Q]) / 2) := by
  have h := Level.rise_of_concave hA hA' hA1 hmu hψ
  have D0 : 0 ≤ D := by rw [hD]; exact integral_nonneg hDhat
  have G0 : 0 ≤ G := by rw [hG]; exact integral_nonneg hGhat
  have t0 : 0 ≤ G / D := div_nonneg G0 D0
  have p0 := h.nonneg t0
  have r0 : ∀ ω, 0 ≤ Ghat ω / Dhat ω := fun ω => div_nonneg (hGhat ω) (hDhat ω)
  obtain rfl : V = fun ω => Dhat ω * (1 + ψ (Ghat ω / Dhat ω)) := funext hV
  obtain rfl : X = fun ω => Ghat ω / G := funext hX
  obtain rfl : Y = fun ω => Dhat ω / D := funext hY
  -- integrability
  have mψ : Measurable fun t : ℝ => ψ (max t 0) :=
    Monotone.measurable fun s t hst => h.mono _ _ (le_max_right _ _) (max_le_max_right 0 hst)
  have eψ : ∀ ω, ψ (Ghat ω / Dhat ω) = ψ (max (Ghat ω / Dhat ω) 0) := fun ω => by rw [max_eq_left (r0 ω)]
  have V1 : Integrable (fun ω => Dhat ω * (1 + ψ (Ghat ω / Dhat ω))) Q := by
    refine (hDi.const_mul (1 + mu)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · simp only [eψ]
      exact (hDi.1.aemeasurable.mul ((mψ.comp_aemeasurable (hGi.1.aemeasurable.div hDi.1.aemeasurable)).const_add 1)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hDhat ω) (by linarith [h.nonneg (r0 ω)])), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [h.top _ (r0 ω)]) (hDhat ω)
  have VD : D ≤ ∫ ω, Dhat ω * (1 + ψ (Ghat ω / Dhat ω)) ∂Q := by
    rw [hD]
    exact integral_mono hDi V1 fun ω => le_mul_of_one_le_right (hDhat ω) (by linarith [h.nonneg (r0 ω)])
  have M0 : 0 ≤ ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q := integral_nonneg fun ω => le_max_right _ _
  have iY : Integrable (fun ω => Dhat ω / D) Q := hDi.div_const D
  have iX : Integrable (fun ω => Ghat ω / G) Q := hGi.div_const G
  have iZ : Integrable (fun ω => Dhat ω / D - Ghat ω / G) Q := iY.sub iX
  have iM : Integrable (fun ω => max (Dhat ω / D - Ghat ω / G) 0) Q := iZ.pos_part
  have zero : G = 0 → s2 ≤ ∫ ω, Dhat ω * (1 + ψ (Ghat ω / Dhat ω)) ∂Q := fun g => by
    rw [g, zero_div, h.zero, add_zero, mul_one] at hpop
    exact hpop.trans VD
  have main : s2 * (1 - lam0 * ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q) ≤ ∫ ω, Dhat ω * (1 + ψ (Ghat ω / Dhat ω)) ∂Q := by
    have l0 : 0 ≤ lam0 := by rw [hlam0]; exact div_nonneg p0 (by linarith)
    rcases G0.eq_or_lt with g | g
    · exact (mul_le_of_le_one_right hs2 (by nlinarith)).trans (zero g.symm)
    rcases D0.eq_or_lt with d | d
    · have : s2 = 0 := le_antisymm (by rw [← d, zero_mul] at hpop; exact hpop) hs2
      rw [this, zero_mul, d]; exact VD
    have eY : ∫ ω, Dhat ω / D ∂Q = 1 := by rw [integral_div, ← hD, div_self d.ne']
    calc s2 * (1 - lam0 * ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q)
        = ∫ ω, s2 * (Dhat ω / D - lam0 * max (Dhat ω / D - Ghat ω / G) 0) ∂Q := by
          rw [integral_const_mul, integral_sub iY (iM.const_mul _), integral_const_mul, eY]
      _ ≤ _ := integral_mono ((iY.sub (iM.const_mul _)).const_mul _) V1 fun ω => by
          rw [hlam0]; exact h.reading_ge_var d g hpop (hDhat ω) (hGhat ω)
  have half : 0 < D → 0 < G → ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q = (∫ ω, |Dhat ω / D - Ghat ω / G| ∂Q) / 2 := fun d g => by
    have eZ : ∫ ω, (Dhat ω / D - Ghat ω / G) ∂Q = 0 := by
      rw [integral_sub iY iX, integral_div, integral_div, ← hD, ← hG, div_self d.ne', div_self g.ne', sub_self]
    have e : ∀ ω, max (Dhat ω / D - Ghat ω / G) 0 = (|Dhat ω / D - Ghat ω / G| + (Dhat ω / D - Ghat ω / G)) / 2 := fun ω => by
      rcases le_total 0 (Dhat ω / D - Ghat ω / G) with c | c
      · rw [max_eq_left c, abs_of_nonneg c]; ring
      · rw [max_eq_right c, abs_of_nonpos c]; ring
    simp only [e]
    rw [integral_div, integral_add iZ.abs iZ, eZ, add_zero]
  refine ⟨V1, main, le_trans (mul_le_mul_of_nonneg_left ?_ hs2) main, zero, half, fun d g hZ => ?_⟩
  · refine sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ M0) _
    rw [hlam0, hlam]; exact Level.share_le p0 (h.top _ t0)
  · have hZ' : MemLp (fun ω => Dhat ω / D - Ghat ω / G) 2 Q := hZ
    show ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q ≤ √(Var[fun ω => Dhat ω / D - Ghat ω / G; Q]) / 2
    rw [half d g]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    have eZ : ∫ ω, (Dhat ω / D - Ghat ω / G) ∂Q = 0 := by
      rw [integral_sub iY iX, integral_div, integral_div, ← hD, ← hG, div_self d.ne', div_self g.ne', sub_self]
    have ha : MemLp (fun ω => |Dhat ω / D - Ghat ω / G|) 2 Q := hZ'.abs
    have v0 := variance_nonneg (fun ω => |Dhat ω / D - Ghat ω / G|) Q
    rw [variance_eq_sub ha] at v0
    rw [variance_eq_sub hZ', eZ]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [Pi.pow_apply, sq_abs] at v0 ⊢
    linarith

end Reciprocity
