import OneFit.FMany
import OneFit.EFit
/-! # `m` more fits: the final statements

One more fit gives the missing term up to `n^{-1/5}`; the error is mostly the noise of one random group. With `m` fits, each with its own
random group for the same pair of folds, the noise falls like `m^{-1/2}`. With groups of about `n^{3/4}` points and `n^{1/4}` fits the error is of
the order `n^{-1/4}`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (pairTarget DeletionTablesUpTo EqualPairs MeanClose Reads Cn_eq_pairTarget reads_of_mean)
open OneFit.BlkA (Sizes crudeC crudeC_nonneg)

namespace OneFit

universe u

open BlkF

/-- **One pair of folds, `m` more fits.** For every learner whose deletion tables stay bounded after up to `2h` points have been removed, the
average of `m` readings with independent random numbers is within `C (n h^{-3/2} m^{-1/2} + ℓ √n / h + ℓ³ h / n)` in mean of the contribution
of the pair, for `√n ≤ h ≤ b / 4` and every `m ≥ 1`. The constant depends on `K`, `s`, `A₀` and `Cω` only. -/
theorem many_readings {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (c₀ ℓ : ℝ),
      2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ∀ k q : Fin K, k ≠ q → ∀ m : ℕ, 0 < m →
        MeanClose (CVNet.sampleLaw K b P) (diceRounds (Fin m) b) (fun y => ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2)
          (pairTarget A P k q) (C * rateRounds K b h m ℓ) := by
  obtain ⟨CB, hCB, HB⟩ := blockControl.{u} hs0 hs1
  obtain ⟨CT, hCT, HT⟩ := blockTables.{u} hK A₀ Cω
  obtain ⟨CN, hCN, HN⟩ := blockNoise (2 * A₀)
  obtain ⟨CS, hCS, HS⟩ := blockSignal A₀ (2 * A₀)
  obtain ⟨CC, hCC, HC⟩ := blockCentred.{u} (K := K) hs0 hs1 hA (blockCurve (2 * A₀))
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hC5 := crudeC_nonneg hK1 hs0 hs1 hA
  set C₆ : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * A₀ ^ 2) with hC₆
  have hC6 : 0 ≤ C₆ := by
    have : 0 ≤ (K : ℝ) - 1 := by linarith
    positivity
  set B₀ : ℝ := 2 * 10 ^ 8 with hB₀
  have hB0 : 0 < B₀ := by norm_num [hB₀]
  set C₁ : ℝ := |manyC K s A₀ Cω CB CT CN CS CC| with hC₁
  set C₂ : ℝ := (crudeC K s A₀ * B₀ ^ 2 + C₆) * (K * B₀) with hC₂
  have hC2 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro Z _ P _ b h A c₀ ℓ hb T hlo hhi k q hkq m hm
  have S : Sizes K b h ℓ := ⟨hK, hb, hlo, hhi, T.one_le⟩
  have hρ := rounds_pos (m := m) S
  have hbr := S.b_pos
  have hhr := S.h_pos
  by_cases hW : 30 * Real.log (Real.exp 1 * b) ≤ h ∧ 40 * (h : ℝ) ≤ b
  · have h3 : Real.log (Real.exp 1 * b) ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left S.b_le_n (Real.exp_pos 1).le)
    have hℓ1 := S.one
    have W : Wide b h (3 * ℓ) := ⟨by omega, by linarith, (h3.trans T.log_le).trans (by nlinarith), hW.1, hW.2⟩
    obtain ⟨Ω₁, mΩ, hΩ, hP, hΨ⟩ := HT Z P b h A c₀ ℓ hb S.h_pos' T k q hkq
    obtain ⟨b1, b2⟩ := HB Z P K b h A A₀ hA T.bdd S.h_pos' S.h_le' k q hkq
    obtain ⟨b3, b4⟩ := HC Z P b h A (3 * ℓ) W T.bdd k q hkq Ω₁ mΩ fun x hx =>
      ⟨BlkA.tame_mono (T.tame (by omega) (hΩ hx) hkq) S.ℓ_pos.le (by linarith), hΨ x hx⟩
    refine (many_wide hK hs0 hs1 hA hCB hCT hCN hCS hCC HN HS T S W hkq b1 b2 mΩ hΩ hP hΨ b3 b4 hm).mono ?_
    refine mul_le_mul_of_nonneg_right ?_ hρ.le
    exact (le_abs_self _).trans (le_add_of_nonneg_right hC2)
  · have hbB : (b : ℝ) ≤ B₀ * h := by
      rcases not_and_or.mp hW with h1 | h1
      · have h2 := BlkA.small_of_log S (not_le.mp h1)
        exact h2.trans (le_mul_of_one_le_right hB0.le S.h_ge)
      · have h2 := not_le.mp h1
        refine h2.le.trans (mul_le_mul_of_nonneg_right ?_ hhr.le)
        norm_num [hB₀]
    refine MeanClose.of_bdd (measurable_ConeAvg A s A₀ h _) fun y => ?_
    have h1 : |ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2 - pairTarget A P k q| ≤ crudeC K s A₀ * ((b : ℝ) / h) ^ 2 + C₆ := by
      have e : ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2 = (∑ r : Fin m, Cone A s A₀ h k q y.1 (y.2 r)) / m := by
        unfold ConeAvg; rw [Fintype.card_fin]
      rw [e]
      exact abs_average_sub_le hm fun r => (abs_sub _ _).trans
        (add_le_add (BlkA.abs_Cone_le A hK1 hs0 hs1 hA S.h_pos' S.h_le' T.bdd k q y.1 (y.2 r))
          (EchoFit.abs_pairTarget_le hK (by omega) A P hA.le T.bdd hkq))
    have h2 : (b : ℝ) / h ≤ B₀ := by rwa [div_le_iff₀ hhr]
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.ratio_pos.le h2 2) hC5
    have h4 := const_le_rounds (m := m) S hB0 hbB
    have h5 : 0 ≤ crudeC K s A₀ * B₀ ^ 2 + C₆ := by positivity
    calc _ ≤ crudeC K s A₀ * B₀ ^ 2 + C₆ := by linarith
      _ ≤ (crudeC K s A₀ * B₀ ^ 2 + C₆) * (K * B₀ * rateRounds K b h m ℓ) := le_mul_of_one_le_right h5 h4
      _ = C₂ * rateRounds K b h m ℓ := by rw [hC₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hρ.le

/-- **`m` more fits give a better error bar.** For learners whose pairs of folds contribute equally the average `Ĉ` of `m` readings of one
pair is within `C ρ` of the missing term in mean and the interval with variance `D̂ + Ĉ` is exact up to `C √ρ + C ℓ⁴ / √n`, where
`ρ = n h^{-3/2} m^{-1/2} + ℓ √n / h + ℓ³ h / n`. The versions with floor and cap are covered as well. -/
theorem many_fits {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ) (hc : 0 < c₀) (hκ : 0 ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (ℓ : ℝ), 2 ≤ b →
      DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        ∀ m : ℕ, 0 < m → Reads A P (diceRounds (Fin m) b) (fun y => ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2) κ₀ C
          (rateRounds K b h m ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C₂, h2, H⟩ := many_readings.{u} hK hs0 hs1 hA Cω
  obtain ⟨C, hC0, hC⟩ := reads_of_mean.{u} hK A₀ c₀ (max Cω 0) κ₀ C₂ 1 hc h2 (le_max_right _ _) hκ le_rfl
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T hlo hhi hE k q hkq m hm => ?_⟩
  have S : Sizes K b h ℓ := ⟨hK, hb, hlo, hhi, T.one_le⟩
  have hh := S.h_pos'
  have T1 := (T.weaken le_rfl (le_max_left Cω 0)).toTables (by omega : 1 ≤ 2 * h)
  have h1 := H Z P b h A c₀ ℓ hb T hlo hhi k q hkq m hm
  rw [← Cn_eq_pairTarget hK (by omega) A P T.bdd hE hkq] at h1
  exact hC Z P b A ℓ hb T1 _ _ _ _ (rounds_pos S) (by rw [one_mul]; exact k5 S) (measurable_ConeAvg A s A₀ h _) h1

/-- **The rate with `n^{1/4}` fits.** For groups of `n^{3/4}` to `2 n^{3/4}` points and at least `n^{1/4}` fits the error of the average is at most
`4 ℓ³ n^{-1/4}`. -/
theorem rateRounds_le {K b h m : ℕ} {ℓ : ℝ} (hn : 1 ≤ (K : ℝ) * b) (hℓ : 1 ≤ ℓ) (h1 : ((K : ℝ) * b) ^ (3 / 4 : ℝ) ≤ h)
    (h2 : (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (3 / 4 : ℝ)) (h3 : ((K : ℝ) * b) ^ (1 / 4 : ℝ) ≤ m) :
    rateRounds K b h m ℓ ≤ 4 * ℓ ^ 3 / ((K : ℝ) * b) ^ (1 / 4 : ℝ) := by
  have hr : 1 ≤ ((K : ℝ) * b) ^ (1 / 8 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have e1 : ((K : ℝ) * b) ^ (1 / 4 : ℝ) = (((K : ℝ) * b) ^ (1 / 8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have e2 : ((K : ℝ) * b) ^ (3 / 4 : ℝ) = (((K : ℝ) * b) ^ (1 / 8 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have e3 : (K : ℝ) * b = (((K : ℝ) * b) ^ (1 / 8 : ℝ)) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [e2] at h1 h2
  rw [e1] at h3 ⊢
  unfold rateRounds
  generalize ((K : ℝ) * b) ^ (1 / 8 : ℝ) = r at hr e3 h1 h2 h3 ⊢
  rw [e3]
  have hr0 : 0 < r := by linarith
  have hh : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) h1
  have s1 : r ^ 3 ≤ √(h : ℝ) := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h1)
  have s2 : r ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le h3
  have s3 : √(r ^ 8) = r ^ 4 := by rw [show r ^ 8 = (r ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  have hℓ13 : ℓ ≤ ℓ ^ 3 := le_self_pow₀ hℓ (by norm_num)
  have t1 : r ^ 8 / (h * √(h : ℝ) * √(m : ℝ)) ≤ ℓ ^ 3 / r ^ 2 := by
    have h5 : r ^ 6 * r ^ 3 * r ≤ h * √(h : ℝ) * √(m : ℝ) :=
      mul_le_mul (mul_le_mul h1 s1 (by positivity) hh.le) s2 hr0.le (by positivity)
    calc _ ≤ r ^ 8 / (r ^ 6 * r ^ 3 * r) := div_le_div_of_nonneg_left (by positivity) (by positivity) h5
      _ = 1 / r ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hℓ3 (by positivity)
  have t2 : ℓ * √(r ^ 8) / h ≤ ℓ ^ 3 / r ^ 2 := by
    rw [s3]
    calc _ ≤ ℓ * r ^ 4 / r ^ 6 := div_le_div_of_nonneg_left (by positivity) (by positivity) h1
      _ = ℓ / r ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hℓ13 (by positivity)
  have t3 : ℓ ^ 3 * h / r ^ 8 ≤ 2 * ℓ ^ 3 / r ^ 2 := by
    calc _ ≤ ℓ ^ 3 * (2 * r ^ 6) / r ^ 8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ℓ ^ 3 / r ^ 2 + ℓ ^ 3 / r ^ 2 + 2 * ℓ ^ 3 / r ^ 2 := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

end OneFit
