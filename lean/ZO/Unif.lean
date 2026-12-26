import PriceLean.Class
/-! # Uniform convergence of interval probabilities -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

theorem unif_of_pointwise {F : ℕ → ℝ → ℝ} {F₀ : ℝ → ℝ} (hm : ∀ n, Monotone (F n)) (h0 : ∀ n x, 0 ≤ F n x)
    (h1 : ∀ n x, F n x ≤ 1) (hs : StrictMono F₀) (F0 : ∀ x, 0 ≤ F₀ x) (F1 : ∀ x, F₀ x ≤ 1)
    (hsur : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ x, F₀ x = y) (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (F₀ x)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, |F n x - F₀ x| ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have M0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMε : 2 / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ M0]; rw [div_lt_iff₀ hε] at hM; linarith
  have grid : ∀ j : ℕ, ∃ x, 0 < j → j < M → F₀ x = j / M := fun j => by
    by_cases h : 0 < j ∧ j < M
    · obtain ⟨x, hx⟩ := hsur ((j : ℝ) / M) ⟨by have : (0 : ℝ) < j := by exact_mod_cast h.1
                                               positivity, by
          rw [div_lt_one M0]; exact_mod_cast h.2⟩
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun a c => absurd ⟨a, c⟩ h⟩
  choose x hx using grid
  have ev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range M, |F n (x j) - F₀ (x j)| ≤ 1 / M := by
    rw [Filter.eventually_all_finset]
    intro j _
    have := (hp (x j)).eventually (Metric.closedBall_mem_nhds _ (by positivity : (0 : ℝ) < 1 / M))
    exact this.mono fun n hn => by simpa [Real.dist_eq] using hn
  refine ev.mono fun n hn y => ?_
  refine le_trans ?_ hMε
  have two : 2 / (M : ℝ) = 1 / M + 1 / M := by ring
  set j := ⌊(M : ℝ) * F₀ y⌋₊ with hj
  have j1 : (j : ℝ) ≤ M * F₀ y := Nat.floor_le (mul_nonneg M0.le (F0 y))
  have j2 : (M : ℝ) * F₀ y < j + 1 := Nat.lt_floor_add_one _
  have j1' : (j : ℝ) / M ≤ F₀ y := by rw [div_le_iff₀ M0]; linarith
  have j2' : F₀ y < (j + 1) / M := by rw [lt_div_iff₀ M0]; linarith
  have spl : ((j : ℝ) + 1) / M = j / M + 1 / M := by ring
  rw [abs_le]
  constructor
  ·
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · have := h0 n y
      rw [hj0] at j2'
      simp only [Nat.cast_zero, zero_add] at j2'
      have : 0 < 1 / (M : ℝ) := by positivity
      linarith
    · by_cases hjM : j < M
      · have e := hx j hj0 hjM
        have le : x j ≤ y := hs.le_iff_le.1 (by rw [e]; exact j1')
        have a := hn j (Finset.mem_range.2 hjM)
        have b := hm n le
        rw [e] at a
        have := (abs_le.1 a).1
        linarith
      ·
        exfalso
        have hMj : (M : ℝ) ≤ j := by exact_mod_cast not_lt.1 hjM
        have a : 1 ≤ F₀ y := by
          have : (1 : ℝ) ≤ j / M := by rw [le_div_iff₀ M0]; linarith
          linarith
        have := hs (lt_add_one y)
        linarith [F1 (y + 1)]
  ·
    by_cases hjM : j + 1 < M
    · have e := hx (j + 1) (Nat.succ_pos _) hjM
      push_cast at e
      have le : y ≤ x (j + 1) := (hs.lt_iff_lt.1 (by rw [e]; exact j2')).le
      have a := hn (j + 1) (Finset.mem_range.2 hjM)
      have b := hm n le
      rw [e] at a
      have := (abs_le.1 a).2
      linarith
    · have hMj : (M : ℝ) ≤ j + 1 := by exact_mod_cast not_lt.1 hjM
      have : (1 : ℝ) ≤ (j + 1) / M := by rw [le_div_iff₀ M0]; linarith
      have := h1 n y
      linarith [show (0 : ℝ) < 1 / M by positivity]

variable {v : ℝ≥0}

lemma gauss_Iic (hv : v ≠ 0) (x : ℝ) : (gaussianReal 0 v).real (Iic x) = Phi (x / √v) := by
  have hv' : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have := gauss_Iic_scale (v := v) hv (x / √v)
  rwa [div_mul_cancel₀ _ hv'.ne'] at this

theorem unif_Icc (hv : v ≠ 0) (μ : ℕ → Measure ℝ) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (hc : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun (gaussianReal 0 v) t))) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a b, a ≤ b →
      (μ n).real (Icc a b) ≤ (gaussianReal 0 v).real (Icc a b) + ε ∧
      (gaussianReal 0 v).real (Icc a b) ≤ (μ n).real (Icc a b) + ε := by
  have hv' : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  let μ' : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n, hμ n⟩
  let γ' : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  have w : Tendsto μ' atTop (𝓝 γ') := ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 hc
  have pt : ∀ x, Tendsto (fun n => (μ n).real (Iic x)) atTop (𝓝 ((gaussianReal 0 v).real (Iic x))) := fun x => by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' w (E := Iic x)
      (by simp [γ'])
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have mono : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Monotone fun x => ρ.real (Iic x) :=
    fun ρ _ a b h => measureReal_mono (Iic_subset_Iic.2 h)
  have F : ∀ x, (gaussianReal 0 v).real (Iic x) = Phi (x / √v) := gauss_Iic hv
  have st : StrictMono fun x => (gaussianReal 0 v).real (Iic x) := fun a b h => by
    simp only [F]; exact Phi_strictMono (by gcongr)
  have hs := unif_of_pointwise (F := fun n x => (μ n).real (Iic x))
    (F₀ := fun x => (gaussianReal 0 v).real (Iic x)) (fun n => mono (μ n)) (fun _ _ => measureReal_nonneg)
    (fun _ _ => measureReal_le_one) st (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    (fun y hy => by
      refine ⟨√v * zq (1 - y), ?_⟩
      simp only [F]
      rw [mul_div_cancel_left₀ _ hv'.ne', Phi_zq (by linarith [hy.2]) (by linarith [hy.1])]; ring)
    pt (half_pos hε)
  refine hs.mono fun n hn a b hab => ?_
  have cc : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ.real (Icc a b) = ρ.real (Iic b) - ρ.real (Iio a) :=
    fun ρ _ => by
      have e : Icc a b = Iic b \ Iio a := by ext x; simp
      rw [e, measureReal_sdiff (fun x hx => (le_of_lt hx).trans hab) measurableSet_Iio]
  have ga : (gaussianReal 0 v).real (Iio a) = (gaussianReal 0 v).real (Iic a) := by
    rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]
  have cont : Continuous fun x => (gaussianReal 0 v).real (Iic x) := by
    simp only [F]; exact Phi_continuous.comp (continuous_id.div_const _)
  have low : (gaussianReal 0 v).real (Iic a) - ε / 2 ≤ (μ n).real (Iio a) := by
    have lim : Tendsto (fun h : ℝ => (gaussianReal 0 v).real (Iic h) - ε / 2) (𝓝[<] a)
        (𝓝 ((gaussianReal 0 v).real (Iic a) - ε / 2)) :=
      ((cont.tendsto a).mono_left nhdsWithin_le_nhds).sub_const _
    refine le_of_tendsto lim (eventually_nhdsWithin_of_forall fun h hh => ?_)
    have h1 := (abs_le.1 (hn h)).1
    have h2 : (μ n).real (Iic h) ≤ (μ n).real (Iio a) :=
      measureReal_mono fun x hx => by simp only [mem_Iic, mem_Iio] at *; linarith
    linarith
  have up : (μ n).real (Iio a) ≤ (gaussianReal 0 v).real (Iic a) + ε / 2 := by
    have h1 := (abs_le.1 (hn a)).2
    have h2 : (μ n).real (Iio a) ≤ (μ n).real (Iic a) :=
      measureReal_mono fun x hx => by simp only [mem_Iic, mem_Iio] at *; linarith
    linarith
  have hb := abs_le.1 (hn b)
  rw [cc, cc, ga]
  constructor <;> linarith [hb.1, hb.2]

end PriceOfTable.ZO
