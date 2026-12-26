import NoSignal.NearestMean

/-!
# No signal: the conventional standard error is short by the factor `√(1 + 2/π)`

* `variance_limit_C1`: the finite-sample bound `variance_bound` read along a sequence of designs
  under condition (C1).
* `multiplier_spelled`: `variance_bound` and `nearest_mean` with every definition unfolded.
* `standard_error_ratio`: true standard deviation over the conventional standard error.
-/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology
open PriceOfTable (gaussCoord)

/-- **(C1) suffices.**  Along any sequence of designs with a fixed number of folds in which, for
every `e > 0`, the fraction of points whose row is zero or has a squared normalized weight above
`e` tends to zero, `4 n Var(error rate) = 1 + (2/π) A + o(1)`.  Nothing is assumed about the
correlations of the scores. -/
theorem variance_limit_C1 {κ : Type*} [Fintype κ] [DecidableEq κ] (hK : 2 ≤ Fintype.card κ)
    {ι : ℕ → Type*} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)] [∀ t, Nonempty (ι t)]
    (fold : ∀ t, ι t → κ) (h : ∀ t, ι t → ι t → ℝ)
    (hh : ∀ t i j, fold t i = fold t j → h t i j = 0)
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, ι t → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t))
    (bad : ∀ t, ℝ → Finset (ι t))
    (hbad : ∀ t e i, i ∈ bad t e ↔ (∑ m, h t i m ^ 2 = 0 ∨ ∃ l, e < nrm (h t) i l ^ 2))
    (C1 : ∀ e : ℝ, 0 < e → Tendsto (fun t => (#(bad t e) : ℝ) / Fintype.card (ι t)) atTop (𝓝 0)) :
    Tendsto (fun t => 4 * Fintype.card (ι t) *
        variance (fun ω => errRate (h t) (fun i => y t i ω)) (P t) -
        (1 + 2 / Real.pi * factorA (h t))) atTop (𝓝 0) := by
  have hK0 : (0:ℝ) < Fintype.card κ := by
    have : 0 < Fintype.card κ := by omega
    exact_mod_cast this
  rw [Metric.tendsto_nhds]
  intro d hd
  set D := (d / (21 * Fintype.card κ)) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set x := min 1 (D / 2) with hx
  have hx0 : 0 < x := lt_min one_pos (by linarith)
  have hx1 : x ≤ 1 := min_le_left _ _
  set η := x ^ 4 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ hx0.le hx1
  have hηx : η ^ (1 / 4 : ℝ) = x := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  filter_upwards [(C1 (η ^ 2) (by positivity)).eventually_lt_const (show (0:ℝ) < D / 2 by linarith)]
    with t ht
  have hv : ∀ i, 0 ≤ ∑ m, h t i m ^ 2 := fun i => sum_nonneg fun m _ => sq_nonneg _
  have h1 := variance_bound hK (fold t) (h t) (hh t) (hy t) η hη0 hη1 (univ \ bad t (η ^ 2)) (by
    intro i hi
    have hi' := (not_congr (hbad t (η ^ 2) i)).1 (mem_sdiff.1 hi).2
    rw [not_or] at hi'
    refine ⟨lt_of_le_of_ne (hv i) (Ne.symm hi'.1), fun l => ?_⟩
    have h2 : nrm (h t) i l ^ 2 ≤ η ^ 2 := by
      by_contra h3; exact hi'.2 ⟨l, not_le.1 h3⟩
    exact abs_le_of_sq_le_sq h2 hη0.le)
  have h2 : univ \ (univ \ bad t (η ^ 2)) = bad t (η ^ 2) := by simp
  rw [h2, hηx] at h1
  rw [Real.dist_eq, sub_zero, ← sub_sub]
  refine lt_of_le_of_lt h1 ?_
  have h3 : √((#(bad t (η ^ 2)) : ℝ) / Fintype.card (ι t) + x) < d / (21 * Fintype.card κ) := by
    rw [Real.sqrt_lt' (by positivity), ← hD]
    have : x ≤ D / 2 := min_le_right _ _
    linarith
  calc 21 * (Fintype.card κ : ℝ) * √((#(bad t (η ^ 2)) : ℝ) / Fintype.card (ι t) + x) <
      21 * Fintype.card κ * (d / (21 * Fintype.card κ)) := by gcongr
    _ = d := by field_simp

section spelled

lemma loss_eq {u z : ℝ} (hu : u = 1 ∨ u = -1) :
    1 / 2 - 1 / 2 * (u * sgn z) = if 0 < u * z then 0 else if u * z < 0 then 1 else 1 / 2 := by
  unfold sgn
  rcases hu with rfl | rfl
  · rcases lt_trichotomy z 0 with h | h | h
    · rw [sign_neg h, one_mul, one_mul, ite_eq_right h.not_gt, ite_eq_left h]; norm_num
    · rw [h]; norm_num
    · rw [sign_pos h, one_mul, one_mul, ite_eq_left h]; norm_num
  · rcases lt_trichotomy z 0 with h | h | h
    · rw [sign_neg h, ite_eq_left (by linarith)]; norm_num
    · rw [h]; norm_num
    · rw [sign_pos h, ite_eq_right (by linarith), ite_eq_left (by linarith)]; norm_num

lemma fair_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ} (hy : FairSigns P y) :
    ∀ᵐ ω ∂P, ∀ i, y i ω = 1 ∨ y i ω = -1 := by
  filter_upwards [ae_eq_sg hy] with ω hω i
  rw [hω i]
  cases pat y ω i
  · right; simp
  · left; simp

/-- **Both theorems with every definition unfolded.**

Labels `y i` are independent and equal to `1` or `-1` with probability one half each, on any
probability space.  The loss at `i` is `0` if `y i` has the sign of the score, `1` if it has the
opposite sign, and `1/2` if the score is zero (a tie); `R` is the average loss over all points.

(1) `n` points, `K ≥ 2` folds given by any map, any real weights `h i j` that vanish inside a fold,
score `∑ j, h i j * y j`, normalized weights `w`, and any set `bad` of points outside which rows are
nonzero with entries of `w` at most `η` in absolute value.

(2) `K` folds of `b t` points, features `X` with independent standard normal coordinates and
independent of the labels, score at `i` the sum of `⟨X i, X j⟩ * y j` over the points `j` of the
other folds, `b t → ∞` and `p t → ∞`: the variance given the features converges in probability, and
the variance over features and labels converges. -/
theorem multiplier_spelled :
    (∀ (n K : ℕ) (_ : 1 ≤ n) (_ : 2 ≤ K) (fold : Fin n → Fin K) (h : Fin n → Fin n → ℝ)
      (_ : ∀ i j, fold i = fold j → h i j = 0)
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (y : Fin n → Ω → ℝ)
      (_ : ∀ i, Measurable (y i)) (_ : iIndepFun y P)
      (_ : ∀ i, P {ω | y i ω = 1} = 1 / 2) (_ : ∀ i, P {ω | y i ω = -1} = 1 / 2)
      (R : Ω → ℝ)
      (_ : ∀ ω, R ω = (∑ i, if 0 < y i ω * ∑ j, h i j * y j ω then (0:ℝ)
        else if y i ω * ∑ j, h i j * y j ω < 0 then 1 else 1 / 2) / n)
      (w : Fin n → Fin n → ℝ) (_ : ∀ i j, w i j = h i j / √(∑ m, h i m ^ 2))
      (A : ℝ) (_ : A = (∑ i, ∑ j, w i j * w j i / √(1 - (∑ m, w i m * w j m) ^ 2)) / n)
      (η : ℝ) (_ : 0 < η) (_ : η ≤ 1) (bad : Finset (Fin n))
      (_ : ∀ i ∉ bad, 0 < ∑ m, h i m ^ 2 ∧ ∀ l, |w i l| ≤ η),
      ∫ ω, R ω ∂P = 1 / 2 ∧
      |4 * n * (∫ ω, (R ω - 1 / 2) ^ 2 ∂P) - (1 + 2 / Real.pi * A)| ≤
        21 * K * √(#bad / n + η ^ (1 / 4 : ℝ))) ∧
    (∀ (K : ℕ) (_ : 2 ≤ K) (b p : ℕ → ℕ) (_ : Tendsto b atTop atTop) (_ : Tendsto p atTop atTop)
      (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
      [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ)
      (_ : ∀ t i, Measurable (y t i)) (_ : ∀ t, iIndepFun (y t) (P t))
      (_ : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (_ : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
      (γ : ∀ t, Measure (Fin K × Fin (b t) → Fin (p t) → ℝ))
      (_ : ∀ t, γ t = Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (f : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → Fin K × Fin (b t) → ℝ)
      (_ : ∀ t X ω i, f t X ω i = ∑ j with j.1 ≠ i.1, (∑ a, X i a * X j a) * y t j ω)
      (R : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → ℝ)
      (_ : ∀ t X ω, R t X ω = (∑ i, if 0 < y t i ω * f t X ω i then (0:ℝ)
        else if y t i ω * f t X ω i < 0 then 1 else 1 / 2) / (K * b t)),
      (∀ e : ℝ, 0 < e → Tendsto (fun t => (γ t).real
        {X | e ≤ |4 * (K * b t : ℝ) * (∫ ω, (R t X ω - 1 / 2) ^ 2 ∂P t) - (1 + 2 / Real.pi)|})
        atTop (𝓝 0)) ∧
      Tendsto (fun t => 4 * (K * b t : ℝ) *
        ∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t, (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t)))
        atTop (𝓝 (1 + 2 / Real.pi))) := by
  refine ⟨?_, ?_⟩
  · intro n K hn hK fold h hh Ω _ P _ y hm hi hp hq R hR w hw A hA η hη hη1 bad hbad
    have hy : FairSigns P y := ⟨hm, hi, hp, hq⟩
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hwn : w = nrm h := by funext i j; rw [hw]; rfl
    have hRe : R =ᵐ[P] fun ω => errRate h (fun i => y i ω) := by
      filter_upwards [fair_ae hy] with ω hω
      rw [hR]
      unfold errRate
      rw [Fintype.card_fin]
      congr 1
      exact sum_congr rfl fun i _ => (loss_eq (hω i)).symm
    have hme := (variance_errRate hh hy).1
    have hmR : ∫ ω, R ω ∂P = 1 / 2 := (integral_congr_ae hRe).trans hme
    have hRm : AEMeasurable R P := by
      refine AEMeasurable.congr ?_ hRe.symm
      unfold errRate
      refine (Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _).aemeasurable
      refine measurable_const.sub (Measurable.const_mul ?_ _)
      exact (hm i).mul (measurable_sgn.comp (Finset.measurable_sum _ fun j _ => (hm j).const_mul _))
    refine ⟨hmR, ?_⟩
    have h1 := variance_bound (by rw [Fintype.card_fin]; exact hK) fold h hh hy η hη hη1
      (univ \ bad) (fun i hi => by
        have := hbad i (mem_sdiff.1 hi).2
        rw [hwn] at this
        exact this)
    have h2 : univ \ (univ \ bad) = bad := by simp
    rw [h2, Fintype.card_fin, Fintype.card_fin, ← variance_congr hRe, variance_eq_integral hRm,
      hmR] at h1
    have h3 : factorA h = A := by rw [hA, hwn]; unfold factorA; rw [Fintype.card_fin]
    rw [h3] at h1
    rw [← sub_sub]
    exact h1
  · intro K hK b p hb hp Ω _ P _ y hm hi hpl hmi γ hγ f hf R hR
    have hy : ∀ t, FairSigns (P t) (y t) := fun t => ⟨hm t, hi t, hpl t, hmi t⟩
    have hγ' : ∀ t, γ t = gaussCoord (Fin K × Fin (b t)) (Fin (p t)) := fun t => hγ t
    have hfe : ∀ t X ω i, f t X ω i = ∑ j, meanRule X i j * y t j ω := by
      intro t X ω i
      rw [hf, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      unfold meanRule
      by_cases h : i.1 = j.1
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h.symm), zero_mul]
      · rw [ite_eq_right h, ite_eq_left (Ne.symm h)]; rfl
    have hpt : ∀ t X ω, (∀ i, y t i ω = 1 ∨ y t i ω = -1) →
        R t X ω = errRate (meanRule X) (fun i => y t i ω) := by
      intro t X ω hω
      rw [hR]
      unfold errRate
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hfe]; exact (loss_eq (hω i)).symm
    have hme : ∀ t (X : Fin K × Fin (b t) → Fin (p t) → ℝ), Measurable fun ω => errRate (meanRule X) (fun i => y t i ω) := by
      intro t X
      unfold errRate
      refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
      refine measurable_const.sub (Measurable.const_mul ?_ _)
      exact (hm t i).mul (measurable_sgn.comp (Finset.measurable_sum _ fun j _ => (hm t j).const_mul _))
    have hmain := nearest_mean hK b p hb hp P y hy
    have hvar : ∀ᶠ t in atTop, ∀ X : Fin K × Fin (b t) → Fin (p t) → ℝ,
        ∫ ω, (R t X ω - 1 / 2) ^ 2 ∂P t =
          variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) := by
      filter_upwards [hb.eventually_ge_atTop 1] with t ht X
      have hne : Nonempty (Fin K × Fin (b t)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      rw [variance_eq_integral (hme t X).aemeasurable,
        (variance_errRate (fold := Prod.fst) (meanRule_same X) (hy t)).1]
      refine integral_congr_ae ?_
      filter_upwards [fair_ae (hy t)] with ω hω
      rw [hpt t X ω hω]
    refine ⟨fun e he => ?_, ?_⟩
    · refine (hmain.2.1 e he).congr' ?_
      filter_upwards [hvar] with t ht
      rw [hγ']
      congr 1
      ext X
      simp only [Set.mem_ofPred_eq]
      rw [ht X]
    · refine hmain.2.2.congr' ?_
      filter_upwards [hb.eventually_ge_atTop 1] with t ht
      have hne : Nonempty (Fin K × Fin (b t)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      have hmj : Measurable fun q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t =>
          errRate (meanRule q.1) (fun i => y t i q.2) := by
        unfold errRate
        refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
        refine measurable_const.sub (Measurable.const_mul ?_ _)
        refine ((hm t i).comp measurable_snd).mul (measurable_sgn.comp
          (Finset.measurable_sum _ fun j _ => ?_))
        exact ((measurable_meanRule i j).comp measurable_fst).mul ((hm t j).comp measurable_snd)
      rw [hγ', variance_eq_integral hmj.aemeasurable,
        (variance_prod (μ := gaussCoord (Fin K × Fin (b t)) (Fin (p t)))
          (fold := Prod.fst) (H := fun X => meanRule X) (fun X => meanRule_same X)
          (fun i j => measurable_meanRule i j) (hy t)).1]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (fair_ae (hy t))] with q hq
      rw [hpt t q.1 q.2 hq]

end spelled

section ratio

lemma sqrt_ratio (v n : ℝ) (hn : 0 ≤ n) : √v / √(1 / 4 / n) = √(4 * n * v) := by
  rw [← Real.sqrt_div' _ (by positivity)]
  congr 1
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · field_simp

/-- numerical value of the multiplier -/
lemma multiplier_value : 1.279 < √(1 + 2 / Real.pi) ∧ √(1 + 2 / Real.pi) < 1.28 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h0 := Real.pi_pos
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    have : 2 / 3.141593 < 2 / Real.pi := div_lt_div_of_pos_left (by norm_num) h0 h2
    norm_num at this ⊢
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    have : 2 / Real.pi < 2 / 3.141592 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h1
    norm_num at this ⊢
    linarith

/-- **The conventional standard error is short by the factor `√(1 + 2/π)`.**  With per-point
variance `1/4` the conventional standard error of the error rate is `√((1/4)/n)`.  For the
nearest-mean rule on independent standard normal features, the true standard deviation divided by
it tends to `√(1 + 2/π) ∈ (1.279, 1.28)`: over features and labels jointly, and given the features
in probability. -/
theorem standard_error_ratio {K : ℕ} (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t)) :
    Tendsto (fun t =>
      √(variance (fun q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t =>
          errRate (meanRule q.1) (fun i => y t i q.2))
          ((gaussCoord (Fin K × Fin (b t)) (Fin (p t))).prod (P t))) / √(1 / 4 / (K * b t)))
      atTop (𝓝 √(1 + 2 / Real.pi)) ∧
    (∀ e : ℝ, 0 < e → Tendsto (fun t => (gaussCoord (Fin K × Fin (b t)) (Fin (p t))).real
      {X | e ≤ |√(variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t)) /
          √(1 / 4 / (K * b t)) - √(1 + 2 / Real.pi)|}) atTop (𝓝 0)) ∧
    1.279 < √(1 + 2 / Real.pi) ∧ √(1 + 2 / Real.pi) < 1.28 := by
  have hmain := nearest_mean hK b p hb hp P y hy
  refine ⟨?_, fun e he => ?_, multiplier_value⟩
  · refine hmain.2.2.sqrt.congr fun t => ?_
    rw [sqrt_ratio _ _ (by positivity)]
  · have hc : 0 < 1 + 2 / Real.pi := by positivity
    have hc1 : 1 ≤ √(1 + 2 / Real.pi) := by linarith [multiplier_value.1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmain.2.1 e he)
      (fun t => measureReal_nonneg) fun t => ?_
    refine measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hX ⊢
    refine hX.trans ?_
    rw [sqrt_ratio _ _ (by positivity)]
    set v := 4 * (K * b t : ℝ) *
      variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) with hv
    have hv0 : 0 ≤ v := by
      have := variance_nonneg (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t)
      positivity
    have h1 : v - (1 + 2 / Real.pi) = (√v - √(1 + 2 / Real.pi)) * (√v + √(1 + 2 / Real.pi)) := by
      ring_nf
      rw [Real.sq_sqrt hv0]
      have := Real.sq_sqrt hc.le
      ring_nf at this ⊢
      linarith
    rw [h1, abs_mul]
    have h2 : 1 ≤ |√v + √(1 + 2 / Real.pi)| := by
      rw [abs_of_nonneg (by positivity)]; linarith [Real.sqrt_nonneg v]
    exact le_mul_of_one_le_right (abs_nonneg _) h2

/-- the proportional-to-sublinear regime, `p → ∞` and `p / n → 0`: it forces `b → ∞`, so `nearest_mean` applies -/
theorem nearest_mean_small_dim {K : ℕ} (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb1 : ∀ t, 1 ≤ b t)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (K * b t)) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t)) :
    Tendsto (fun t => 4 * (K * b t : ℝ) *
        variance (fun q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t =>
          errRate (meanRule q.1) (fun i => y t i q.2))
          ((gaussCoord (Fin K × Fin (b t)) (Fin (p t))).prod (P t))) atTop (𝓝 (1 + 2 / Real.pi)) := by
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := by omega
    exact_mod_cast this
  have hb : Tendsto b atTop atTop := by
    rw [tendsto_atTop]
    intro M
    filter_upwards [hp.eventually_ge_atTop 1, hpn.eventually_lt_const
      (show (0:ℝ) < 1 / (K * (M + 1)) by positivity)] with t h1 h2
    have hbt : (0:ℝ) < b t := by exact_mod_cast hb1 t
    have h3 : (1:ℝ) ≤ p t := by exact_mod_cast h1
    have h4 : 1 / (K * b t : ℝ) < 1 / (K * (M + 1)) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right h3 (by positivity)) h2
    have h5 : (K * (M + 1) : ℝ) < K * b t := (one_div_lt_one_div (by positivity) (by positivity)).1 h4
    have h6 : (M + 1 : ℝ) < b t := lt_of_mul_lt_mul_left h5 hK0.le
    have h7 : (M:ℝ) ≤ b t := by linarith
    exact_mod_cast h7
  exact (nearest_mean hK b p hb hp P y hy).2.2

end ratio

end NoSignal
