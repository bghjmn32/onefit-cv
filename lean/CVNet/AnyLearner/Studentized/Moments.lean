import CVNet.AnyLearner.Studentized.SumRate
/-! # Conditional second moments of the variance estimator given the sample -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

theorem bm_sqrt {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : BM f) : BM fun x => √(f x) := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.sqrt, √C, fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC x))⟩

theorem bm_ind {X : Type*} [MeasurableSpace X] {f h : X → ℝ} (hf : Measurable f) (hh : Measurable h) :
    BM fun x => ind (f x) (h x) :=
  ⟨Measurable.ite (measurableSet_le hf hh) measurable_const measurable_const, 1, fun x => by
    rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _⟩

/-- The combined deviation `√(r² + (v - S)² + ∑ (v - v_i)²)`. -/
noncomputable def dev {ι : Type*} [Fintype ι] (r S v : ℝ) (v' : ι → ℝ) : ℝ :=
  √(r ^ 2 + (v - S) ^ 2 + ∑ i, (v - v' i) ^ 2)

section
variable {ι : Type*} [Fintype ι] (r S v : ℝ) (v' : ι → ℝ)

theorem dev_nonneg : 0 ≤ dev r S v v' := Real.sqrt_nonneg _

theorem dev_sq : dev r S v v' ^ 2 = r ^ 2 + (v - S) ^ 2 + ∑ i, (v - v' i) ^ 2 :=
  Real.sq_sqrt (by have := Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v - v' i); positivity)

theorem le_dev {r : ℝ} (_hr : 0 ≤ r) : r ≤ dev r S v v' :=
  Real.le_sqrt_of_sq_le (by
    have := Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v - v' i); nlinarith [sq_nonneg (v - S)])

theorem abs_sub_le_dev : |v - S| ≤ dev r S v v' := by
  refine Real.abs_le_sqrt ?_
  have := Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v - v' i)
  nlinarith [sq_nonneg r]

theorem sum_sq_le_dev_sq : ∑ i, (v - v' i) ^ 2 ≤ dev r S v v' ^ 2 := by
  rw [dev_sq]; nlinarith [sq_nonneg r, sq_nonneg (v - S)]

theorem abs_sub_le_dev' (i : ι) : |v - v' i| ≤ dev r S v v' := by
  refine Real.abs_le_sqrt ?_
  have h1 : (v - v' i) ^ 2 ≤ ∑ i, (v - v' i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (v - v' i) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg r, sq_nonneg (v - S)]

/-- Cauchy–Schwarz for `n^{-1/2} ∑ |a_i|`. -/
theorem sum_abs_le_sqrt_mul {a : ι → ℝ} {ρ sn : ℝ} (hρ : 0 ≤ ρ) (hsn : 0 < sn) (hcard : (Fintype.card ι : ℝ) = sn * sn)
    (h : ∑ i, a i ^ 2 ≤ ρ ^ 2) : ∑ i, |a i| ≤ sn * ρ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => |a i|)
  simp only [sq_abs, card_univ, hcard] at h1
  calc (∑ i, |a i|) ^ 2 ≤ sn * sn * ∑ i, a i ^ 2 := h1
    _ ≤ sn * sn * ρ ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (sn * ρ) ^ 2 := by ring

end

section
variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]

/-- Bias–variance decomposition. -/
theorem integral_sq_shift {f : Ω → ℝ} (hf : BM f) {a : ℝ} (ha : ∫ ω, f ω ∂Q = a) (b : ℝ) :
    ∫ ω, (f ω - b) ^ 2 ∂Q = ∫ ω, (f ω - a) ^ 2 ∂Q + (a - b) ^ 2 := by
  have h : ∀ ω, (f ω - b) ^ 2 = (f ω - a) ^ 2 + (2 * (a - b) * (f ω - a) + (a - b) ^ 2) := fun ω => by ring
  simp only [h]
  rw [integral_add ((hf.sub (BM.const a)).pow 2).integrable (((hf.sub (BM.const a)).const_mul _).add (BM.const _)).integrable,
    integral_add ((hf.sub (BM.const a)).const_mul _).integrable (BM.const _).integrable, integral_const_mul,
    integral_sub hf.integrable (BM.const a).integrable, ha]
  simp

variable {ι : Type*} [Fintype ι] {v : Ω → ℝ} {v' : ι → Ω → ℝ} {m : ℝ} {m' : ι → ℝ} {r S ς : ℝ}

theorem bm_dev (hv : BM v) (hv' : ∀ i, BM (v' i)) (r S : ℝ) : BM fun ω => dev r S (v ω) fun i => v' i ω :=
  bm_sqrt (((BM.const _).add ((hv.sub (BM.const _)).pow 2)).add (BM.sum _ fun i _ => (hv.sub (hv' i)).pow 2))

/-- Conditional second moment of the combined deviation. -/
theorem integral_dev_sq_le (hv : BM v) (hv' : ∀ i, BM (v' i)) (hm : ∫ ω, v ω ∂Q = m) (hm' : ∀ i, ∫ ω, v' i ω ∂Q = m' i)
    (hr : 0 ≤ r) (hrς : r ≤ ς) (h1 : ∫ ω, (v ω - m) ^ 2 ∂Q ≤ ς ^ 2)
    (h2 : ∑ i, ∫ ω, (v ω - v' i ω - (m - m' i)) ^ 2 ∂Q ≤ ς ^ 2) (h3 : ∑ i, (m - m' i) ^ 2 ≤ r ^ 2) :
    ∫ ω, dev r S (v ω) (fun i => v' i ω) ^ 2 ∂Q ≤ 4 * ς ^ 2 + (m - S) ^ 2 := by
  have hr2 : r ^ 2 ≤ ς ^ 2 := pow_le_pow_left₀ hr hrς 2
  simp only [dev_sq]
  rw [integral_add ((BM.const _).add ((hv.sub (BM.const _)).pow 2)).integrable (BM.sum _ fun i _ => (hv.sub (hv' i)).pow 2).integrable,
    integral_add (BM.const _).integrable ((hv.sub (BM.const _)).pow 2).integrable, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ => ((hv.sub (hv' i)).pow 2).integrable, integral_sq_shift Q hv hm S]
  have h4 : ∀ i, ∫ ω, (v ω - v' i ω) ^ 2 ∂Q = ∫ ω, (v ω - v' i ω - (m - m' i)) ^ 2 ∂Q + (m - m' i) ^ 2 := fun i => by
    have h5 := integral_sq_shift Q (hv.sub (hv' i)) (a := m - m' i)
      (by rw [integral_sub hv.integrable (hv' i).integrable, hm, hm' i]) 0
    simpa only [sub_zero] using h5
  simp only [h4]
  rw [Finset.sum_add_distrib]
  linarith

/-- The jump term: a dyadic sum over the distance `q` of the statistic to the smoothing interval,
plus the bias. -/
theorem integral_jump_le {R : Ω → ℝ} (hR : BM R) (hR0 : ∀ ω, 0 ≤ R ω) {b q a : ℝ} (hς : 0 < ς)
    (h : ∫ ω, R ω ^ 2 ∂Q ≤ 4 * ς ^ 2 + b ^ 2) (ha : 0 ≤ a) (k : ℕ) :
    ∫ ω, R ω * ind q (a * R ω) ∂Q ≤ ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * (3 * ς) * (if q ≤ 2 ^ j * (a * (3 * ς)) then 1 else 0)
      + 2 * (1 / 2) ^ k * (3 * ς) + 3 * |b| := by
  have hRi : BM fun ω => R ω * ind q (a * R ω) := hR.mul (bm_ind measurable_const (hR.1.const_mul a))
  have h1 : ∫ ω, R ω * ind q (a * R ω) ∂Q ≤ ∫ ω, |R ω| ∂Q := integral_mono hRi.integrable hR.abs.integrable fun ω => by
    show R ω * ind q (a * R ω) ≤ |R ω|
    exact (mul_le_of_le_one_right (hR0 ω) (ind_le_one _ _)).trans (le_abs_self _)
  have h2 : q * ∫ ω, R ω * ind q (a * R ω) ∂Q ≤ a * ∫ ω, R ω ^ 2 ∂Q := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hRi.const_mul q).integrable ((hR.pow 2).const_mul a).integrable fun ω => ?_
    show q * (R ω * ind q (a * R ω)) ≤ a * R ω ^ 2
    have h3 := hR0 ω
    unfold ind
    split_ifs with h4
    · nlinarith
    · rw [mul_zero, mul_zero]; positivity
  have hS : 0 ≤ ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * (3 * ς) * (if q ≤ 2 ^ j * (a * (3 * ς)) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  rcases le_total |b| ς with hb | hb
  · have h3 : ∫ ω, R ω ^ 2 ∂Q ≤ (3 * ς) ^ 2 := by
      have : b ^ 2 ≤ ς ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith [sq_nonneg ς]
    have h4 := integral_abs_le_of_sq Q hR (by positivity : 0 < 3 * ς) h3
    have h5 := dyadic_bound (by positivity : 0 ≤ 3 * ς) ha (h1.trans h4) (h2.trans (mul_le_mul_of_nonneg_left h3 ha)) k
    linarith [abs_nonneg b]
  · have hb0 : 0 < |b| := hς.trans_le hb
    have h3 : ∫ ω, R ω ^ 2 ∂Q ≤ (3 * |b|) ^ 2 := by
      have h4 : ς ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ hς.le hb 2
      have h5 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith [sq_nonneg b]
    have h4 := integral_abs_le_of_sq Q hR (by positivity : 0 < 3 * |b|) h3
    have h5 : 0 ≤ 2 * (1 / 2 : ℝ) ^ k * (3 * ς) := by positivity
    linarith

end

/-- The number of dyadic layers. -/
theorem exists_layers {ς ℓ : ℝ} (hς : 0 < ς) (hℓ : 1 ≤ ℓ) (h : Real.log (1 / ς) ≤ ℓ ^ 2) :
    ∃ k : ℕ, (k : ℝ) ≤ 3 * ℓ ^ 2 ∧ (1 / 2 : ℝ) ^ k ≤ ς := by
  refine ⟨⌈2 * ℓ ^ 2⌉₊, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ℓ ^ 2)).le
    nlinarith
  · set k := ⌈2 * ℓ ^ 2⌉₊ with hk
    have h1 : 2 * ℓ ^ 2 ≤ k := Nat.le_ceil _
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log (1 / ς) ≤ Real.log (2 ^ k) := by
      rw [Real.log_pow]
      have h4 : (k : ℝ) * (1 / 2) ≤ k * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h4 : 1 / ς ≤ 2 ^ k := (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
    rw [one_div, inv_pow]
    exact inv_le_of_inv_le₀ hς (by rwa [one_div] at h4)

end CVNet.AnyLearner
