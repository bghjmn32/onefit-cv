import CVNet.Variance.EfronStein
/-! # Limits under a dominating function

`DomLim p μ u v`: `u n → v` almost everywhere, with one bound for all `n` that lies in `L^p`. The class is closed under the operations from which the estimates of cross-validation are built, and the
integrals converge for `p = 1`. At the end: cutting a number to `[-n, n]`. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace CVNet
universe u v w

section DomLim
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `u n → v` almost everywhere, with a bound for all `n` that is integrable (`p = 1`) or square integrable (`p = 2`). -/
structure DomLim (p : ENNReal) (μ : Measure X) (u : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  meas : ∀ n, AEStronglyMeasurable (u n) μ
  lim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))
  bound : ∃ g : X → ℝ, MemLp g p μ ∧ ∀ᵐ x ∂μ, ∀ n, |u n x| ≤ g x

namespace DomLim
variable {p : ENNReal} {u u' : ℕ → X → ℝ} {v v' : X → ℝ}

theorem add (h : DomLim p μ u v) (h' : DomLim p μ u' v') : DomLim p μ (fun n x => u n x + u' n x) fun x => v x + v' x where
  meas n := (h.meas n).add (h'.meas n)
  lim := by filter_upwards [h.lim, h'.lim] with x a b using a.add b
  bound := by
    obtain ⟨g, hg, hb⟩ := h.bound
    obtain ⟨g', hg', hb'⟩ := h'.bound
    refine ⟨fun x => g x + g' x, hg.add hg', ?_⟩
    filter_upwards [hb, hb'] with x a b n
    exact (abs_add_le _ _).trans (add_le_add (a n) (b n))

theorem const_mul (c : ℝ) (h : DomLim p μ u v) : DomLim p μ (fun n x => c * u n x) fun x => c * v x where
  meas n := (h.meas n).const_mul c
  lim := by filter_upwards [h.lim] with x a using a.const_mul c
  bound := by
    obtain ⟨g, hg, hb⟩ := h.bound
    refine ⟨fun x => |c| * g x, hg.const_mul _, ?_⟩
    filter_upwards [hb] with x a n
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (a n) (abs_nonneg _)

theorem sub (h : DomLim p μ u v) (h' : DomLim p μ u' v') : DomLim p μ (fun n x => u n x - u' n x) fun x => v x - v' x := by
  have e := h.add (h'.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using e

theorem div_const (h : DomLim p μ u v) (c : ℝ) : DomLim p μ (fun n x => u n x / c) fun x => v x / c := by
  have e := h.const_mul c⁻¹
  simpa only [← div_eq_inv_mul] using e

theorem zero : DomLim p μ (fun _ _ => 0) fun _ => 0 where
  meas _ := aestronglyMeasurable_const
  lim := ae_of_all _ fun _ => tendsto_const_nhds
  bound := ⟨fun _ => 0, MemLp.zero', ae_of_all _ fun _ _ => by simp⟩

theorem sum {I : Type*} (s : Finset I) {u : I → ℕ → X → ℝ} {v : I → X → ℝ} (h : ∀ i ∈ s, DomLim p μ (u i) (v i)) :
    DomLim p μ (fun n x => ∑ i ∈ s, u i n x) fun x => ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mul (h : DomLim 2 μ u v) (h' : DomLim 2 μ u' v') : DomLim 1 μ (fun n x => u n x * u' n x) fun x => v x * v' x where
  meas n := (h.meas n).mul (h'.meas n)
  lim := by filter_upwards [h.lim, h'.lim] with x a b using a.mul b
  bound := by
    obtain ⟨g, hg, hb⟩ := h.bound
    obtain ⟨g', hg', hb'⟩ := h'.bound
    refine ⟨fun x => g x * g' x, memLp_one_iff_integrable.2 (hg.integrable_mul hg'), ?_⟩
    filter_upwards [hb, hb'] with x a b n
    rw [abs_mul]
    exact mul_le_mul (a n) (b n) (abs_nonneg _) ((abs_nonneg _).trans (a n))

theorem sq (h : DomLim 2 μ u v) : DomLim 1 μ (fun n x => u n x ^ 2) fun x => v x ^ 2 := by
  have e := h.mul h
  simpa only [← pow_two] using e

theorem ite (c : Prop) [Decidable c] (h : ¬c → DomLim p μ u v) : DomLim p μ (fun n x => if c then 0 else u n x) fun x => if c then 0 else v x := by
  by_cases hc : c
  · simpa only [ite_eq_left hc] using zero
  · simpa only [ite_eq_right hc] using h hc

theorem comp_fst {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] [SFinite μ] (h : DomLim p μ u v) :
    DomLim p (μ.prod ν) (fun n q => u n q.1) fun q => v q.1 where
  meas n := (h.meas n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  lim := Measure.quasiMeasurePreserving_fst.ae h.lim
  bound := by
    obtain ⟨g, hg, hb⟩ := h.bound
    exact ⟨fun q => g q.1, hg.comp_fst ν, Measure.quasiMeasurePreserving_fst.ae hb⟩

theorem tendsto (h : DomLim 1 μ u v) : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  obtain ⟨g, hg, hb⟩ := h.bound
  exact tendsto_integral_of_dominated_convergence g h.meas (memLp_one_iff_integrable.1 hg) (fun n => by filter_upwards [hb] with x a using a n) h.lim

theorem integrable_seq (h : DomLim 1 μ u v) (n : ℕ) : Integrable (u n) μ := by
  obtain ⟨g, hg, hb⟩ := h.bound
  exact (memLp_one_iff_integrable.1 hg).mono' (h.meas n) (by filter_upwards [hb] with x a using a n)

theorem integrable (h : DomLim 1 μ u v) : Integrable v μ := by
  obtain ⟨g, hg, hb⟩ := h.bound
  refine (memLp_one_iff_integrable.1 hg).mono' (aestronglyMeasurable_of_tendsto_ae atTop h.meas h.lim) ?_
  filter_upwards [hb, h.lim] with x a l
  exact le_of_tendsto l.abs (Eventually.of_forall fun n => a n)

end DomLim
end DomLim

theorem abs_cut_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |max (-M) (min M t)| ≤ |t| :=
  abs_le.2 ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg t]) (neg_abs_le t)),
    max_le (by linarith [abs_nonneg t]) ((min_le_right _ _).trans (le_abs_self t))⟩

theorem tendsto_cut (t : ℝ) : Tendsto (fun n : ℕ => max (-(n : ℝ)) (min (n : ℝ) t)) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
  have h : |t| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [min_eq_right ((le_abs_self t).trans h), max_eq_right (by linarith [neg_abs_le t])]

/-- `|E f| ≤ √(E g²)` when `|f| ≤ |g|`. -/
theorem abs_integral_le_sqrt {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {f g : Z → ℝ} (hf : MemLp f 2 P)
    (hg : Integrable (fun z => g z ^ 2) P) (h : ∀ z, |f z| ≤ |g z|) : |∫ z, f z ∂P| ≤ √(∫ z, g z ^ 2 ∂P) := by
  refine Real.abs_le_sqrt ?_
  have h1 := variance_nonneg f P
  rw [variance_eq_sub hf] at h1
  have h2 : ∫ z, f z ^ 2 ∂P ≤ ∫ z, g z ^ 2 ∂P := integral_mono hf.integrable_sq hg fun z => sq_le_sq.2 (h z)
  simp only [Pi.pow_apply] at h1
  linarith

end CVNet
