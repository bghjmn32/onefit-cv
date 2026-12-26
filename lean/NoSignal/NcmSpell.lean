import NoSignal.NcmFinal
import NoSignal.Final

/-! The nearest class mean theorem with every definition unfolded. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology
open PriceOfTable (gaussCoord)

section classes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma class_sum_pos {S : Finset ι} {v : ι → ℝ} (hv : ∀ j, v j = 1 ∨ v j = -1) (c : ι → ℝ) :
    ∑ j ∈ S, (1 + v j) / 2 * c j = ∑ j ∈ S with v j = 1, c j := by
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases hv j with h | h
  · rw [h, ite_eq_left rfl]; norm_num
  · rw [h, ite_eq_right (by norm_num)]; norm_num

lemma class_sum_neg {S : Finset ι} {v : ι → ℝ} (hv : ∀ j, v j = 1 ∨ v j = -1) (c : ι → ℝ) :
    ∑ j ∈ S, (1 - v j) / 2 * c j = ∑ j ∈ S with v j = -1, c j := by
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases hv j with h | h
  · rw [h, ite_eq_right (by norm_num)]; norm_num
  · rw [h, ite_eq_left rfl]; norm_num

lemma class_card_pos {S : Finset ι} {v : ι → ℝ} (hv : ∀ j, v j = 1 ∨ v j = -1) :
    ∑ j ∈ S, (1 + v j) / 2 = #{j ∈ S | v j = 1} := by
  have h := class_sum_pos (S := S) hv fun _ => (1:ℝ)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  exact h

lemma class_card_neg {S : Finset ι} {v : ι → ℝ} (hv : ∀ j, v j = 1 ∨ v j = -1) :
    ∑ j ∈ S, (1 - v j) / 2 = #{j ∈ S | v j = -1} := by
  have h := class_sum_neg (S := S) hv fun _ => (1:ℝ)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  exact h

end classes

section meas
variable {ι : Type*} [Fintype ι] {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {F : A → ι → (ι → ℝ) → ℝ} {y : ι → Ω → ℝ}

lemma measurable_errOf_gen (hFm : ∀ i, Measurable fun q : A × (ι → ℝ) => F q.1 i q.2)
    (hm : ∀ i, Measurable (y i)) :
    Measurable fun q : A × Ω => errOf (F q.1) (fun i => y i q.2) := by
  have hy' : Measurable fun q : A × Ω => (q.1, fun i => y i q.2) :=
    measurable_fst.prodMk (Measurable.of_eval fun i => (hm i).comp measurable_snd)
  unfold errOf
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  refine measurable_const.sub (Measurable.const_mul ?_ _)
  exact ((hm i).comp measurable_snd).mul (measurable_sgn.comp ((hFm i).comp hy'))

lemma measurable_errOf_gen' (hFm : ∀ i, Measurable fun q : A × (ι → ℝ) => F q.1 i q.2)
    (hm : ∀ i, Measurable (y i)) (a : A) :
    Measurable fun ω => errOf (F a) (fun i => y i ω) := by
  have h1 : ∀ i, Measurable fun ω => F a i (fun i => y i ω) := by
    intro i
    have h2 : Measurable fun ω => (a, fun i => y i ω) :=
      measurable_const.prodMk (Measurable.of_eval hm)
    exact (hFm i).comp h2
  unfold errOf
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  refine measurable_const.sub (Measurable.const_mul ?_ _)
  exact (hm i).mul (measurable_sgn.comp (h1 i))

end meas

/-- **Nearest class mean, no signal, every definition unfolded.**

`n = K b` points `i = (fold, position)`; features independent standard normal in dimension `p`;
labels independent of each other and of the features, `±1` with probability one half each.
`mp`, `mn` are the means of the points outside the fold of `i` labelled `1` and `-1` (an absent class
has mean `0`); `dp`, `dn` the squared distances of `x_i` to them.  The predicted class is the one
with the nearer mean; an error costs `1`, a tie `1/2`.  `R` is the cross-validated error rate.

If `p → ∞` and `p / n → 0` with `K` fixed, then `4 n Var R → 1 + 2/π`, given the features (in
probability) and jointly, and the standard error is `√(1 + 2/π)` times the binomial one. -/
theorem nearest_class_mean_spelled (K : ℕ) (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb1 : ∀ t, 1 ≤ b t)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (K * b t)) atTop (𝓝 0))
    (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ)
    (hm : ∀ t i, Measurable (y t i)) (hi : ∀ t, iIndepFun (y t) (P t))
    (hpl : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (hmi : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
    (γ : ∀ t, Measure (Fin K × Fin (b t) → Fin (p t) → ℝ))
    (hγ : ∀ t, γ t = Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
    (mp mn : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → Fin K × Fin (b t) → Fin (p t) → ℝ)
    (hmp : ∀ t X ω i a, mp t X ω i a = (∑ j with j.1 ≠ i.1 ∧ y t j ω = 1, X j a) /
      #{j : Fin K × Fin (b t) | j.1 ≠ i.1 ∧ y t j ω = 1})
    (hmn : ∀ t X ω i a, mn t X ω i a = (∑ j with j.1 ≠ i.1 ∧ y t j ω = -1, X j a) /
      #{j : Fin K × Fin (b t) | j.1 ≠ i.1 ∧ y t j ω = -1})
    (dp dn : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → Fin K × Fin (b t) → ℝ)
    (hdp : ∀ t X ω i, dp t X ω i = ∑ a, (X i a - mp t X ω i a) ^ 2)
    (hdn : ∀ t X ω i, dn t X ω i = ∑ a, (X i a - mn t X ω i a) ^ 2)
    (R : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → ℝ)
    (hR : ∀ t X ω, R t X ω = (∑ i, if 0 < y t i ω * (dn t X ω i - dp t X ω i) then (0:ℝ)
      else if y t i ω * (dn t X ω i - dp t X ω i) < 0 then 1 else 1 / 2) / (K * b t)) :
    (∀ t X, ∫ ω, R t X ω ∂P t = 1 / 2) ∧
    (∀ e : ℝ, 0 < e → Tendsto (fun t => (γ t).real
      {X | e ≤ |4 * (K * b t : ℝ) * (∫ ω, (R t X ω - 1 / 2) ^ 2 ∂P t) - (1 + 2 / Real.pi)|})
      atTop (𝓝 0)) ∧
    Tendsto (fun t => 4 * (K * b t : ℝ) *
      ∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t, (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t)))
      atTop (𝓝 (1 + 2 / Real.pi)) ∧
    Tendsto (fun t => √(∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t,
      (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t))) / √(1 / 4 / (K * b t)))
      atTop (𝓝 √(1 + 2 / Real.pi)) := by
  have hy : ∀ t, FairSigns (P t) (y t) := fun t => ⟨hm t, hi t, hpl t, hmi t⟩
  have hγ' : ∀ t, γ t = gaussCoord (Fin K × Fin (b t)) (Fin (p t)) := fun t => hγ t
  have hne : ∀ t, Nonempty (Fin K × Fin (b t)) := fun t =>
    ⟨(⟨0, by omega⟩, ⟨0, by have := hb1 t; omega⟩)⟩
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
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
  have hpb : Tendsto (fun t => (p t : ℝ) / (b t : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => (K:ℝ) / (b t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hb)
    have h2 := hpn.mul h1
    rw [zero_mul] at h2
    refine h2.congr fun t => ?_
    have hbt : (b t : ℝ) ≠ 0 := by
      have := hb1 t
      exact_mod_cast (by omega : b t ≠ 0)
    field_simp
  -- the unfolded error rate is the one of the library
  have hsc : ∀ t X ω, (∀ i, y t i ω = 1 ∨ y t i ω = -1) → ∀ i,
      dn t X ω i - dp t X ω i = ncmRule X i (fun i => y t i ω) := by
    intro t X ω hω i
    unfold ncmRule ncmScore
    rw [hdn, hdp]
    simp_rw [hmp, hmn, class_sum_pos hω, class_sum_neg hω, class_card_pos hω, class_card_neg hω]
    unfold off
    simp_rw [filter_filter]
  have hpt : ∀ t X ω, (∀ i, y t i ω = 1 ∨ y t i ω = -1) →
      R t X ω = errOf (ncmRule X) (fun i => y t i ω) := by
    intro t X ω hω
    rw [hR]
    unfold errOf
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hsc t X ω hω]; exact (loss_eq (hω i)).symm
  have hmj : ∀ t, Measurable fun q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t =>
      errOf (ncmRule q.1) (fun i => y t i q.2) := fun t =>
    measurable_errOf_gen (F := fun X => ncmRule X) (fun i => measurable_ncm_joint i) (hm t)
  have hme : ∀ t (X : Fin K × Fin (b t) → Fin (p t) → ℝ),
      Measurable fun ω => errOf (ncmRule X) (fun i => y t i ω) := fun t X =>
    measurable_errOf_gen' (F := fun X => ncmRule X) (fun i => measurable_ncm_joint i) (hm t) X
  have hmain := nearest_class_mean hK b p hb hp hpb P y hy
  have hmean : ∀ t X, ∫ ω, R t X ω ∂P t = 1 / 2 := by
    intro t X
    have := hne t
    rw [← (variance_errOf (ncmRule_blind X) (hy t)).2.1]
    refine integral_congr_ae ?_
    filter_upwards [fair_ae (hy t)] with ω hω
    exact hpt t X ω hω
  have hvar : ∀ t (X : Fin K × Fin (b t) → Fin (p t) → ℝ), ∫ ω, (R t X ω - 1 / 2) ^ 2 ∂P t =
      variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) := by
    intro t X
    have := hne t
    rw [variance_eq_integral (hme t X).aemeasurable, (variance_errOf (ncmRule_blind X) (hy t)).2.1]
    refine integral_congr_ae ?_
    filter_upwards [fair_ae (hy t)] with ω hω
    rw [hpt t X ω hω]
  have hjoint : Tendsto (fun t => 4 * (K * b t : ℝ) *
      ∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t, (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t)))
      atTop (𝓝 (1 + 2 / Real.pi)) := by
    refine hmain.2.2.congr fun t => ?_
    have := hne t
    rw [hγ', variance_eq_integral (hmj t).aemeasurable,
      (variance_prod_errOf (μ := gaussCoord (Fin K × Fin (b t)) (Fin (p t)))
        (fold := Prod.fst) (F := fun X => ncmRule X) (fun X => ncmRule_blind X)
        (fun i => measurable_ncm_joint i) (hy t)).1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (fair_ae (hy t))] with q hq
    rw [hpt t q.1 q.2 hq]
  refine ⟨hmean, fun e he => ?_, hjoint, ?_⟩
  · refine (hmain.2.1 e he).congr fun t => ?_
    rw [hγ']
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq]
    rw [hvar t X]
  · refine hjoint.sqrt.congr fun t => ?_
    rw [sqrt_ratio _ _ (by positivity)]

end NoSignal
