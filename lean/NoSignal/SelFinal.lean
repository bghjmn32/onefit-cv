import NoSignal.SelModel

/-! The selection theorem with every definition unfolded. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory Filter Topology

/-- **Upper bound for rules that use the labels, every definition unfolded.**

`K ≥ 2` folds of `b t` points each, `n t` points in total, `p t` features; `b t → ∞`, `p t → ∞`,
no condition on `p t / n t`.  Feature entries are independent with a symmetric law `ν` of variance
one and finite fourth moment; labels are independent fair signs, independent of the features.  For
fold `l`, feature `a` gets the weight `T t l (y · X a)`, a symmetric function of the label-signed
training entries (coordinates outside fold `l`) whose square, divided by its mean `m t l`, is
uniformly integrable.  The prediction at point `i` is the sign of `f`; a zero score is counted as
half an error; `R` is the error rate, `V` its variance over features and labels.  `q` is the average
over ordered pairs of points in different folds of `L` times the correlation of one-feature signed
contributions (`L = n - b`), written as `(1/n) Σ_i Σ_j`. -/
theorem selection_spelled (K : ℕ) (hK : 2 ≤ K) (b p n : ℕ → ℕ)
    (hb : Tendsto b atTop atTop) (hp : Tendsto p atTop atTop)
    (fold : ∀ t, Fin (n t) → Fin K) (hfold : ∀ t l, #{i | fold t i = l} = b t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (hfour : Integrable (fun x => x ^ 4) ν)
    (T : ∀ t, Fin K → (Fin (n t) → ℝ) → ℝ) (hTm : ∀ t l, Measurable (T t l))
    (hTtrain : ∀ t l w w', (∀ j, fold t j ≠ l → w j = w' j) → T t l w = T t l w')
    (hTsymm : ∀ t l w x y, fold t x ≠ l → fold t y ≠ l → T t l (w ∘ Equiv.swap x y) = T t l w)
    (hTsq : ∀ t l, Integrable (fun w => T t l w ^ 2) (Measure.pi fun _ => ν))
    (m : ∀ _ : ℕ, Fin K → ℝ) (hm : ∀ t l, m t l = ∫ w, T t l w ^ 2 ∂(Measure.pi fun _ => ν))
    (hmpos : ∀ t l, 0 < m t l)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t l,
      ∫ w, (if B < T t l w ^ 2 / m t l then T t l w ^ 2 / m t l else 0) ∂(Measure.pi fun _ => ν) ≤ ε)
    (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin (n t) → Ω t → ℝ)
    (hym : ∀ t i, Measurable (y t i)) (hyi : ∀ t, iIndepFun (y t) (P t))
    (hyp : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (hyn : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
    (f : ∀ t, (Fin (p t) → Fin (n t) → ℝ) → Ω t → Fin (n t) → ℝ)
    (hf : ∀ t X ω i, f t X ω i = ∑ a, X a i * T t (fold t i) (fun j => y t j ω * X a j))
    (R : ∀ t, (Fin (p t) → Fin (n t) → ℝ) × Ω t → ℝ)
    (hR : ∀ t x, R t x = (∑ i, if 0 < y t i x.2 * f t x.1 x.2 i then (0:ℝ)
      else if y t i x.2 * f t x.1 x.2 i < 0 then 1 else 1 / 2) / n t)
    (μ : ∀ t, Measure ((Fin (p t) → Fin (n t) → ℝ) × Ω t))
    (hμ : ∀ t, μ t = (Measure.pi fun _ => Measure.pi fun _ => ν).prod (P t))
    (V : ℕ → ℝ) (hV : ∀ t, V t = ∫ x, (R t x - 1 / 2) ^ 2 ∂μ t)
    (q : ℕ → ℝ) (hq : ∀ t, q t = (∑ i, ∑ j, if fold t i = fold t j then 0 else
      (∫ w, w i * w j * (T t (fold t i) w * T t (fold t j) w) ∂(Measure.pi fun _ => ν)) /
        (√(m t (fold t i)) * √(m t (fold t j)))) / n t) :
    (∀ᶠ t in atTop, ∫ x, R t x ∂μ t = 1 / 2) ∧
    Tendsto (fun t => 4 * n t * V t - (1 + 2 / Real.pi * q t)) atTop (𝓝 0) ∧
    (∀ᶠ t in atTop, q t ≤ (K - 1 : ℝ) * (((K - 2) * b t).choose (K - 2) : ℝ) /
      (((K - 1) * b t - 1).choose (K - 2) : ℝ)) ∧
    Tendsto (fun t => (K - 1 : ℝ) * (((K - 2) * b t).choose (K - 2) : ℝ) /
      (((K - 1) * b t - 1).choose (K - 2) : ℝ)) atTop
      (𝓝 ((K - 1 : ℝ) * (((K - 2 : ℝ) / (K - 1)) ^ (K - 2)))) ∧
    (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, √(V t) / √(1 / 4 / n t) ≤
      √(1 + 2 / Real.pi * ((K - 1 : ℝ) * ((K - 2 : ℝ) / (K - 1)) ^ (K - 2))) + e) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hν : SymLaw ν := ⟨hsymm, hvar, hfour⟩
  have hy : ∀ t, FairSigns (P t) (y t) := fun t => ⟨hym t, hyi t, hyp t, hyn t⟩
  have hraw : ∀ t, RawRule (fold t) ν (T t) := fun t =>
    ⟨hTm t, hTsq t, fun l => by have := hmpos t l; rwa [hm] at this, hTtrain t, hTsymm t⟩
  have hKc : Fintype.card (Fin (k + 2)) = k + 2 := Fintype.card_fin _
  have : Nontrivial (Fin (k + 2)) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hnT : ∀ t l w, normT ν (T t) l w ^ 2 = T t l w ^ 2 / m t l := by
    intro t l w
    unfold normT
    rw [div_pow, ← hm, Real.sq_sqrt (hmpos t l).le]
  -- uniform integrability in the form used above
  have hUI' : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t l,
      ∫ w, (if B < |normT ν (T t) l w| then normT ν (T t) l w ^ 2 else 0) ∂colLaw (Fin (n t)) ν ≤ ε := by
    intro ε hε
    obtain ⟨B, hB⟩ := hUI ε hε
    refine ⟨√(max B 0), fun t l => le_trans ?_ (hB t l)⟩
    have hTq : Measurable fun w => T t l w ^ 2 / m t l := ((hTm t l).pow_const 2).div_const _
    refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) ?_ (ae_of_all _ fun w => ?_)
    · show 0 ≤ (if √(max B 0) < |normT ν (T t) l w| then normT ν (T t) l w ^ 2 else 0)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    · refine ((hTsq t l).div_const (m t l)).mono' (Measurable.ite
        (measurableSet_lt measurable_const hTq) hTq measurable_const).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      have h0 : 0 ≤ T t l w ^ 2 / m t l := div_nonneg (sq_nonneg _) (hmpos t l).le
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg h0]
      · rw [norm_zero]; exact h0
    · show (if √(max B 0) < |normT ν (T t) l w| then normT ν (T t) l w ^ 2 else 0) ≤
        (if B < T t l w ^ 2 / m t l then T t l w ^ 2 / m t l else 0)
      have h0 : 0 ≤ T t l w ^ 2 / m t l := div_nonneg (sq_nonneg _) (hmpos t l).le
      by_cases h : √(max B 0) < |normT ν (T t) l w|
      · have h1 := Real.lt_sq_of_sqrt_lt h
        rw [sq_abs, hnT] at h1
        rw [ite_eq_left h, ite_eq_left ((le_max_left _ _).trans_lt h1), hnT]
      · rw [ite_eq_right h]
        split_ifs
        · exact h0
        · exact le_rfl
  have hSR := fun t => (hraw t).selRule
  -- identification of `q`
  have hqe : ∀ t, q t = qbar (fold t) (normT ν (T t)) ν := by
    intro t
    rw [hq]
    unfold qbar
    rw [Fintype.card_fin]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [Ac, normT]
      rw [← hm, ← hm]
      ring
  -- identification of `V`
  have hVe : ∀ᶠ t in atTop, ∫ x, R t x ∂μ t = 1 / 2 ∧
      4 * n t * V t = v4 (fold t) (normT ν (T t)) ν (p t) := by
    filter_upwards [hb.eventually_ge_atTop 1, hp.eventually_ge_atTop 1] with t hb1 hp1
    have hne : Nonempty (Fin (n t)) := by
      have : 0 < #{i | fold t i = 0} := by rw [hfold]; omega
      obtain ⟨j, _⟩ := card_pos.1 this
      exact ⟨j⟩
    obtain ⟨h1, h2⟩ := variance_selErr (fold := fold t) hν (hy t) (hraw t) hp1
    have hae : ∀ᵐ x ∂μ t, R t x = selErr (fold t) (T t) x.1 (fun i => y t i x.2) := by
      rw [hμ]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (fair_ae (hy t))] with x hx
      rw [hR]
      unfold selErr
      rw [Fintype.card_fin]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hf]; exact (loss_eq (hx i)).symm
    have hme : ∫ x, R t x ∂μ t = 1 / 2 := by rw [integral_congr_ae hae, hμ]; exact h1
    refine ⟨hme, ?_⟩
    rw [Fintype.card_fin] at h2
    rw [← h2, hV]
    congr 1
    have hms : Measurable fun x : (Fin (p t) → Fin (n t) → ℝ) × Ω t =>
        selErr (fold t) (T t) x.1 (fun i => y t i x.2) := by
      unfold selErr selScore
      refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
      refine measurable_const.sub (Measurable.const_mul ?_ _)
      refine ((hym t i).comp measurable_snd).mul (measurable_sgn.comp
        (Finset.measurable_sum _ fun a _ => ?_))
      have hc : Measurable fun x : (Fin (p t) → Fin (n t) → ℝ) × Ω t =>
          fun j => y t j x.2 * x.1 a j := measurable_pi_iff.2 fun j =>
        ((hym t j).comp measurable_snd).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_fst))
      have hT1 : Measurable fun x : (Fin (p t) → Fin (n t) → ℝ) × Ω t =>
          T t (fold t i) (fun j => y t j x.2 * x.1 a j) := (hTm t _).comp hc
      have hX1 : Measurable fun x : (Fin (p t) → Fin (n t) → ℝ) × Ω t => x.1 a i :=
        (measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_fst)
      exact hX1.mul hT1
    rw [variance_eq_integral hms.aemeasurable, h1, ← hμ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  -- constants
  have hk1 : ((k + 2 : ℕ) : ℝ) - 1 = k + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) - 2 = k := by push_cast; ring
  have hk3 : k + 2 - 2 = k := by omega
  have hk4 : k + 2 - 1 = k + 1 := by omega
  rw [hk1, hk2, hk3, hk4]
  have hlim := selection_limit hKc fold b p hfold hb hp hν (fun t => normT ν (T t)) hSR hUI'
  have hup := fun e he => selection_upper hKc fold b p hfold hb hp hν (fun t => normT ν (T t)) hSR hUI'
    (e := e) he
  refine ⟨hVe.mono fun t ht => ht.1, ?_, ?_, ?_, ?_⟩
  · refine hlim.congr' ?_
    filter_upwards [hVe] with t ht
    rw [ht.2, hqe]; ring
  · filter_upwards [hb.eventually_ge_atTop 1] with t ht
    rw [hqe, ← muB_eq k (b t) ht]
    exact qbar_le hν (hSR t) ht hKc (hfold t)
  · refine (tendsto_muB k).comp hb |>.congr' ?_
    filter_upwards [hb.eventually_ge_atTop 1] with t ht
    exact muB_eq k (b t) ht
  · intro e he
    filter_upwards [hVe, hup (e ^ 2) (by positivity)] with t ht h1
    rw [sqrt_ratio _ _ (Nat.cast_nonneg _), ht.2]
    have hmu : ((k:ℝ) + 1) * ((k:ℝ) / (k + 1)) ^ k = muLim k := rfl
    rw [hmu]
    have h0 : 0 ≤ 1 + 2 / Real.pi * muLim k := by unfold muLim; have := Real.pi_pos; positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    have h2 := Real.sqrt_nonneg (1 + 2 / Real.pi * muLim k)
    have h3 := Real.sq_sqrt h0
    nlinarith [mul_nonneg h2 he.le]

end NoSignal
