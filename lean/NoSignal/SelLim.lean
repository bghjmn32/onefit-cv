import NoSignal.SelVar
import NoSignal.Binom

/-! Limits for symmetric label-using rules. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory Filter Topology

section one
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}
variable (hν : SymLaw ν) (hT : SelRule fold ν T)
include hν hT

/-- the averaged covariance is at most the combinatorial constant -/
lemma qbar_le [Nontrivial κ] {k b : ℕ} (hb : 1 ≤ b) (hK : Fintype.card κ = k + 2)
    (hcard : ∀ l, #{i | fold i = l} = b) : qbar fold T ν ≤ muB k b := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hL0 : (0:ℝ) < (((k + 1) * b : ℕ) : ℝ) := by
    have : 0 < (k + 1) * b := by positivity
    exact_mod_cast this
  have hne : Nonempty ι := by
    obtain ⟨l⟩ : Nonempty κ := inferInstance
    have : 0 < #{i | fold i = l} := by rw [hcard]; omega
    obtain ⟨j, _⟩ := card_pos.1 this
    exact ⟨j⟩
  have hn0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold qbar
  rw [div_le_iff₀ hn0]
  calc _ ≤ ∑ i : ι, muB k b := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨j0, hj0⟩ := exists_other hν hT hcard hb i
        have hc := (card_training hν hT hK hcard (l := fold i) (l' := fold j0) hj0).1
        calc _ ≤ ∑ j, if fold i = fold j then 0 else muB k b / (((k + 1) * b : ℕ) : ℝ) := by
              refine sum_le_sum fun j _ => ?_
              split_ifs with hf
              · exact le_rfl
              · rw [le_div_iff₀ hL0, mul_comm]
                exact cov_le_muB hν hT hb hK hcard hf
          _ = #{j | fold j ≠ fold i} * (muB k b / (((k + 1) * b : ℕ) : ℝ)) := by
              rw [← nsmul_eq_mul, ← sum_const, sum_filter]
              refine sum_congr rfl fun j _ => ?_
              by_cases hf : fold i = fold j
              · rw [ite_eq_left hf, ite_eq_right (by rw [hf]; exact fun h => h rfl)]
              · rw [ite_eq_right hf, ite_eq_left fun h => hf h.symm]
          _ = muB k b := by rw [hc]; field_simp
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- truncation: a uniform tail bound gives the smallness condition -/
lemma tailBd_of_tail {p : ℕ} (hp : 1 ≤ p) {R ε τ : ℝ} (_hR : 0 ≤ R) (hτ : 0 ≤ τ)
    (htail : ∀ k, ∫ w, (if R < |T k w| then T k w ^ 2 else 0) ∂colLaw ι ν ≤ ε)
    (h : (∫ x, x ^ 4 ∂ν) * R ^ 2 / p + 4 * ε ≤ τ ^ 2) : TailBd fold ν T p τ := by
  refine ⟨hτ, fun i u => ?_⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hs : √(p:ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  set α := u / √(p:ℝ) with hα
  have hα2 : α ^ 2 = u ^ 2 / p := by rw [hα, div_pow, hs]
  set g : (ι → ℝ) → ℝ := fun w => if R < |T (fold i) w| then T (fold i) w ^ 2 else 0 with hg
  have hTm := hT.meas (fold i)
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const hTm.abs) (hTm.pow_const 2) measurable_const
  have hgi : Integrable g (colLaw ι ν) := by
    refine (hT.sq (fold i)).mono' hgm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    simp only [hg]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rw [norm_zero]; exact sq_nonneg _
  have hm : Measurable fun z : ℝ => mm (α * z) := measurable_mm.comp (measurable_id.const_mul α)
  have e := int_Ac hT i hm
  rw [e]
  have i1 : Integrable (fun q : (ι → ℝ) × ℝ => α ^ 4 * R ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 4))
      ((colLaw ι ν).prod ν) := ((hT.sq (fold i)).mul_prod hν.fourth).const_mul _
  have i2 : Integrable (fun q : (ι → ℝ) × ℝ => 4 * α ^ 2 * (g q.1 * q.2 ^ 2))
      ((colLaw ι ν).prod ν) := (hgi.mul_prod (integrable_id_sq hν)).const_mul _
  have hpt : ∀ q : (ι → ℝ) × ℝ, mm (α * (q.2 * T (fold i) q.1)) ≤
      α ^ 4 * R ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 4) + 4 * α ^ 2 * (g q.1 * q.2 ^ 2) := by
    intro q
    simp only [hg]
    split_ifs with hlt
    · have h0 : 0 ≤ α ^ 4 * R ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 4) := by positivity
      calc _ ≤ 4 * (α * (q.2 * T (fold i) q.1)) ^ 2 := mm_le_sq _
        _ = 4 * α ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 2) := by ring
        _ ≤ _ := by linarith
    · have h1 : T (fold i) q.1 ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hlt) 2
      calc _ ≤ (α * (q.2 * T (fold i) q.1)) ^ 4 := mm_le_four _
        _ = α ^ 4 * (T (fold i) q.1 ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 4)) := by ring
        _ ≤ α ^ 4 * (R ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 4)) := by gcongr
        _ = _ := by ring
  have h1 : ∫ q : (ι → ℝ) × ℝ, mm (α * (q.2 * T (fold i) q.1)) ∂((colLaw ι ν).prod ν) ≤
      α ^ 4 * R ^ 2 * (∫ x, x ^ 4 ∂ν) + 4 * α ^ 2 * ε := by
    calc _ ≤ ∫ q : (ι → ℝ) × ℝ, (α ^ 4 * R ^ 2 * (T (fold i) q.1 ^ 2 * q.2 ^ 4) +
          4 * α ^ 2 * (g q.1 * q.2 ^ 2)) ∂((colLaw ι ν).prod ν) :=
          integral_mono_of_nonneg (ae_of_all _ fun q => mm_nonneg _) (i1.add i2) (ae_of_all _ hpt)
      _ = α ^ 4 * R ^ 2 * (∫ x, x ^ 4 ∂ν) + 4 * α ^ 2 * ∫ w, g w ∂colLaw ι ν := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
            integral_prod_mul (fun w => T (fold i) w ^ 2) (fun x : ℝ => x ^ 4),
            integral_prod_mul g (fun x : ℝ => x ^ 2), hT.one, hν.var]
          ring
      _ ≤ _ := by have := htail (fold i); gcongr
  have hM : 0 ≤ ∫ x, x ^ 4 ∂ν := integral_nonneg fun x => by positivity
  have hu := abs_nonneg u
  have hU : u ^ 2 ≤ (1 + |u|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ hu (by linarith) 2
  have hU1 : 1 ≤ (1 + |u|) ^ 2 := one_le_pow₀ (by linarith)
  have hε : 0 ≤ ε := le_trans (integral_nonneg fun w => by
    show 0 ≤ (if R < |T (fold i) w| then T (fold i) w ^ 2 else 0)
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl) (htail (fold i))
  calc _ ≤ (p:ℝ) * (α ^ 4 * R ^ 2 * (∫ x, x ^ 4 ∂ν) + 4 * α ^ 2 * ε) :=
        mul_le_mul_of_nonneg_left h1 hp0.le
    _ = u ^ 2 * (u ^ 2 * ((∫ x, x ^ 4 ∂ν) * R ^ 2 / p) + 1 * (4 * ε)) := by
        have : α ^ 4 = (α ^ 2) ^ 2 := by ring
        rw [this, hα2]; field_simp
    _ ≤ u ^ 2 * ((1 + |u|) ^ 2 * ((∫ x, x ^ 4 ∂ν) * R ^ 2 / p) + (1 + |u|) ^ 2 * (4 * ε)) := by
        gcongr
    _ = u ^ 2 * (1 + |u|) ^ 2 * ((∫ x, x ^ 4 ∂ν) * R ^ 2 / p + 4 * ε) := by ring
    _ ≤ u ^ 2 * (1 + |u|) ^ 2 * τ ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring

end one

/-- the explicit error is small when `E` is small and `δ` is chosen well -/
lemma exists_delta (K : ℝ) {e : ℝ} (he : 0 < e) : ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
    ∀ E : ℝ, 0 ≤ E → E < η → (1 + K) * (Smo E δ + 2 * √(Smo E δ)) + K * Xer E δ < e := by
  have h0 : Tendsto (fun δ : ℝ => (1 + K) * (Smo 0 δ + 2 * √(Smo 0 δ)) + K * Xer 0 δ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun δ : ℝ => (1 + K) * (δ / 2 * (√(2 * Real.pi)) +
        2 * √(δ / 2 * (√(2 * Real.pi)))) + K * (δ * (4 * √(2 * Real.pi)) / Real.pi ^ 2) := by
      fun_prop
    have h1 := hc.tendsto 0
    simp only [zero_div, zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h1
    refine h1.congr fun δ => ?_
    unfold Smo Xer
    simp only [zero_mul, add_zero, zero_add]
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), (1 + K) * (Smo 0 δ + 2 * √(Smo 0 δ)) + K * Xer 0 δ < e :=
    (h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds he)
  obtain ⟨δ, hδe, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  have hc : Continuous fun E : ℝ => (1 + K) * (Smo E δ + 2 * √(Smo E δ)) + K * Xer E δ := by
    unfold Smo Xer; fun_prop
  have h2 := (hc.tendsto 0).eventually (gt_mem_nhds hδe)
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨η, hη, fun E hE hEη => h3 ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hE]; exact hEη

section limit
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **limit theorem**: at every symmetric rule the variance factor is `1 + (2/π) q̄` -/
theorem selection_limit {k : ℕ} (hK : Fintype.card κ = k + 2)
    {ι : ℕ → Type*} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (fold : ∀ t, ι t → κ) (b p : ℕ → ℕ) (hcard : ∀ t l, #{i | fold t i = l} = b t)
    (hb : Tendsto b atTop atTop) (hp : Tendsto p atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : SymLaw ν)
    (T : ∀ t, κ → (ι t → ℝ) → ℝ) (hT : ∀ t, SelRule (fold t) ν (T t))
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t l,
      ∫ w, (if R < |T t l w| then T t l w ^ 2 else 0) ∂colLaw (ι t) ν ≤ ε) :
    Tendsto (fun t => v4 (fold t) (T t) ν (p t) - 1 - 2 / Real.pi * qbar (fold t) (T t) ν)
      atTop (𝓝 0) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [Metric.tendsto_atTop']
  intro e he
  obtain ⟨δ, hδ, η, hη, hE⟩ := exists_delta (Fintype.card κ : ℝ) he
  set τ : ℝ := min 1 (η / 50) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτ2 : τ ≤ η / 50 := min_le_right _ _
  obtain ⟨R0, hR0⟩ := hUI (τ ^ 2 / 8) (by positivity)
  set R := max R0 0 with hR
  have hR1 : ∀ t l, ∫ w, (if R < |T t l w| then T t l w ^ 2 else 0) ∂colLaw (ι t) ν ≤ τ ^ 2 / 8 := by
    intro t l
    refine le_trans ?_ (hR0 t l)
    have hTm := (hT t).meas l
    refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) ?_ (ae_of_all _ fun w => ?_)
    · show 0 ≤ (if R < |T t l w| then T t l w ^ 2 else 0)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    · refine ((hT t).sq l).mono' (Measurable.ite (measurableSet_lt measurable_const hTm.abs)
        (hTm.pow_const 2) measurable_const).aestronglyMeasurable (ae_of_all _ fun w => ?_)
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [norm_zero]; exact sq_nonneg _
    · show (if R < |T t l w| then T t l w ^ 2 else 0) ≤ (if R0 < |T t l w| then T t l w ^ 2 else 0)
      by_cases h : R < |T t l w|
      · rw [ite_eq_left h, ite_eq_left (lt_of_le_of_lt (le_max_left _ _) h)]
      · rw [ite_eq_right h]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
  have hpr : Tendsto (fun t => (p t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hbr : Tendsto (fun t => (b t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have l1 : Tendsto (fun t => (∫ x, x ^ 4 ∂ν) * R ^ 2 / (p t : ℝ)) atTop (𝓝 0) :=
    hpr.const_div_atTop _
  have l2 : Tendsto (fun t => 1 / (b t : ℝ)) atTop (𝓝 0) := hbr.const_div_atTop _
  have l3 : Tendsto (fun t => 1 / (p t : ℝ)) atTop (𝓝 0) := hpr.const_div_atTop _
  have ev := ((l1.eventually (gt_mem_nhds (by positivity : 0 < τ ^ 2 / 2))).and
    ((l2.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).and
    ((l3.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).and
    ((hb.eventually_ge_atTop 1).and (hp.eventually_ge_atTop 1)))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hN t ht.le
  have htb : TailBd (fold t) ν (T t) (p t) τ :=
    tailBd_of_tail hν (hT t) a5 (le_max_right _ _) hτ0.le (hR1 t) (by linarith)
  have hEs : Esel τ (b t) (p t) < η := by
    unfold Esel
    have : τ ^ 2 ≤ τ := by nlinarith
    linarith
  rw [Real.dist_eq, sub_zero]
  exact (selection_variance_bound hν (hT t) (hcard t) a5 htb a4 hδ).trans_lt
    (hE _ (Esel_nonneg hτ0.le _ _) hEs)

/-- **upper bound over all symmetric rules** -/
theorem selection_upper {k : ℕ} (hK : Fintype.card κ = k + 2)
    {ι : ℕ → Type*} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (fold : ∀ t, ι t → κ) (b p : ℕ → ℕ) (hcard : ∀ t l, #{i | fold t i = l} = b t)
    (hb : Tendsto b atTop atTop) (hp : Tendsto p atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : SymLaw ν)
    (T : ∀ t, κ → (ι t → ℝ) → ℝ) (hT : ∀ t, SelRule (fold t) ν (T t))
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t l,
      ∫ w, (if R < |T t l w| then T t l w ^ 2 else 0) ∂colLaw (ι t) ν ≤ ε) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in atTop, v4 (fold t) (T t) ν (p t) ≤ 1 + 2 / Real.pi * muLim k + e := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have h1 := selection_limit hK fold b p hcard hb hp hν T hT hUI
  have h2 : Tendsto (fun t => 2 / Real.pi * muB k (b t)) atTop (𝓝 (2 / Real.pi * muLim k)) :=
    ((tendsto_muB k).comp hb).const_mul _
  have hpi := Real.pi_pos
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos he)),
    h2.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he))),
    hb.eventually_ge_atTop 1] with t a1 a2 a3
  have h3 := mul_le_mul_of_nonneg_left (qbar_le hν (hT t) a3 hK (hcard t))
    (by positivity : 0 ≤ 2 / Real.pi)
  linarith

end limit

end NoSignal
