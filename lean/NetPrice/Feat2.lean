import NetPrice.Feat
/-! # The score table on the hard side against an explicit Gaussian table -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

section
variable {K b d : ℕ}

/-- Rewriting through fold sums and within-fold deviations: `Y_{(k,i)} = g_k/√b + X'_{(k,i)} -
X̄'_k`. -/
noncomputable def reY (g : Fin K → Fin d → ℝ) (X' : Pt K b → Fin d → ℝ) : Pt K b → Fin d → ℝ :=
  fun p j => (√b)⁻¹ * g p.1 j + (X' p j - (b : ℝ)⁻¹ * ∑ i, X' (p.1, i) j)

lemma measurable_reY :
    Measurable fun q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => reY q.1 q.2 := by
  unfold reY; fun_prop

theorem map_reY (hb : 1 ≤ b) : ((gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map
    (fun q => reY q.1 q.2) = gaussCoord (Pt K b) (Fin d) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h := map_orth (ι := Fin K ⊕ Pt K b) (τ := Pt K b) (κ := Fin d)
    (fun p => Sum.elim (fun k => if k = p.1 then (√b)⁻¹ else 0)
      (fun q => (if q = p then 1 else 0) - (b : ℝ)⁻¹ * if q.1 = p.1 then 1 else 0)) (fun p p' => by
    simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ k : Fin K, (if k = p.1 then (√(b : ℝ))⁻¹ else 0) * (if k = p'.1 then (√(b : ℝ))⁻¹ else 0)
        = (b : ℝ)⁻¹ * if p.1 = p'.1 then 1 else 0 := by
      rw [Finset.sum_eq_single p.1]
      · by_cases h : p.1 = p'.1
        · simp only [h, ite_true, mul_one]; rw [← mul_inv, Real.mul_self_sqrt hb'.le]
        · simp [h]
      · intro k _ hk; simp [hk]
      · simp
    have e2 : ∑ q : Pt K b, (if q.1 = p.1 then (1 : ℝ) else 0) * (if q.1 = p'.1 then 1 else 0)
        = b * if p.1 = p'.1 then 1 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · by_cases h : p.1 = p'.1 <;> simp [h]
      · intro k _ hk; simp [hk]
      · simp
    have e3 : ∀ r s : Pt K b, ∑ q : Pt K b, (if q = r then (1 : ℝ) else 0) * (if q.1 = s.1 then 1 else 0)
        = if r.1 = s.1 then 1 else 0 := by
      intro r s; rw [Finset.sum_eq_single r]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    have e4 : ∑ q : Pt K b, (if q = p then (1 : ℝ) else 0) * (if q = p' then 1 else 0) = if p = p' then 1 else 0 := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    have e5 : ∑ q : Pt K b, ((if q = p then (1 : ℝ) else 0) - (b : ℝ)⁻¹ * if q.1 = p.1 then 1 else 0)
          * ((if q = p' then 1 else 0) - (b : ℝ)⁻¹ * if q.1 = p'.1 then 1 else 0)
        = (∑ q : Pt K b, (if q = p then (1 : ℝ) else 0) * (if q = p' then 1 else 0))
          - (b : ℝ)⁻¹ * (∑ q : Pt K b, (if q = p then (1 : ℝ) else 0) * (if q.1 = p'.1 then 1 else 0))
          - (b : ℝ)⁻¹ * (∑ q : Pt K b, (if q = p' then (1 : ℝ) else 0) * (if q.1 = p.1 then 1 else 0))
          + (b : ℝ)⁻¹ * ((b : ℝ)⁻¹ * ∑ q : Pt K b, (if q.1 = p.1 then (1 : ℝ) else 0) * (if q.1 = p'.1 then 1 else 0)) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e5, e4, e3, e3, e2]
    simp only [eq_comm (a := p'.1) (b := p.1)]
    field_simp; ring)
  have hs : (gaussCoord (Fin K ⊕ Pt K b) (Fin d)).map (fun G => ((fun k => G (Sum.inl k)), fun p => G (Sum.inr p)))
      = (gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin K ⊕ Pt K b => gs (Fin d))).map_eq
  rw [← hs, Measure.map_map measurable_reY (by fun_prop), ← h]
  congr 1
  funext G p j
  simp only [Function.comp, reY, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero]
  congr 2
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [Finset.mul_sum]
  · intro k _ hk; simp [hk]
  · simp

/-- Surrogate for the hard side: `q` collects the pairwise inner products (upper triangle) and
`N` is an independent standard normal. -/
noncomputable def hS (q : Fin K → Fin K → ℝ) (N : Pt K b → ℝ) (p : Pt K b) : ℝ :=
  (√(Lr K b))⁻¹ * ∑ l, (q l p.1 + q p.1 l) + (N p - (b : ℝ)⁻¹ * ∑ i, N (p.1, i))

lemma measurable_hS : Measurable fun q : (Fin K → Fin K → ℝ) × (Pt K b → ℝ) => hS q.1 q.2 := by
  unfold hS; fun_prop

lemma wv_reY (hb : 1 ≤ b) (c : ℝ) (g : Fin K → Fin d → ℝ) (X' : Pt K b → Fin d → ℝ) (k : Fin K) :
    wv c (reY g X') k = fun j => c * (√b * ∑ l ∈ univ.filter (fun l : Fin K => l ≠ k), g l j) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  funext j
  unfold wv
  congr 1
  rw [sum_off k fun a => reY g X' a j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [reY, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : (b : ℝ) * ((√b)⁻¹ * g l j) = √b * g l j := by
    rw [← mul_assoc]; congr 1
    rw [← div_eq_mul_inv, Real.div_sqrt]
  have h2 : (b : ℝ) * ((b : ℝ)⁻¹ * ∑ i, X' (l, i) j) = ∑ i, X' (l, i) j := by field_simp
  rw [h1, h2]; ring

lemma wq_sym_sum (g : Fin K → Fin d → ℝ) (k : Fin K) :
    ∑ l, (wq d g l k + wq d g k l) = (√d)⁻¹ * ∑ l ∈ univ.filter (fun l : Fin K => l ≠ k), dot (g l) (g k) := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold wq
  rcases lt_trichotomy l k with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt, dot_comm (g k) (g l)]

lemma hT_reY (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (g : Fin K → Fin d → ℝ) (X' : Pt K b → Fin d → ℝ) :
    hT (cw K b d) (reY g X') = hS (wq d g) fun p => dot (wv (cw K b d) (reY g X') p.1) (X' p) := by
  have hb' : (0 : ℝ) < √b := Real.sqrt_pos.2 (by exact_mod_cast hb)
  have hd' : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hL := Real.sqrt_pos.2 (Lr_pos hK hb)
  funext p
  unfold hT hS
  set w := wv (cw K b d) (reY g X') p.1 with hw
  have e1 : dot w (reY g X' p) = (√b)⁻¹ * dot w (g p.1) + (dot w (X' p) - (b : ℝ)⁻¹ * ∑ i, dot w (X' (p.1, i))) := by
    have : reY g X' p = fun j => (√b)⁻¹ * g p.1 j + (X' p j + (-(b : ℝ)⁻¹) * ∑ i, X' (p.1, i) j) := by
      funext j; unfold reY; ring
    rw [this, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_sum_right]; ring
  rw [e1, wq_sym_sum]
  congr 1
  rw [hw, wv_reY hb]
  have e2 : dot (fun j => cw K b d * (√b * ∑ l ∈ univ.filter (fun l : Fin K => l ≠ p.1), g l j)) (g p.1)
      = cw K b d * (√b * ∑ l ∈ univ.filter (fun l : Fin K => l ≠ p.1), dot (g l) (g p.1)) := by
    rw [dot_smul_left, dot_smul_left, dot_sum_left]
  rw [e2, cw]; field_simp

/-- Fold weights expressed through the fold sums. -/
noncomputable def wg (K b d : ℕ) (g : Fin K → Fin d → ℝ) (k : Fin K) : Fin d → ℝ := fun j =>
  cw K b d * (√b * ∑ l ∈ univ.filter (fun l : Fin K => l ≠ k), g l j)

lemma measurable_wg (k : Fin K) : Measurable fun g : Fin K → Fin d → ℝ => wg K b d g k := by
  unfold wg; fun_prop

lemma integral_wvg (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) :
    Integrable (fun g : Fin K → Fin d → ℝ => (dot (wg K b d g k) (wg K b d g k) - 1) ^ 2) (gaussCoord (Fin K) (Fin d)) ∧
      ∫ g, (dot (wg K b d g k) (wg K b d g k) - 1) ^ 2 ∂gaussCoord (Fin K) (Fin d) = c4 / d := by
  have hL := Lr_pos hK hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < √b := Real.sqrt_pos.2 hb0
  have hd' : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                                         linarith
  have hKs : 0 < √((K : ℝ) - 1) := Real.sqrt_pos.2 hK1
  refine integral_len _ hd (measurable_wg k) ?_
  have h := map_comb (ι := Fin K) (κ := Fin d) (fun l => if l ≠ k then (√((K : ℝ) - 1))⁻¹ else 0) (by
    have : ∀ l : Fin K, (if l ≠ k then (√((K : ℝ) - 1))⁻¹ else 0) * (if l ≠ k then (√((K : ℝ) - 1))⁻¹ else 0)
        = ((K : ℝ) - 1)⁻¹ * if l ≠ k then (1 : ℝ) else 0 := by
      intro l
      by_cases h : l = k
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, ite_true, mul_one]
        rw [← mul_inv, Real.mul_self_sqrt hK1.le]
    simp only [dot, this]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_ne hK,
      inv_mul_cancel₀ hK1.ne'])
  rw [← h]
  congr 1
  funext g j
  simp only [wg, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, cw, Lr, Real.sqrt_mul hK1.le]
  field_simp

/-- Score table once the fold sums are given. -/
noncomputable def hG (q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) (p : Pt K b) : ℝ :=
  dot (wg K b d q.1 p.1) (q.2 p)

lemma measurable_hG : Measurable (hG : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) → Pt K b → ℝ) :=
  Measurable.of_eval fun p =>
    measurable_dot₂ ((measurable_wg p.1).comp measurable_fst) ((measurable_pi_apply p).comp measurable_snd)

lemma map_hT_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) :
    (gaussCoord (Pt K b) (Fin d)).map (hT (cw K b d))
      = ((gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map fun q => hS (wq d q.1) (hG q) := by
  conv_lhs => rw [← map_reY (K := K) (d := d) hb]
  rw [Measure.map_map (measurable_hT _) measurable_reY]
  congr 1
  funext q
  rw [Function.comp_apply, hT_reY hK hb hd]
  congr 1
  funext p
  exact congrArg (fun w => dot w (q.2 p)) (wv_reY hb _ _ _ _)

lemma hG_mk (g : Fin K → Fin d → ℝ) (X : Pt K b → Fin d → ℝ) :
    hG (g, X) = fun p : Pt K b => dot (wg K b d g p.1) (X p) := rfl

attribute [local irreducible] dot wq up wg hG hS

lemma tvLe_hard1 (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) :
    TVLe (((gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map fun q => hS (wq d q.1) (hG q))
      (((gaussCoord (Fin K) (Fin d)).prod (gs (Pt K b))).map fun q => hS (wq d q.1) q.2)
      (√(2 * ((K : ℝ) * b * (c4 / d)))) := by
  obtain ⟨h1, h2⟩ := integral_fold_sum (b := b) (gaussCoord (Fin K) (Fin d))
    (f := fun k g => (dot (wg K b d g k) (wg K b d g k) - 1) ^ 2)
    (fun k => (integral_wvg hK hb hd k).1) (fun k => (integral_wvg hK hb hd k).2) fun k g => sq_nonneg _
  have mq : Measurable fun q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => wq d q.1 :=
    (measurable_wq d).comp measurable_fst
  have mq' : Measurable fun q : (Fin K → Fin d → ℝ) × (Pt K b → ℝ) => wq d q.1 :=
    (measurable_wq d).comp measurable_fst
  have mF : Measurable fun q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => hS (wq d q.1) (hG q) :=
    measurable_hS.comp (mq.prodMk measurable_hG)
  have mF' : Measurable fun q : (Fin K → Fin d → ℝ) × (Pt K b → ℝ) => hS (wq d q.1) q.2 :=
    measurable_hS.comp (mq'.prodMk measurable_snd)
  have h4 : ∀ g : Fin K → Fin d → ℝ,
      TVLe ((gaussCoord (Pt K b) (Fin d)).map fun X => hS (wq d g) (hG (g, X)))
        ((gs (Pt K b)).map fun N => hS (wq d g) N)
        (√(2 * ∑ p : Pt K b, (dot (wg K b d g p.1) (wg K b d g p.1) - 1) ^ 2)) := by
    intro g
    have h3 := tvLe_rowdot fun p : Pt K b => wg K b d g p.1
    have mA : Measurable fun N : Pt K b → ℝ => hS (wq d g) N := measurable_hS.comp measurable_prodMk_left
    have mB : Measurable fun (X : Pt K b → Fin d → ℝ) (p : Pt K b) => dot (wg K b d g p.1) (X p) :=
      Measurable.of_eval fun p => (measurable_dot _).comp (measurable_pi_apply p)
    have h4 := h3.map mA
    rw [Measure.map_map mA mB] at h4
    simp only [hG_mk]
    exact h4
  have b1 := tvLe_kernel (gaussCoord (Fin K) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) mF mF' h1 h4
  exact b1.mono h2

lemma tvLe_hard2 (hd : 0 < d) :
    TVLe (((gaussCoord (Fin K) (Fin d)).prod (gs (Pt K b))).map fun q => hS (wq d q.1) q.2)
      (((gaussCoord (Fin K) (Fin K)).prod (gs (Pt K b))).map fun q => hS (up q.1) q.2) (wErr d K) := by
  have iw : IsProbabilityMeasure ((gaussCoord (Fin K) (Fin d)).map (wq d)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_wq d).aemeasurable).2 inferInstance
  have iu : IsProbabilityMeasure ((gaussCoord (Fin K) (Fin K)).map up) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).2 inferInstance
  have b2 := ((tvLe_wish d hd K).prod_right (gs (Pt K b))).map (measurable_hS (K := K) (b := b))
  have e1 : ((gaussCoord (Fin K) (Fin d)).map (wq d)).prod (gs (Pt K b))
      = ((gaussCoord (Fin K) (Fin d)).prod (gs (Pt K b))).map (Prod.map (wq d) id) := by
    rw [← Measure.map_prod_map _ _ (measurable_wq d) measurable_id, Measure.map_id]
  have e2 : ((gaussCoord (Fin K) (Fin K)).map up).prod (gs (Pt K b))
      = ((gaussCoord (Fin K) (Fin K)).prod (gs (Pt K b))).map (Prod.map up id) := by
    rw [← Measure.map_prod_map _ _ measurable_up measurable_id, Measure.map_id]
  rw [e1, e2, Measure.map_map measurable_hS ((measurable_wq d).prodMap measurable_id),
    Measure.map_map measurable_hS (measurable_up.prodMap measurable_id)] at b2
  exact b2

theorem tvLe_hardT (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) :
    TVLe ((gaussCoord (Pt K b) (Fin d)).map (hT (cw K b d)))
      (((gaussCoord (Fin K) (Fin K)).prod (gs (Pt K b))).map fun q => hS (up q.1) q.2)
      (√(2 * ((K : ℝ) * b * (c4 / d))) + wErr d K) := by
  rw [map_hT_eq hK hb hd]
  exact (tvLe_hard1 hK hb hd).trans (tvLe_hard2 hd)

end
end NetPrice
