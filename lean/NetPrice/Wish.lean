import NetPrice.Mom
/-! # Normalised inner products of high-dimensional Gaussian vectors -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable

theorem map_snoc {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) => μ).map (fun G => ((fun l : Fin m => G l.castSucc), G (Fin.last m)))
      = (Measure.pi fun _ : Fin m => μ).prod μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).map_eq
  have h2 := congrArg (fun ν : Measure (α × (Fin m → α)) => ν.map Prod.swap) h
  simp only [Measure.prod_swap] at h2
  rw [← h2, Measure.map_map measurable_swap (MeasurableEquiv.measurable _)]
  congr 1
  funext G
  simp only [Function.comp, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Prod.swap_prod_mk]
  congr 1
  funext l
  simp [Fin.removeNth, Fin.succAbove_last]

theorem map_pair {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {l l' : ι}
    (h : l ≠ l') : (Measure.pi fun _ : ι => μ).map (fun G => (G l, G l')) = μ.prod μ := by
  have hind : iIndepFun (fun (i : ι) (G : ι → α) => G i) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply l).aemeasurable
    (measurable_pi_apply l').aemeasurable).1 (hind.indepFun h)
  have e : ∀ i, (Measure.pi fun _ : ι => μ).map (fun G : ι → α => G i) = μ := fun i =>
    (measurePreserving_eval (fun _ : ι => μ) i).map_eq
  rw [e l, e l'] at h1
  exact h1

theorem map_unzip {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SigmaFinite μ] [SigmaFinite ν] :
    (Measure.pi fun _ : ι => μ.prod ν).map (fun G => ((fun i => (G i).1), fun i => (G i).2))
      = (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν) :=
  (measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => μ) (fun _ => ν)).map_eq

/-- Pairwise normalised inner products, upper triangle only. -/
noncomputable def wq (d : ℕ) {m : ℕ} (G : Fin m → Fin d → ℝ) : Fin m → Fin m → ℝ :=
  fun l k => if l < k then (√d)⁻¹ * dot (G l) (G k) else 0

/-- Keeps the upper triangle. -/
def up {m : ℕ} (Q : Fin m → Fin m → ℝ) : Fin m → Fin m → ℝ := fun l k => if l < k then Q l k else 0

/-- Appends a column to an upper triangular array. -/
def addCol {m : ℕ} (q : Fin m → Fin m → ℝ) (c : Fin m → ℝ) : Fin (m + 1) → Fin (m + 1) → ℝ := fun l k =>
  Fin.lastCases (motive := fun _ => ℝ) (Fin.lastCases (motive := fun _ => ℝ) 0 c l)
    (fun k' => Fin.lastCases (motive := fun _ => ℝ) 0 (fun l' => q l' k') l) k

section
variable {m : ℕ}

lemma measurable_wq (d : ℕ) : Measurable (wq d : (Fin m → Fin d → ℝ) → _) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun k => ?_
  unfold wq
  by_cases h : l < k
  · simp only [h, ite_true]
    exact (measurable_dot₂ (measurable_pi_apply l) (measurable_pi_apply k)).const_mul _
  · simp only [h, ite_false]; exact measurable_const

lemma measurable_up : Measurable (up : (Fin m → Fin m → ℝ) → _) := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun k => ?_
  unfold up
  by_cases h : l < k
  · simp only [h, ite_true]; fun_prop
  · simp only [h, ite_false]; exact measurable_const

lemma measurable_addCol : Measurable fun p : (Fin m → Fin m → ℝ) × (Fin m → ℝ) => addCol p.1 p.2 := by
  refine Measurable.of_eval fun l => Measurable.of_eval fun k => ?_
  unfold addCol
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · refine Fin.lastCases ?_ (fun l' => ?_) l
    · simp only [Fin.lastCases_last]; exact measurable_const
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; fun_prop
  · refine Fin.lastCases ?_ (fun l' => ?_) l
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact measurable_const
    · simp only [Fin.lastCases_castSucc]; fun_prop

lemma wq_eq_addCol (d : ℕ) (G : Fin (m + 1) → Fin d → ℝ) : wq d G
    = addCol (wq d fun l => G l.castSucc) (fun l => (√d)⁻¹ * dot (G l.castSucc) (G (Fin.last m))) := by
  funext l k
  refine Fin.lastCases ?_ (fun k' => ?_) k <;> refine Fin.lastCases ?_ (fun l' => ?_) l
  · simp [wq, addCol]
  · simp [wq, addCol, Fin.castSucc_lt_last]
  · simp [wq, addCol, Fin.le_last]
  · simp [wq, addCol]

lemma up_eq_addCol (Q : Fin (m + 1) → Fin (m + 1) → ℝ) : up Q
    = addCol (up fun l k => Q l.castSucc k.castSucc) (fun l => Q l.castSucc (Fin.last m)) := by
  funext l k
  refine Fin.lastCases ?_ (fun k' => ?_) k <;> refine Fin.lastCases ?_ (fun l' => ?_) l
  · simp [up, addCol]
  · simp [up, addCol, Fin.castSucc_lt_last]
  · simp [up, addCol, Fin.le_last]
  · simp [up, addCol]

lemma map_block : (gaussCoord (Fin (m + 1)) (Fin (m + 1))).map
      (fun Q => ((fun (l k : Fin m) => Q l.castSucc k.castSucc), fun l : Fin m => Q l.castSucc (Fin.last m)))
    = (gaussCoord (Fin m) (Fin m)).prod (gs (Fin m)) := by
  have h1 : (gaussCoord (Fin (m + 1)) (Fin (m + 1))).map (fun Q => fun l : Fin m => Q l.castSucc)
      = gaussCoord (Fin m) (Fin (m + 1)) := by
    have h := congrArg (fun ν : Measure ((Fin m → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) => ν.map Prod.fst)
      (map_snoc (gs (Fin (m + 1))) m)
    rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  have h2 : (gaussCoord (Fin m) (Fin (m + 1))).map (fun Q => fun l : Fin m => ((fun k : Fin m => Q l k.castSucc), Q l (Fin.last m)))
      = Measure.pi fun _ : Fin m => (gs (Fin m)).prod (gaussianReal 0 1) := by
    have h := map_snoc (gaussianReal 0 1) m
    have hm : Measurable (fun x : Fin (m + 1) → ℝ => ((fun k : Fin m => x k.castSucc), x (Fin.last m))) := by fun_prop
    have hs : ∀ _ : Fin m, SigmaFinite ((Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
        (fun x : Fin (m + 1) → ℝ => ((fun k : Fin m => x k.castSucc), x (Fin.last m)))) := fun _ => by
      rw [h]; infer_instance
    unfold gaussCoord
    rw [Measure.pi_map_pi (f := fun (_ : Fin m) (x : Fin (m + 1) → ℝ) => ((fun k : Fin m => x k.castSucc), x (Fin.last m)))
      fun _ => hm.aemeasurable]
    simp only [h]; rfl
  have h3 := map_unzip (ι := Fin m) (gs (Fin m)) (gaussianReal 0 1)
  have e : (gaussCoord (Fin m) (Fin m)).prod (gs (Fin m))
      = (Measure.pi fun _ : Fin m => gs (Fin m)).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1) := rfl
  rw [e, ← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma gramErr_eq (d : ℕ) (G : Fin m → Fin d → ℝ) :
    gramErr (fun l i => (√d)⁻¹ * G l i) = ∑ l, ∑ l', (dot (G l) (G l') / d - if l = l' then 1 else 0) ^ 2 := by
  unfold gramErr
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [dot_smul_left, dot_smul_right, ← mul_assoc]
  have : (√(d : ℝ))⁻¹ * (√(d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  rw [this, div_eq_inv_mul]

lemma integral_gramErr (d : ℕ) (hd : 0 < d) :
    Integrable (fun G : Fin m → Fin d → ℝ => gramErr (fun l i => (√d)⁻¹ * G l i)) (gaussCoord (Fin m) (Fin d)) ∧
      ∫ G, gramErr (fun l i => (√d)⁻¹ * G l i) ∂gaussCoord (Fin m) (Fin d) ≤ (m : ℝ) ^ 2 * ((c4 + 1) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ l l' : Fin m,
      Integrable (fun G : Fin m → Fin d → ℝ => (dot (G l) (G l') / d - if l = l' then 1 else 0) ^ 2)
        (gaussCoord (Fin m) (Fin d)) ∧
      ∫ G, (dot (G l) (G l') / d - if l = l' then 1 else 0) ^ 2 ∂gaussCoord (Fin m) (Fin d) ≤ (c4 + 1) / d := by
    intro l l'
    by_cases h : l = l'
    · subst h
      simp only [ite_true]
      have he : (gaussCoord (Fin m) (Fin d)).map (fun G => G l) = gs (Fin d) :=
        (measurePreserving_eval (fun _ : Fin m => gs (Fin d)) l).map_eq
      obtain ⟨i1, i2⟩ := integral_normsq_div d hd
      have mf : Measurable fun h : Fin d → ℝ => (dot h h / d - 1) ^ 2 :=
        (((measurable_dot₂ measurable_id measurable_id).div_const _).sub_const _).pow_const 2
      rw [← he] at i1 i2
      rw [integrable_map_measure mf.aestronglyMeasurable (measurable_pi_apply l).aemeasurable] at i1
      rw [integral_map (measurable_pi_apply l).aemeasurable mf.aestronglyMeasurable] at i2
      refine ⟨i1, i2.le.trans ?_⟩
      gcongr; linarith
    · simp only [h, ite_false, sub_zero]
      have he : (gaussCoord (Fin m) (Fin d)).map (fun G => (G l, G l')) = (gs (Fin d)).prod (gs (Fin d)) :=
        map_pair (gs (Fin d)) h
      obtain ⟨i1, i2⟩ := integral_dot_pair (Fin d)
      have mf : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => dot p.1 p.2 ^ 2 :=
        (measurable_dot₂ measurable_fst measurable_snd).pow_const 2
      have mg : Measurable fun G : Fin m → Fin d → ℝ => (G l, G l') := by fun_prop
      rw [← he] at i1 i2
      rw [integrable_map_measure mf.aestronglyMeasurable mg.aemeasurable] at i1
      rw [integral_map mg.aemeasurable mf.aestronglyMeasurable, Fintype.card_fin] at i2
      have e : ∀ G : Fin m → Fin d → ℝ, (dot (G l) (G l') / d) ^ 2 = ((d : ℝ) ^ 2)⁻¹ * dot (G l) (G l') ^ 2 := by
        intro G; rw [div_pow, div_eq_inv_mul]
      simp only [e]
      refine ⟨i1.const_mul _, ?_⟩
      rw [integral_const_mul, i2]
      have := c4_nonneg
      rw [le_div_iff₀ hd']; field_simp; linarith
  simp only [gramErr_eq d]
  refine ⟨integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => (key l l').1, ?_⟩
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => (key l l').1]
  calc _ ≤ ∑ _l : Fin m, ∑ _l' : Fin m, (c4 + 1) / d := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [integral_finsetSum _ fun l' _ => (key l l').1]
        exact Finset.sum_le_sum fun l' _ => (key l l').2
    _ = _ := by simp; ring

/-- Error term `∑_{j<m} √(2 j² (c4+1)/d)`. -/
noncomputable def wErr (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => wErr d m + √(2 * ((m : ℝ) ^ 2 * ((c4 + 1) / d)))

theorem tvLe_wish (d : ℕ) (hd : 0 < d) (m : ℕ) :
    TVLe ((gaussCoord (Fin m) (Fin d)).map (wq d)) ((gaussCoord (Fin m) (Fin m)).map up) (wErr d m) := by
  induction m with
  | zero =>
    have h1 : (wq d : (Fin 0 → Fin d → ℝ) → _) = fun _ => fun l => l.elim0 := by funext G l; exact l.elim0
    have h2 : (up : (Fin 0 → Fin 0 → ℝ) → _) = fun _ => fun l => l.elim0 := by funext G l; exact l.elim0
    rw [h1, h2, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    exact TVLe.refl _ le_rfl
  | succ m ih =>
    have iw : IsProbabilityMeasure ((gaussCoord (Fin m) (Fin d)).map (wq d)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_wq d).aemeasurable).2 inferInstance
    have iu : IsProbabilityMeasure ((gaussCoord (Fin m) (Fin m)).map up) :=
      (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).2 inferInstance
    have mF : Measurable fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
        addCol (wq d p.1) (fun l => (√d)⁻¹ * dot (p.1 l) p.2) := by
      refine measurable_addCol.comp (((measurable_wq d).comp measurable_fst).prodMk ?_)
      exact Measurable.of_eval fun l =>
        (measurable_dot₂ ((measurable_pi_apply l).comp measurable_fst) measurable_snd).const_mul _
    have mF' : Measurable fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => addCol (wq d p.1) p.2 :=
      measurable_addCol.comp (((measurable_wq d).comp measurable_fst).prodMk measurable_snd)
    have a1 : (gaussCoord (Fin (m + 1)) (Fin d)).map (wq d)
        = ((gaussCoord (Fin m) (Fin d)).prod (gs (Fin d))).map
            fun p => addCol (wq d p.1) (fun l => (√d)⁻¹ * dot (p.1 l) p.2) := by
      have h := map_snoc (gs (Fin d)) m
      have e : (gaussCoord (Fin m) (Fin d)).prod (gs (Fin d)) = (Measure.pi fun _ : Fin m => gs (Fin d)).prod (gs (Fin d)) := rfl
      rw [e, ← h, Measure.map_map mF (by fun_prop)]
      congr 1; funext G
      exact wq_eq_addCol d G
    have a3 : (gaussCoord (Fin (m + 1)) (Fin (m + 1))).map up
        = (((gaussCoord (Fin m) (Fin m)).map up).prod (gs (Fin m))).map fun p => addCol p.1 p.2 := by
      have e : ((gaussCoord (Fin m) (Fin m)).map up).prod (gs (Fin m))
          = ((gaussCoord (Fin m) (Fin m)).prod (gs (Fin m))).map (Prod.map up id) := by
        rw [← Measure.map_prod_map _ _ measurable_up measurable_id, Measure.map_id]
      rw [e, Measure.map_map measurable_addCol (measurable_up.prodMap measurable_id), ← map_block,
        Measure.map_map (measurable_addCol.comp (measurable_up.prodMap measurable_id)) (by fun_prop)]
      congr 1; funext Q
      exact up_eq_addCol Q
    have a2 : ((gaussCoord (Fin m) (Fin d)).prod (gs (Fin m))).map (fun p => addCol (wq d p.1) p.2)
        = (((gaussCoord (Fin m) (Fin d)).map (wq d)).prod (gs (Fin m))).map fun p => addCol p.1 p.2 := by
      have e : ((gaussCoord (Fin m) (Fin d)).map (wq d)).prod (gs (Fin m))
          = ((gaussCoord (Fin m) (Fin d)).prod (gs (Fin m))).map (Prod.map (wq d) id) := by
        rw [← Measure.map_prod_map _ _ (measurable_wq d) measurable_id, Measure.map_id]
      rw [e, Measure.map_map measurable_addCol ((measurable_wq d).prodMap measurable_id)]
      rfl
    obtain ⟨g1, g2⟩ := integral_gramErr (m := m) d hd
    obtain ⟨s1, s2⟩ := integral_sqrt_le _ (g1.const_mul 2) fun G => by
      have : 0 ≤ gramErr (fun l i => (√(d : ℝ))⁻¹ * G l i) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have b1 := tvLe_kernel (gaussCoord (Fin m) (Fin d)) (gs (Fin d)) (gs (Fin m)) mF mF' s1 fun G => by
      have h := tvLe_gram (fun l i => (√(d : ℝ))⁻¹ * G l i)
      have mA : Measurable fun c : Fin m → ℝ => addCol (wq d G) c := measurable_addCol.comp measurable_prodMk_left
      have h2 := h.map mA
      have mc : Measurable fun (y : Fin d → ℝ) (l : Fin m) => dot (fun i => (√(d : ℝ))⁻¹ * G l i) y :=
        Measurable.of_eval fun l => measurable_dot _
      rw [Measure.map_map mA mc] at h2
      have e : ((fun c => addCol (wq d G) c) ∘ fun (y : Fin d → ℝ) (l : Fin m) => dot (fun i => (√(d : ℝ))⁻¹ * G l i) y)
          = fun y => addCol (wq d G) fun l => (√(d : ℝ))⁻¹ * dot (G l) y := by
        funext y; simp only [Function.comp, dot_smul_left]
      rw [e] at h2
      exact h2
    have b2 := (ih.prod_right (gs (Fin m))).map measurable_addCol
    rw [a1, a3]
    rw [a2] at b1
    refine (b1.trans b2).mono ?_
    rw [wErr, add_comm]
    gcongr
    refine s2.trans (Real.sqrt_le_sqrt ?_)
    rw [integral_const_mul]
    linarith

lemma wErr_le (d m : ℕ) : wErr d m ≤ (m : ℝ) ^ 2 * √(2 * ((c4 + 1) / d)) := by
  have hc := c4_nonneg
  have hx : 0 ≤ √(2 * ((c4 + 1) / (d : ℝ))) := Real.sqrt_nonneg _
  induction m with
  | zero => simp [wErr]
  | succ m ih =>
    rw [wErr]
    have : √(2 * ((m : ℝ) ^ 2 * ((c4 + 1) / d))) = m * √(2 * ((c4 + 1) / d)) := by
      rw [show 2 * ((m : ℝ) ^ 2 * ((c4 + 1) / d)) = (m : ℝ) ^ 2 * (2 * ((c4 + 1) / d)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg m)]
    rw [this]; push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg hm hx]

end
end NetPrice
