import PolyPrice.AsymVar
import PolyPrice.CvCov
/-! # The star-shaped pair: linear forms and distance of the Gram matrices -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d b : ℕ}

/-- Indicator of the central fold times `ide`, plus the indicator of the leaf folds. -/
noncomputable def cG (w : Fin b → ℝ) (x : Xf b m r d) (i : Fin m × Pt (r + 1) b) : ℝ :=
  if i.2.1 = 0 then (√(m : ℝ))⁻¹ * (PS x i.1 i.2.2 * w i.2.2) else 0

/-- Weights on the `g` block: a point `(0,u)` of the central fold uses only itself, a point of a
leaf fold uses the average over the central fold. -/
noncomputable def wG (p : Pt (r + 1) b) (u : Fin b) : ℝ := if p.1 = 0 then (if u = p.2 then 1 else 0) else (b : ℝ)⁻¹

/-- Coefficients of the hard table on the blocks `g` and `N`. -/
noncomputable def cH (x : Xf b m r d) (p : Pt (r + 1) b) : CvNz (r + 1) b m → ℝ :=
  Sum.elim (cG (wG p) x) (fun a => if p.1 = 0 then 0 else ide a p + (-(b : ℝ)⁻¹) * (1 - dif a p))

/-- Reference weights on the `g` block: not used by the leaf folds. -/
noncomputable def wR (p : Pt (r + 1) b) (u : Fin b) : ℝ := if p.1 = 0 then (if u = p.2 then 1 else 0) else 0

/-- Coefficients of the reference (easy) table on the blocks `g` and `N`. -/
noncomputable def cR (x : Xf b m r d) (p : Pt (r + 1) b) : CvNz (r + 1) b m → ℝ :=
  Sum.elim (cG (wR p) x) (fun a => if p.1 = 0 then 0 else ide a p)

lemma measurable_cG (w : Fin b → ℝ) (i : Fin m × Pt (r + 1) b) : Measurable fun x : Xf b m r d => cG w x i := by
  unfold cG
  by_cases h : i.2.1 = 0
  · simp only [h, ite_true]; exact ((measurable_PS _ _).mul_const _).const_mul _
  · simp only [h, ite_false]; exact measurable_const

lemma measurable_cH (p : Pt (r + 1) b) : Measurable fun x : Xf b m r d => cH x p := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | a
  · exact measurable_cG _ i
  · exact measurable_const

lemma measurable_cR (p : Pt (r + 1) b) : Measurable fun x : Xf b m r d => cR x p := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | a
  · exact measurable_cG _ i
  · exact measurable_const

lemma dot_cG (w w' : Fin b → ℝ) (x : Xf b m r d) : dot (cG w x) (cG w' x) = ∑ u, VV x u * (w u * w' u) := by
  unfold NetPrice.dot
  rw [Fintype.sum_prod_type]
  have h1 : ∀ h : Fin m, ∑ a : Pt (r + 1) b, cG w x (h, a) * cG w' x (h, a)
      = ∑ u, (m : ℝ)⁻¹ * (PS x h u ^ 2 * (w u * w' u)) := by
    intro h
    rw [sum_split]
    unfold cG
    simp only [ite_true, Fin.succ_ne_zero, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : (√(m : ℝ))⁻¹ * (√(m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    linear_combination (PS x h u ^ 2 * (w u * w' u)) * e
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold VV
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Average deviation of `V`. -/
noncomputable def Vb (x : Xf b m r d) : ℝ := (b : ℝ)⁻¹ * ∑ u, (VV x u - 1)

/-- Diagonal error: `V_u - 1` in the central fold, 0 in the leaf folds. -/
noncomputable def eV (x : Xf b m r d) (p : Pt (r + 1) b) : ℝ := if p.1 = 0 then VV x p.2 - 1 else 0

/-- Covariance errors between table entries: 0 inside the central fold, `b⁻¹ (V_u - 1)` between
centre and leaf, `b⁻¹ (V̄ - 1)` between leaves. -/
noncomputable def eD (x : Xf b m r d) (p q : Pt (r + 1) b) : ℝ :=
  if p.1 = 0 then (if q.1 = 0 then 0 else (b : ℝ)⁻¹ * (VV x p.2 - 1))
  else (if q.1 = 0 then (b : ℝ)⁻¹ * (VV x q.2 - 1) else (b : ℝ)⁻¹ * Vb x)

lemma sum_wG (p : Pt (r + 1) b) (F : Fin b → ℝ) :
    ∑ u, F u * wG p u = if p.1 = 0 then F p.2 else (b : ℝ)⁻¹ * ∑ u, F u := by
  unfold wG
  by_cases h : p.1 = 0
  · simp only [h, ite_true]
    rw [Finset.sum_eq_single p.2]
    · rw [ite_eq_left rfl, mul_one]
    · intro u _ hu; rw [ite_eq_right hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h, ite_false]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring

lemma ip_cR (x : Xf b m r d) (p q : Pt (r + 1) b) : dot (cR x p) (cR x q) = ide p q * (1 + eV x p) := by
  rw [dot_sum_type]
  simp only [cR, Sum.elim_inl, Sum.elim_inr]
  rw [dot_cG]
  obtain ⟨k, i⟩ := p; obtain ⟨l, j⟩ := q
  by_cases hk : k = 0
  · subst hk
    have e2 : dot (fun a : Pt (r + 1) b => if (0 : Fin (r + 1)) = 0 then (0 : ℝ) else ide a (0, i))
        (fun a => if l = 0 then 0 else ide a (l, j)) = 0 := by simp [NetPrice.dot]
    rw [e2, add_zero]
    by_cases hl : l = 0
    · subst hl
      have e1 : ∑ u, VV x u * (wR ((0 : Fin (r + 1)), i) u * wR ((0 : Fin (r + 1)), j) u)
          = ∑ u, (if u = i then VV x u * (if u = j then 1 else 0) else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold wR; simp only [ite_true]
        by_cases h : u = i <;> simp [h]
      rw [e1, Finset.sum_ite_eq' univ i, ite_eq_left (Finset.mem_univ i)]
      unfold ide eV
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    · have e1 : ∑ u, VV x u * (wR ((0 : Fin (r + 1)), i) u * wR (l, j) u) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        unfold wR; simp only [hl, ite_false, mul_zero]
      have e3 : ide ((0 : Fin (r + 1)), i) (l, j) = 0 := by
        unfold ide; exact ite_eq_right fun h => hl (congrArg Prod.fst h).symm
      rw [e1, e3, zero_mul]
  · have e1 : ∑ u, VV x u * (wR (k, i) u * wR (l, j) u) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      unfold wR; simp only [hk, ite_false, zero_mul, mul_zero]
    rw [e1, zero_add]
    unfold eV
    simp only [hk, ite_false, add_zero, mul_one]
    by_cases hl : l = 0
    · subst hl
      have e3 : ide (k, i) ((0 : Fin (r + 1)), j) = 0 := by
        unfold ide; exact ite_eq_right fun h => hk (congrArg Prod.fst h)
      rw [e3]; simp [NetPrice.dot]
    · simp only [hl, ite_false]
      unfold NetPrice.dot; rw [sum_ide_mul]

lemma ip_cH (hb : 1 ≤ b) (x : Xf b m r d) (p q : Pt (r + 1) b) :
    dot (cH x p) (cH x q) = ide p q * (1 + eV x p) + eD x p q + (b : ℝ)⁻¹ * dif p q := by
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  rw [dot_sum_type]
  simp only [cH, Sum.elim_inl, Sum.elim_inr]
  rw [dot_cG]
  have hVb : (b : ℝ)⁻¹ * ∑ u, VV x u = 1 + Vb x := by
    unfold Vb
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp; ring
  have e0 : ∀ p q : Pt (r + 1) b, ∑ u, VV x u * (wG p u * wG q u)
      = if q.1 = 0 then VV x q.2 * wG p q.2 else (b : ℝ)⁻¹ * ∑ u, VV x u * wG p u := by
    intro p q
    have := sum_wG q fun u => VV x u * wG p u
    rw [← this]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [e0]
  obtain ⟨k, i⟩ := p; obtain ⟨l, j⟩ := q
  by_cases hk : k = 0
  · subst hk
    have e2 : dot (fun a : Pt (r + 1) b => if (0 : Fin (r + 1)) = 0 then (0 : ℝ)
        else ide a (0, i) + (-(b : ℝ)⁻¹) * (1 - dif a (0, i)))
        (fun a => if l = 0 then 0 else ide a (l, j) + (-(b : ℝ)⁻¹) * (1 - dif a (l, j))) = 0 := by simp [NetPrice.dot]
    rw [e2, add_zero]
    by_cases hl : l = 0
    · subst hl
      unfold eD ide dif eV wG
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun e => h e.symm
        simp [h, h']
    · have h1 := sum_wG ((0 : Fin (r + 1)), i) (VV x)
      rw [ite_eq_left rfl] at h1
      simp only [hl, ite_false]
      rw [h1]
      have e3 : ide ((0 : Fin (r + 1)), i) (l, j) = 0 := by
        unfold ide; exact ite_eq_right fun h => hl (congrArg Prod.fst h).symm
      have e4 : dif ((0 : Fin (r + 1)), i) (l, j) = 1 := by
        unfold dif; exact ite_eq_left fun h => hl h.symm
      rw [e3, e4]
      unfold eD
      simp only [hl, ite_true, ite_false]
      ring
  · by_cases hl : l = 0
    · subst hl
      have e3 : ide (k, i) ((0 : Fin (r + 1)), j) = 0 := by
        unfold ide; exact ite_eq_right fun h => hk (congrArg Prod.fst h)
      have e4 : dif (k, i) ((0 : Fin (r + 1)), j) = 1 := by unfold dif; exact ite_eq_left hk
      have e5 : dot (fun a : Pt (r + 1) b => if k = 0 then (0 : ℝ) else ide a (k, i) + (-(b : ℝ)⁻¹) * (1 - dif a (k, i)))
          (fun a => if (0 : Fin (r + 1)) = 0 then 0 else ide a (0, j) + (-(b : ℝ)⁻¹) * (1 - dif a (0, j))) = 0 := by
        simp [NetPrice.dot]
      rw [e5, e3, e4]
      unfold eD wG
      simp only [hk, ite_true, ite_false]
      ring
    · have h1 := sum_wG (k, i) (VV x)
      simp only [hk, ite_false] at h1
      simp only [hl, hk, ite_false]
      rw [h1, hVb, cv_center hb]
      unfold eD eV
      simp only [hk, hl, ite_false]
      unfold ide dif
      by_cases h : k = l <;> simp [h] <;> ring

end
end PolyPrice.Asym
