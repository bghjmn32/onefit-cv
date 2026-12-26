import NetPrice.Feat2
/-! # The Gaussian surrogate table -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

section
variable {K b : ℕ}

/-- Average over the points outside fold `k`. -/
noncomputable def tk (k : Fin K) (e : Pt K b → ℝ) : ℝ :=
  (Lr K b)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), e a

/-- Average over all points. -/
noncomputable def mn (u : Pt K b → ℝ) : ℝ := ((K : ℝ) * b)⁻¹ * ∑ p, u p

/-- Indicator of equal points. -/
def ide (r p : Pt K b) : ℝ := if r = p then 1 else 0
/-- Indicator of different folds. -/
def dif (r p : Pt K b) : ℝ := if r.1 ≠ p.1 then 1 else 0
/-- Number of points lying outside both folds. -/
def cnt (p q : Pt K b) : ℝ := ∑ r : Pt K b, dif r p * dif r q

lemma dif_comm (p q : Pt K b) : dif p q = dif q p := by
  unfold dif; by_cases h : p.1 = q.1 <;> simp [h, eq_comm]

lemma ide_comm (p q : Pt K b) : ide p q = ide q p := by
  unfold ide; by_cases h : p = q <;> simp [h, eq_comm]

lemma sum_ide_mul (p : Pt K b) (f : Pt K b → ℝ) : ∑ r, ide r p * f r = f p := by
  simp [ide]

lemma sum_dif (hK : 2 ≤ K) (p : Pt K b) : ∑ r : Pt K b, dif r p = Lr K b := by
  rw [← card_off hK p.1, Finset.sum_filter]; rfl

lemma sum_dif_mul (p : Pt K b) (f : Pt K b → ℝ) :
    ∑ r, dif r p * f r = ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), f a := by
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ => by unfold dif; by_cases h : r.1 = p.1 <;> simp [h]

lemma sum_cnt (hK : 2 ≤ K) (p : Pt K b) : ∑ q, cnt p q = Lr K b * Lr K b := by
  unfold cnt
  rw [Finset.sum_comm]
  have : ∀ r : Pt K b, ∑ q, dif r p * dif r q = dif r p * Lr K b := by
    intro r
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_dif hK r]
    exact Finset.sum_congr rfl fun q _ => dif_comm _ _
  simp only [this]
  rw [← Finset.sum_mul, sum_dif hK]

variable {ι : Type*} [Fintype ι]

/-- Coefficients of `u_p`: `α_p` times those of `T`, plus two noise blocks. -/
noncomputable def cU (α : Pt K b → ℝ) (cT : Pt K b → ι → ℝ) (s β g : ℝ) (p : Pt K b) :
    ι ⊕ (Pt K b ⊕ Pt K b) → ℝ :=
  Sum.elim (fun i => α p * cT p i)
    (Sum.elim (fun r => s * ide r p + β * ((Lr K b)⁻¹ * dif r p)) (fun r => g * ((Lr K b)⁻¹ * dif r p)))

/-- Coefficients of `η̄`. -/
noncomputable def cE (ι : Type*) (K b : ℕ) (β g : ℝ) : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => β * ((K : ℝ) * b)⁻¹) (fun _ => g * ((K : ℝ) * b)⁻¹))

lemma dot_sum_type {κ : Type*} [Fintype κ] (u v : ι ⊕ κ → ℝ) :
    dot u v = dot (fun i => u (Sum.inl i)) (fun i => v (Sum.inl i)) + dot (fun j => u (Sum.inr j)) (fun j => v (Sum.inr j)) := by
  unfold dot; rw [Fintype.sum_sum_type]

lemma dot_cU_apply (α : Pt K b → ℝ) (cT : Pt K b → ι → ℝ) (s β g : ℝ) (p : Pt K b) (y : ι → ℝ) (ξ ζ : Pt K b → ℝ) :
    dot (cU α cT s β g p) (Sum.elim y (Sum.elim ξ ζ))
      = α p * dot (cT p) y + s * ξ p + tk p.1 (fun a => β * ξ a + g * ζ a) := by
  rw [dot_sum_type, dot_sum_type]
  simp only [cU, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left]
  have e1 : dot (fun r => s * ide r p + β * ((Lr K b)⁻¹ * dif r p)) ξ
      = s * ξ p + β * ((Lr K b)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), ξ a) := by
    rw [dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left]
    unfold dot; rw [sum_ide_mul, sum_dif_mul]
  have e2 : dot (fun r => g * ((Lr K b)⁻¹ * dif r p)) ζ
      = g * ((Lr K b)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), ζ a) := by
    rw [dot_smul_left, dot_smul_left]; unfold dot; rw [sum_dif_mul]
  rw [e1, e2, tk, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

lemma dot_cE_apply (β g : ℝ) (y : ι → ℝ) (ξ ζ : Pt K b → ℝ) :
    dot (cE ι K b β g) (Sum.elim y (Sum.elim ξ ζ)) = mn (fun a => β * ξ a + g * ζ a) := by
  rw [dot_sum_type, dot_sum_type]
  simp only [cE, Sum.elim_inl, Sum.elim_inr, dot, mn, zero_mul, Finset.sum_const_zero, zero_add]
  have e : ∑ a, (β * ξ a + g * ζ a) = β * ∑ a, ξ a + g * ∑ a, ζ a := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum, e]; ring

lemma dot_cU (α : Pt K b → ℝ) (cT : Pt K b → ι → ℝ) (s β g : ℝ) (p q : Pt K b) :
    dot (cU α cT s β g p) (cU α cT s β g q) = α p * α q * dot (cT p) (cT q)
      + (s ^ 2 * ide p q + 2 * (s * β) * ((Lr K b)⁻¹ * dif p q) + (β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q)) := by
  rw [dot_sum_type, dot_sum_type]
  simp only [cU, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_right]
  have e1 : dot (fun r => s * ide r p + β * ((Lr K b)⁻¹ * dif r p)) (fun r => s * ide r q + β * ((Lr K b)⁻¹ * dif r q))
      = s ^ 2 * ide p q + 2 * (s * β) * ((Lr K b)⁻¹ * dif p q) + β ^ 2 * ((Lr K b)⁻¹ ^ 2 * cnt p q) := by
    rw [dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left]
    have a1 : dot (fun r => ide r p) (fun r => s * ide r q + β * ((Lr K b)⁻¹ * dif r q))
        = s * ide p q + β * ((Lr K b)⁻¹ * dif p q) := by unfold dot; rw [sum_ide_mul]
    have a2 : dot (fun r => dif r p) (fun r => s * ide r q + β * ((Lr K b)⁻¹ * dif r q))
        = s * dif p q + β * ((Lr K b)⁻¹ * cnt p q) := by
      rw [dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
      congr 2
      rw [dot_comm]; unfold dot; rw [sum_ide_mul, dif_comm]
    rw [a1, a2]; ring
  have e2 : dot (fun r => g * ((Lr K b)⁻¹ * dif r p)) (fun r => g * ((Lr K b)⁻¹ * dif r q))
      = g ^ 2 * ((Lr K b)⁻¹ ^ 2 * cnt p q) := by
    rw [dot_smul_left, dot_smul_left, dot_smul_right, dot_smul_right]; unfold dot cnt; ring
  rw [e1, e2]; ring

lemma nr_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : (0 : ℝ) < (K : ℝ) * b := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

lemma dot_cU_cE (hK : 2 ≤ K) (hb : 1 ≤ b) (α : Pt K b → ℝ) (cT : Pt K b → ι → ℝ) (s β g : ℝ) (p : Pt K b) :
    dot (cU α cT s β g p) (cE ι K b β g) = ((K : ℝ) * b)⁻¹ * (s * β + (β ^ 2 + g ^ 2)) := by
  have hL := (Lr_pos hK hb).ne'
  rw [dot_sum_type, dot_sum_type]
  simp only [cU, cE, Sum.elim_inl, Sum.elim_inr]
  have e0 : dot (fun i => α p * cT p i) (fun _ => (0 : ℝ)) = 0 := by simp [dot]
  have e1 : dot (fun r => s * ide r p + β * ((Lr K b)⁻¹ * dif r p)) (fun _ => β * ((K : ℝ) * b)⁻¹)
      = (s + β) * (β * ((K : ℝ) * b)⁻¹) := by
    unfold dot
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_dif hK,
      inv_mul_cancel₀ hL]
    congr 1
    have := sum_ide_mul p fun _ => (1 : ℝ)
    simp only [mul_one] at this
    rw [this]; ring
  have e2 : dot (fun r => g * ((Lr K b)⁻¹ * dif r p)) (fun _ => g * ((K : ℝ) * b)⁻¹) = g * (g * ((K : ℝ) * b)⁻¹) := by
    unfold dot
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_dif hK, inv_mul_cancel₀ hL, mul_one]
  rw [e0, e1, e2]; ring

lemma dot_cE_cE (hK : 2 ≤ K) (hb : 1 ≤ b) (β g : ℝ) :
    dot (cE ι K b β g) (cE ι K b β g) = ((K : ℝ) * b)⁻¹ * (β ^ 2 + g ^ 2) := by
  have hn := (nr_pos hK hb).ne'
  rw [dot_sum_type, dot_sum_type]
  simp only [cE, Sum.elim_inl, Sum.elim_inr, dot, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp; ring

/-- Coefficients of the target minus the table average. -/
noncomputable def cW (a : ℝ) (cT : Pt K b → ι → ℝ) (s β g : ℝ) : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ :=
  fun i => cE ι K b β g i + (-((K : ℝ) * b)⁻¹) * ∑ q, cU (fun _ => a) cT s β g q i

lemma dot_cW_left (a : ℝ) (cT : Pt K b → ι → ℝ) (s β g : ℝ) (v : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ) :
    dot (cW a cT s β g) v
      = dot (cE ι K b β g) v + (-((K : ℝ) * b)⁻¹) * ∑ q, dot (cU (fun _ => a) cT s β g q) v := by
  have : cW a cT s β g = fun i => cE ι K b β g i + (-((K : ℝ) * b)⁻¹) * ∑ q, cU (fun _ => a) cT s β g q i := rfl
  rw [this, dot_add_left, dot_smul_left, dot_sum_left]

lemma dot_cU_cW (hK : 2 ≤ K) (hb : 1 ≤ b) {a s β g : ℝ} {cT : Pt K b → ι → ℝ}
    (hT : ∀ p q, dot (cT p) (cT q) = ide p q + (Lr K b)⁻¹ * dif p q) (h : s * β = -(2 * a ^ 2 + s ^ 2)) (p : Pt K b) :
    dot (cU (fun _ => a) cT s β g p) (cW a cT s β g) = 0 := by
  have hL := (Lr_pos hK hb).ne'
  have hn := (nr_pos hK hb).ne'
  rw [dot_comm, dot_cW_left, dot_comm, dot_cU_cE hK hb]
  simp only [dot_comm _ (cU (fun _ => a) cT s β g p)]
  simp only [dot_cU, hT]
  have h1 : ∑ q : Pt K b, ide p q = 1 := by
    have := sum_ide_mul p fun _ => (1 : ℝ)
    simp only [mul_one] at this
    rw [← this]; exact Finset.sum_congr rfl fun q _ => ide_comm _ _
  have h2 : ∑ q : Pt K b, dif p q = Lr K b := by
    rw [← sum_dif hK p]; exact Finset.sum_congr rfl fun q _ => dif_comm _ _
  have h3 : ∑ q : Pt K b, (a * a * (ide p q + (Lr K b)⁻¹ * dif p q)
      + (s ^ 2 * ide p q + 2 * (s * β) * ((Lr K b)⁻¹ * dif p q) + (β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q)))
      = 2 * a ^ 2 + s ^ 2 + 2 * (s * β) + (β ^ 2 + g ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, sum_cnt hK]
    field_simp; ring
  rw [h3, h]; ring

lemma dot_cW_cW (hK : 2 ≤ K) (hb : 1 ≤ b) {a s β g : ℝ} {cT : Pt K b → ι → ℝ}
    (hT : ∀ p q, dot (cT p) (cT q) = ide p q + (Lr K b)⁻¹ * dif p q) (h : s * β = -(2 * a ^ 2 + s ^ 2)) :
    dot (cW a cT s β g) (cW a cT s β g) = (2 * a ^ 2 + s ^ 2) / ((K : ℝ) * b) := by
  have hn := (nr_pos hK hb).ne'
  rw [dot_cW_left]
  simp only [dot_cU_cW hK hb hT h, Finset.sum_const_zero, mul_zero, add_zero]
  rw [dot_comm, dot_cW_left, dot_cE_cE hK hb]
  simp only [dot_cU_cE hK hb, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [h]; field_simp; ring

theorem map_hard_target (hK : 2 ≤ K) (hb : 1 ≤ b) {a s β g : ℝ} {cT : Pt K b → ι → ℝ}
    (hT : ∀ p q, dot (cT p) (cT q) = ide p q + (Lr K b)⁻¹ * dif p q) (h : s * β = -(2 * a ^ 2 + s ^ 2)) :
    (gs (ι ⊕ (Pt K b ⊕ Pt K b))).map
        (fun x => ((fun p => dot (cU (fun _ => a) cT s β g p) x), dot (cE ι K b β g) x))
      = gaussTarget ((gs (ι ⊕ (Pt K b ⊕ Pt K b))).map fun x p => dot (cU (fun _ => a) cT s β g p) x) mn
          (Real.toNNReal ((2 * a ^ 2 + s ^ 2) / ((K : ℝ) * b))) := by
  have h1 := map_dot_prod_eq (fun p => cU (fun _ => a) cT s β g p) (cW a cT s β g) (dot_cU_cW hK hb hT h)
  rw [dot_cW_cW hK hb hT h] at h1
  have mm : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
  have mu : Measurable fun (x : ι ⊕ (Pt K b ⊕ Pt K b) → ℝ) (p : Pt K b) => dot (cU (fun _ => a) cT s β g p) x :=
    Measurable.of_eval fun p => measurable_dot _
  rw [gaussTarget, ← h1, Measure.map_map (measurable_gaussShift mm) (mu.prodMk (measurable_dot _))]
  congr 1
  funext x
  simp only [Function.comp, Prod.mk.injEq, true_and]
  rw [dot_cW_left, mn]; ring

/-- Surrogate `T` of the easy side: independent standard normals. -/
def cT0 (p : Pt K b) : Pt K b → ℝ := fun r => ide r p

lemma dot_cT0 (p q : Pt K b) : dot (cT0 p) (cT0 q) = ide p q := by unfold dot cT0; rw [sum_ide_mul]

lemma dot_cT0_apply (p : Pt K b) (N : Pt K b → ℝ) : dot (cT0 p) N = N p := by unfold dot cT0; rw [sum_ide_mul]

/-- Coefficients of the pairwise inner products (upper triangle). -/
def cQ (k : Fin K) (lm : Fin K × Fin K) : ℝ :=
  if lm.1 < lm.2 then (if lm.2 = k then 1 else 0) + (if lm.1 = k then 1 else 0) else 0

lemma dot_cQ (hK : 2 ≤ K) (k k' : Fin K) : dot (cQ k) (cQ k') = if k = k' then (K : ℝ) - 1 else 1 := by
  unfold dot
  rw [Fintype.sum_prod_type]
  by_cases h : k = k'
  · subst h
    have e : ∀ l m : Fin K, cQ k (l, m) * cQ k (l, m)
        = (if m = k then (if l < k then 1 else 0) else 0) + (if l = k then (if k < m then 1 else 0) else 0) := by
      intro l m
      unfold cQ
      by_cases h1 : l < m
      · by_cases h2 : m = k
        · have h3 : l ≠ k := by rintro rfl; exact absurd h1 (by rw [h2]; exact lt_irrefl _)
          have h4 : l < k := h2 ▸ h1
          simp [h2, h3, h4]
        · by_cases h3 : l = k
          · have h4 : k < m := h3 ▸ h1
            simp [h2, h3, h4]
          · simp [h1, h2, h3]
      · by_cases h2 : m = k
        · have h4 : ¬ l < k := h2 ▸ h1
          by_cases h3 : l = k
          · simp [h2, h3]
          · simp [h2, h3, h4]
        · by_cases h3 : l = k
          · have h4 : ¬ k < m := h3 ▸ h1
            simp [h2, h3, h4]
          · simp [h1, h2, h3]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun l m : Fin K => if l = k then (if k < m then (1 : ℝ) else 0) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib, ← card_ne hK k, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy l k with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  · have e : ∀ l m : Fin K, cQ k (l, m) * cQ k' (l, m)
        = (if m = k then (if l = k' then (if k' < k then 1 else 0) else 0) else 0)
          + (if m = k' then (if l = k then (if k < k' then 1 else 0) else 0) else 0) := by
      intro l m
      unfold cQ
      by_cases h2 : m = k
      · have h2' : m ≠ k' := fun e => h (h2 ▸ e)
        by_cases h3 : l = k'
        · have h3' : l ≠ k := fun e => h (e ▸ h3)
          subst h2; subst h3
          by_cases h1 : l < m <;> simp [h1, h2', h3']
        · subst h2
          by_cases h1 : l < m <;> simp [h1, h2', h3]
      · by_cases h2' : m = k'
        · by_cases h3 : l = k
          · have h3' : l ≠ k' := fun e => h (h3 ▸ e)
            subst h2'; subst h3
            by_cases h1 : l < m <;> simp [h1, h2, h3']
          · subst h2'
            by_cases h1 : l < m <;> simp [h1, h2, h3]
        · by_cases h3 : l = k
          · have h3' : l ≠ k' := fun e => h (h3 ▸ e)
            by_cases h1 : l < m <;> simp [h2, h2', h3, h]
          · by_cases h1 : l < m <;> simp [h1, h2, h2', h3]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with h1 | h1
    · simp [h1, h1.not_gt]
    · simp [h1, h1.not_gt]

/-- Surrogate `T` of the hard side. -/
noncomputable def cT1 (p : Pt K b) : (Fin K × Fin K) ⊕ Pt K b → ℝ :=
  Sum.elim (fun lm => (√(Lr K b))⁻¹ * cQ p.1 lm) (fun r => ide r p + (-(b : ℝ)⁻¹) * (1 - dif r p))

lemma dot_cT1 (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    dot (cT1 p) (cT1 q) = ide p q + (Lr K b)⁻¹ * dif p q := by
  have hL := Lr_pos hK hb
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  rw [dot_sum_type]
  simp only [cT1, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_right, dot_cQ hK, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hL.le]
  rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
  have s0 : ∀ r s : Pt K b, 1 - dif r s = if r.1 = s.1 then 1 else 0 := by
    intro r s; unfold dif; by_cases h : r.1 = s.1 <;> simp [h]
  have a1 : dot (fun r => ide r p) (fun r => ide r q) = ide p q := by unfold dot; rw [sum_ide_mul]
  have a2 : dot (fun r => ide r p) (fun r => 1 - dif r q) = 1 - dif p q := by unfold dot; rw [sum_ide_mul]
  have a3 : dot (fun r => 1 - dif r p) (fun r => ide r q) = 1 - dif p q := by
    rw [dot_comm]; unfold dot; rw [sum_ide_mul, dif_comm]
  have a4 : dot (fun r : Pt K b => 1 - dif r p) (fun r => 1 - dif r q) = b * (1 - dif p q) := by
    unfold dot
    simp only [s0]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · by_cases h : p.1 = q.1 <;> simp [h]
    · intro k _ hk; simp [hk]
    · simp
  rw [a1, a2, a3, a4]
  by_cases h : p.1 = q.1
  · have : dif p q = 0 := by simp [dif, h]
    rw [this, ite_eq_left h, Lr]
    have hK1 : (K : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    field_simp; ring
  · have : dif p q = 1 := by simp [dif, h]
    rw [this, ite_eq_right h]; ring

lemma dot_cT1_apply (p : Pt K b) (q : Fin K → Fin K → ℝ) (N : Pt K b → ℝ) :
    dot (cT1 p) (Sum.elim (fun lm => q lm.1 lm.2) N) = hS (up q) N p := by
  rw [dot_sum_type]
  simp only [cT1, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_add_left, dot_smul_left, hS]
  have a1 : dot (fun r => ide r p) N = N p := by unfold dot; rw [sum_ide_mul]
  have a2 : dot (fun r => 1 - dif r p) N = ∑ i, N (p.1, i) := by
    unfold dot
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · simp [dif]
    · intro k _ hk; simp [dif, hk]
    · simp
  have a3 : dot (cQ p.1) (fun lm => q lm.1 lm.2) = ∑ l, (up q l p.1 + up q p.1 l) := by
    unfold dot
    rw [Fintype.sum_prod_type]
    have e : ∀ l m : Fin K, cQ p.1 (l, m) * q l m
        = (if m = p.1 then up q l p.1 else 0) + (if l = p.1 then up q p.1 m else 0) := by
      intro l m
      unfold cQ up
      by_cases h2 : m = p.1 <;> by_cases h3 : l = p.1
      · simp [h2, h3]
      · by_cases h1 : l < p.1 <;> simp [h2, h3, h1]
      · by_cases h1 : p.1 < m <;> simp [h2, h3, h1]
      · simp [h2, h3]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [a1, a2, a3]; ring

theorem map_table_eq (hK : 2 ≤ K) (hb : 1 ≤ b) {a s β₀ g₀ β₁ g₁ : ℝ} (h1 : a ^ 2 + 2 * (s * β₁) = 2 * (s * β₀))
    (h2 : β₁ ^ 2 + g₁ ^ 2 = β₀ ^ 2 + g₀ ^ 2) :
    (gs (((Fin K × Fin K) ⊕ Pt K b) ⊕ (Pt K b ⊕ Pt K b))).map (fun x (p : Pt K b) => dot (cU (fun _ => a) cT1 s β₁ g₁ p) x)
      = (gs (Pt K b ⊕ (Pt K b ⊕ Pt K b))).map (fun x (p : Pt K b) => dot (cU (fun _ => a) cT0 s β₀ g₀ p) x) := by
  refine map_dot_eq _ _ fun p q => ?_
  rw [dot_cU, dot_cU, dot_cT1 hK hb, dot_cT0, h2]
  linear_combination ((Lr K b)⁻¹ * dif p q) * h1

lemma mean_tk (hK : 2 ≤ K) (hb : 1 ≤ b) (e : Pt K b → ℝ) : (K : ℝ)⁻¹ * ∑ k, tk k e = mn e := by
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  unfold tk mn
  rw [← Finset.mul_sum]
  have : ∑ k : Fin K, ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), e a = ((K : ℝ) - 1) * ∑ a, e a := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← card_ne hK a.1, ← Finset.sum_boole, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : a.1 = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [this, Lr]; field_simp

end
end NetPrice
