import PolyPrice.Mo
/-! # Moments of a single slot -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

/-- `E N⁴`. -/
noncomputable def m4 : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

lemma int_sq_gauss : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := integral_sq_sub
  rw [integral_sub (mo_gauss.pow 2).int (integrable_const _)] at h
  simp at h; linarith

lemma m4_eq : m4 = c4 + 1 := by
  have e : ∀ x : ℝ, (x ^ 2 - 1) ^ 2 = x ^ 4 - (2 * x ^ 2 - 1) := fun x => by ring
  unfold c4 m4
  simp only [e]
  rw [integral_sub (mo_gauss.pow 4).int (((mo_gauss.pow 2).cmul 2).sub (Mo.const 1)).int,
    integral_sub ((mo_gauss.pow 2).cmul 2).int (integrable_const _), integral_const_mul, int_sq_gauss]
  simp; ring

lemma one_le_m4 : 1 ≤ m4 := by rw [m4_eq]; linarith [c4_nonneg]

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma mo_dot (u : ι → ℝ) : Mo (gs ι) (fun x => dot u x) := Mo.dotm (fun i => Mo.const (u i)) fun i => mo_gs i
lemma mo_len : Mo (gs ι) (fun x => dot x x) := Mo.dotm mo_gs mo_gs

lemma integral_len4 (ι : Type*) [Fintype ι] :
    ∫ x, dot x x ^ 2 ∂gs ι = (Fintype.card ι : ℝ) ^ 2 + c4 * Fintype.card ι := by
  have e : ∀ x : ι → ℝ, dot x x ^ 2
      = (dot x x - Fintype.card ι) ^ 2 + (2 * Fintype.card ι * dot x x - (Fintype.card ι : ℝ) ^ 2) := fun x => by ring
  simp only [e]
  rw [integral_add (integral_normsq ι).1 ((mo_len.cmul _).sub (Mo.const _)).int, (integral_normsq ι).2,
    integral_sub (mo_len.cmul _).int (integrable_const _), integral_const_mul, (integral_dot_self ι).2]
  simp; ring

lemma integral_dot_four (u : ι → ℝ) : ∫ x, dot u x ^ 4 ∂gs ι = m4 * dot u u ^ 2 := by
  have h1 := map_dot_one u
  have h2 : (gaussianReal 0 1).map (fun y => √(dot u u) * y) = gaussianReal 0 (Real.toNNReal (dot u u)) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (dot_self_nonneg u), dot_self_nonneg u]
  have e1 : ∫ x, dot u x ^ 4 ∂gs ι = ∫ y, y ^ 4 ∂((gs ι).map fun x => dot u x) := by
    rw [integral_map (measurable_dot u).aemeasurable (by fun_prop)]
  rw [e1, h1, ← h2, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, show √(dot u u) ^ 4 = (√(dot u u) ^ 2) ^ 2 by ring, Real.sq_sqrt (dot_self_nonneg u), m4]
  ring

lemma mo_row {a : ι} (u : κ → ℝ) : Mo (gaussCoord ι κ) (fun X => dot u (X a)) := (mo_dot u).pi a

lemma row_sq (u : κ → ℝ) (a : ι) : ∫ X, dot u (X a) ^ 2 ∂gaussCoord ι κ = dot u u :=
  (mp_int (measurePreserving_eval (fun _ : ι => gs κ) a) ((mo_dot u).pow 2).aes).trans (integral_dot_sq u)

lemma row_four (u : κ → ℝ) (a : ι) : ∫ X, dot u (X a) ^ 4 ∂gaussCoord ι κ = m4 * dot u u ^ 2 :=
  (mp_int (measurePreserving_eval (fun _ : ι => gs κ) a) ((mo_dot u).pow 4).aes).trans (integral_dot_four u)

lemma row_pair (u : κ → ℝ) {a a' : ι} (h : a ≠ a') :
    ∫ X, dot u (X a) ^ 2 * dot u (X a') ^ 2 ∂gaussCoord ι κ = dot u u ^ 2 := by
  have h1 : MeasurePreserving (fun X : ι → κ → ℝ => (X a, X a')) (gaussCoord ι κ) ((gs κ).prod (gs κ)) :=
    ⟨by fun_prop, map_pair (gs κ) h⟩
  have hF : Mo ((gs κ).prod (gs κ)) (fun p : (κ → ℝ) × (κ → ℝ) => dot u p.1 ^ 2 * dot u p.2 ^ 2) :=
    ((mo_dot u).pow 2).fst.mul ((mo_dot u).pow 2).snd
  refine (mp_int h1 hF.aes).trans ?_
  rw [integral_prod_mul (fun x => dot u x ^ 2) fun x => dot u x ^ 2, integral_dot_sq, sq]

lemma row_mul (x : κ → ℝ) [DecidableEq ι] (l l' : ι) :
    ∫ X, dot x (X l) * dot x (X l') ∂gaussCoord ι κ = if l = l' then dot x x else 0 := by
  have e : ∀ (l : ι) (X : ι → κ → ℝ), dot x (X l) = lin (fun a c => if a = l then x c else 0) X := by
    intro l X
    unfold lin NetPrice.dot
    rw [Finset.sum_eq_single l]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  simp only [e]
  rw [integral_lin_mul]
  unfold ip NetPrice.dot
  rw [Finset.sum_eq_single l]
  · by_cases h : l = l' <;> simp [h]
  · intro a _ ha; simp [ha]
  · simp

end

section
variable {K b d : ℕ}

lemma mo_wv (c : ℝ) (k : Fin K) (j : Fin d) : Mo (gaussCoord (Pt K b) (Fin d)) (fun B => wv c B k j) :=
  (Mo.sum _ fun a => mo_gc a j).cmul c

/-- Squared length of the weights. -/
noncomputable def wl (K b d : ℕ) (k : Fin K) (B : Pt K b → Fin d → ℝ) : ℝ :=
  dot (wv (cw K b d) B k) (wv (cw K b d) B k)

lemma mo_wl (k : Fin K) : Mo (gaussCoord (Pt K b) (Fin d)) (wl K b d k) := Mo.dotm (mo_wv _ k) (mo_wv _ k)

lemma wl_nonneg (k : Fin K) (B : Pt K b → Fin d → ℝ) : 0 ≤ wl K b d k B := dot_self_nonneg _

lemma integral_wl (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) :
    ∫ B, wl K b d k B ∂gaussCoord (Pt K b) (Fin d) = 1 ∧
      ∫ B, wl K b d k B ^ 2 ∂gaussCoord (Pt K b) (Fin d) = 1 + c4 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have mm : Measurable fun (B : Pt K b → Fin d → ℝ) j => √d * wv (cw K b d) B k j :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp (measurable_wv _ k)).const_mul _
  have hp : MeasurePreserving (fun (B : Pt K b → Fin d → ℝ) j => √d * wv (cw K b d) B k j)
      (gaussCoord (Pt K b) (Fin d)) (gs (Fin d)) := ⟨mm, map_wv hK hb hd k⟩
  have e : ∀ B : Pt K b → Fin d → ℝ, dot (fun j => √d * wv (cw K b d) B k j) (fun j => √d * wv (cw K b d) B k j)
      = d * wl K b d k B := by
    intro B
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, Real.mul_self_sqrt hd'.le, wl]
  have h1 := mp_int hp (mo_len (ι := Fin d)).aes
  have h2 := mp_int hp ((mo_len (ι := Fin d)).pow 2).aes
  simp only [e, mul_pow] at h1 h2
  rw [integral_const_mul, (integral_dot_self _).2, Fintype.card_fin] at h1
  rw [integral_const_mul, integral_len4, Fintype.card_fin] at h2
  constructor
  · exact mul_left_cancel₀ hd'.ne' (h1.trans (mul_one _).symm)
  · refine mul_left_cancel₀ (pow_ne_zero 2 hd'.ne') (h2.trans ?_)
    field_simp

/-- Law of one slot in training coordinates. -/
noncomputable def slB (K b d : ℕ) : Measure ((Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) :=
  (gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))

instance : IsProbabilityMeasure (slB K b d) := by unfold slB; infer_instance

/-- `⟨w_k(B), A_a⟩`. -/
noncomputable def yB (k : Fin K) (a : Pt K b) (q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) : ℝ :=
  dot (wv (cw K b d) q.2 k) (q.1 a)

lemma mo_yB (k : Fin K) (a : Pt K b) : Mo (slB K b d) (yB k a) :=
  Mo.dotm (fun j => (mo_wv _ k j).snd) (fun j => (mo_gc a j).fst)

lemma measurable_yB (k : Fin K) (a : Pt K b) : Measurable (yB (d := d) k a) :=
  measurable_dot₂ ((measurable_wv _ k).comp measurable_snd) ((measurable_pi_apply a).comp measurable_fst)

lemma yB_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) (a : Pt K b) :
    ∫ q, yB k a q ^ 2 ∂slB K b d = 1 := by
  rw [slB, integral_prod_symm _ ((mo_yB k a).pow 2).int]
  simp only [yB, row_sq]
  exact (integral_wl hK hb hd k).1

lemma yB_pair (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) {a a' : Pt K b} (h : a ≠ a') :
    ∫ q, yB k a q ^ 2 * yB k a' q ^ 2 ∂slB K b d = 1 + c4 / d := by
  rw [slB, integral_prod_symm _ (((mo_yB k a).pow 2).mul ((mo_yB k a').pow 2)).int]
  simp only [yB, row_pair _ h]
  exact (integral_wl hK hb hd k).2

lemma yB_four (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) (a : Pt K b) :
    ∫ q, yB k a q ^ 4 ∂slB K b d = m4 * (1 + c4 / d) := by
  rw [slB, integral_prod_symm _ ((mo_yB k a).pow 4).int]
  simp only [yB, row_four]
  rw [integral_const_mul]
  congr 1
  exact (integral_wl hK hb hd k).2

/-- Law of one slot in fold-sum coordinates. -/
noncomputable def slU (K b d : ℕ) : Measure ((Pt K b → Fin d → ℝ) × (Fin K → Fin d → ℝ)) :=
  (gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Fin K) (Fin d))

instance : IsProbabilityMeasure (slU K b d) := by unfold slU; infer_instance

/-- `cw √b ⟨A_a, β_l⟩`. -/
noncomputable def uB (a : Pt K b) (q : (Pt K b → Fin d → ℝ) × (Fin K → Fin d → ℝ)) (l : Fin K) : ℝ :=
  cw K b d * √b * dot (q.1 a) (q.2 l)

lemma measurable_uB (a : Pt K b) : Measurable (uB (d := d) a) :=
  Measurable.of_eval fun l =>
    (measurable_dot₂ ((measurable_pi_apply a).comp measurable_fst) ((measurable_pi_apply l).comp measurable_snd)).const_mul _

lemma mo_uB (a : Pt K b) (l : Fin K) : Mo (slU K b d) (fun q => uB a q l) :=
  (Mo.dotm (fun j => (mo_gc a j).fst) (fun j => (mo_gc l j).snd)).cmul _

lemma cw_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) : (cw K b d * √b) ^ 2 * d = ((K : ℝ) - 1)⁻¹ := by
  have hL := Lr_pos hK hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  rw [cw, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hd'.le, Real.sq_sqrt hb0.le, Lr]
  field_simp

lemma uB_sec (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) (l l' : Fin K) :
    ∫ q, uB a q l * uB a q l' ∂slU K b d = if l = l' then ((K : ℝ) - 1)⁻¹ else 0 := by
  rw [slU, integral_prod _ ((mo_uB a l).mul (mo_uB a l')).int]
  have e : ∀ (A : Pt K b → Fin d → ℝ) (β : Fin K → Fin d → ℝ), uB a (A, β) l * uB a (A, β) l'
      = (cw K b d * √b) ^ 2 * (dot (A a) (β l) * dot (A a) (β l')) := fun A β => by unfold uB; ring
  simp only [e]
  simp only [integral_const_mul, row_mul]
  by_cases h : l = l'
  · simp only [h, ite_true]
    have : ∫ A : Pt K b → Fin d → ℝ, dot (A a) (A a) ∂gaussCoord (Pt K b) (Fin d) = d := by
      refine (mp_int (measurePreserving_eval (fun _ : Pt K b => gs (Fin d)) a) (mo_len (ι := Fin d)).aes).trans ?_
      rw [(integral_dot_self _).2, Fintype.card_fin]
    rw [this, cw_sq hK hb hd]
  · simp [h]

lemma uB_four (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) (l : Fin K) :
    ∫ q, uB a q l ^ 4 ∂slU K b d ≤ m4 * (1 + c4) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [slU, integral_prod _ ((mo_uB a l).pow 4).int]
  have e : ∀ (A : Pt K b → Fin d → ℝ) (β : Fin K → Fin d → ℝ), uB a (A, β) l ^ 4
      = (cw K b d * √b) ^ 4 * dot (A a) (β l) ^ 4 := fun A β => by unfold uB; ring
  simp only [e]
  simp only [integral_const_mul, row_four]
  have : ∫ A : Pt K b → Fin d → ℝ, dot (A a) (A a) ^ 2 ∂gaussCoord (Pt K b) (Fin d) = (d : ℝ) ^ 2 + c4 * d := by
    refine (mp_int (measurePreserving_eval (fun _ : Pt K b => gs (Fin d)) a) ((mo_len (ι := Fin d)).pow 2).aes).trans ?_
    rw [integral_len4, Fintype.card_fin]
  rw [this]
  have h1 := cw_sq hK hb hd
  set t := (cw K b d * √b) ^ 2 with ht
  have h2 : (cw K b d * √b) ^ 4 * (m4 * ((d : ℝ) ^ 2 + c4 * d)) = m4 * ((t * d) ^ 2 * (1 + c4 / d)) := by
    rw [ht]; field_simp
  rw [h2, h1]
  have hm := one_le_m4
  have hc := c4_nonneg
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h3 : (((K : ℝ) - 1)⁻¹) ^ 2 ≤ 1 := by
    have : ((K : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h0 : 0 ≤ ((K : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith
  have h4 : c4 / d ≤ c4 := div_le_self hc hd1
  have h5 : 0 ≤ c4 / d := by positivity
  nlinarith [sq_nonneg (((K : ℝ) - 1)⁻¹)]

end
end PolyPrice
