import PriceLean.SameTable
import PriceLean.Gauss
/-! # Leave-one-out: normal rows with a sign

A row carries two standard normal numbers and a fair sign. Given the product of all signs, the losses are linear forms in the normal numbers.
The inner products of their coefficients do not depend on this product, so the losses are jointly normal. -/

open MeasureTheory ProbabilityTheory Finset
open TwoStepNetwork (signCoin signCoin_ae integral_signCoin)

namespace PriceOfTable
variable {K : ℕ}

section Params

/-- The scales of the rows for every value of the covariance. -/
theorem loo_params (hK : 2 ≤ K) {c₀ D₀ : ℝ} (hc₀ : -1 < c₀) (hD : 0 < D₀) : ∃ r : ℝ, ∀ c : ℝ, c₀ ≤ c → c ≤ K - 1 → ∃ t p q : ℝ,
    t ^ 2 + (p ^ 2 + (K - 1) * q ^ 2) = D₀ ∧ 2 * p * q + (K - 2) * q ^ 2 = c / (K - 1) * D₀ ∧ 2 * t * r = D₀ - c / (K - 1) * D₀ := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  have h0 : 0 < 1 + c₀ := by linarith
  have hR : 0 < 1 + 1 / (1 + c₀) := by positivity
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = (1 + 1 / (1 + c₀)) * D₀ :=
    ⟨√((1 + 1 / (1 + c₀)) * D₀), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  refine ⟨r, fun c h1 h2 => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = c / (K - 1) := ⟨_, rfl⟩
  have hc : (K - 1) * ρ = c := by rw [hρ]; field_simp
  have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hK1]; exact h2
  have ρ0 : -1 ≤ ρ := by rw [hρ, le_div_iff₀ hK1]; linarith
  rw [← hρ]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 * t * r = D₀ - ρ * D₀ := ⟨(D₀ - ρ * D₀) / (2 * r), by field_simp⟩
  -- the square of `t` is small
  have t1 : t ^ 2 * (4 * (1 + 1 / (1 + c₀))) = (1 - ρ) ^ 2 * D₀ := by
    have : t ^ 2 * (4 * r ^ 2) = ((1 - ρ) * D₀) ^ 2 := by rw [show (1 - ρ) * D₀ = 2 * t * r by rw [ht]; ring]; ring
    rw [hr2] at this
    exact mul_right_cancel₀ hD.ne' (by linear_combination this)
  have s1 : 0 ≤ 1 / (1 + c₀) := by positivity
  have s2 : 1 / (1 + c₀) * (1 + c₀) = 1 := by field_simp
  have t2 : t ^ 2 ≤ D₀ - ρ * D₀ := by
    have a1 : (1 - ρ) ^ 2 * D₀ ≤ (D₀ - ρ * D₀) * 4 := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ρ1) (by linarith : 0 ≤ 3 + ρ)) hD.le]
    nlinarith [mul_nonneg (sq_nonneg t) s1, mul_nonneg (mul_nonneg (sub_nonneg.2 ρ1) hD.le) s1]
  have t3 : t ^ 2 ≤ D₀ + c * D₀ := by
    have a1 : (1 - ρ) ^ 2 * D₀ ≤ 4 * D₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + ρ) (by linarith : 0 ≤ 3 - ρ)) hD.le]
    have a2 : t ^ 2 * (1 / (1 + c₀)) ≤ D₀ := by nlinarith [sq_nonneg t]
    have a3 := mul_le_mul_of_nonneg_right a2 h0.le
    rw [mul_assoc, s2, mul_one] at a3
    nlinarith [mul_le_mul_of_nonneg_right h1 hD.le]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ^ 2 = D₀ - t ^ 2 - ρ * D₀ := ⟨_, Real.sq_sqrt (by linarith)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B ^ 2 = D₀ - t ^ 2 + c * D₀ := ⟨_, Real.sq_sqrt (by linarith)⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, K * β = B - a := ⟨(B - a) / K, by field_simp⟩
  have key : K * β ^ 2 + 2 * a * β = ρ * D₀ :=
    mul_left_cancel₀ (show (K : ℝ) ≠ 0 by linarith) (by linear_combination (K * β + B - a + 2 * a) * hβ + hB - ha - D₀ * hc)
  exact ⟨t, a + β, β, by linear_combination ha + key, by linear_combination key, ht⟩

end Params

section Coefficients

/-- Coefficients of the losses: `t` and `p` for the own row, `r` and `q` for the other rows, `σ` is the product of the signs. -/
def looCoef (t r p q σ : ℝ) (k : Fin K) : Fin K → Fin 2 → ℝ :=
  fun j c => if c = 0 then (if j = k then t else r) else σ * (if j = k then p else q)

lemma lin_looCoef (t r p q σ : ℝ) (k : Fin K) (γ : Fin K → Fin 2 → ℝ) :
    lin (looCoef t r p q σ k) γ = t * γ k 0 + ∑ j with j ≠ k, r * γ j 0 + σ * (p * γ k 1 + ∑ j with j ≠ k, q * γ j 1) := by
  have h : ∀ (a b : ℝ) (f : Fin K → ℝ), ∑ j, (if j = k then a else b) * f j = a * f k + ∑ j with j ≠ k, b * f j := fun a b f => by
    rw [← Finset.add_sum_erase _ _ (mem_univ k), ite_eq_left rfl, Finset.filter_ne' univ k,
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]]
  have e : ∀ j, ∑ c, looCoef t r p q σ k j c * γ j c = (if j = k then t else r) * γ j 0 + σ * ((if j = k then p else q) * γ j 1) := fun j => by
    rw [Fin.sum_univ_two]; unfold looCoef; rw [ite_eq_left rfl, ite_eq_right one_ne_zero, mul_assoc]
  unfold lin
  simp only [e]
  rw [sum_add_distrib, h t r fun j => γ j 0, ← h p q fun j => γ j 1, Finset.mul_sum]

lemma sum_two_scales (t r : ℝ) (k l : Fin K) : ∑ j, (if j = k then t else r) * (if j = l then t else r)
    = if k = l then t ^ 2 + (K - 1) * r ^ 2 else 2 * t * r + (K - 2) * r ^ 2 := by
  have e : ∀ j, (if j = k then t else r) * (if j = l then t else r) = r ^ 2 + (if j = k then r * (t - r) else 0)
      + (if j = l then r * (t - r) else 0) + (if j = k then (if k = l then (t - r) ^ 2 else 0) else 0) := fun j => by
    rcases eq_or_ne j k with rfl | h1
    · rcases eq_or_ne j l with rfl | h2
      · simp only [ite_true]; ring
      · simp only [h2, ite_true, ite_false]; ring
    · rcases eq_or_ne j l with rfl | h2
      · simp only [h1, ite_true, ite_false]; ring
      · simp only [h1, h2, ite_false]; ring
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

/-- The inner products do not see the sign. -/
lemma ip_looCoef (t r p q : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k l : Fin K) :
    ip (looCoef t r p q σ k) (looCoef t r p q σ l) = (if k = l then t ^ 2 + (K - 1) * r ^ 2 else 2 * t * r + (K - 2) * r ^ 2)
      + if k = l then p ^ 2 + (K - 1) * q ^ 2 else 2 * p * q + (K - 2) * q ^ 2 := by
  rw [← sum_two_scales, ← sum_two_scales, ← sum_add_distrib]
  unfold ip
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  unfold looCoef
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
  rcases hσ with rfl | rfl <;> ring

/-- The joint law of the linear forms does not see the sign. -/
theorem mp_loo (t r p q : ℝ) :
    MeasurePreserving (fun (ω : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ)) k => lin (looCoef t r p q (∏ j, ω.2 j) k) ω.1)
      ((gaussCoord (Fin K) (Fin 2)).prod (Measure.pi fun _ => signCoin))
      ((gaussCoord (Fin K) (Fin 2)).map fun γ k => lin (looCoef t r p q 1 k) γ) := by
  have m1 : Measurable fun (γ : Fin K → Fin 2 → ℝ) k => lin (looCoef t r p q 1 k) γ := Measurable.of_eval fun k => measurable_lin _
  have : IsProbabilityMeasure ((gaussCoord (Fin K) (Fin 2)).map fun γ k => lin (looCoef t r p q 1 k) γ) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have h1 := Measure.measurePreserving_swap (μ := gaussCoord (Fin K) (Fin 2)) (ν := Measure.pi fun _ : Fin K => signCoin)
  have h2 : MeasurePreserving (fun w : (Fin K → ℝ) × (Fin K → Fin 2 → ℝ) => (w.1, fun k => lin (looCoef t r p q (∏ j, w.1 j) k) w.2))
      ((Measure.pi fun _ => signCoin).prod (gaussCoord (Fin K) (Fin 2)))
      ((Measure.pi fun _ => signCoin).prod ((gaussCoord (Fin K) (Fin 2)).map fun γ k => lin (looCoef t r p q 1 k) γ)) :=
    (MeasurePreserving.id _).skew_product
      (g := fun (s : Fin K → ℝ) (γ : Fin K → Fin 2 → ℝ) (k : Fin K) => lin (looCoef t r p q (∏ j, s j) k) γ)
      (Measurable.of_eval fun k => by simp only [Function.uncurry_def, lin_looCoef]; fun_prop) (by
        filter_upwards [signs_ae (K := K)] with s hs
        exact map_lin_eq_of_ip_eq _ _ fun k l => by rw [ip_looCoef _ _ _ _ (prod_sign _ hs), ip_looCoef _ _ _ _ (Or.inl rfl)])
  exact measurePreserving_snd.comp (h2.comp h1)

lemma law_lin (u : Fin K → Fin K → Fin 2 → ℝ) :
    (∀ k, MemLp (fun y : Fin K → ℝ => y k) 2 ((gaussCoord (Fin K) (Fin 2)).map fun γ k => lin (u k) γ)) ∧
    (∀ k, ∫ y, y k ∂(gaussCoord (Fin K) (Fin 2)).map (fun γ k => lin (u k) γ) = 0) ∧
    ∀ k l, ∫ y, y k * y l ∂(gaussCoord (Fin K) (Fin 2)).map (fun γ k => lin (u k) γ) = ip (u k) (u l) := by
  have m : Measurable fun (γ : Fin K → Fin 2 → ℝ) k => lin (u k) γ := Measurable.of_eval fun k => measurable_lin _
  have mp : MeasurePreserving (fun (γ : Fin K → Fin 2 → ℝ) k => lin (u k) γ) (gaussCoord (Fin K) (Fin 2)) _ := ⟨m, rfl⟩
  refine ⟨fun k => ?_, fun k => ?_, fun k l => ?_⟩
  · rw [memLp_map_measure_iff (measurable_pi_apply k).aestronglyMeasurable m.aemeasurable]
    exact memLp_lin (u k)
  · exact (Ladder.mp_integral (f := fun y : Fin K → ℝ => y k) mp (measurable_pi_apply k).aestronglyMeasurable).symm.trans (integral_lin (u k))
  · exact (Ladder.mp_integral (f := fun y : Fin K → ℝ => y k * y l) mp
      ((measurable_pi_apply k).mul (measurable_pi_apply l)).aestronglyMeasurable).symm.trans (integral_lin_mul (u k) (u l))

end Coefficients

section Rows

/-- A row: own loss, contribution to the risk of the other models, sign, and two contributions to the common part. -/
noncomputable def looRow (t r p q : ℝ) (w : (Fin 2 → ℝ) × ℝ) : Fin 5 → ℝ := ![t * w.1 0, r * w.1 0, w.2, p * w.1 1, q * w.1 1]

lemma measurable_looRow (t r p q : ℝ) : Measurable (looRow t r p q) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact (show Measurable fun w : (Fin 2 → ℝ) × ℝ => t * w.1 0 by fun_prop)
  · exact (show Measurable fun w : (Fin 2 → ℝ) × ℝ => r * w.1 0 by fun_prop)
  · exact (show Measurable fun w : (Fin 2 → ℝ) × ℝ => w.2 by fun_prop)
  · exact (show Measurable fun w : (Fin 2 → ℝ) × ℝ => p * w.1 1 by fun_prop)
  · exact (show Measurable fun w : (Fin 2 → ℝ) × ℝ => q * w.1 1 by fun_prop)

noncomputable def looPop (t r p q : ℝ) : Measure (Fin 5 → ℝ) :=
  ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin).map (looRow t r p q)

instance (t r p q : ℝ) : IsProbabilityMeasure (looPop t r p q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_looRow t r p q).aemeasurable).2 inferInstance

lemma mp_looSample (t r p q : ℝ) :
    MeasurePreserving (fun (ω : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ)) k => looRow t r p q (ω.1 k, ω.2 k))
      ((gaussCoord (Fin K) (Fin 2)).prod (Measure.pi fun _ => signCoin)) (Measure.pi fun _ => looPop t r p q) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Fin 2 → ℝ) ℝ (Fin K) (fun _ => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
    fun _ => signCoin).symm (MeasurableEquiv.arrowProdEquivProdArrow (Fin 2 → ℝ) ℝ (Fin K))
  have h2 : MeasurePreserving (fun (y : Fin K → (Fin 2 → ℝ) × ℝ) k => looRow t r p q (y k))
      (Measure.pi fun _ => (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin) (Measure.pi fun _ => looPop t r p q) :=
    measurePreserving_pi (fun _ : Fin K => (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin) (fun _ : Fin K => looPop t r p q)
      fun _ => ⟨measurable_looRow t r p q, rfl⟩
  exact h2.comp h1

/-- The law of a function of the sample that is a family of linear forms given the signs. -/
lemma mp_of_lin {t r p q r' : ℝ} {F : (Fin K → Fin 5 → ℝ) → Fin K → ℝ} (mF : Measurable F)
    (hF : ∀ (ω : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ)) k, F (fun j => looRow t r p q (ω.1 j, ω.2 j)) k = lin (looCoef t r' p q (∏ j, ω.2 j) k) ω.1) :
    MeasurePreserving F (Measure.pi fun _ => looPop t r p q)
      ((gaussCoord (Fin K) (Fin 2)).map fun γ k => lin (looCoef t r' p q 1 k) γ) := by
  refine ⟨mF, ?_⟩
  rw [← (mp_looSample t r p q).map_eq, Measure.map_map mF (mp_looSample t r p q).measurable, ← (mp_loo t r' p q).map_eq]
  congr 1
  exact funext fun ω => funext fun k => hF ω k

lemma normal_coord (c : Fin 2) : Integrable (fun x : Fin 2 → ℝ => x c) (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ x : Fin 2 → ℝ, x c ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 := by
  have ev := measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) c
  have i : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  exact ⟨ev.integrable_comp_of_integrable i, (Ladder.mp_integral ev i.aestronglyMeasurable).trans integral_id_gaussianReal⟩

lemma integrable_signCoin : Integrable (fun s : ℝ => s) signCoin := by
  refine memLp_one_iff_integrable.1 (MemLp.of_bound (by fun_prop) 1 ?_)
  filter_upwards [signCoin_ae] with x hx
  rcases hx with h | h <;> rw [h] <;> norm_num

lemma loo_sources (t p X a V : ℝ) :
    Integrable (fun w : (Fin 2 → ℝ) × ℝ => (t * w.1 0 + X) + (p * w.1 1 + V) * (w.2 * a))
      ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin) ∧
    ∫ w : (Fin 2 → ℝ) × ℝ, ((t * w.1 0 + X) + (p * w.1 1 + V) * (w.2 * a)) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin = X := by
  have j1 : Integrable (fun x : Fin 2 → ℝ => t * x 0 + X) (Measure.pi fun _ => gaussianReal 0 1) :=
    ((normal_coord 0).1.const_mul t).add (integrable_const X)
  have j2 : Integrable (fun x : Fin 2 → ℝ => p * x 1 + V) (Measure.pi fun _ => gaussianReal 0 1) :=
    ((normal_coord 1).1.const_mul p).add (integrable_const V)
  have i1 : Integrable (fun w : (Fin 2 → ℝ) × ℝ => t * w.1 0 + X) ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin) :=
    j1.comp_fst _
  have i2 : Integrable (fun w : (Fin 2 → ℝ) × ℝ => (p * w.1 1 + V) * (w.2 * a)) ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin) :=
    j2.mul_prod (integrable_signCoin.mul_const a)
  refine ⟨i1.add i2, ?_⟩
  have z1 : ∫ s : ℝ, s * a ∂signCoin = 0 := by rw [integral_mul_const, integral_signCoin]; norm_num
  have z2 : ∫ x : Fin 2 → ℝ, (t * x 0 + X) ∂(Measure.pi fun _ => gaussianReal 0 1) = X := by
    rw [integral_add ((normal_coord 0).1.const_mul t) (integrable_const X), integral_const_mul, (normal_coord 0).2]; simp
  rw [integral_add i1 i2, integral_prod_mul (fun x : Fin 2 → ℝ => p * x 1 + V) fun s : ℝ => s * a, z1, mul_zero, add_zero]
  exact (integral_fun_fst fun x : Fin 2 → ℝ => t * x 0 + X).trans (by rw [probReal_univ, one_smul, z2])

/-- The risk of a model is the contribution of its training rows. -/
lemma loo_new (t r p q X a V : ℝ) : Integrable (fun z : Fin 5 → ℝ => z 0 + X + z 2 * a * (z 3 + V)) (looPop t r p q) ∧
    ∫ z, (z 0 + X + z 2 * a * (z 3 + V)) ∂looPop t r p q = X := by
  have mp : MeasurePreserving (looRow t r p q) ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).prod signCoin) (looPop t r p q) :=
    ⟨measurable_looRow t r p q, rfl⟩
  have e : (fun z : Fin 5 → ℝ => z 0 + X + z 2 * a * (z 3 + V)) ∘ looRow t r p q
      = fun w => (t * w.1 0 + X) + (p * w.1 1 + V) * (w.2 * a) := funext fun w => by
    show t * w.1 0 + X + w.2 * a * (p * w.1 1 + V) = _
    ring
  have m : Measurable (fun z : Fin 5 → ℝ => z 0 + X + z 2 * a * (z 3 + V)) := by fun_prop
  obtain ⟨h1, h2⟩ := loo_sources t p X a V
  rw [← e] at h1 h2
  exact ⟨(mp.integrable_comp m.aestronglyMeasurable).1 h1, (Ladder.mp_integral mp m.aestronglyMeasurable).symm.trans h2⟩

end Rows

end PriceOfTable
