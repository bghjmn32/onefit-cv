import PolyPrice.Len
import PolyPrice.Split
/-! # Leaf noise: conditional law and moments of the conditional variance -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {S T U X : Type*} [Fintype S] [Fintype T] [Fintype U] [MeasurableSpace X] (μ : Measure X)
  [IsProbabilityMeasure μ]

lemma lf_reidx (e : S ≃ T) : MeasurePreserving (fun (x : T → X) (s : S) => x (e s))
    (Measure.pi fun _ : T => μ) (Measure.pi fun _ : S => μ) := by
  have hm : Measurable (fun (x : T → X) (s : S) => x (e s)) := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : T → X) (i : S) => x (e i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun t => s (e.symm t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    constructor
    · intro h t; simpa using h (e.symm t)
    · intro h i; simpa using h (e i)
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => μ (s i)

/-- `((s, t), u) ↔ (t, (s, u))`. -/
def lfE (S T U : Type*) : (S × T) × U ≃ T × (S × U) where
  toFun x := (x.1.2, (x.1.1, x.2))
  invFun y := ((y.2.1, y.1), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma lf_resh : MeasurePreserving (fun (Y : T → S × U → X) (s : S) (t : T) (u : U) => Y t (s, u))
    (Measure.pi fun _ : T => Measure.pi fun _ : S × U => μ)
    (Measure.pi fun _ : S => Measure.pi fun _ : T => Measure.pi fun _ : U => μ) := by
  have h1 := mp_uncurry (ι := T) (κ := S × U) μ
  have h2 := lf_reidx μ (lfE S T U)
  have h3 := mp_curry (ι := S × T) (κ := U) μ
  have h4 := mp_curry (ι := S) (κ := T) (Measure.pi fun _ : U => μ)
  exact h4.comp (h3.comp (h2.comp h1))

end

section
variable {K b m r d : ℕ}

/-- The leaf term for fixed coefficients `v`. -/
noncomputable def lY (v : Sl m r → Fin K → Fin d → ℝ) (X : Ft K b m r d) (p : Pt K b) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ s, dot (v (h, s) p.1) (X (h, s) p)

/-- Conditional variance `ν_k²`. -/
noncomputable def nu2 (v : Sl m r → Fin K → Fin d → ℝ) (k : Fin K) : ℝ :=
  (((r : ℝ) + 1) * m)⁻¹ * ∑ h, ∑ s, dot (v (h, s) k) (v (h, s) k)

lemma nu2_nonneg (v : Sl m r → Fin K → Fin d → ℝ) (k : Fin K) : 0 ≤ nu2 v k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dot_self_nonneg _)

lemma measurable_lY (v : Sl m r → Fin K → Fin d → ℝ) : Measurable (lY v : Ft K b m r d → Pt K b → ℝ) := by
  unfold lY NetPrice.dot; fun_prop

lemma lf_a0 (m r : ℕ) : (√(((r : ℝ) + 1) * m))⁻¹ * (√(((r : ℝ) + 1) * m))⁻¹ = (((r : ℝ) + 1) * m)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem map_lY (v : Sl m r → Fin K → Fin d → ℝ) :
    (ftM K b m r d).map (lY v) = (gs (Pt K b)).map fun N p => √(nu2 v p.1) * N p := by
  have h := lf_resh (S := Sl m r) (T := Pt K b) (U := Fin d) (gaussianReal 0 1)
  have h0 : ftM K b m r d = (Measure.pi fun _ : Sl m r => Measure.pi fun _ : Pt K b =>
      Measure.pi fun _ : Fin d => gaussianReal 0 1) := rfl
  rw [h0, ← h.map_eq, Measure.map_map (measurable_lY v) h.measurable]
  have e : (lY v) ∘ (fun (Y : Pt K b → Sl m r × Fin d → ℝ) (s : Sl m r) (t : Pt K b) (u : Fin d) => Y t (s, u))
      = fun Y p => dot (fun c : Sl m r × Fin d => (√(((r : ℝ) + 1) * m))⁻¹ * v c.1 p.1 c.2) (Y p) := by
    funext Y p
    simp only [Function.comp, lY, NetPrice.dot]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have h1 := map_rowdot (τ := Pt K b) (κ := Sl m r × Fin d) fun p c => (√(((r : ℝ) + 1) * m))⁻¹ * v c.1 p.1 c.2
  have e2 : ∀ p : Pt K b, dot (fun c : Sl m r × Fin d => (√(((r : ℝ) + 1) * m))⁻¹ * v c.1 p.1 c.2)
      (fun c => (√(((r : ℝ) + 1) * m))⁻¹ * v c.1 p.1 c.2) = nu2 v p.1 := by
    intro p
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, lf_a0, nu2]
    congr 1
    unfold NetPrice.dot
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [e2] at h1
  exact h1

lemma rr_pos (hr : 1 ≤ r) : 0 < rr r := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  unfold rr; positivity

lemma rr_sq (r : ℕ) : rr r ^ 2 = (r : ℝ) / ((r : ℝ) + 1) := Real.sq_sqrt (by positivity)

theorem tv_lY (hr : 1 ≤ r) (v : Sl m r → Fin K → Fin d → ℝ) :
    TVLe ((ftM K b m r d).map (lY v)) ((gs (Pt K b)).map fun N p => rr r * N p)
      (√(2 * ∑ p : Pt K b, (nu2 v p.1 / rr r ^ 2 - 1) ^ 2)) := by
  have hp := rr_pos hr
  have h := (tvLe_scale (fun p : Pt K b => √(nu2 v p.1) / rr r) fun p => by positivity).map
    (f := fun (N : Pt K b → ℝ) p => rr r * N p) (by fun_prop)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  have e : ((fun (N : Pt K b → ℝ) p => rr r * N p) ∘ fun (x : Pt K b → ℝ) i => √(nu2 v i.1) / rr r * x i)
      = fun N p => √(nu2 v p.1) * N p := by
    funext N p; simp only [Function.comp]; field_simp
  have e2 : ∀ p : Pt K b, (√(nu2 v p.1) / rr r) ^ 2 = nu2 v p.1 / rr r ^ 2 := fun p => by
    rw [div_pow, Real.sq_sqrt (nu2_nonneg v p.1)]
  rw [e, ← map_lY] at h
  simp only [e2] at h
  exact h

/-- `v` in the flat coordinates. -/
noncomputable def vF (f : Fl K b m r d) : Sl m r → Fin K → Fin d → ℝ := fun σ k => vv f σ.1 σ.2 k

lemma measurable_vF : Measurable fun f : Fl K b m r d => vF f :=
  Measurable.of_eval fun σ => Measurable.of_eval fun k => Measurable.of_eval fun j => measurable_vv σ.1 σ.2 k j

/-- Deviation of one group, `r⁻¹ ∑_s (|v_k^s|² - 1)`. -/
noncomputable def lR (k : Fin K) (ω : GB K b d r) : ℝ := (r : ℝ)⁻¹ * ∑ s, (dot (gv ω s k) (gv ω s k) - 1)

lemma lf_R (hK : 2 ≤ K) (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) :
    Mo (gpB K b d r) (lR k) ∧ ∫ ω, lR k ω ∂gpB K b d r = 0 ∧
      ∫ ω, lR k ω ^ 2 ∂gpB K b d r ≤ lenC r * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have m1 : ∀ s : Fin r, Mo (gpB K b d r) (fun ω => dot (gv ω s k) (gv ω s k) - 1) := fun s =>
    (mo_gvl s k).sub (Mo.const 1)
  have hR : Mo (gpB K b d r) (lR k) := (Mo.sum _ m1).cmul _
  refine ⟨hR, ?_, ?_⟩
  · unfold lR
    rw [integral_const_mul, integral_finsetSum _ fun s _ => (m1 s).int]
    have : ∀ s : Fin r, ∫ ω, (dot (gv ω s k) (gv ω s k) - 1) ∂gpB K b d r = 0 := fun s => by
      rw [integral_sub (mo_gvl s k).int (integrable_const _), (len_grp hK hb hd s k).1]; simp
    simp [this]
  · have hpt : ∀ ω : GB K b d r, lR k ω ^ 2 ≤ (r : ℝ)⁻¹ * ∑ s, (dot (gv ω s k) (gv ω s k) - 1) ^ 2 := by
      intro ω
      have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin r))) (f := fun s => dot (gv ω s k) (gv ω s k) - 1)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      unfold lR
      rw [mul_pow]
      calc _ ≤ ((r : ℝ)⁻¹) ^ 2 * (r * ∑ s, (dot (gv ω s k) (gv ω s k) - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    refine (integral_mono (hR.pow 2).int ((Mo.sum _ fun s => (m1 s).pow 2).cmul _).int hpt).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun s _ => ((m1 s).pow 2).int]
    calc (r : ℝ)⁻¹ * ∑ s : Fin r, ∫ ω, (dot (gv ω s k) (gv ω s k) - 1) ^ 2 ∂gpB K b d r
        ≤ (r : ℝ)⁻¹ * ∑ _s : Fin r, lenC r * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (len_grp hK hb hd s k).2) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr0.ne',
            one_mul]

lemma lf_dev (hr : 1 ≤ r) (hm : 1 ≤ m) (f : Fl K b m r d) (k : Fin K) :
    nu2 (vF f) k / rr r ^ 2 - 1 = (m : ℝ)⁻¹ * ∑ h, lR k (gr (prB f) h) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ h : Fin m, lR k (gr (prB f) h) = (r : ℝ)⁻¹ * ∑ s, dot (vF f (h, s) k) (vF f (h, s) k) - 1 := by
    intro h
    unfold lR
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hr0.ne'
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, nu2, rr_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

lemma lf_dL (hK : 2 ≤ K) (hd : (K - 1) * b ≤ d) : Lr K b ≤ d := by
  have h : (((K - 1) * b : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
  rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h

lemma lf_dpos (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) : 0 < d := by
  have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
  omega

lemma lf_dev_sq (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) (k : Fin K) :
    Mo (flM K b m r d) (fun f => nu2 (vF f) k / rr r ^ 2 - 1) ∧
      ∫ f, (nu2 (vF f) k / rr r ^ 2 - 1) ^ 2 ∂flM K b m r d ≤ 2 * lenC r * (Lr K b)⁻¹ / m := by
  have hd0 := lf_dpos hK hb hd
  have hL := Lr_pos hK hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2, h3⟩ := lf_R hK hr hb hd0 k
  have h4 : lenC r * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) ≤ 2 * lenC r * (Lr K b)⁻¹ := by
    have h5 : (d : ℝ)⁻¹ ≤ (Lr K b)⁻¹ := inv_anti₀ hL (lf_dL hK hd)
    have := mul_le_mul_of_nonneg_left h5 (lenC_nonneg r)
    linarith
  obtain ⟨h6, h7⟩ := avg_sq_gr (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) hm h1 h2
    (h3.trans h4)
  simp only [lf_dev hr hm]
  exact ⟨h6.comp mp_prB, (mp_int mp_prB (h6.pow 2).aes).trans_le h7⟩

lemma lf_err (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) :
    Integrable (fun f : Fl K b m r d => √(2 * ∑ p : Pt K b, (nu2 (vF f) p.1 / rr r ^ 2 - 1) ^ 2)) (flM K b m r d) ∧
      ∫ f, √(2 * ∑ p : Pt K b, (nu2 (vF f) p.1 / rr r ^ 2 - 1) ^ 2) ∂flM K b m r d ≤ √(8 * lenC r) / √m := by
  have hL := Lr_pos hK hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hC := lenC_nonneg r
  have mo1 : ∀ p : Pt K b, Mo (flM K b m r d) (fun f => (nu2 (vF f) p.1 / rr r ^ 2 - 1) ^ 2) := fun p =>
    (lf_dev_sq hK hr hm hb hd p.1).1.pow 2
  have hi : Mo (flM K b m r d) (fun f => 2 * ∑ p : Pt K b, (nu2 (vF f) p.1 / rr r ^ 2 - 1) ^ 2) :=
    (Mo.sum _ mo1).cmul 2
  obtain ⟨h1, h2⟩ := integral_sqrt_le (flM K b m r d) hi.int fun f =>
    mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ => sq_nonneg _)
  refine ⟨h1, h2.trans ?_⟩
  rw [← Real.sqrt_div (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ => (mo1 p).int]
  calc 2 * ∑ p : Pt K b, ∫ f, (nu2 (vF f) p.1 / rr r ^ 2 - 1) ^ 2 ∂flM K b m r d
      ≤ 2 * ∑ _p : Pt K b, 2 * lenC r * (Lr K b)⁻¹ / m := by
        gcongr with p _; exact (lf_dev_sq hK hr hm hb hd p.1).2
    _ = 4 * lenC r * ((K : ℝ) * b * (Lr K b)⁻¹) / m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring
    _ ≤ 4 * lenC r * 2 / m := by
        have h3 : (K : ℝ) * b * (Lr K b)⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hL, Lr]; nlinarith
        gcongr
    _ = 8 * lenC r / m := by ring

lemma measurable_lYv : Measurable fun q : Fl K b m r d × Ft K b m r d => lY (vF q.1) q.2 := by
  refine Measurable.of_eval fun p => ?_
  unfold lY
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun h _ => Finset.measurable_fun_sum _ fun s _ => ?_) _
  have h1 : Measurable fun q : Fl K b m r d × Ft K b m r d => vF q.1 (h, s) p.1 :=
    Measurable.of_eval fun j => (measurable_vv h s p.1 j).comp measurable_fst
  have h2 : Measurable fun q : Fl K b m r d × Ft K b m r d => q.2 (h, s) p := by fun_prop
  exact measurable_dot₂ h1 h2

theorem leaf_core (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d)
    {E : Type*} [MeasurableSpace E] {Ψ : Fl K b m r d × (Pt K b → ℝ) → E} (hΨ : Measurable Ψ) :
    TVLe (((flM K b m r d).prod (ftM K b m r d)).map fun q => Ψ (q.1, lY (vF q.1) q.2))
      (((flM K b m r d).prod (gs (Pt K b))).map fun q => Ψ (q.1, fun p => rr r * q.2 p)) (√(8 * lenC r) / √m) := by
  obtain ⟨h1, h2⟩ := lf_err (d := d) hK hr hm hb hd
  have mF : Measurable fun q : Fl K b m r d × Ft K b m r d => Ψ (q.1, lY (vF q.1) q.2) :=
    hΨ.comp (measurable_fst.prodMk measurable_lYv)
  have mF' : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => Ψ (q.1, fun p => rr r * q.2 p) :=
    hΨ.comp (measurable_fst.prodMk (by fun_prop))
  refine (tvLe_kernel (flM K b m r d) (ftM K b m r d) (gs (Pt K b)) mF mF' h1 fun f => ?_).mono h2
  have mA : Measurable fun y : Pt K b → ℝ => Ψ (f, y) := hΨ.comp measurable_prodMk_left
  have h := (tv_lY (b := b) hr (vF f)).map mA
  rw [Measure.map_map mA (measurable_lY _), Measure.map_map mA (by fun_prop)] at h
  exact h

end
end PolyPrice
