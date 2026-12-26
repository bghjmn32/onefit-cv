import Secret.HatLaw
import Secret.PostFix
/-! # Splitting off the first hidden matrix -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

/-- Reading a standard normal vector along an injective map gives a standard normal vector. -/
theorem gs_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (e : ι → ι') (he : Function.Injective e) :
    (gs ι').map (fun x t => x (e t)) = gs ι := by
  have h := NetPrice.map_dot_eq (fun t : ι => fun j : ι' => if j = e t then (1 : ℝ) else 0) (fun t j : ι => if j = t then (1 : ℝ) else 0) fun s t => by
    rw [NetPrice.dot_single, NetPrice.dot_single]
    simp only [he.eq_iff]
  simp only [NetPrice.dot_single] at h
  rw [h]
  exact Measure.map_id

variable {K b d : ℕ}

/-- Hidden normals with the first matrix replaced by `h`. -/
def repl (y : Hid K d → ℝ) (h : Fin d × Fin d → ℝ) : Hid K d → ℝ :=
  Sum.elim (fun q => y (Sum.inl q)) (Sum.elim h fun s => y (Sum.inr (Sum.inr s)))

theorem measurable_repl : Measurable fun q : (Hid K d → ℝ) × (Fin d × Fin d → ℝ) => repl q.1 q.2 := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | i | i
  · have h : Measurable fun q : (Hid K d → ℝ) × (Fin d × Fin d → ℝ) => q.1 (Sum.inl i) := by fun_prop
    exact h
  · have h : Measurable fun q : (Hid K d → ℝ) × (Fin d × Fin d → ℝ) => q.2 i := by fun_prop
    exact h
  · have h : Measurable fun q : (Hid K d → ℝ) × (Fin d × Fin d → ℝ) => q.1 (Sum.inr (Sum.inr i)) := by fun_prop
    exact h

theorem gs_repl : ((gs (Hid K d)).prod (gs (Fin d × Fin d))).map (fun q => repl q.1 q.2) = gs (Hid K d) := by
  classical
  have ms : Measurable fun y : Hid K d ⊕ (Fin d × Fin d) → ℝ => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := by fun_prop
  rw [← NetPrice.gs_sum, Measure.map_map measurable_repl ms]
  let e : Hid K d → Hid K d ⊕ (Fin d × Fin d) :=
    Sum.elim (fun q => Sum.inl (Sum.inl q)) (Sum.elim (fun s => Sum.inr s) fun s => Sum.inl (Sum.inr (Sum.inr s)))
  have he : Function.Injective e := by
    rintro (a | a | a) (a' | a' | a') h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> rw [h]
  rw [← gs_reindex e he]
  congr 1
  funext y i
  rcases i with i | i | i <;> rfl

/-- A law over the hidden normals and more, with the first matrix drawn separately. -/
theorem prod_repl {B C : Type*} [MeasurableSpace B] [MeasurableSpace C] (μ : Measure B) [IsProbabilityMeasure μ] {Φ : (Hid K d → ℝ) × B → C}
    (hΦ : Measurable Φ) :
    ((gs (Hid K d)).prod μ).map Φ = ((gs (Hid K d)).prod ((gs (Fin d × Fin d)).prod μ)).map fun q => Φ (repl q.1 q.2.1, q.2.2) := by
  have h1 : (gs (Hid K d)).prod μ = (((gs (Hid K d)).prod (gs (Fin d × Fin d))).prod μ).map (Prod.map (fun q => repl q.1 q.2) id) := by
    rw [← Measure.map_prod_map _ _ measurable_repl measurable_id, Measure.map_id, gs_repl]
  have h2 : (((gs (Hid K d)).prod (gs (Fin d × Fin d))).prod μ).map MeasurableEquiv.prodAssoc = (gs (Hid K d)).prod ((gs (Fin d × Fin d)).prod μ) :=
    measurePreserving_prodAssoc _ _ _ |>.map_eq
  have m3 : Measurable fun q : (Hid K d → ℝ) × ((Fin d × Fin d → ℝ) × B) => Φ (repl q.1 q.2.1, q.2.2) :=
    hΦ.comp ((measurable_repl.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  rw [h1, Measure.map_map hΦ (measurable_repl.prodMap measurable_id), ← h2, Measure.map_map m3 MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- Coefficients of the hidden matrix in the output weights. -/
noncomputable def Bk (e0 : ℝ) (x : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ := fun j => √e0 * sc d * avec x k j

/-- Hidden coefficient of the unknown mean in `w_k`. -/
noncomputable def nu (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ) (k : Fin K) : ℝ := (κ : ℝ) ^ (3 / 4 : ℝ) * dot (sig y) (avec x k)

/-- Output weights without the first hidden matrix. -/
noncomputable def rr (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ) : Fin K → Fin d → ℝ :=
  fun k i => dot (cV hard e0 κ x k (Pi.single i 1) (uc x i)) (repl y 0)

theorem form0_repl (y : Hid K d → ℝ) (h : Fin d × Fin d → ℝ) (i : Fin d) (a : Fin d → ℝ) : form0 (repl y h) (Pi.single i 1) a = sc d * ∑ j, h (i, j) * a j := by
  unfold form0
  congr 1
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [repl]
  · intro k _ hk
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne hk]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem meanOf_postv (hd : 1 ≤ d) (x : Pt K b → Raw d) (g : Fin d → ℝ) (i : Fin d) : meanOf (postv x g) i = uc x i + √(th K b d) * g i := by
  have h1 : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  rw [uc_eq' hd]
  unfold meanOf postv sc
  field_simp

/-- The output weights as a function of the hidden matrix and the unknown part of the mean. -/
theorem wvec_repl (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ)
    (h : Fin d × Fin d → ℝ) (g : Fin d → ℝ) (k : Fin K) (i : Fin d) :
    wvec hard e0 κ (repl y h, postv x g) x k i = rr hard e0 κ x y k i + mv h (Bk e0 x k) i + √(th K b d) * nu κ x y k * g i := by
  rw [wvec_eq hK hb, meanOf_postv hd]
  unfold rr
  rw [dot_cV_apply, dot_cV_apply, form0_repl, form0_repl]
  have t1 : ∀ s, tform (repl y h) (tagOf hard s) (slot (avec x k) (Pi.single i 1) s) = tform (repl y 0) (tagOf hard s) (slot (avec x k) (Pi.single i 1) s) :=
    fun s => rfl
  have t2 : form1 (repl y h) (mk x k (Pi.single i 1)) (avec x k) = form1 (repl y 0) (mk x k (Pi.single i 1)) (avec x k) := rfl
  have t3 : ∀ h, sig (repl y h) = sig y := fun h => rfl
  have t4 : mv h (Bk e0 x k) i = √e0 * (sc d * ∑ j, h (i, j) * avec x k j) := by
    unfold mv Bk
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [t1, t2, t3, t4]
  unfold nu
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
  ring

theorem wcirc_repl (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ)
    (h : Fin d × Fin d → ℝ) : wcirc hard e0 κ x (repl y h) = Wm (Bk e0 x) (rr hard e0 κ x y) h := by
  funext k i
  have := wvec_repl hK hb hd hard e0 κ x y h 0 k i
  simp only [Pi.zero_apply, mul_zero, add_zero] at this
  exact this

/-- The error is linear in the unknown mean. -/
theorem linErr_shift (hd : 1 ≤ d) (x : Pt K b → Raw d) (g : Fin d → ℝ) (W : Fin K → Fin d → ℝ) :
    linErr (meanOf (postv x g)) x W = linErr (uc x) x W + √((K : ℝ) * b) / K * √(th K b d) * -dot g (Ws W) := by
  have h1 : meanOf (postv x g) = fun i => uc x i + √(th K b d) * g i := funext fun i => meanOf_postv hd x g i
  have h2 : dot g (Ws W) = ∑ k, dot g (W k) := NetPrice.dot_sum_right univ g fun k i => W k i
  rw [h1, h2]
  unfold linErr
  simp only [NetPrice.dot_add_left, NetPrice.dot_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `E ν_k² = κ^{3/2} |A_k|² / d`. -/
theorem nu_sq (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) : Integrable (fun y : Hid K d → ℝ => nu κ x y k ^ 2) (gs (Hid K d)) ∧
    ∫ y, nu κ x y k ^ 2 ∂gs (Hid K d) = ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * ((d : ℝ)⁻¹ * dot (avec x k) (avec x k)) := by
  let w : Hid K d → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun i => (κ : ℝ) ^ (3 / 4 : ℝ) * sc d * avec x k i))
  have h1 : ∀ y : Hid K d → ℝ, nu κ x y k = dot w y := fun y => by
    unfold nu sig
    simp only [dot, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : dot w w = ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * ((d : ℝ)⁻¹ * dot (avec x k) (avec x k)) := by
    have h3 : (d : ℝ)⁻¹ = sc d ^ 2 := by unfold sc; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    rw [h3]
    simp only [dot, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h1]
  rw [← h2]
  exact sq_lin w

end Secret
