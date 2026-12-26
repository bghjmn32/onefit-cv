import PolyPrice.SlotM
import PolyPrice.Poly
/-! # Moments of lengths -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  (a : Measure α) (b : Measure β) (e : Measure γ) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure e]

lemma mp_x : MeasurePreserving (fun q : (α × β) × γ => ((q.1.1, q.2), q.1.2)) ((a.prod b).prod e) ((a.prod e).prod b) := by
  have h1 := measurePreserving_prodAssoc a b e
  have h2 := (MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ := b) (ν := e))
  have h3 := (measurePreserving_prodAssoc a e b).symm
  exact h3.comp (h2.comp h1)

end

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma map_combo (z : ι → ℝ) : (gaussCoord ι κ).map (fun G j => ∑ a, z a * G a j)
    = (gs κ).map (fun y j => √(dot z z) * y j) := by
  classical
  have h := map_lin_eq_of_ip_eq (ι := ι) (κ := κ) (ι' := Unit) (κ' := κ) (τ := κ)
    (fun j a c => z a * if c = j then 1 else 0) (fun j _ c => √(dot z z) * if c = j then 1 else 0) (fun s t => by
      have e1 : ∀ x : ℝ, ∑ c : κ, (x * if c = s then (1 : ℝ) else 0) * (x * if c = t then 1 else 0)
          = x * x * if s = t then 1 else 0 := by
        intro x
        rw [Finset.sum_eq_single s]
        · by_cases h : s = t <;> simp [h]
        · intro c _ hc; simp [hc]
        · simp
      unfold ip
      simp only [e1, Finset.univ_unique, Finset.sum_singleton]
      rw [Real.mul_self_sqrt (dot_self_nonneg z), ← Finset.sum_mul]
      rfl)
  have e1 : (fun (γ : ι → κ → ℝ) (j : κ) => lin (fun a c => z a * if c = j then (1 : ℝ) else 0) γ)
      = fun G j => ∑ a, z a * G a j := by
    funext G j; simp [lin]
  have e2 : (fun (γ : Unit → κ → ℝ) (j : κ) => lin (fun _ c => √(dot z z) * if c = j then (1 : ℝ) else 0) γ)
      = (fun (y : κ → ℝ) j => √(dot z z) * y j) ∘ fun γ => γ () := by
    funext G j; simp [lin]
  rw [e1, e2, ← Measure.map_map (by fun_prop) (by fun_prop), ← gs_eq] at h
  exact h

lemma mo_combo (z : ι → ℝ) (j : κ) : Mo (gaussCoord ι κ) (fun G => ∑ a, z a * G a j) :=
  Mo.sum _ fun a => (mo_gc a j).cmul _

lemma combo_len {d : ℕ} (hd : 0 < d) (z : ι → ℝ) :
    (∫ G : ι → Fin d → ℝ, dot (fun j => ∑ a, z a * G a j) (fun j => ∑ a, z a * G a j) ∂gaussCoord ι (Fin d)
        = d * dot z z) ∧
      ∫ G : ι → Fin d → ℝ, (dot (fun j => ∑ a, z a * G a j) (fun j => ∑ a, z a * G a j) - 1) ^ 2 ∂gaussCoord ι (Fin d)
        = (d * dot z z - 1) ^ 2 + c4 / d * (d * dot z z) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have mV : Measurable fun (G : ι → Fin d → ℝ) (j : Fin d) => ∑ a, z a * G a j := by fun_prop
  have mS : Measurable fun (y : Fin d → ℝ) (j : Fin d) => √(dot z z) * y j := by fun_prop
  have md : Measurable fun v : Fin d → ℝ => dot v v := measurable_dot₂ measurable_id measurable_id
  have key : ∀ F : (Fin d → ℝ) → ℝ, Measurable F →
      ∫ G : ι → Fin d → ℝ, F (fun j => ∑ a, z a * G a j) ∂gaussCoord ι (Fin d)
        = ∫ y, F (fun j => √(dot z z) * y j) ∂gs (Fin d) := by
    intro F hF
    rw [← integral_map (φ := fun (G : ι → Fin d → ℝ) (j : Fin d) => ∑ a, z a * G a j) mV.aemeasurable
      hF.aestronglyMeasurable, map_combo, integral_map mS.aemeasurable hF.aestronglyMeasurable]
  have e : ∀ y : Fin d → ℝ, dot (fun j => √(dot z z) * y j) (fun j => √(dot z z) * y j) = dot z z * dot y y := by
    intro y
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, Real.mul_self_sqrt (dot_self_nonneg z)]
  constructor
  · rw [key _ md]
    simp only [e]
    rw [integral_const_mul, (integral_dot_self _).2, Fintype.card_fin]; ring
  · rw [key (fun v => (dot v v - 1) ^ 2) ((md.sub_const 1).pow_const 2)]
    simp only [e]
    have e2 : ∀ y : Fin d → ℝ, (dot z z * dot y y - 1) ^ 2
        = dot z z ^ 2 * dot y y ^ 2 - (2 * dot z z * dot y y - 1) := fun y => by ring
    simp only [e2]
    rw [integral_sub ((mo_len.pow 2).cmul _).int ((mo_len.cmul _).sub (Mo.const 1)).int, integral_const_mul,
      integral_len4, integral_sub (mo_len.cmul _).int (integrable_const _), integral_const_mul, (integral_dot_self _).2,
      Fintype.card_fin]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    field_simp; ring

end

lemma integral_erase {r : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : X × Y → ℝ} (hF : Measurable F) (s : Fin r) :
    ∫ q, ∏ s' ∈ univ.erase s, F (q.1 s', q.2 s') ∂((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν))
      = (∫ x, F x ∂(μ.prod ν)) ^ (r - 1) := by
  have e : ∀ q : (Fin r → X) × (Fin r → Y), ∏ s' ∈ univ.erase s, F (q.1 s', q.2 s')
      = ∏ s', (fun x => if s' = s then (1 : ℝ) else F x) (q.1 s', q.2 s') := by
    intro q
    rw [← one_mul (∏ s' ∈ univ.erase s, F (q.1 s', q.2 s')), prod_upd s 1 fun s' => F (q.1 s', q.2 s')]
  simp only [e]
  rw [integral_slots μ ν (fun s' x => if s' = s then (1 : ℝ) else F x) fun s' => by
    by_cases h : s' = s
    · simp only [h, ite_true]; exact measurable_const
    · simp only [h, ite_false]; exact hF]
  have h2 : ∀ s' : Fin r, ∫ x, (if s' = s then (1 : ℝ) else F x) ∂(μ.prod ν) = if s' = s then 1 else ∫ x, F x ∂(μ.prod ν) := by
    intro s'
    by_cases h : s' = s <;> simp [h]
  simp only [h2]
  rw [← prod_upd s 1 fun _ => ∫ x, F x ∂(μ.prod ν), one_mul, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]

lemma bern (n : ℕ) {c x : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 + c * x) ^ n ≤ 1 + ((1 + c) ^ n - 1) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hP : (1 : ℝ) ≤ (1 + c) ^ n := one_le_pow₀ (by linarith)
    have hq : 0 ≤ 1 + c * x := by positivity
    calc (1 + c * x) ^ (n + 1) = (1 + c * x) ^ n * (1 + c * x) := pow_succ _ _
      _ ≤ (1 + ((1 + c) ^ n - 1) * x) * (1 + c * x) := mul_le_mul_of_nonneg_right ih hq
      _ ≤ 1 + ((1 + c) ^ (n + 1) - 1) * x := by
          have h3 : 0 ≤ ((1 + c) ^ n - 1) * c * (x * (1 - x)) :=
            mul_nonneg (mul_nonneg (by linarith) hc) (mul_nonneg h0 (by linarith))
          rw [pow_succ]
          nlinarith

section grp
variable {K b d r : ℕ}

/-- Coordinates of one group, `((A, B), g)`. -/
abbrev GB (K b d r : ℕ) := ((Fin r → Pt K b → Fin d → ℝ) × (Fin r → Pt K b → Fin d → ℝ)) × (Pt K b → ℝ)

/-- Law of the coordinates of one group. -/
noncomputable def gpB (K b d r : ℕ) : Measure (GB K b d r) :=
  gpM (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) r

instance : IsProbabilityMeasure (gpB K b d r) := by unfold gpB; infer_instance

/-- `∏_{s'≠s} ⟨w_k^{s'}, A_a^{s'}⟩`. -/
noncomputable def gc (ω : GB K b d r) (s : Fin r) (k : Fin K) (a : Pt K b) : ℝ :=
  ∏ s' ∈ univ.erase s, yB k a (ω.1.1 s', ω.1.2 s')

/-- `v_k^s` in the coordinates of one group. -/
noncomputable def gv (ω : GB K b d r) (s : Fin r) (k : Fin K) : Fin d → ℝ := fun j =>
  cw K b d * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), ω.2 a * gc ω s k a * ω.1.1 s a j

/-- Coefficients of `v`. -/
noncomputable def gz (ω : GB K b d r) (s : Fin r) (k : Fin K) (a : Pt K b) : ℝ :=
  if a.1 ≠ k then cw K b d * (ω.2 a * gc ω s k a) else 0

lemma gv_eq (ω : GB K b d r) (s : Fin r) (k : Fin K) : gv ω s k = fun j => ∑ a, gz ω s k a * ω.1.1 s a j := by
  funext j
  unfold gv gz
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.1 = k
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ite_true]; ring

lemma mp_slot (s : Fin r) : MeasurePreserving (fun ω : GB K b d r => (ω.1.1 s, ω.1.2 s)) (gpB K b d r) (slB K b d) :=
  ((measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) s).prod
    (measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) s)).comp measurePreserving_fst

lemma mo_gc' (s : Fin r) (k : Fin K) (a : Pt K b) : Mo (gpB K b d r) (fun ω => gc ω s k a) :=
  Mo.prod _ fun s' => (mo_yB k a).comp (mp_slot s')

lemma mo_gg (a : Pt K b) : Mo (gpB K b d r) (fun ω => ω.2 a) := (mo_gs a).comp measurePreserving_snd

lemma mo_gA (s : Fin r) (a : Pt K b) (j : Fin d) : Mo (gpB K b d r) (fun ω => ω.1.1 s a j) :=
  ((mo_gc a j).fst).comp (mp_slot s)

lemma mo_gz (s : Fin r) (k : Fin K) (a : Pt K b) : Mo (gpB K b d r) (fun ω => gz ω s k a) := by
  unfold gz
  by_cases h : a.1 = k
  · simp only [h, ne_eq, not_true_eq_false, ite_false]; exact Mo.const 0
  · simp only [h, ne_eq, not_false_eq_true, ite_true]; exact ((mo_gg a).mul (mo_gc' s k a)).cmul _

lemma mo_gv (s : Fin r) (k : Fin K) (j : Fin d) : Mo (gpB K b d r) (fun ω => gv ω s k j) :=
  (Mo.sum _ fun a => ((mo_gg a).mul (mo_gc' s k a)).mul (mo_gA s a j)).cmul _

lemma mo_gvl (s : Fin r) (k : Fin K) : Mo (gpB K b d r) (fun ω => dot (gv ω s k) (gv ω s k)) :=
  Mo.dotm (mo_gv s k) (mo_gv s k)

/-- Replaces `A` in slot `s` by a new sample. -/
def up1 (s : Fin r) (q : GB K b d r × (Pt K b → Fin d → ℝ)) : GB K b d r :=
  ((Function.update q.1.1.1 s q.2, q.1.1.2), q.1.2)

lemma mp_up1 (s : Fin r) : MeasurePreserving (up1 s) ((gpB K b d r).prod (gaussCoord (Pt K b) (Fin d))) (gpB K b d r) := by
  have h0 := mp_update (S := Fin r) (gaussCoord (Pt K b) (Fin d)) s
  have h1 := mp_x ((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod
    (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d))) (gs (Pt K b)) (gaussCoord (Pt K b) (Fin d))
  have h2 := mp_x (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d))
    (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d))
  exact (((h0.prod (MeasurePreserving.id _)).comp h2).prod (MeasurePreserving.id _)).comp h1

lemma gz_up1 (s : Fin r) (k : Fin K) (q : GB K b d r × (Pt K b → Fin d → ℝ)) : gz (up1 s q) s k = gz q.1 s k := by
  funext a
  unfold gz
  have : gc (up1 s q) s k a = gc q.1 s k a := by
    unfold gc up1
    refine Finset.prod_congr rfl fun s' hs' => ?_
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hs')]
  rw [this]
  rfl

/-- Average of `|v|²` given the other coordinates. -/
noncomputable def gT (ω : GB K b d r) (s : Fin r) (k : Fin K) : ℝ := d * dot (gz ω s k) (gz ω s k)

lemma mo_gT (s : Fin r) (k : Fin K) : Mo (gpB K b d r) (fun ω => gT ω s k) :=
  (Mo.dotm (mo_gz s k) (mo_gz s k)).cmul _

lemma len_cond (hd : 0 < d) (s : Fin r) (k : Fin K) :
    (∫ ω, dot (gv ω s k) (gv ω s k) ∂gpB K b d r = ∫ ω, gT ω s k ∂gpB K b d r) ∧
      ∫ ω, (dot (gv ω s k) (gv ω s k) - 1) ^ 2 ∂gpB K b d r
        = ∫ ω, ((gT ω s k - 1) ^ 2 + c4 / d * gT ω s k ^ 2) ∂gpB K b d r := by
  have e : ∀ (ω : GB K b d r) (x : Pt K b → Fin d → ℝ), gv (up1 s (ω, x)) s k = fun j => ∑ a, gz ω s k a * x a j := by
    intro ω x
    rw [gv_eq, gz_up1]
    funext j
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [up1]
  have m1 := mo_gvl (K := K) (b := b) (d := d) s k
  have m2 := (m1.sub (Mo.const 1)).pow 2
  constructor
  · rw [← mp_int (mp_up1 s) m1.aes, integral_prod _ (m1.comp (mp_up1 s)).int]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [e]
    exact (combo_len hd _).1
  · rw [← mp_int (mp_up1 s) m2.aes, integral_prod _ (m2.comp (mp_up1 s)).int]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [e]
    exact (combo_len hd _).2

/-- `g_a² c_a²`. -/
noncomputable def gX (ω : GB K b d r) (s : Fin r) (k : Fin K) (a : Pt K b) : ℝ := ω.2 a ^ 2 * gc ω s k a ^ 2

lemma mo_gX (s : Fin r) (k : Fin K) (a : Pt K b) : Mo (gpB K b d r) (fun ω => gX ω s k a) :=
  ((mo_gg a).pow 2).mul ((mo_gc' s k a).pow 2)

lemma cw_sq' (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) : cw K b d ^ 2 * d = (Lr K b)⁻¹ := by
  have hL := Lr_pos hK hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [cw, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hd'.le]
  field_simp

lemma gT_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (ω : GB K b d r) (s : Fin r) (k : Fin K) :
    gT ω s k = (Lr K b)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), gX ω s k a := by
  unfold gT NetPrice.dot
  have e : ∀ a : Pt K b, gz ω s k a * gz ω s k a = cw K b d ^ 2 * if a.1 ≠ k then gX ω s k a else 0 := by
    intro a
    unfold gz gX
    by_cases h : a.1 = k
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, ite_true]; ring
  simp only [e]
  rw [← Finset.mul_sum, ← Finset.sum_filter, ← mul_assoc, mul_comm (d : ℝ), cw_sq' hK hb hd]

lemma gsum_sq (a : Pt K b) : ∫ g, g a ^ 2 ∂gs (Pt K b) = 1 :=
  (mp_int (measurePreserving_eval (fun _ : Pt K b => gaussianReal 0 1) a) (mo_gauss.pow 2).aes).trans int_sq_gauss

lemma gsum_four (a : Pt K b) : ∫ g, g a ^ 2 * g a ^ 2 ∂gs (Pt K b) = m4 := by
  have e : ∀ g : Pt K b → ℝ, g a ^ 2 * g a ^ 2 = g a ^ 4 := fun g => by ring
  simp only [e]
  exact (mp_int (measurePreserving_eval (fun _ : Pt K b => gaussianReal 0 1) a) (mo_gauss.pow 4).aes).trans rfl

lemma gsum_pair {a a' : Pt K b} (h : a ≠ a') : ∫ g, g a ^ 2 * g a' ^ 2 ∂gs (Pt K b) = 1 := by
  have h1 : MeasurePreserving (fun g : Pt K b → ℝ => (g a, g a')) (gs (Pt K b)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, map_pair (gaussianReal 0 1) h⟩
  have hF : Mo ((gaussianReal 0 1).prod (gaussianReal 0 1)) (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 2) :=
    (mo_gauss.pow 2).fst.mul (mo_gauss.pow 2).snd
  refine (mp_int h1 hF.aes).trans ?_
  rw [integral_prod_mul (fun x : ℝ => x ^ 2) fun x : ℝ => x ^ 2, int_sq_gauss, one_mul]

lemma gX_one (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (s : Fin r) (k : Fin K) (a : Pt K b) :
    ∫ ω, gX ω s k a ∂gpB K b d r = 1 := by
  have e : ∀ ω : GB K b d r, gX ω s k a = (∏ s' ∈ univ.erase s, yB k a (ω.1.1 s', ω.1.2 s') ^ 2) * ω.2 a ^ 2 := by
    intro ω; unfold gX gc; rw [Finset.prod_pow, mul_comm]
  simp only [e]
  unfold gpB gpM
  rw [integral_prod_mul (fun q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Pt K b → Fin d → ℝ) =>
    ∏ s' ∈ univ.erase s, yB k a (q.1 s', q.2 s') ^ 2) fun g : Pt K b → ℝ => g a ^ 2, gsum_sq, mul_one,
    integral_erase _ _ (F := fun x => yB k a x ^ 2) ((measurable_yB k a).pow_const 2) s]
  have := yB_sq hK hb hd k a
  unfold slB at this
  rw [this, one_pow]

lemma gX_two (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (s : Fin r) (k : Fin K) (a a' : Pt K b) :
    ∫ ω, gX ω s k a * gX ω s k a' ∂gpB K b d r
      = if a = a' then m4 * (m4 * (1 + c4 / d)) ^ (r - 1) else (1 + c4 / d) ^ (r - 1) := by
  have e : ∀ ω : GB K b d r, gX ω s k a * gX ω s k a'
      = (∏ s' ∈ univ.erase s, yB k a (ω.1.1 s', ω.1.2 s') ^ 2 * yB k a' (ω.1.1 s', ω.1.2 s') ^ 2)
        * (ω.2 a ^ 2 * ω.2 a' ^ 2) := by
    intro ω; unfold gX gc; rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]; ring
  simp only [e]
  unfold gpB gpM
  rw [integral_prod_mul (fun q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Pt K b → Fin d → ℝ) =>
    ∏ s' ∈ univ.erase s, yB k a (q.1 s', q.2 s') ^ 2 * yB k a' (q.1 s', q.2 s') ^ 2)
      fun g : Pt K b → ℝ => g a ^ 2 * g a' ^ 2,
    integral_erase _ _ (F := fun x => yB k a x ^ 2 * yB k a' x ^ 2)
      (((measurable_yB k a).pow_const 2).mul ((measurable_yB k a').pow_const 2)) s]
  by_cases h : a = a'
  · subst h
    rw [ite_eq_left rfl, gsum_four]
    have := yB_four hK hb hd k a
    unfold slB at this
    have e4 : ∀ x : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ), yB k a x ^ 2 * yB k a x ^ 2 = yB k a x ^ 4 := fun x => by ring
    simp only [e4]
    rw [this, mul_comm]
  · rw [ite_eq_right h, gsum_pair h, mul_one]
    have := yB_pair hK hb hd k h
    unfold slB at this
    rw [this]

/-- Constant in the second moment of the length. -/
noncomputable def lenC (r : ℕ) : ℝ := (1 + c4) * (m4 * (m4 * (1 + c4)) ^ (r - 1) + (1 + c4) ^ (r - 1)) + c4

lemma lenC_nonneg (r : ℕ) : 0 ≤ lenC r := by
  have := c4_nonneg; have := one_le_m4
  unfold lenC; positivity

lemma gT_one (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (s : Fin r) (k : Fin K) : ∫ ω, gT ω s k ∂gpB K b d r = 1 := by
  simp only [gT_eq hK hb hd]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => (mo_gX s k a).int]
  simp only [gX_one hK hb hd]
  rw [card_off hK, inv_mul_cancel₀ (Lr_pos hK hb).ne']

lemma gT_two (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (s : Fin r) (k : Fin K) :
    ∫ ω, (gT ω s k - 1) ^ 2 ∂gpB K b d r
      ≤ m4 * (m4 * (1 + c4)) ^ (r - 1) * (Lr K b)⁻¹ + (1 + c4) ^ (r - 1) * (d : ℝ)⁻¹ := by
  have hL := Lr_pos hK hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := c4_nonneg
  have hm := one_le_m4
  set S := univ.filter (fun a : Pt K b => a.1 ≠ k) with hS
  have hcard : ∑ _a ∈ S, (1 : ℝ) = Lr K b := card_off hK k
  set M := m4 * (m4 * (1 + c4)) ^ (r - 1) with hM
  set B := (1 + c4) ^ (r - 1) with hB
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have e : ∀ ω : GB K b d r, (gT ω s k - 1) ^ 2
      = ((Lr K b)⁻¹) ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, (gX ω s k a - 1) * (gX ω s k a' - 1) := by
    intro ω
    have h1 : gT ω s k - 1 = (Lr K b)⁻¹ * ∑ a ∈ S, (gX ω s k a - 1) := by
      rw [gT_eq hK hb hd, ← hS, Finset.sum_sub_distrib, hcard]; field_simp
    rw [h1, mul_pow, sq (∑ a ∈ S, (gX ω s k a - 1)), Finset.sum_mul_sum]
  simp only [e]
  have hmo : ∀ a a' : Pt K b, Mo (gpB K b d r) (fun ω => (gX ω s k a - 1) * (gX ω s k a' - 1)) := fun a a' =>
    ((mo_gX s k a).sub (Mo.const 1)).mul ((mo_gX s k a').sub (Mo.const 1))
  rw [integral_const_mul, integral_finsetSum _ fun a _ => (Mo.sum _ fun a' => hmo a a').int]
  have h2 : ∀ a ∈ S, ∫ ω, ∑ a' ∈ S, (gX ω s k a - 1) * (gX ω s k a' - 1) ∂gpB K b d r
      ≤ ∑ a' ∈ S, ((if a = a' then M else 0) + B * (d : ℝ)⁻¹) := by
    intro a _
    rw [integral_finsetSum _ fun a' _ => (hmo a a').int]
    refine Finset.sum_le_sum fun a' _ => ?_
    have e2 : ∀ ω : GB K b d r, (gX ω s k a - 1) * (gX ω s k a' - 1)
        = gX ω s k a * gX ω s k a' - (gX ω s k a + gX ω s k a' - 1) := fun ω => by ring
    simp only [e2]
    rw [integral_sub ((mo_gX s k a).mul (mo_gX s k a')).int (((mo_gX s k a).add (mo_gX s k a')).sub (Mo.const 1)).int,
      integral_sub ((mo_gX s k a).add (mo_gX s k a')).int (integrable_const _),
      integral_add (mo_gX s k a).int (mo_gX s k a').int, gX_one hK hb hd, gX_one hK hb hd, gX_two hK hb hd]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    have hx1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
    have hx0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
    by_cases h : a = a'
    · simp only [h, ite_true]
      have h3 : m4 * (m4 * (1 + c4 / d)) ^ (r - 1) ≤ M := by
        rw [hM]
        have : c4 / d ≤ c4 := div_le_self hc hd1
        gcongr
      have h4 : 0 ≤ B * (d : ℝ)⁻¹ := by positivity
      linarith
    · simp only [h, ite_false]
      have h3 := bern (r - 1) hc hx0 hx1
      rw [← div_eq_mul_inv] at h3
      have h4 : (B - 1) * (d : ℝ)⁻¹ ≤ B * (d : ℝ)⁻¹ := by nlinarith
      linarith
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by positivity)).trans (le_of_eq ?_)
  have h5 : ∀ a ∈ S, ∑ a' ∈ S, ((if a = a' then M else 0) + B * (d : ℝ)⁻¹) = M + Lr K b * (B * (d : ℝ)⁻¹) := by
    intro a ha
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left ha, ← hcard, Finset.sum_mul]
    simp only [one_mul]
  rw [Finset.sum_congr rfl h5]
  have h6 : ∑ _a ∈ S, (M + Lr K b * (B * (d : ℝ)⁻¹)) = Lr K b * (M + Lr K b * (B * (d : ℝ)⁻¹)) := by
    have hcard' : (S.card : ℝ) = Lr K b := by rw [← hcard]; simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard']
  rw [h6]
  have := hL.ne'
  field_simp

theorem len_grp (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (s : Fin r) (k : Fin K) :
    (∫ ω, dot (gv ω s k) (gv ω s k) ∂gpB K b d r = 1) ∧
      ∫ ω, (dot (gv ω s k) (gv ω s k) - 1) ^ 2 ∂gpB K b d r ≤ lenC r * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) := by
  obtain ⟨h1, h2⟩ := len_cond (K := K) (b := b) hd s k
  refine ⟨h1.trans (gT_one hK hb hd s k), ?_⟩
  have hT := mo_gT (K := K) (b := b) (d := d) s k
  have hL := Lr_pos hK hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := c4_nonneg
  have hm := one_le_m4
  rw [h2, integral_add ((hT.sub (Mo.const 1)).pow 2).int ((hT.pow 2).cmul _).int, integral_const_mul]
  have e : ∀ ω : GB K b d r, gT ω s k ^ 2 = (gT ω s k - 1) ^ 2 + (2 * gT ω s k - 1) := fun ω => by ring
  have h3 : ∫ ω, gT ω s k ^ 2 ∂gpB K b d r = ∫ ω, (gT ω s k - 1) ^ 2 ∂gpB K b d r + 1 := by
    simp only [e]
    rw [integral_add ((hT.sub (Mo.const 1)).pow 2).int ((hT.cmul 2).sub (Mo.const 1)).int,
      integral_sub (hT.cmul 2).int (integrable_const _), integral_const_mul, gT_one hK hb hd]
    simp; norm_num
  rw [h3]
  have h4 := gT_two hK hb hd s k
  set I := ∫ ω, (gT ω s k - 1) ^ 2 ∂gpB K b d r
  have hI : 0 ≤ I := integral_nonneg fun ω => sq_nonneg _
  have hx : c4 / d ≤ c4 := div_le_self hc hd1
  have hx0 : 0 ≤ c4 / d := by positivity
  set M := m4 * (m4 * (1 + c4)) ^ (r - 1) with hM
  set B := (1 + c4) ^ (r - 1) with hB
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hl : 0 ≤ (Lr K b)⁻¹ := by positivity
  have hdi : 0 ≤ (d : ℝ)⁻¹ := by positivity
  calc I + c4 / d * (I + 1) = (1 + c4 / d) * I + c4 * (d : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ (1 + c4) * (M * (Lr K b)⁻¹ + B * (d : ℝ)⁻¹) + c4 * (d : ℝ)⁻¹ := by gcongr
    _ ≤ (1 + c4) * ((M + B) * ((Lr K b)⁻¹ + (d : ℝ)⁻¹)) + c4 * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) := by
        have h5 : M * (Lr K b)⁻¹ + B * (d : ℝ)⁻¹ ≤ (M + B) * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) := by
          nlinarith [mul_nonneg hM0 hdi, mul_nonneg hB0 hl]
        have h6 : c4 * (d : ℝ)⁻¹ ≤ c4 * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) := by nlinarith [mul_nonneg hc hl]
        have h7 : (0 : ℝ) ≤ 1 + c4 := by linarith
        linarith [mul_le_mul_of_nonneg_left h5 h7]
    _ = lenC r * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) := by unfold lenC; rw [← hM, ← hB]; ring

end grp

section
variable {K b m r d : ℕ}

/-- Keeps only the coordinates used in training, `((A, B), g)`. -/
def prB (f : Fl K b m r d) : ((Ft K b m r d) × (Ft K b m r d)) × (Fin m → Pt K b → ℝ) := ((f.1.1, f.1.2.1), f.2.1)

lemma mp_prB : MeasurePreserving (prB : Fl K b m r d → _) (flM K b m r d)
    (toM (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) m r) := by
  have h1 : MeasurePreserving (Prod.fst : Ft K b m r d × Ft K b m r d → _) ((ftM K b m r d).prod (ftM K b m r d))
    (ftM K b m r d) := measurePreserving_fst
  have h2 := (MeasurePreserving.id (ftM K b m r d)).prod h1
  have h3 : MeasurePreserving (Prod.fst : (Fin m → Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)) → _)
    ((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b))))
    (Measure.pi fun _ : Fin m => gs (Pt K b)) := measurePreserving_fst
  exact h2.prod h3

lemma mp_grp (h : Fin m) : MeasurePreserving (fun f : Fl K b m r d => gr (prB f) h) (flM K b m r d) (gpB K b d r) :=
  (mp_gr _ _ _ h).comp mp_prB

lemma vv_eq (f : Fl K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) : vv f h s k = gv (gr (prB f) h) s k := rfl

end

theorem len_mom : LenStmt := by
  intro K r hK hr
  have hc := c4_nonneg
  have hlc := lenC_nonneg r
  refine ⟨(1 + c4) ^ r + (2 * lenC r + 1), fun m b d hb hd h k => ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) ≤ (1 + c4) ^ r := by positivity
  -- `∏_s |w_k^{hs}|²`
  have hW : ∀ n : ℕ, ∫ f : Fl K b m r d, (∏ s, wl K b d k (f.1.2.1 (h, s))) ^ n ∂flM K b m r d
      = (∫ B, wl K b d k B ^ n ∂gaussCoord (Pt K b) (Fin d)) ^ r := by
    intro n
    have mo1 : Mo (gpB K b d r) (fun ω => (∏ s, wl K b d k (ω.1.2 s)) ^ n) :=
      (Mo.prod _ fun s => ((mo_wl k).snd (μ := gaussCoord (Pt K b) (Fin d))).comp (mp_slot s)).pow n
    refine (mp_int (mp_grp h) mo1.aes).trans ?_
    simp only [← Finset.prod_pow]
    have mo2 : Mo ((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod
        (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)))
        (fun q => ∏ s, wl K b d k (q.2 s) ^ n) := Mo.prod _ fun s => (((mo_wl k).pow n).pi s).snd
    unfold gpB gpM
    refine (mp_int (measurePreserving_fst) mo2.aes).trans ?_
    have mw : Measurable (wl K b d k) := measurable_dot₂ (measurable_wv _ k) (measurable_wv _ k)
    rw [integral_slots _ _ (fun _ x => wl K b d k x.2 ^ n) fun _ => (mw.comp measurable_snd).pow_const n]
    have h1 : ∫ x : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ), wl K b d k x.2 ^ n
        ∂((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)))
        = ∫ B, wl K b d k B ^ n ∂gaussCoord (Pt K b) (Fin d) := mp_int measurePreserving_snd ((mo_wl k).pow n).aes
    rw [h1]; simp
  obtain ⟨w1, w2⟩ := integral_wl hK hb hd k
  refine ⟨?_, ?_, fun s => ?_⟩
  · have := hW 1
    simp only [pow_one] at this
    refine this.trans ?_
    rw [w1, one_pow]
  · refine (hW 2).trans_le ?_
    rw [w2]
    have h1 : (1 + c4 / d) ^ r ≤ (1 + c4) ^ r := by
      have : c4 / d ≤ c4 := div_le_self hc hd1
      gcongr
    linarith
  · obtain ⟨v1, v2⟩ := len_grp hK hb hd s k
    have mo1 := mo_gvl (K := K) (b := b) (d := d) s k
    have e1 : ∫ f : Fl K b m r d, dot (vv f h s k) (vv f h s k) ∂flM K b m r d = 1 :=
      (mp_int (mp_grp h) mo1.aes).trans v1
    refine ⟨e1, ?_⟩
    have e2 : ∫ f : Fl K b m r d, dot (vv f h s k) (vv f h s k) ^ 2 ∂flM K b m r d
        = ∫ ω, dot (gv ω s k) (gv ω s k) ^ 2 ∂gpB K b d r := mp_int (mp_grp h) (mo1.pow 2).aes
    rw [e2]
    have e3 : ∀ ω : GB K b d r, dot (gv ω s k) (gv ω s k) ^ 2
        = (dot (gv ω s k) (gv ω s k) - 1) ^ 2 + (2 * dot (gv ω s k) (gv ω s k) - 1) := fun ω => by ring
    simp only [e3]
    rw [integral_add ((mo1.sub (Mo.const 1)).pow 2).int ((mo1.cmul 2).sub (Mo.const 1)).int,
      integral_sub (mo1.cmul 2).int (integrable_const _), integral_const_mul, v1]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    have hL1 : (Lr K b)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      unfold Lr; nlinarith
    have hx1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
    have : lenC r * ((Lr K b)⁻¹ + (d : ℝ)⁻¹) ≤ lenC r * 2 := mul_le_mul_of_nonneg_left (by linarith) hlc
    linarith

end PolyPrice
