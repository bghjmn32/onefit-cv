import PolyPrice.TrainKap
import PolyPrice.Mo
import CVNet.StatBase
/-! # The error caused by the squashing of the score -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {H : ℝ}

/-- Squashing error. -/
noncomputable def psi (H x : ℝ) : ℝ := sq H x - x

lemma psi_neg (x : ℝ) : psi H (-x) = -psi H x := by
  unfold psi sq
  rw [neg_div, Real.tanh_neg]; ring

lemma psi_zero : psi H 0 = 0 := by simp [psi, sq]

lemma hasDerivAt_psi (hH : 0 < H) (x : ℝ) : HasDerivAt (psi H) (-Real.tanh (x / H) ^ 2) x := by
  have h := (hasDerivAt_sq hH x).sub (hasDerivAt_id x)
  have e : sq H x / H = Real.tanh (x / H) := by unfold sq; rw [mul_div_cancel_left₀ _ hH.ne']
  rw [e] at h
  have e2 : (1 - Real.tanh (x / H) ^ 2 - 1 : ℝ) = -Real.tanh (x / H) ^ 2 := by ring
  rw [e2] at h
  exact h

lemma abs_tanh_le (u : ℝ) : |Real.tanh u| ≤ |u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh) (f' := fun x => 1 - Real.tanh x ^ 2) (C := 1)
    (s := Set.univ) (x := 0) (y := u) (fun x _ => (tg_hasDerivAt_tanh x).hasDerivWithinAt) (fun x _ => by
      have h1 := Real.abs_tanh_lt_one x
      have h2 : Real.tanh x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (Real.tanh x)]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

lemma tanh_sq_le (hH : 0 < H) {s y t : ℝ} (hs : |s| ≤ |y| + |t|) :
    Real.tanh (s / H) ^ 2 ≤ 2 * y ^ 2 / H ^ 2 + 2 * |t| / H := by
  have h0 : 0 ≤ 2 * y ^ 2 / H ^ 2 := by positivity
  have h1 : 0 ≤ 2 * |t| / H := by positivity
  by_cases ht : |t| ≤ H
  · have h2 : Real.tanh (s / H) ^ 2 ≤ (s / H) ^ 2 := by
      rw [← sq_abs (Real.tanh _), ← sq_abs (s / H)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le _) 2
    have h3 : s ^ 2 ≤ 2 * y ^ 2 + 2 * t ^ 2 := by
      rw [← sq_abs s, ← sq_abs y, ← sq_abs t]
      nlinarith [sq_nonneg (|y| - |t|), abs_nonneg s, abs_nonneg y, abs_nonneg t]
    have h4 : t ^ 2 ≤ |t| * H := by rw [← sq_abs, _root_.sq]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    have h5 : 2 * y ^ 2 / H ^ 2 + 2 * |t| / H = (2 * y ^ 2 + 2 * (|t| * H)) / H ^ 2 := by field_simp
    rw [h5]
    refine h2.trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h2 : 1 ≤ |t| / H := by rw [le_div_iff₀ hH]; linarith [not_le.1 ht]
    have h3 : Real.tanh (s / H) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le
    have h4 : 2 * |t| / H = 2 * (|t| / H) := by ring
    rw [h4]; linarith

lemma abs_psi_le (hH : 0 < H) (x : ℝ) : |psi H x| ≤ x ^ 2 / H := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := psi H) (f' := fun x => -Real.tanh (x / H) ^ 2) (C := |x| / H)
    (s := Set.uIcc 0 x) (x := 0) (y := x) (fun y _ => (hasDerivAt_psi hH y).hasDerivWithinAt) (fun s hs => by
      have h1 : |s| ≤ |x| := by
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)
        · rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans (neg_le_abs _)
      rw [Real.norm_eq_abs, abs_neg, abs_pow, _root_.sq]
      have h2 := abs_tanh_le (s / H)
      have h3 := (Real.abs_tanh_lt_one (s / H)).le
      rw [abs_div, abs_of_pos hH] at h2
      have h4 : |s| / H ≤ |x| / H := div_le_div_of_nonneg_right h1 hH.le
      calc |Real.tanh (s / H)| * |Real.tanh (s / H)| ≤ |Real.tanh (s / H)| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact h2.trans h4) (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [psi_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, ← _root_.sq, sq_abs]

lemma abs_psi_pair_le (hH : 0 < H) (y t : ℝ) :
    |psi H (y + t) + psi H (-y + t)| ≤ 4 * |t| * y ^ 2 / H ^ 2 + 4 * t ^ 2 / H := by
  have e : psi H (-y + t) = -psi H (y - t) := by rw [← psi_neg]; congr 1; ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := psi H) (f' := fun x => -Real.tanh (x / H) ^ 2)
    (C := 2 * y ^ 2 / H ^ 2 + 2 * |t| / H) (s := Set.uIcc (y - t) (y + t)) (x := y - t) (y := y + t)
    (fun y _ => (hasDerivAt_psi hH y).hasDerivWithinAt) (fun s hs => by
      have h1 : |s| ≤ |y| + |t| := by
        have a1 := neg_abs_le y; have a2 := le_abs_self y; have a3 := neg_abs_le t; have a4 := le_abs_self t
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact tanh_sq_le hH h1) (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [e, ← sub_eq_add_neg]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show y + t - (y - t) = 2 * t by ring, abs_mul, abs_two] at h
  refine h.trans (le_of_eq ?_)
  have h2 : |t| * |t| = t ^ 2 := by rw [← _root_.sq, sq_abs]
  field_simp
  rw [← h2]; ring

end

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma sq_near {u w : α → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) {H : ℝ} (hH : 1 ≤ H) :
    |∫ a, (u a + w a) ^ 2 ∂μ - ∫ a, u a ^ 2 ∂μ| ≤ (∫ a, u a ^ 2 ∂μ) / H + (1 + H) * ∫ a, w a ^ 2 ∂μ := by
  have hH0 : 0 < H := by linarith
  have i1 : Integrable (fun a => (u a + w a) ^ 2) μ := (hu.add hw).integrable_sq
  have i2 : Integrable (fun a => u a ^ 2) μ := hu.integrable_sq
  have i3 : Integrable (fun a => w a ^ 2) μ := hw.integrable_sq
  rw [← integral_sub i1 i2, ← integral_div, ← integral_const_mul, ← integral_add (i2.div_const _) (i3.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs ((i2.div_const _).add (i3.const_mul _)) fun a => ?_)
  show |(u a + w a) ^ 2 - u a ^ 2| ≤ u a ^ 2 / H + (1 + H) * w a ^ 2
  have e : (u a + w a) ^ 2 - u a ^ 2 = 2 * u a * w a + w a ^ 2 := by ring
  have h1 : u a ^ 2 / H + H * w a ^ 2 - 2 * u a * w a = (u a - H * w a) ^ 2 / H := by field_simp; ring
  have h2 : u a ^ 2 / H + H * w a ^ 2 + 2 * u a * w a = (u a + H * w a) ^ 2 / H := by field_simp; ring
  have h3 : 0 ≤ (u a - H * w a) ^ 2 / H := by positivity
  have h4 : 0 ≤ (u a + H * w a) ^ 2 / H := by positivity
  rw [e, abs_le]
  constructor <;> nlinarith [sq_nonneg (w a)]

end

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P]

lemma mp_upd (p : Pt K b) : MeasurePreserving (fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2)
    ((sampleLaw K b P).prod P) (sampleLaw K b P) := mp_update P p

theorem fold_sum_sq (k : Fin K) {Φ : (Pt K b → Z) → Z → ℝ} (m : Measurable fun q : (Pt K b → Z) × Z => Φ q.1 q.2)
    (o : MemLp (fun q : (Pt K b → Z) × Z => Φ q.1 q.2) 2 ((sampleLaw K b P).prod P))
    (loc : ∀ x p ζ, p.1 = k → Φ (Function.update x p ζ) = Φ x) (h0 : ∀ x, ∫ ζ, Φ x ζ ∂P = 0) :
    (∀ i : Fin b, MemLp (fun x => Φ x (x (k, i))) 2 (sampleLaw K b P)) ∧
      ∫ x, (∑ i : Fin b, Φ x (x (k, i))) ^ 2 ∂sampleLaw K b P
        = b * ∫ q, Φ q.1 q.2 ^ 2 ∂((sampleLaw K b P).prod P) := by
  have mg : ∀ i : Fin b, Measurable fun x : Pt K b → Z => Φ x (x (k, i)) := fun i =>
    m.comp (measurable_id.prodMk (measurable_pi_apply _))
  have e1 : ∀ (i : Fin b) (q : (Pt K b → Z) × Z), Φ (Function.update q.1 (k, i) q.2) (Function.update q.1 (k, i) q.2 (k, i))
      = Φ q.1 q.2 := fun i q => by rw [loc _ _ _ rfl, Function.update_self]
  have e2 : ∀ (i j : Fin b), i ≠ j → ∀ q : (Pt K b → Z) × Z,
      Φ (Function.update q.1 (k, j) q.2) (Function.update q.1 (k, j) q.2 (k, i)) = Φ q.1 (q.1 (k, i)) := fun i j h q => by
    rw [loc _ _ _ rfl, Function.update_of_ne (by simpa using h)]
  have hL : ∀ i : Fin b, MemLp (fun x => Φ x (x (k, i))) 2 (sampleLaw K b P) := by
    intro i
    have h1 := mp_upd (P := P) (k, i)
    rw [← h1.map_eq, memLp_map_measure_iff (mg i).aestronglyMeasurable h1.measurable.aemeasurable]
    refine o.congr_norm ((mg i).comp h1.measurable).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simp only [Function.comp]
    rw [e1]
  refine ⟨hL, ?_⟩
  have h1 : ∀ i, ∫ x, Φ x (x (k, i)) ^ 2 ∂sampleLaw K b P = ∫ q, Φ q.1 q.2 ^ 2 ∂((sampleLaw K b P).prod P) := by
    intro i
    rw [← mp_int (mp_upd (P := P) (k, i)) ((mg i).pow_const 2).aestronglyMeasurable]
    simp only [e1]
  have h2 : ∀ i j, i ≠ j → ∫ x, Φ x (x (k, i)) * Φ x (x (k, j)) ∂sampleLaw K b P = 0 := by
    intro i j hij
    have mij : Measurable fun x : Pt K b → Z => Φ x (x (k, i)) * Φ x (x (k, j)) := (mg i).mul (mg j)
    rw [← mp_int (mp_upd (P := P) (k, j)) mij.aestronglyMeasurable]
    simp only [e1, e2 i j hij]
    have i1 : Integrable (fun q : (Pt K b → Z) × Z => Φ q.1 (q.1 (k, i)) * Φ q.1 q.2) ((sampleLaw K b P).prod P) :=
      ((hL i).comp_measurePreserving measurePreserving_fst).integrable_mul o
    rw [integral_prod _ i1]
    simp only [integral_const_mul, h0, mul_zero, integral_zero]
  have e3 : ∀ x : Pt K b → Z, (∑ i : Fin b, Φ x (x (k, i))) ^ 2 = ∑ i, ∑ j, Φ x (x (k, i)) * Φ x (x (k, j)) := fun x => by
    rw [_root_.sq, Finset.sum_mul_sum]
  have iij : ∀ i j, Integrable (fun x => Φ x (x (k, i)) * Φ x (x (k, j))) (sampleLaw K b P) := fun i j =>
    (hL i).integrable_mul (hL j)
  simp only [e3]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iij i j]
  have h3 : ∀ i, ∫ x, ∑ j, Φ x (x (k, i)) * Φ x (x (k, j)) ∂sampleLaw K b P
      = ∫ q, Φ q.1 q.2 ^ 2 ∂((sampleLaw K b P).prod P) := by
    intro i
    rw [integral_finsetSum _ fun j _ => iij i j, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hj => h2 i j (Ne.symm hj)]
    rw [← h1 i]
    exact integral_congr_ae (ae_of_all _ fun x => (_root_.sq _).symm)
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- Score of a fold model before squashing, `Y_k(x, ζ) + t_k(x)`: `Y_k(x, ·)` is symmetric and
reads only points outside the fold, fourth moments are bounded, `E Y_k² = D₀`, and `n E t_k² ≤
ℓ`. -/
structure Mdl (P : Measure Z) (Y : Fin K → (Pt K b → Z) → Z → ℝ) (t : Fin K → (Pt K b → Z) → ℝ) (C₄ ℓ D₀ : ℝ) : Prop where
  mY : ∀ k, Measurable fun q : (Pt K b → Z) × Z => Y k q.1 q.2
  mt : ∀ k, Measurable (t k)
  oY : ∀ k, Mo ((sampleLaw K b P).prod P) fun q => Y k q.1 q.2
  oYx : ∀ k x, Mo P (Y k x)
  ot : ∀ k, Mo (sampleLaw K b P) (t k)
  loc : ∀ k x p ζ, p.1 = k → Y k (Function.update x p ζ) = Y k x
  sym : ∀ k x, P.map (fun ζ => -Y k x ζ) = P.map (Y k x)
  Y4 : ∀ k, ∫ q, Y k q.1 q.2 ^ 4 ∂((sampleLaw K b P).prod P) ≤ C₄
  t4 : ∀ k, ∫ x, t k x ^ 4 ∂sampleLaw K b P ≤ C₄
  t2 : ∀ k, ((K : ℝ) * b) * ∫ x, t k x ^ 2 ∂sampleLaw K b P ≤ ℓ
  Y2 : ∀ k, ∫ q, Y k q.1 q.2 ^ 2 ∂((sampleLaw K b P).prod P) = D₀

variable {P : Measure Z} [IsProbabilityMeasure P] {Y : Fin K → (Pt K b → Z) → Z → ℝ} {t : Fin K → (Pt K b → Z) → ℝ}
  {C₄ ℓ D₀ H : ℝ} {A : CVArray Z K b}

lemma BM.mo {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (h : BM f) : Mo μ f :=
  fun p => h.memLp p

namespace Mdl

omit [IsProbabilityMeasure P] in
lemma mYx (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) (x : Pt K b → Z) : Measurable (Y k x) :=
  (h.mY k).comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure P] in
lemma mean_zero (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) (x : Pt K b → Z) : ∫ ζ, Y k x ζ ∂P = 0 := by
  have h1 := integral_map (μ := P) (φ := Y k x) (f := fun y : ℝ => y) (h.mYx k x).aemeasurable (by fun_prop)
  have h2 := integral_map (μ := P) (φ := fun ζ => -Y k x ζ) (f := fun y : ℝ => y) (h.mYx k x).neg.aemeasurable (by fun_prop)
  rw [h.sym, h1, integral_neg] at h2
  linarith

omit [IsProbabilityMeasure P] in
lemma sym_int (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) (x : Pt K b → Z) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ζ, φ (-Y k x ζ) ∂P = ∫ ζ, φ (Y k x ζ) ∂P := by
  have h1 := integral_map (μ := P) (φ := Y k x) (f := φ) (h.mYx k x).aemeasurable hφ.aestronglyMeasurable
  have h2 := integral_map (μ := P) (φ := fun ζ => -Y k x ζ) (f := φ) (h.mYx k x).neg.aemeasurable hφ.aestronglyMeasurable
  rw [h.sym] at h2
  exact h2.symm.trans h1

variable (hφ : ∀ x k ζ, A.φ x k ∅ ζ = sq H (Y k x ζ + t k x)) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ H)
include hφ hM

lemma risk_eq (h : Mdl P Y t C₄ ℓ D₀) (x : Pt K b → Z) (k : Fin K) :
    A.risk P x k ∅ = t k x + ∫ ζ, psi H (Y k x ζ + t k x) ∂P := by
  have i1 : Integrable (fun ζ => A.φ x k ∅ ζ) P := (A.bm_phi hM x k ∅).integrable
  have i2 : Integrable (fun ζ => Y k x ζ) P := (h.oYx k x).int
  have e : ∀ ζ, psi H (Y k x ζ + t k x) = A.φ x k ∅ ζ - (Y k x ζ + t k x) := fun ζ => by rw [hφ]; rfl
  have i3 : Integrable (fun ζ => Y k x ζ + t k x) P := i2.add (integrable_const _)
  simp only [e]
  rw [integral_sub i1 i3, integral_add i2 (integrable_const _), h.mean_zero, integral_const,
    probReal_univ, one_smul, zero_add]
  unfold CVArray.risk; ring

/-- The error term `F = loss - risk - Y`. -/
noncomputable def Fe (A : CVArray Z K b) (P : Measure Z) (Y : Fin K → (Pt K b → Z) → Z → ℝ) (k : Fin K)
    (x : Pt K b → Z) (ζ : Z) : ℝ := A.φ x k ∅ ζ - A.risk P x k ∅ - Y k x ζ

omit hφ hM in
lemma measurable_Fe (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) :
    Measurable fun q : (Pt K b → Z) × Z => Fe A P Y k q.1 q.2 :=
  ((A.meas k ∅).sub ((A.measurable_risk P k ∅).comp measurable_fst)).sub (h.mY k)

omit hφ in
lemma mo_Fe (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) : Mo ((sampleLaw K b P).prod P) fun q => Fe A P Y k q.1 q.2 :=
  ((BM.mo ⟨A.meas k ∅, H, fun q => hM q.1 k ∅ q.2⟩).sub (BM.mo ((A.bm_risk P hM k ∅).comp measurable_fst))).sub (h.oY k)

omit hφ in
lemma mo_Fe_x (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) (x : Pt K b → Z) : Mo P (Fe A P Y k x) :=
  ((BM.mo (A.bm_phi hM x k ∅)).sub (Mo.const _)).sub (h.oYx k x)

omit hφ hM [IsProbabilityMeasure P] in
lemma loc_phi (k : Fin K) (x : Pt K b → Z) (p : Pt K b) (ζ : Z) (hp : p.1 = k) :
    A.φ (Function.update x p ζ) k ∅ = A.φ x k ∅ :=
  A.reads k ∅ ∅ _ _ (fun _ _ => Iff.rfl) fun q hq _ => Function.update_of_ne (fun h => hq (by rw [h]; exact hp)) _ _

omit hφ hM [IsProbabilityMeasure P] in
lemma loc_Fe (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) (x : Pt K b → Z) (p : Pt K b) (ζ : Z) (hp : p.1 = k) :
    Fe A P Y k (Function.update x p ζ) = Fe A P Y k x := by
  funext y
  unfold Fe CVArray.risk
  rw [loc_phi k x p ζ hp, h.loc k x p ζ hp]

omit hφ in
lemma mean_Fe (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) (x : Pt K b → Z) : ∫ ζ, Fe A P Y k x ζ ∂P = 0 := by
  have i1 : Integrable (fun ζ => A.φ x k ∅ ζ) P := (A.bm_phi hM x k ∅).integrable
  have i2 : Integrable (fun ζ => A.φ x k ∅ ζ - A.risk P x k ∅) P := i1.sub (integrable_const _)
  unfold Fe
  rw [integral_sub i2 (h.oYx k x).int, integral_sub i1 (integrable_const _), h.mean_zero,
    integral_const, probReal_univ, one_smul]
  unfold CVArray.risk; ring

theorem Fe_sq (h : Mdl P Y t C₄ ℓ D₀) (hH : 0 < H) (k : Fin K) :
    ∫ q, Fe A P Y k q.1 q.2 ^ 2 ∂((sampleLaw K b P).prod P) ≤ 16 * C₄ / H ^ 2 := by
  have m1 := h.mo_Fe (A := A) hM k
  have i4 : Integrable (fun q : (Pt K b → Z) × Z => 8 / H ^ 2 * (Y k q.1 q.2 ^ 4 + t k q.1 ^ 4)) ((sampleLaw K b P).prod P) :=
    (((h.oY k).pow 4).add ((h.ot k).pow 4).fst).int.const_mul _
  have h1 : ∀ x, ∫ ζ, Fe A P Y k x ζ ^ 2 ∂P ≤ ∫ ζ, 8 / H ^ 2 * (Y k x ζ ^ 4 + t k x ^ 4) ∂P := by
    intro x
    have oG : Mo P fun ζ => psi H (Y k x ζ + t k x) := by
      have e : (fun ζ => psi H (Y k x ζ + t k x)) = fun ζ => A.φ x k ∅ ζ - (Y k x ζ + t k x) := by
        funext ζ; rw [hφ]; rfl
      rw [e]
      exact (BM.mo (A.bm_phi hM x k ∅)).sub ((h.oYx k x).add (Mo.const _))
    have e1 : ∀ ζ, Fe A P Y k x ζ = psi H (Y k x ζ + t k x) - ∫ ζ, psi H (Y k x ζ + t k x) ∂P := by
      intro ζ
      unfold Fe
      rw [h.risk_eq hφ hM, hφ]; unfold psi; ring
    simp only [e1]
    have h2 := variance_eq_integral (μ := P) (X := fun ζ => psi H (Y k x ζ + t k x)) oG.aes.aemeasurable
    have h3 := variance_le_expectation_sq (μ := P) (X := fun ζ => psi H (Y k x ζ + t k x)) oG.aes
    rw [← h2]
    refine h3.trans (integral_mono (oG.pow 2).int ((((h.oYx k x).pow 4).add (Mo.const _)).int.const_mul _) fun ζ => ?_)
    show psi H (Y k x ζ + t k x) ^ 2 ≤ 8 / H ^ 2 * (Y k x ζ ^ 4 + t k x ^ 4)
    have h4 := abs_psi_le hH (Y k x ζ + t k x)
    have h5 : psi H (Y k x ζ + t k x) ^ 2 ≤ ((Y k x ζ + t k x) ^ 2 / H) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    refine h5.trans ?_
    rw [div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (Y k x ζ - t k x), sq_nonneg (Y k x ζ + t k x), sq_nonneg (Y k x ζ ^ 2 - t k x ^ 2),
      mul_nonneg (sq_nonneg (Y k x ζ - t k x)) (sq_nonneg (Y k x ζ + t k x)), sq_nonneg (Y k x ζ * t k x),
      mul_nonneg (sq_nonneg (Y k x ζ - t k x)) (sq_nonneg (Y k x ζ)), mul_nonneg (sq_nonneg (Y k x ζ - t k x)) (sq_nonneg (t k x)),
      mul_nonneg (sq_nonneg (Y k x ζ - t k x)) (sq_nonneg (Y k x ζ - t k x))]
  rw [integral_prod _ (m1.pow 2).int]
  refine (integral_mono (m1.pow 2).int.integral_prod_left i4.integral_prod_left h1).trans ?_
  rw [← integral_prod _ i4, integral_const_mul, integral_add ((h.oY k).pow 4).int ((h.ot k).pow 4).fst.int]
  have h5 : ∫ q : (Pt K b → Z) × Z, t k q.1 ^ 4 ∂((sampleLaw K b P).prod P) = ∫ x, t k x ^ 4 ∂sampleLaw K b P :=
    mp_int (measurePreserving_fst (μ := sampleLaw K b P) (ν := P)) ((h.ot k).pow 4).aes
  rw [h5]
  have h6 := h.Y4 k
  have h7 := h.t4 k
  calc 8 / H ^ 2 * (∫ q, Y k q.1 q.2 ^ 4 ∂((sampleLaw K b P).prod P) + ∫ x, t k x ^ 4 ∂sampleLaw K b P)
      ≤ 8 / H ^ 2 * (C₄ + C₄) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Mdl
end
end PolyPrice.Train
