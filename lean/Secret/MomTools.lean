import Secret.RawGram
import Secret.RawHeld
import Secret.RecordBlock
import Secret.MomentIds
/-! # Tools for moment bounds

`MBd` collects bounds on expectations of nonnegative functions; `MBd.rows` bounds all moments of
a sum of squares of `d` linear forms of the same variance, free of the dimension; `lint_split`
averages over the hidden normals first and then over the raw data. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

section Bounds
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ} {v w : ℝ}

/-- `f` is measurable, nonnegative, and its expectation is at most `v`. -/
structure MBd (μ : Measure A) (f : A → ℝ) (v : ℝ) : Prop where
  meas : Measurable f
  nn : ∀ a, 0 ≤ f a
  v0 : 0 ≤ v
  le : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal v

theorem MBd.add (hf : MBd μ f v) (hg : MBd μ g w) : MBd μ (fun a => f a + g a) (v + w) := by
  refine ⟨hf.meas.add hg.meas, fun a => add_nonneg (hf.nn a) (hg.nn a), add_nonneg hf.v0 hg.v0, ?_⟩
  have e : ∀ a, ENNReal.ofReal (f a + g a) = ENNReal.ofReal (f a) + ENNReal.ofReal (g a) := fun a =>
    ENNReal.ofReal_add (hf.nn a) (hg.nn a)
  simp only [e]
  rw [lintegral_add_left hf.meas.ennreal_ofReal, ENNReal.ofReal_add hf.v0 hg.v0]
  exact add_le_add hf.le hg.le

theorem MBd.cmul (hf : MBd μ f v) {c : ℝ} (hc : 0 ≤ c) : MBd μ (fun a => c * f a) (c * v) := by
  refine ⟨hf.meas.const_mul c, fun a => mul_nonneg hc (hf.nn a), mul_nonneg hc hf.v0, ?_⟩
  rw [lint_cmul μ hf.meas hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hf.le _

theorem MBd.mono (hf : MBd μ f v) (hg : Measurable g) (h0 : ∀ a, 0 ≤ g a) (h : ∀ a, g a ≤ f a) (hv : v ≤ w) : MBd μ g w :=
  ⟨hg, h0, hf.v0.trans hv, (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (h a)).trans (hf.le.trans (ENNReal.ofReal_le_ofReal hv))⟩

theorem MBd.sum {J : Type*} (S : Finset J) {F : J → A → ℝ} (hv : 0 ≤ v) (h : ∀ p ∈ S, MBd μ (F p) v) :
    MBd μ (fun a => ∑ p ∈ S, F p a) (S.card * v) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp, by simp⟩
  | insert p S hp ih =>
    have h1 := (h p (Finset.mem_insert_self p S)).add (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
    simp only [Finset.sum_insert hp]
    refine ⟨h1.meas, h1.nn, by positivity, h1.le.trans (le_of_eq ?_)⟩
    rw [Finset.card_insert_of_notMem hp]
    push_cast
    congr 1; ring

theorem MBd.const [IsProbabilityMeasure μ] (hv : 0 ≤ v) : MBd μ (fun _ => v) v :=
  ⟨measurable_const, fun _ => hv, hv, by simp⟩

/-- Even moments of the standard normal law. -/
noncomputable def gmom (m : ℕ) : ℝ := ∫ x, (x ^ 2) ^ m ∂gaussianReal 0 1

theorem gmom_nonneg (m : ℕ) : 0 ≤ gmom m := integral_nonneg fun x => by positivity

theorem lint_lin_pow {ι : Type*} [Fintype ι] (u : ι → ℝ) (m : ℕ) :
    ∫⁻ y, ENNReal.ofReal ((dot u y ^ 2) ^ m) ∂gs ι = ENNReal.ofReal (dot u u ^ m * gmom m) := by
  have h0 := dot_self_nonneg u
  have m1 : Measurable fun x : ℝ => ENNReal.ofReal ((x ^ 2) ^ m) := by fun_prop
  have h1 : gaussianReal 0 (Real.toNNReal (dot u u)) = (gaussianReal 0 1).map (√(dot u u) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt h0, Real.coe_toNNReal _ h0]
  have h2 : ∫⁻ y, ENNReal.ofReal ((dot u y ^ 2) ^ m) ∂gs ι = ∫⁻ x, ENNReal.ofReal ((x ^ 2) ^ m) ∂(gs ι).map (fun y => dot u y) :=
    (lintegral_map m1 (NetPrice.measurable_dot u)).symm
  rw [h2, NetPrice.map_dot_one, h1, lintegral_map m1 (by fun_prop)]
  have e : ∀ x : ℝ, ENNReal.ofReal (((√(dot u u) * x) ^ 2) ^ m) = ENNReal.ofReal (dot u u ^ m) * ENNReal.ofReal ((x ^ 2) ^ m) := fun x => by
    rw [mul_pow, Real.sq_sqrt h0, mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp only [e]
  rw [lintegral_const_mul _ m1, ENNReal.ofReal_mul (by positivity)]
  congr 1
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => by positivity)).symm
  have h3 : MemLp (id : ℝ → ℝ) ((2 * m : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
  refine h3.integrable_norm_pow'.congr (ae_of_all _ fun x => ?_)
  show ‖x‖ ^ (2 * m) = (x ^ 2) ^ m
  rw [pow_mul, Real.norm_eq_abs, sq_abs]

/-- All moments of the sum of squares of `d` linear forms of the same variance. -/
theorem MBd.rows {ι : Type*} [Fintype ι] (hd : 1 ≤ d) (u : Fin d → ι → ℝ) {B : ℝ} (h : ∀ j, dot (u j) (u j) = B) (m : ℕ) :
    MBd (gs ι) (fun y => (∑ j, dot (u j) y ^ 2) ^ m) ((d * B) ^ m * gmom m) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 ≤ B := by rw [← h ⟨0, hd⟩]; exact dot_self_nonneg _
  refine ⟨by fun_prop, fun y => by positivity, mul_nonneg (by positivity) (gmom_nonneg m), ?_⟩
  have e : ∀ y : ι → ℝ, (∑ j, dot (u j) y ^ 2) ^ m ≤ ∑ j, ((d : ℝ)⁻¹ * (d : ℝ) ^ m) * (dot (u j) y ^ 2) ^ m := fun y => by
    have h1 := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : Fin d => (d : ℝ)⁻¹) (fun j => d * dot (u j) y ^ 2)
      (fun _ _ => by positivity) (by simp [hd0.ne']) (fun _ _ => by positivity) m
    have h2 : ∀ j, (d : ℝ)⁻¹ * (d * dot (u j) y ^ 2) = dot (u j) y ^ 2 := fun j => by field_simp
    simp only [h2] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [mul_pow]; ring
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (e y)).trans (le_of_eq ?_)
  have e2 : ∀ y : ι → ℝ, ENNReal.ofReal (∑ j, ((d : ℝ)⁻¹ * (d : ℝ) ^ m) * (dot (u j) y ^ 2) ^ m)
      = ∑ j, ENNReal.ofReal (((d : ℝ)⁻¹ * (d : ℝ) ^ m) * (dot (u j) y ^ 2) ^ m) := fun y =>
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity
  simp only [e2]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  have e3 : ∀ j, ∫⁻ y, ENNReal.ofReal (((d : ℝ)⁻¹ * (d : ℝ) ^ m) * (dot (u j) y ^ 2) ^ m) ∂gs ι
      = ENNReal.ofReal (((d : ℝ)⁻¹ * (d : ℝ) ^ m) * (B ^ m * gmom m)) := fun j => by
    rw [lint_cmul _ (by fun_prop) (by positivity), lint_lin_pow, h, ← ENNReal.ofReal_mul (by positivity)]
  simp only [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [mul_pow]; field_simp

/-- Mean of a sum of squares of linear forms. -/
theorem lint_sum_sq' {J ι : Type*} [Fintype J] [Fintype ι] (u : J → ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal (∑ j, dot (u j) y ^ 2) ∂gs ι = ENNReal.ofReal (∑ j, dot (u j) (u j)) := by
  have e : ∀ y : ι → ℝ, ENNReal.ofReal (∑ j, dot (u j) y ^ 2) = ∑ j, ENNReal.ofReal (dot (u j) y ^ 2) := fun y =>
    ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _
  simp only [e]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop, ENNReal.ofReal_sum_of_nonneg fun j _ => dot_self_nonneg _]
  exact Finset.sum_congr rfl fun j _ => lint_sq _

end Bounds

section Split

/-- Normals behind the unknown mean. -/
def vOf (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) : Fin d → ℝ := fun j => q.1 (Sum.inl j)

/-- The centred sample. -/
def xiOf (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) : Pt K b → Raw d := fun p => (fun j => q.1 (Sum.inr (p, j)), fun j => q.2 (p, j))

theorem shift_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) : shift (vOf q) (xiOf q) = raw q := rfl

theorem pair_raw : MeasurePreserving (fun q => (vOf q, xiOf q)) (rawN K b d) ((gs (Fin d)).prod (sampleLaw K b (pop 0))) := by
  have m1 : MeasurePreserving (fun x : Ux K b d → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j))) (gs (Ux K b d))
      ((gs (Fin d)).prod (gs (Pt K b × Fin d))) := ⟨by fun_prop, NetPrice.gs_sum⟩
  have m2 := m1.prod (MeasurePreserving.id (gs (Pt K b × Fin d)))
  have m3 := measurePreserving_prodAssoc (gs (Fin d)) (gs (Pt K b × Fin d)) (gs (Pt K b × Fin d))
  have h1 := (PolyPrice.mp_curry (ι := Pt K b) (κ := Fin d) (gaussianReal 0 1)).prod (PolyPrice.mp_curry (ι := Pt K b) (κ := Fin d) (gaussianReal 0 1))
  have h2 := (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Pt K b) (fun _ => gs (Fin d)) (fun _ => gs (Fin d))).symm
  have m4 := (MeasurePreserving.id (gs (Fin d))).prod (h2.comp h1)
  exact m4.comp (m3.comp m2)

/-- Averages over hidden constants and sample: the hidden normals first, then the raw data. -/
theorem lint_split {F : Secrets K d × (Pt K b → Raw d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(prior K d).prod (sampleLaw K b (pop 0)) = ∫⁻ q, ∫⁻ y, F ((y, vOf q), xiOf q) ∂gs (Hid K d) ∂rawN K b d := by
  have a1 := (measurePreserving_prodAssoc (gs (Hid K d)) (gs (Fin d)) (sampleLaw K b (pop (0 : Fin d → ℝ)))).symm
  have m0 : Measurable fun r : (Hid K d → ℝ) × (Fin d → ℝ) × (Pt K b → Raw d) => F ((r.1, r.2.1), r.2.2) := hF.comp (by fun_prop)
  have h1 : ∫⁻ q, F q ∂(prior K d).prod (sampleLaw K b (pop 0))
      = ∫⁻ r, F ((r.1, r.2.1), r.2.2) ∂(gs (Hid K d)).prod ((gs (Fin d)).prod (sampleLaw K b (pop 0))) := (a1.lintegral_comp hF).symm
  rw [h1, lintegral_prod_symm _ m0.aemeasurable]
  have m2 : Measurable fun r : (Fin d → ℝ) × (Pt K b → Raw d) => ∫⁻ y, F ((y, r.1), r.2) ∂gs (Hid K d) := m0.lintegral_prod_left'
  exact ((pair_raw (K := K) (b := b) (d := d)).lintegral_comp m2).symm

end Split

end Secret
