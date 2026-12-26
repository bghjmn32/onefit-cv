import OpenPrice.Pops
import OpenPrice.GaussLaw
import PriceLean.Pivot
import PriceLean.Perturb
/-! # The easy family

On the easy family the trainable features vanish. The model does not move, the held-out losses are independent, `C = 0`
and `D = 4 s² σ² + 2 σ⁴`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

variable {p h K b : ℕ}

/-! ## The closed form without features -/

lemma slope_zero (c : Cst h) (r : Pt K b → ℝ) (k : Fin K) (u : Fin p) : slope c (fun _ _ => 0) r k u = 0 := by
  have h1 : mOne (fun (_ : Fin p) (_ : Pt K b) => (0 : ℝ)) r k u = 0 := by unfold mOne avgOut; simp
  have h2 : mTwo c (fun (_ : Fin p) (_ : Pt K b) => (0 : ℝ)) r k u = 0 := by unfold mTwo avgOut; simp
  unfold slope; rw [h1, h2]; ring

lemma shiftK_zero (η : ℝ) (ω : Fin h → ℝ) (ζ : Fin p → Pt K b → ℝ) (r : Pt K b → ℝ) (k : Fin K) :
    shiftK (cst η 0 ω) ζ r k = 0 := by
  unfold shiftK cst; simp

lemma resOut_zero (η : ℝ) (ω : Fin h → ℝ) (r : Pt K b → ℝ) (i : Pt K b) :
    resOut (cst η 0 ω) (fun (_ : Fin p) _ => 0) r i = r i := by
  unfold resOut; rw [shiftK_zero]; simp

section EasyPop
variable (η : ℝ) {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (s σ : ℝ)

lemma mkSmp_easy (w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :
    mkSmp 0 0 s σ w = smp 0 w.1 (fun j => s - σ * w.2.1 j) fun (_ : Fin p) _ => 0 := by
  unfold mkSmp; simp only [zero_mul]

include hω

lemma heldOut_easy {w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)} (hy : ∀ j, w.1 j ^ 2 = 1) :
    heldOut η ω (mkSmp 0 0 s σ w) = fun i => w.1 i * (1 - (s - σ * w.2.1 i)) := by
  funext i
  rw [mkSmp_easy, heldOut_smp η 0 _ _ hω hy, resOut_zero]

lemma lossTable_easy {w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)} (hy : ∀ j, w.1 j ^ 2 = 1) :
    lossTable (openRule p η ω) (mkSmp 0 0 s σ w) = fun i => (s - σ * w.2.1 i) ^ 2 := by
  funext i
  rw [mkSmp_easy, lossTable_smp η 0 _ _ hω hy, resOut_zero]

lemma foldRisk_easy {w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)} (hy : ∀ j, w.1 j ^ 2 = 1) (k : Fin K) :
    foldRisk (openRule p η ω) (pop p 0 0 s σ) (mkSmp 0 0 s σ w) k = s ^ 2 + σ ^ 2 := by
  rw [mkSmp_easy, foldRisk_pop η 0 _ _ k hω hy, shiftK_zero]; ring

omit hω in
/-- Centred loss of a data point of the easy family, as a function of its normal number. -/
noncomputable def jEasy (s σ g : ℝ) : ℝ := (s - σ * g) ^ 2 - (s ^ 2 + σ ^ 2)

lemma resid_easy {w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)} (hy : ∀ j, w.1 j ^ 2 = 1) (i : Pt K b) :
    resid (openRule p η ω) (pop p 0 0 s σ) (mkSmp 0 0 s σ w) i = jEasy s σ (w.2.1 i) := by
  unfold resid jEasy; rw [lossTable_easy η hω s σ hy, foldRisk_easy η hω s σ hy]

omit hω

lemma gauss_sq : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at h
  simpa using h

lemma gauss_cube : ∫ g : ℝ, g ^ 3 ∂gaussianReal 0 1 = 0 := by
  have h1 : (gaussianReal 0 1).map (fun g : ℝ => -g) = gaussianReal 0 1 := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    simpa using this
  have h2 := integral_map (μ := gaussianReal 0 1) (φ := fun g : ℝ => -g) (by fun_prop) (f := fun g : ℝ => g ^ 3)
    (by fun_prop)
  rw [h1] at h2
  have h3 : ∀ g : ℝ, (-g) ^ 3 = -(g ^ 3) := fun g => by ring
  simp only [h3, integral_neg] at h2
  linarith

lemma integrable_gauss_pow (n : ℕ) : Integrable (fun g : ℝ => g ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have m : MemLp (fun g : ℝ => g) (n : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal n
    have := m.integrable_norm_pow (by omega)
    refine (integrable_norm_iff (by fun_prop)).1 (this.congr (ae_of_all _ fun g => ?_))
    show ‖g‖ ^ n = ‖g ^ n‖
    rw [norm_pow]

lemma integral_jEasy : ∫ g, jEasy s σ g ∂gaussianReal 0 1 = 0 := by
  have i : Integrable (fun g : ℝ => (s - σ * g) ^ 2) (gaussianReal 0 1) :=
    ((memLp_const s).sub ((memLp_id_gaussianReal 2).const_mul σ)).integrable_sq
  unfold jEasy
  rw [integral_sub i (integrable_const _), integral_gauss_affine]
  simp

lemma jEasy_sq (g : ℝ) : jEasy s σ g ^ 2
    = σ ^ 4 * g ^ 4 - 4 * s * σ ^ 3 * g ^ 3 + (4 * s ^ 2 * σ ^ 2 - 2 * σ ^ 4) * g ^ 2 + 4 * s * σ ^ 3 * g ^ 1 + σ ^ 4 := by
  unfold jEasy; ring

lemma integral_jEasy_sq : ∫ g, jEasy s σ g ^ 2 ∂gaussianReal 0 1 = 4 * s ^ 2 * σ ^ 2 + 2 * σ ^ 4 := by
  have h4 : ∫ g : ℝ, g ^ 4 ∂gaussianReal 0 1 = 3 := BB.mom4_eq
  have h1 : ∫ g : ℝ, g ^ 1 ∂gaussianReal 0 1 = 0 := by simp only [pow_one]; exact integral_id_gaussianReal
  have I := integrable_gauss_pow
  simp only [jEasy_sq]
  have i4 : Integrable (fun g : ℝ => σ ^ 4 * g ^ 4) (gaussianReal 0 1) := (I 4).const_mul _
  have i3 : Integrable (fun g : ℝ => 4 * s * σ ^ 3 * g ^ 3) (gaussianReal 0 1) := (I 3).const_mul _
  have i2 : Integrable (fun g : ℝ => (4 * s ^ 2 * σ ^ 2 - 2 * σ ^ 4) * g ^ 2) (gaussianReal 0 1) := (I 2).const_mul _
  have i1 : Integrable (fun g : ℝ => 4 * s * σ ^ 3 * g ^ 1) (gaussianReal 0 1) := (I 1).const_mul _
  have a1 : Integrable (fun g : ℝ => σ ^ 4 * g ^ 4 - 4 * s * σ ^ 3 * g ^ 3) (gaussianReal 0 1) := i4.sub i3
  have a2 : Integrable (fun g : ℝ => σ ^ 4 * g ^ 4 - 4 * s * σ ^ 3 * g ^ 3 + (4 * s ^ 2 * σ ^ 2 - 2 * σ ^ 4) * g ^ 2)
    (gaussianReal 0 1) := a1.add i2
  have a3 : Integrable (fun g : ℝ => σ ^ 4 * g ^ 4 - 4 * s * σ ^ 3 * g ^ 3 + (4 * s ^ 2 * σ ^ 2 - 2 * σ ^ 4) * g ^ 2
    + 4 * s * σ ^ 3 * g ^ 1) (gaussianReal 0 1) := a2.add i1
  rw [integral_add a3 (integrable_const _), integral_add a2 i1, integral_add a1 i2, integral_sub i4 i3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h4, gauss_cube, gauss_sq, h1]
  simp
  ring

lemma measurable_jEasy : Measurable (jEasy s σ) := by unfold jEasy; fun_prop

lemma memLp_jEasy : MemLp (jEasy s σ) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (measurable_jEasy s σ).aestronglyMeasurable]
  simp only [jEasy_sq]
  have I := integrable_gauss_pow
  exact ((((((I 4).const_mul _).sub ((I 3).const_mul _)).add ((I 2).const_mul _)).add ((I 1).const_mul _)).add
    (integrable_const _))

/-- One coordinate of a table of independent standard normals. -/
lemma mp_coord (i : Pt K b) : MeasurePreserving (fun g : Pt K b → ℝ => g i) (stdTable K b) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : Pt K b => gaussianReal 0 1) i

/-- Projection of the source of randomness to the normal number of one point. -/
lemma mp_normal (i : Pt K b) :
    MeasurePreserving (fun w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => w.2.1 i) (srcLaw K b p) (gaussianReal 0 1) := by
  unfold srcLaw
  exact (measurePreserving_eval (fun _ : Pt K b => gaussianReal 0 1) i).comp (measurePreserving_fst.comp measurePreserving_snd)

lemma mp_normals :
    MeasurePreserving (fun w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => w.2.1) (srcLaw K b p) (stdTable K b) := by
  unfold srcLaw
  exact measurePreserving_fst.comp measurePreserving_snd

lemma integral_mp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {f : A → B}
    (hf : MeasurePreserving f μ ν) {F : B → ℝ} (hF : Measurable F) : ∫ a, F (f a) ∂μ = ∫ b, F b ∂ν := by
  have := integral_map (μ := μ) hf.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [hf.map_eq] at this
  exact this.symm

lemma integral_jEasy_mul {i j : Pt K b} (hij : i ≠ j) :
    ∫ g, jEasy s σ (g i) * jEasy s σ (g j) ∂stdTable K b = 0 := by
  have mj := measurable_jEasy s σ
  have ind : IndepFun (fun g : Pt K b → ℝ => g i) (fun g => g j) (stdTable K b) :=
    (iIndepFun_pi (μ := fun _ : Pt K b => gaussianReal 0 1) (X := fun _ x => x) (fun _ => aemeasurable_id)).indepFun hij
  have ind2 := ind.comp mj mj
  have mi : ∀ i : Pt K b, Measurable fun g : Pt K b → ℝ => jEasy s σ (g i) := fun i => mj.comp (measurable_pi_apply i)
  have e := ind2.integral_mul_eq_mul_integral (mi i).aestronglyMeasurable (mi j).aestronglyMeasurable
  have e1 : ∫ g : Pt K b → ℝ, jEasy s σ (g i) ∂stdTable K b = 0 := by
    rw [integral_mp (mp_coord i) mj, integral_jEasy]
  refine e.trans ?_
  show (∫ g : Pt K b → ℝ, jEasy s σ (g i) ∂stdTable K b) * _ = 0
  rw [e1, zero_mul]

include hω

/-- Transfer of integrals of products of centred losses to independent normal numbers. -/
lemma integral_resid_easy (hb : 1 ≤ b) (i j : Pt K b) :
    ∫ x, resid (openRule p η ω) (pop p 0 0 s σ) x i * resid (openRule p η ω) (pop p 0 0 s σ) x j
        ∂sampleLaw K b (pop p 0 0 s σ) = ∫ g, jEasy s σ (g i) * jEasy s σ (g j) ∂stdTable K b := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  have mr : ∀ i : Pt K b, Measurable fun x => resid (openRule p η ω) (pop p 0 0 s σ) x i := fun i => by
    unfold resid
    exact ((measurable_pi_apply i).comp mT).sub (measurable_foldRisk_gen hb mT i.1)
  have mj := measurable_jEasy s σ
  have mij : Measurable fun x => resid (openRule p η ω) (pop p 0 0 s σ) x i * resid (openRule p η ω) (pop p 0 0 s σ) x j :=
    (mr i).mul (mr j)
  rw [sampleLaw_pop, integral_map (measurable_mkSmp 0 0 s σ).aemeasurable mij.aestronglyMeasurable]
  have e : ∀ᵐ w ∂srcLaw K b p, resid (openRule p η ω) (pop p 0 0 s σ) (mkSmp 0 0 s σ w) i
      * resid (openRule p η ω) (pop p 0 0 s σ) (mkSmp 0 0 s σ w) j = jEasy s σ (w.2.1 i) * jEasy s σ (w.2.1 j) := by
    filter_upwards [srcLaw_ae] with w hw
    rw [resid_easy η hω s σ hw, resid_easy η hω s σ hw]
  rw [integral_congr_ae e]
  exact integral_mp (F := fun g : Pt K b → ℝ => jEasy s σ (g i) * jEasy s σ (g j)) mp_normals
    ((mj.comp (measurable_pi_apply i)).mul (mj.comp (measurable_pi_apply j)))

/-- **Easy family: the textbook covariance is right.** -/
theorem Cn_easy (hb : 1 ≤ b) : Cn K b (openRule p η ω) (pop p 0 0 s σ) = 0 := by
  unfold Cn
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · rfl
  · rw [integral_resid_easy η hω s σ hb, integral_jEasy_mul s σ fun e => hij (by rw [e])]

/-- **Easy family: the within-fold variance.** -/
theorem Dn_easy (hK : 1 ≤ K) (hb : 1 ≤ b) :
    Dn K b (openRule p η ω) (pop p 0 0 s σ) = 4 * s ^ 2 * σ ^ 2 + 2 * σ ^ 4 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : ∀ i : Pt K b, ∫ x, resid (openRule p η ω) (pop p 0 0 s σ) x i ^ 2 ∂sampleLaw K b (pop p 0 0 s σ)
      = 4 * s ^ 2 * σ ^ 2 + 2 * σ ^ 4 := fun i => by
    have h := integral_resid_easy (p := p) η hω s σ hb i i
    simp only [← pow_two] at h
    rw [h, integral_mp (F := fun g => jEasy s σ g ^ 2) (mp_coord i) ((measurable_jEasy s σ).pow_const 2),
      integral_jEasy_sq]
  unfold Dn
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end EasyPop
/-! ## The interval `R̂ ± t √(D̂/n)` on a table of losses

Whether it covers a value depends on the losses only up to affine maps. -/

section Tables

/-- The tables for which the interval `R̂ ± t √(D̂/n)` covers `0`. -/
def pivotEv (K b : ℕ) (t : ℝ) : Set (Pt K b → ℝ) := {T | |Rhat T| ≤ t * √(Dhat T / ((K : ℝ) * b))}

lemma measurableSet_pivotEv (t : ℝ) : MeasurableSet (pivotEv K b t) := by
  have h1 := measurable_Dhat (K := K) (b := b)
  have h2 := measurable_Rhat (K := K) (b := b)
  exact measurableSet_le h2.abs ((h1.div_const _).sqrt.const_mul _)

lemma Rhat_affine (hK : 1 ≤ K) (hb : 1 ≤ b) (a c : ℝ) (T : Pt K b → ℝ) : Rhat (fun i => a + c * T i) = a + c * Rhat T := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold Rhat
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; field_simp

lemma Dhat_affine (hK : 1 ≤ K) (hb : 1 ≤ b) (a c : ℝ) (T : Pt K b → ℝ) : Dhat (fun i => a + c * T i) = c ^ 2 * Dhat T := by
  have e : dev (fun i => a + c * T i) = dev fun i => c * T i := by
    have h0 := Rhat_affine hK hb a c T
    have h1 := Rhat_affine hK hb 0 c T
    simp only [zero_add] at h1
    funext i; unfold dev; rw [h0, h1]; ring
  rw [← Dhat_dev hb, e, Dhat_dev hb, Dhat_scale]

lemma pivot_affine (hK : 1 ≤ K) (hb : 1 ≤ b) (a : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (T : Pt K b → ℝ) :
    |Rhat (fun i => a + c * T i) - a| ≤ t * √(Dhat (fun i => a + c * T i) / ((K : ℝ) * b)) ↔ T ∈ pivotEv K b t := by
  have c1 : 0 < |c| := abs_pos.2 hc
  rw [Rhat_affine hK hb, Dhat_affine hK hb, add_sub_cancel_left, mul_div_assoc, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_mul, mul_left_comm, mul_le_mul_iff_right₀ c1]
  rfl

/-! ### Small quadratic bends -/

/-- A table bent by a quadratic. -/
def bend (t : ℝ) (g : Pt K b → ℝ) : Pt K b → ℝ := fun i => g i - t * (g i ^ 2 - 1)

lemma measurable_bend (t : ℝ) : Measurable (bend (K := K) (b := b) t) := by
  refine Measurable.of_eval fun i => ?_
  have : Measurable fun g : Pt K b → ℝ => g i := measurable_pi_apply i
  exact this.sub (((this.pow_const 2).sub_const 1).const_mul t)

/-- A small bend changes the law of a table of independent normal numbers by little in total variation. -/
lemma bend_near (K b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), TVLe ((stdTable K b).map (bend t)) (stdTable K b) δ := by
  have d : ContDiff ℝ 1 fun q : ℝ × (Pt K b → ℝ) => bend q.1 q.2 := by
    unfold bend
    refine contDiff_pi.2 fun i => ?_
    fun_prop
  exact perturb (E := Pt K b → ℝ) volume
    (continuous_finsetProd _ fun c _ => continuous_pdf.comp (continuous_apply c))
    (fun x => Finset.prod_nonneg fun c _ => gaussianPDFReal_nonneg 0 1 _) (stdTable K b) (stdG_dens (Pt K b)) d
    (fun x => by funext i; simp [bend]) hδ

/-! ### Exact coverage on equicorrelated normal losses -/

/-- Coefficients of the vector `√c x₀ + √D x_i`. -/
noncomputable def zref (c D : ℝ) (i : Pt K b) (o : Option (Pt K b)) : ℝ := o.elim (√c) fun j => if i = j then √D else 0

/-- Forget the first coordinate. -/
def tl' (x : Option (Pt K b) → ℝ) : Pt K b → ℝ := fun i => x (some i)

lemma mp_tl : MeasurePreserving (tl' (K := K) (b := b)) (stdG (Option (Pt K b))) (stdTable K b) :=
  (measurePreserving_snd (μ := gaussianReal 0 1) (ν := stdG (Pt K b))).comp mp_opt

lemma zref_apply (c D : ℝ) (x : Option (Pt K b) → ℝ) :
    (fun i => ∑ o, zref c D i o * x o) = fun i => √c * x none + √D * tl' x i := by
  funext i
  rw [Fintype.sum_option]
  show √c * x none + ∑ j, (if i = j then √D else 0) * x (some j) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl

/-- **Exact coverage.** On normal losses with a common part of variance `C/n` and independent parts of variance `D`, the
interval `R̂ ± t √(D̂/n)` covers with the probability `tCover` at `t / √(1 + C/D)`. -/
theorem gauss_pivot (hK : 1 ≤ K) (hb : 1 ≤ b) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (t : ℝ) :
    (linG (zref (K := K) (b := b) (C / ((K : ℝ) * b)) D)).real (pivotEv K b t) = tCover K b (t / √(1 + C / D)) := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (K : ℝ) * b := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  have cardn : ((Fintype.card (Pt K b) : ℕ) : ℝ) = n := by
    rw [hn, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  let u : Pt K b → Option (Pt K b) → ℝ := fun i o => o.elim 0 fun j => (if i = j then 1 else 0) - n⁻¹
  let w : Option (Pt K b) → ℝ := fun o => o.elim √(C / n) fun _ => √D * n⁻¹
  have uw : ∀ i, ip (fun _ : Unit => u i) (fun _ => w) = 0 := fun i => by
    rw [ip_unit, Fintype.sum_option]
    show 0 * √(C / n) + ∑ j : Pt K b, ((if i = j then 1 else 0) - n⁻¹) * (√D * n⁻¹) = 0
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardn]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_inv_cancel₀ n0.ne']; ring
  have ww : ip (fun _ : Unit => w) (fun _ => w) = (1 + C / D) * D / n := by
    rw [ip_unit, Fintype.sum_option]
    show √(C / n) * √(C / n) + ∑ _j : Pt K b, √D * n⁻¹ * (√D * n⁻¹) = _
    have h1 : √D * n⁻¹ * (√D * n⁻¹) = D * n⁻¹ ^ 2 := by
      have := Real.mul_self_sqrt hD.le
      calc √D * n⁻¹ * (√D * n⁻¹) = (√D * √D) * n⁻¹ ^ 2 := by ring
        _ = _ := by rw [this]
    rw [Real.mul_self_sqrt (by positivity), h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardn]
    field_simp; ring
  have lu : ∀ (γ : Unit → Option (Pt K b) → ℝ) i, lin (fun _ => u i) γ = dev (tl' (γ ())) i := fun γ i => by
    rw [lin_unit, Fintype.sum_option]
    show 0 * γ () none + ∑ j : Pt K b, ((if i = j then 1 else 0) - n⁻¹) * γ () (some j) = _
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold dev Rhat tl'
    rw [← Finset.mul_sum, ← hn, div_eq_inv_mul]; ring
  have lw : ∀ γ : Unit → Option (Pt K b) → ℝ, lin (fun _ => w) γ = √(C / n) * γ () none + √D * Rhat (tl' (γ ())) := fun γ => by
    rw [lin_unit, Fintype.sum_option]
    show √(C / n) * γ () none + ∑ j : Pt K b, √D * n⁻¹ * γ () (some j) = _
    unfold Rhat tl'
    rw [← Finset.mul_sum, ← hn]; ring
  have J := map_lin_prod_eq (fun i (_ : Unit) => u i) (fun _ => w) uw
  simp only [lu, lw, ww] at J
  have mt : Measurable (tl' (K := K) (b := b)) := mp_tl.measurable
  have mE : Measurable fun γ : Unit → Option (Pt K b) → ℝ => γ () := measurable_pi_apply ()
  have m1 : Measurable fun x : Option (Pt K b) → ℝ => (dev (tl' x), √(C / n) * x none + √D * Rhat (tl' x)) :=
    (measurable_dev.comp mt).prodMk (((measurable_pi_apply none).const_mul _).add ((measurable_Rhat.comp mt).const_mul _))
  have J' : (stdG (Option (Pt K b))).map (fun x => (dev (tl' x), √(C / n) * x none + √D * Rhat (tl' x)))
      = ((stdTable K b).map dev).prod (gaussianReal 0 (Real.toNNReal ((1 + C / D) * D / n))) := by
    rw [← gaussCoord_unit, Measure.map_map m1 mE, ← mp_tl.map_eq, Measure.map_map measurable_dev mt, ← gaussCoord_unit,
      Measure.map_map (measurable_dev.comp mt) mE]
    exact J
  obtain ⟨v, hv⟩ : ∃ v, v = (1 + C / D) * D / n := ⟨_, rfl⟩
  have c0 : 0 < 1 + C / D := by positivity
  have v0 : 0 < v := by rw [hv]; positivity
  have gs : gaussianReal 0 (Real.toNNReal v) = (gaussianReal 0 1).map (√v * ·) := by
    have h1 : √v ^ 2 = v := Real.sq_sqrt v0.le
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      rw [Real.coe_toNNReal _ v0.le, ← h1]; simp
  have mS : MeasurableSet {q : (Pt K b → ℝ) × ℝ | |q.2| ≤ t * √(D * Dhat q.1 / n)} := by
    have := measurable_Dhat (K := K) (b := b)
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have e1 : (fun (x : Option (Pt K b) → ℝ) i => ∑ o, zref (C / n) D i o * x o) ⁻¹' pivotEv K b t
      = (fun x => (dev (tl' x), √(C / n) * x none + √D * Rhat (tl' x))) ⁻¹' {q | |q.2| ≤ t * √(D * Dhat q.1 / n)} := by
    ext x
    show |Rhat (fun i => ∑ o, zref (C / n) D i o * x o)| ≤ t * √(Dhat (fun i => ∑ o, zref (C / n) D i o * x o) / ((K : ℝ) * b))
      ↔ |√(C / n) * x none + √D * Rhat (tl' x)| ≤ t * √(D * Dhat (dev (tl' x)) / n)
    rw [zref_apply, Rhat_affine hK hb, Dhat_affine hK hb, Real.sq_sqrt hD.le, Dhat_dev hb, ← hn]
  have pm := Measure.map_prod_map (stdTable K b) (gaussianReal 0 1) measurable_dev (measurable_const_mul √v)
  unfold linG
  rw [← hn, map_measureReal_apply (measurable_linG _) (measurableSet_pivotEv t), e1, ← map_measureReal_apply m1 mS, J', ← hv,
    gs, pm, map_measureReal_apply (measurable_dev.prodMap (measurable_const_mul √v)) mS]
  unfold tCover
  congr 1
  ext q
  show |√v * q.2| ≤ t * √(D * Dhat (dev q.1) / n) ↔ |q.2| ≤ t / √(1 + C / D) * √(Dhat q.1)
  have s1 : √v = √(1 + C / D) * √(D / n) := by rw [hv, mul_div_assoc, Real.sqrt_mul c0.le]
  have s2 : √(D * Dhat q.1 / n) = √(D / n) * √(Dhat q.1) := by
    rw [mul_div_right_comm, Real.sqrt_mul (by positivity)]
  have a1 : 0 < √(1 + C / D) := Real.sqrt_pos.2 c0
  have a2 : 0 < √(D / n) := Real.sqrt_pos.2 (by positivity)
  rw [Dhat_dev hb, s1, s2, abs_mul, abs_of_pos (mul_pos a1 a2)]
  have x1 : √(1 + C / D) * √(D / n) * |q.2| = √(D / n) * (√(1 + C / D) * |q.2|) := by ring
  have x2 : t * (√(D / n) * √(Dhat q.1)) = √(D / n) * (t * √(Dhat q.1)) := by ring
  rw [x1, x2, mul_le_mul_iff_right₀ a2, div_mul_eq_mul_div, le_div_iff₀ a1, mul_comm |q.2|]

/-- On independent standard normal losses the interval covers with the probability `tCover`. -/
theorem std_pivot (hK : 1 ≤ K) (hb : 1 ≤ b) (t : ℝ) : (stdTable K b).real (pivotEv K b t) = tCover K b t := by
  have h1 := gauss_pivot (K := K) (b := b) hK hb (C := 0) (D := 1) le_rfl one_pos t
  have h2 : linG (zref (K := K) (b := b) (0 / ((K : ℝ) * b)) 1) = stdTable K b := by
    unfold linG
    rw [← mp_tl.map_eq]
    congr 1
    funext x
    rw [zref_apply]; funext i; simp
  rw [h2] at h1
  rw [h1]; simp

end Tables

end OpenPrice
