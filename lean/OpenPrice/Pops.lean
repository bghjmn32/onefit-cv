import OpenPrice.ClosedForm
import BB.Wick
/-! # The populations, the law of a sample and the risks of the trained models -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

variable {p h : ℕ}

/-- Randomness of one data point: a fair label, a standard normal number and `p` fair signs, all independent. -/
noncomputable def ptLaw (p : ℕ) : Measure (ℝ × ℝ × (Fin p → ℝ)) :=
  signCoin.prod ((gaussianReal 0 1).prod (Measure.pi fun _ => signCoin))

instance : IsProbabilityMeasure (ptLaw p) := by unfold ptLaw; infer_instance

/-- The data point built from one draw `(y, g, ζ)`: `x₀ = y (1 - r)` with `r = s - σ g`, `x' = ν y`, `x_u = δ y ζ_u`. -/
noncomputable def point (p : ℕ) (ν δ s σ : ℝ) (z : ℝ × ℝ × (Fin p → ℝ)) : Feat p × ℝ :=
  dat ν z.1 (s - σ * z.2.1) fun u => δ * z.2.2 u

/-- The population. The hard family has `δ = 1`; the easy family has `ν = 0`, `δ = 0`. -/
noncomputable def pop (p : ℕ) (ν δ s σ : ℝ) : Measure (Feat p × ℝ) := (ptLaw p).map (point p ν δ s σ)

lemma measurable_dat (ν : ℝ) : Measurable fun q : ℝ × ℝ × (Fin p → ℝ) => dat ν q.1 q.2.1 q.2.2 := by
  unfold dat; fun_prop

lemma measurable_point (ν δ s σ : ℝ) : Measurable (point p ν δ s σ) := by
  unfold point dat; fun_prop

instance (ν δ s σ : ℝ) : IsProbabilityMeasure (pop p ν δ s σ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_point ν δ s σ).aemeasurable).2 inferInstance

/-- Labels are fair coins. -/
theorem pop_label (ν δ s σ : ℝ) : (pop p ν δ s σ).map Prod.snd = signCoin := by
  unfold pop
  rw [Measure.map_map measurable_snd (measurable_point ν δ s σ)]
  have : (Prod.snd ∘ point p ν δ s σ) = Prod.fst := rfl
  rw [this]
  unfold ptLaw
  simp

/-! ## The law of a sample -/

section Swap
variable {J U : Type*} [Fintype J] [Fintype U]

/-- Rows and columns of an array of independent coins may be exchanged. -/
lemma pi_swap (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : J => Measure.pi fun _ : U => μ).map (fun z u j => z j u)
      = Measure.pi fun _ : U => Measure.pi fun _ : J => μ := by
  classical
  have mS : Measurable fun (z : J → U → ℝ) (u : U) (j : J) => z j u := by fun_prop
  refine (Measure.pi_eq_generateFrom
    (C := fun _ : U => Set.univ.pi '' Set.univ.pi fun _ : J => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ : J => μ.toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose t ht hs' using hs
  have ht' : ∀ u j, MeasurableSet (t u j) := fun u j => ht u j (Set.mem_univ j)
  have ms : ∀ u, MeasurableSet (s u) := fun u => by rw [← hs' u]; exact .univ_pi (ht' u)
  rw [Measure.map_apply mS (.univ_pi ms)]
  have e : (fun (z : J → U → ℝ) (u : U) (j : J) => z j u) ⁻¹' Set.univ.pi s
      = Set.univ.pi fun j => Set.univ.pi fun u => t u j := by
    ext z
    simp only [← hs', Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_comm
  rw [e, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← hs' u, Measure.pi_pi]

end Swap

section Sample
variable {K b : ℕ}

/-- Independent fair signs, one for every feature and every data point. -/
noncomputable def signLaw (p K b : ℕ) : Measure (Fin p → Pt K b → ℝ) := Measure.pi fun _ => Measure.pi fun _ => signCoin

/-- Independent fair labels. -/
noncomputable def labelLaw (K b : ℕ) : Measure (Pt K b → ℝ) := Measure.pi fun _ => signCoin

instance : IsProbabilityMeasure (signLaw p K b) := by unfold signLaw; infer_instance
instance : IsProbabilityMeasure (labelLaw K b) := by unfold labelLaw; infer_instance

/-- Randomness of a sample: labels, normal numbers and signs, independent of each other. -/
noncomputable def srcLaw (K b p : ℕ) : Measure ((Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :=
  (labelLaw K b).prod ((stdTable K b).prod (signLaw p K b))

instance : IsProbabilityMeasure (srcLaw K b p) := by unfold srcLaw; infer_instance

/-- The sample built from `(y, g, ζ)`. -/
noncomputable def mkSmp (ν δ s σ : ℝ) (w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) : Pt K b → Feat p × ℝ :=
  smp ν w.1 (fun j => s - σ * w.2.1 j) fun u j => δ * w.2.2 u j

lemma measurable_mkSmp (ν δ s σ : ℝ) : Measurable (mkSmp (K := K) (b := b) (p := p) ν δ s σ) := by
  unfold mkSmp smp dat; fun_prop

lemma pi_ptLaw : MeasurePreserving
    (fun z : Pt K b → ℝ × ℝ × (Fin p → ℝ) => ((fun j => (z j).1), (fun j => (z j).2.1), fun u j => (z j).2.2 u))
    (Measure.pi fun _ => ptLaw p) (srcLaw K b p) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × (Fin p → ℝ)) (Pt K b) (fun _ => signCoin)
    (fun _ => (gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => signCoin))
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin p → ℝ) (Pt K b) (fun _ => gaussianReal 0 1)
    (fun _ => Measure.pi fun _ : Fin p => signCoin)
  have h3 : MeasurePreserving (fun (z : Pt K b → Fin p → ℝ) (u : Fin p) (j : Pt K b) => z j u)
      (Measure.pi fun _ => Measure.pi fun _ => signCoin) (signLaw p K b) := ⟨by fun_prop, pi_swap signCoin⟩
  have h4 := (MeasurePreserving.id (Measure.pi fun _ : Pt K b => gaussianReal 0 1)).prod h3
  have h5 := (MeasurePreserving.id (Measure.pi fun _ : Pt K b => signCoin)).prod (h4.comp h2)
  exact h5.comp h1

/-- **The law of a sample from the population.** -/
theorem sampleLaw_pop (ν δ s σ : ℝ) :
    sampleLaw K b (pop p ν δ s σ) = (srcLaw K b p).map (mkSmp ν δ s σ) := by
  have h1 := Measure.pi_map_pi (μ := fun _ : Pt K b => ptLaw p) (f := fun _ => point p ν δ s σ)
    fun _ => (measurable_point ν δ s σ).aemeasurable
  unfold sampleLaw pop
  rw [← h1, ← pi_ptLaw.map_eq, Measure.map_map (measurable_mkSmp ν δ s σ) pi_ptLaw.measurable]
  rfl

lemma srcLaw_ae : ∀ᵐ w ∂srcLaw K b p, ∀ j, w.1 j ^ 2 = 1 := by
  have h1 : ∀ᵐ y ∂signCoin, y ^ 2 = 1 := by
    filter_upwards [signCoin_ae] with y hy
    rcases hy with e | e <;> rw [e] <;> norm_num
  have h2 : ∀ᵐ y ∂labelLaw K b, ∀ j, y j ^ 2 = 1 :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : Pt K b => signCoin) (i := j)).eventually h1
  exact (Measure.quasiMeasurePreserving_fst (μ := labelLaw K b) (ν := (stdTable K b).prod (signLaw p K b))).ae h2

end Sample

/-! ## Risks -/

lemma memLp_signCoin : MemLp (fun y : ℝ => y) 2 signCoin := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [signCoin_ae] with y hy
  rcases hy with e | e <;> simp [e]

lemma memLp_coins (β : Fin p → ℝ) :
    MemLp (fun ζ : Fin p → ℝ => ∑ u, β u * ζ u) 2 (Measure.pi fun _ => signCoin) :=
  memLp_finsetSum _ fun u _ =>
    (memLp_signCoin.comp_measurePreserving (measurePreserving_eval (fun _ : Fin p => signCoin) u)).const_mul (β u)

lemma memLp_coin_coord (u : Fin p) : MemLp (fun ζ : Fin p → ℝ => ζ u) 2 (Measure.pi fun _ => signCoin) :=
  memLp_signCoin.comp_measurePreserving (measurePreserving_eval (fun _ : Fin p => signCoin) u)

lemma integral_coin_coord (u : Fin p) : ∫ ζ : Fin p → ℝ, ζ u ∂(Measure.pi fun _ => signCoin) = 0 := by
  have h1 := (measurePreserving_eval (fun _ : Fin p => signCoin) u)
  have h3 := integral_map (μ := Measure.pi fun _ : Fin p => signCoin) h1.measurable.aemeasurable (f := fun y : ℝ => y)
    measurable_id.aestronglyMeasurable
  rw [h1.map_eq, integral_signCoin] at h3
  have h4 : ∫ ζ : Fin p → ℝ, Function.eval u ζ ∂(Measure.pi fun _ => signCoin) = 0 := by rw [← h3]; norm_num
  exact h4

lemma integral_coins (β : Fin p → ℝ) : ∫ ζ : Fin p → ℝ, ∑ u, β u * ζ u ∂(Measure.pi fun _ => signCoin) = 0 := by
  have hi : ∀ u : Fin p, Integrable (fun ζ : Fin p → ℝ => β u * ζ u) (Measure.pi fun _ => signCoin) := fun u =>
    ((memLp_coin_coord u).integrable one_le_two).const_mul (β u)
  rw [integral_finsetSum _ fun u _ => hi u]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [integral_const_mul, integral_coin_coord, mul_zero]

lemma integral_coins_sq (β : Fin p → ℝ) :
    ∫ ζ : Fin p → ℝ, (∑ u, β u * ζ u) ^ 2 ∂(Measure.pi fun _ => signCoin) = ∑ u, β u ^ 2 := by
  have h0 : ∀ u, MemLp (fun y : ℝ => β u * y) 2 signCoin := fun u => memLp_signCoin.const_mul _
  have e : (fun ζ : Fin p → ℝ => ∑ u, β u * ζ u) = ∑ u, fun ζ : Fin p → ℝ => (fun y => β u * y) (ζ u) := by
    ext ζ; simp
  have v := variance_sum_pi h0
  rw [← e] at v
  rw [variance_of_integral_eq_zero (memLp_coins β).aemeasurable (integral_coins β)] at v
  rw [v]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [variance_const_mul, variance_of_integral_eq_zero (by fun_prop) (by rw [integral_signCoin]; norm_num), integral_signCoin]
  ring

lemma integral_gauss_affine (B σ : ℝ) : ∫ g, (B - σ * g) ^ 2 ∂gaussianReal 0 1 = B ^ 2 + σ ^ 2 := by
  have h2 : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at h
    simpa using h
  have m : MemLp (fun g : ℝ => g) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have e : ∀ g : ℝ, (B - σ * g) ^ 2 = B ^ 2 - 2 * B * σ * g + σ ^ 2 * g ^ 2 := fun g => by ring
  simp only [e]
  have i1 : Integrable (fun g : ℝ => 2 * B * σ * g) (gaussianReal 0 1) := (m.integrable one_le_two).const_mul _
  have i2 : Integrable (fun g : ℝ => B ^ 2 - 2 * B * σ * g) (gaussianReal 0 1) := (integrable_const _).sub i1
  have i3 : Integrable (fun g : ℝ => σ ^ 2 * g ^ 2) (gaussianReal 0 1) := m.integrable_sq.const_mul _
  rw [integral_add i2 i3, integral_sub (integrable_const _) i1, integral_const_mul, integral_const_mul, h2,
    integral_id_gaussianReal]
  simp

lemma integral_pt (B σ : ℝ) (β : Fin p → ℝ) :
    ∫ z, (B - σ * z.2.1 - ∑ u, β u * z.2.2 u) ^ 2 ∂ptLaw p = B ^ 2 + σ ^ 2 + ∑ u, β u ^ 2 := by
  unfold ptLaw
  have e0 : ∫ z : ℝ × ℝ × (Fin p → ℝ), (B - σ * z.2.1 - ∑ u, β u * z.2.2 u) ^ 2
      ∂(signCoin.prod ((gaussianReal 0 1).prod (Measure.pi fun _ => signCoin)))
      = ∫ q : ℝ × (Fin p → ℝ), (B - σ * q.1 - ∑ u, β u * q.2 u) ^ 2 ∂((gaussianReal 0 1).prod (Measure.pi fun _ => signCoin)) := by
    have := integral_fun_snd (μ := signCoin) (ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => signCoin))
      (fun q : ℝ × (Fin p → ℝ) => (B - σ * q.1 - ∑ u, β u * q.2 u) ^ 2)
    simpa using this
  have m1 : MemLp (fun q : ℝ × (Fin p → ℝ) => B - σ * q.1 - ∑ u, β u * q.2 u) 2
      ((gaussianReal 0 1).prod (Measure.pi fun _ => signCoin)) :=
    ((memLp_const B).sub (((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst).const_mul σ)).sub
      ((memLp_coins β).comp_measurePreserving measurePreserving_snd)
  rw [e0, integral_prod _ m1.integrable_sq]
  have inner : ∀ g : ℝ, ∫ ζ : Fin p → ℝ, (B - σ * g - ∑ u, β u * ζ u) ^ 2 ∂(Measure.pi fun _ => signCoin)
      = (B - σ * g) ^ 2 + ∑ u, β u ^ 2 := fun g => by
    have e : ∀ ζ : Fin p → ℝ, (B - σ * g - ∑ u, β u * ζ u) ^ 2
        = (B - σ * g) ^ 2 - 2 * (B - σ * g) * (∑ u, β u * ζ u) + (∑ u, β u * ζ u) ^ 2 := fun ζ => by ring
    simp only [e]
    have i1 : Integrable (fun ζ : Fin p → ℝ => 2 * (B - σ * g) * ∑ u, β u * ζ u) (Measure.pi fun _ => signCoin) :=
      ((memLp_coins β).integrable one_le_two).const_mul _
    have i2 : Integrable (fun ζ : Fin p → ℝ => (B - σ * g) ^ 2 - 2 * (B - σ * g) * ∑ u, β u * ζ u)
      (Measure.pi fun _ => signCoin) := (integrable_const _).sub i1
    rw [integral_add i2 (memLp_coins β).integrable_sq, integral_sub (integrable_const _) i1, integral_const_mul,
      integral_coins, integral_coins_sq]
    simp
  simp only [inner]
  have mg : MemLp (fun g : ℝ => B - σ * g) 2 (gaussianReal 0 1) := (memLp_const B).sub ((memLp_id_gaussianReal 2).const_mul σ)
  rw [integral_add mg.integrable_sq (integrable_const _), integral_gauss_affine]
  simp

lemma measurable_predict (θ : Par p h) : Measurable (predict θ) := by unfold predict; fun_prop

section Risk
variable {K b : ℕ} (η ν : ℝ) {ω : Fin h → ℝ} {y : Pt K b → ℝ} (r : Pt K b → ℝ) (ζ : Fin p → Pt K b → ℝ) (k : Fin K)

/-- **Risk of the fold-`k` model**, for a sample with the structure of the data. -/
theorem foldRisk_pop (hω : ∀ l, ω l ≠ 0) (hy : ∀ j, y j ^ 2 = 1) (δ s σ : ℝ) :
    foldRisk (openRule p η ω) (pop p ν δ s σ) (smp ν y r ζ) k
      = (s - shiftK (cst η ν ω) ζ r k) ^ 2 + σ ^ 2 + δ ^ 2 * ∑ u, slope (cst η ν ω) ζ r k u ^ 2 := by
  have m0 : Measurable fun z : Feat p × ℝ => openRule p η ω (trainSet (smp ν y r ζ) k) z := by
    unfold openRule
    exact (measurable_snd.sub ((measurable_predict _).comp measurable_fst)).pow_const 2
  unfold foldRisk pop
  rw [integral_map (measurable_point ν δ s σ).aemeasurable m0.aestronglyMeasurable]
  have e : ∀ᵐ z ∂ptLaw p, openRule p η ω (trainSet (smp ν y r ζ) k) (point p ν δ s σ z)
      = ((s - shiftK (cst η ν ω) ζ r k) - σ * z.2.1 - ∑ u, (δ * slope (cst η ν ω) ζ r k u) * z.2.2 u) ^ 2 := by
    have h1 : ∀ᵐ z ∂ptLaw p, z.1 = 1 ∨ z.1 = -1 :=
      (Measure.quasiMeasurePreserving_fst (μ := signCoin)
        (ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin p => signCoin))).ae signCoin_ae
    filter_upwards [h1] with z hz
    have hz' : z.1 ^ 2 = 1 := by rcases hz with e | e <;> rw [e] <;> norm_num
    unfold point
    rw [openRule_new η ν r ζ k hω hy hz']
    congr 1
    have : ∑ u, slope (cst η ν ω) ζ r k u * (δ * z.2.2 u) = ∑ u, (δ * slope (cst η ν ω) ζ r k u) * z.2.2 u :=
      Finset.sum_congr rfl fun u _ => by ring
    rw [this]; ring
  rw [integral_congr_ae e, integral_pt]
  simp only [mul_pow, ← Finset.mul_sum]

/-- In the hard family the target is `riskBar`. -/
theorem Rbar_pop (hω : ∀ l, ω l ≠ 0) (hy : ∀ j, y j ^ 2 = 1) (s σ : ℝ) :
    Rbar (openRule p η ω) (pop p ν 1 s σ) (smp ν y r ζ) = riskBar (cst η ν ω) ζ r s (σ ^ 2) := by
  unfold Rbar riskBar riskK
  simp only [foldRisk_pop η ν r ζ _ hω hy]
  simp

end Risk
section MeasSection
variable {K b : ℕ}

/-! ## Measurability -/

section Meas
variable {X : Type*} [MeasurableSpace X]

lemma measurable_predict₂ {Θ : X → Par p h} (hΘ : ∀ i, Measurable fun x => Θ x i) {Y : X → Feat p} (hY : Measurable Y) :
    Measurable fun x => predict (Θ x) (Y x) := by
  unfold predict
  exact ((measurable_fst.comp hY).add ((hΘ none).mul (measurable_fst.comp (measurable_snd.comp hY)))).add
    (Finset.measurable_sum _ fun u _ => (Finset.measurable_prod _ fun l _ => hΘ (some (u, l))).mul
      ((measurable_pi_apply u).comp (measurable_snd.comp (measurable_snd.comp hY))))

lemma measurable_gvec {Θ : X → Par p h} (hΘ : ∀ i, Measurable fun x => Θ x i) {Y : X → Feat p} (hY : Measurable Y)
    (i : Option (Fin p × Fin (h + 1))) : Measurable fun x => gvec (Θ x) (Y x) i := by
  match i with
  | none => exact measurable_fst.comp (measurable_snd.comp hY)
  | some (u, l) =>
    exact (Finset.measurable_prod _ fun j _ => hΘ (some (u, j))).mul
      ((measurable_pi_apply u).comp (measurable_snd.comp (measurable_snd.comp hY)))

lemma measurable_gdStep (η : ℝ) {Θ : X → Par p h} (hΘ : ∀ i, Measurable fun x => Θ x i) {D : X → Pt K b → Feat p × ℝ}
    (hD : Measurable D) (k : Fin K) (i : Option (Fin p × Fin (h + 1))) :
    Measurable fun x => gdStep η (trainSet (D x) k) (Θ x) i := by
  simp only [gdStep_apply, avg_trainSet]
  unfold avgOut
  have h1 : ∀ j : Pt K b, Measurable fun x => D x j := fun j => (measurable_pi_apply j).comp hD
  have h2 : ∀ j : Pt K b, Measurable fun x => ((D x j).2 - predict (Θ x) (D x j).1) * gvec (Θ x) (D x j).1 i := fun j =>
    ((measurable_snd.comp (h1 j)).sub (measurable_predict₂ hΘ (measurable_fst.comp (h1 j)))).mul
      (measurable_gvec hΘ (measurable_fst.comp (h1 j)) i)
  exact (hΘ i).add (((Finset.measurable_sum _ fun j _ => h2 j).div_const _).const_mul _)

lemma measurable_fit (η : ℝ) (ω : Fin h → ℝ) (k : Fin K) (i : Option (Fin p × Fin (h + 1))) :
    Measurable fun x : Pt K b → Feat p × ℝ => fit η ω (trainSet x k) i := by
  unfold fit
  exact measurable_gdStep η (measurable_gdStep η (fun i => measurable_const) measurable_id k) measurable_id k i

lemma measurable_heldOut (η : ℝ) (ω : Fin h → ℝ) :
    Measurable (heldOut (K := K) (b := b) (p := p) η ω) := by
  refine Measurable.of_eval fun i => ?_
  unfold heldOut
  exact measurable_predict₂ (fun j => measurable_fit η ω i.1 j) (measurable_fst.comp (measurable_pi_apply i))

lemma measurable_openTable (η : ℝ) (ω : Fin h → ℝ) :
    Measurable (lossTable (K := K) (b := b) (openRule p η ω)) := by
  refine Measurable.of_eval fun i => ?_
  have e : (fun x : Pt K b → Feat p × ℝ => lossTable (openRule p η ω) x i)
      = fun x => ((x i).2 - heldOut η ω x i) ^ 2 := rfl
  rw [e]
  have h1 : Measurable fun x : Pt K b → Feat p × ℝ => (x i).2 := measurable_snd.comp (measurable_pi_apply i)
  have h2 : Measurable fun x : Pt K b → Feat p × ℝ => heldOut η ω x i := (measurable_pi_apply i).comp (measurable_heldOut η ω)
  exact (h1.sub h2).pow_const 2

end Meas

/-! ### Accuracy of the fold classifiers -/

/-- Accuracy at a new point of the classifier `sign f_k` trained without fold `k`. -/
noncomputable def foldAcc (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) (x : Pt K b → Feat p × ℝ) (k : Fin K) : ℝ :=
  P.real {s | 0 < s.2 * predict (fit η ω (trainSet x k)) s.1}

/-- If held-out points are rarely on the wrong side, then with large probability all `K` classifiers are accurate. -/
theorem acc_of_heldOut (hK : 1 ≤ K) (hb : 1 ≤ b) (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) (H : ∀ i : Pt K b, (sampleLaw K b P).real {x | (x i).2 * heldOut η ω x i ≤ 0} ≤ ε ^ 2 / K) :
    1 - ε ≤ (sampleLaw K b P).real {x : Pt K b → Feat p × ℝ | ∀ k, 1 - ε ≤ foldAcc η ω P x k} := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let W : Fin K → Set ((Pt K b → Feat p × ℝ) × (Feat p × ℝ)) := fun k =>
    {q | q.2.2 * predict (fit η ω (trainSet q.1 k)) q.2.1 ≤ 0}
  let bad : Fin K → (Pt K b → Feat p × ℝ) → ℝ := fun k x => P.real (Prod.mk x ⁻¹' W k)
  have key : ∀ k, MeasurableSet (W k) ∧ ((sampleLaw K b P).prod P).real (W k) ≤ ε ^ 2 / K := fun k => by
    have mi : MeasurableSet {x : Pt K b → Feat p × ℝ | (x (k, ⟨0, hb⟩)).2 * heldOut η ω x (k, ⟨0, hb⟩) ≤ 0} :=
      measurableSet_le ((measurable_snd.comp (measurable_pi_apply _)).mul
        ((measurable_pi_apply _).comp (measurable_heldOut η ω))) measurable_const
    have mp := update_mp P ((k, ⟨0, hb⟩) : Pt K b)
    have e : W k = (fun q : (Pt K b → Feat p × ℝ) × (Feat p × ℝ) => Function.update q.1 (k, ⟨0, hb⟩) q.2) ⁻¹'
        {x | (x (k, ⟨0, hb⟩)).2 * heldOut η ω x (k, ⟨0, hb⟩) ≤ 0} := by
      ext q
      show _ ↔ (Function.update q.1 (k, ⟨0, hb⟩) q.2 (k, ⟨0, hb⟩)).2
        * heldOut η ω (Function.update q.1 (k, ⟨0, hb⟩) q.2) (k, ⟨0, hb⟩) ≤ 0
      unfold heldOut
      rw [trainSet_update_self, Function.update_self]; rfl
    rw [e]
    exact ⟨mp.measurable mi, by rw [mp.measureReal_preimage mi.nullMeasurableSet]; exact H _⟩
  have mbad : ∀ k, Measurable (bad k) := fun k => (measurable_measure_prodMk_left (key k).1).ennreal_toReal
  have markov : ∀ k, (sampleLaw K b P).real {x | ε ≤ bad k x} ≤ ε / K := fun k => by
    have ib : Integrable (bad k) (sampleLaw K b P) :=
      Integrable.of_bound (mbad k).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (measureReal_nonneg : 0 ≤ bad k x)) ib ε
    have h2 : ∫ x, bad k x ∂sampleLaw K b P = ((sampleLaw K b P).prod P).real (W k) := by
      rw [measureReal_def, Measure.prod_apply (key k).1]
      exact integral_toReal (measurable_measure_prodMk_left (key k).1).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)
    have h3 := h1.trans (h2.le.trans (key k).2)
    rw [le_div_iff₀ hK']
    rw [le_div_iff₀ hK', pow_two, mul_assoc] at h3
    exact le_of_mul_le_mul_left h3 hε
  have un : (sampleLaw K b P).real (⋃ k, {x | ε ≤ bad k x}) ≤ ε :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ => markov k).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)))
  have mU : MeasurableSet (⋃ k, {x | ε ≤ bad k x}) := MeasurableSet.iUnion fun k => measurableSet_le measurable_const (mbad k)
  have h1 := probReal_compl_eq_one_sub (μ := sampleLaw K b P) mU
  have sub : (⋃ k, {x | ε ≤ bad k x})ᶜ ⊆ {x : Pt K b → Feat p × ℝ | ∀ k, 1 - ε ≤ foldAcc η ω P x k} := fun x hx k => by
    have hx' : bad k x < ε := not_le.1 fun hc => hx (Set.mem_iUnion.2 ⟨k, hc⟩)
    have e : {s : Feat p × ℝ | 0 < s.2 * predict (fit η ω (trainSet x k)) s.1} = (Prod.mk x ⁻¹' W k)ᶜ := by
      ext s; show (0 : ℝ) < _ ↔ ¬ (_ : ℝ) ≤ 0; exact not_le.symm
    show 1 - ε ≤ P.real _
    rw [e, probReal_compl_eq_one_sub (measurable_prodMk_left (key k).1)]
    show 1 - ε ≤ 1 - bad k x
    linarith
  exact (by rw [h1]; linarith : 1 - ε ≤ (sampleLaw K b P).real (⋃ k, {x | ε ≤ bad k x})ᶜ).trans (measureReal_mono sub)

end MeasSection
end OpenPrice
