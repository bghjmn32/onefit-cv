import PriceLean.NoisyTable
import PriceLean.Final
/-! # The extremal rule with noise and with a scale

A row carries a point of the extremal family, an independent double exponential number and a scale, which is a constant of the population. The
rule adds the number to the loss and multiplies by the scale. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- The extremal rule with noise and scale; it contains no parameter of the population. -/
noncomputable def noisyRule (K N : ℕ) (σ : ℝ) : Rule (Pnt N × ℝ × ℝ) := fun S z => z.2.2 * (hashRule K N (S.map Prod.fst) z.1 + σ * z.2.1)

noncomputable def noisyPop (N : ℕ) (π : Par) (s : ℝ) : Measure (Pnt N × ℝ × ℝ) := ((pop N π).prod lap).map fun q => (q.1, q.2, s)

lemma measurable_addScale (s : ℝ) : Measurable fun q : Pnt N × ℝ => ((q.1, q.2, s) : Pnt N × ℝ × ℝ) := by fun_prop

instance [NeZero N] (π : Par) (s : ℝ) : IsProbabilityMeasure (noisyPop N π s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_addScale s).aemeasurable).2 inferInstance

lemma mp_point [NeZero N] (π : Par) (s : ℝ) : MeasurePreserving (fun z : Pnt N × ℝ × ℝ => z.1) (noisyPop N π s) (pop N π) := by
  refine ⟨measurable_fst, ?_⟩
  unfold noisyPop
  rw [Measure.map_map measurable_fst (measurable_addScale s)]
  exact (measurePreserving_fst (μ := pop N π) (ν := lap)).map_eq

lemma noisyRule_new (σ : ℝ) (x : Pt K b → Pnt N × ℝ × ℝ) (k : Fin K) (z : Pnt N × ℝ × ℝ) :
    noisyRule K N σ (trainSet x k) z = z.2.2 * (hashRule K N (trainSet (fun a => (x a).1) k) z.1 + σ * z.2.1) := by
  unfold noisyRule trainSet; rw [Multiset.map_map]; rfl

lemma noisyRule_loss (σ : ℝ) (x : Pt K b → Pnt N × ℝ × ℝ) (p : Pt K b) :
    lossTable (noisyRule K N σ) x p = (x p).2.2 * (lossTable (hashRule K N) (fun a => (x a).1) p + σ * (x p).2.1) :=
  noisyRule_new σ x p.1 (x p)

lemma measurable_noisyTable (σ : ℝ) : Measurable (lossTable (K := K) (b := b) (noisyRule K N σ)) := by
  refine Measurable.of_eval fun p => ?_
  have m1 : Measurable fun (x : Pt K b → Pnt N × ℝ × ℝ) a => (x a).1 := by fun_prop
  have m2 : Measurable fun x : Pt K b → Pnt N × ℝ × ℝ => lossTable (hashRule K N) (fun a => (x a).1) p :=
    ((measurable_pi_apply p).comp measurable_lossTable).comp m1
  have e : (fun x : Pt K b → Pnt N × ℝ × ℝ => lossTable (noisyRule K N σ) x p)
      = fun x => (x p).2.2 * (lossTable (hashRule K N) (fun a => (x a).1) p + σ * (x p).2.1) := funext fun x => noisyRule_loss σ x p
  rw [e]
  have m3 : Measurable fun x : Pt K b → Pnt N × ℝ × ℝ => (x p).2.2 := by fun_prop
  have m4 : Measurable fun x : Pt K b → Pnt N × ℝ × ℝ => (x p).2.1 := by fun_prop
  exact m3.mul (m2.add (m4.const_mul σ))

/-- The risk is the scaled risk without noise. -/
lemma noisy_newLoss [NeZero N] (hb : 1 ≤ b) (σ : ℝ) (π : Par) (s : ℝ) (x : Pt K b → Pnt N × ℝ × ℝ) (k : Fin K) :
    Integrable (fun z => noisyRule K N σ (trainSet x k) z) (noisyPop N π s) ∧
    foldRisk (noisyRule K N σ) (noisyPop N π s) x k = s * foldRisk (hashRule K N) (pop N π) (fun a => (x a).1) k := by
  have h0 := integrable_newLoss (N := N) hb π (fun a => (x a).1) k
  have h1 : Integrable (fun q : Pnt N × ℝ => hashRule K N (trainSet (fun a => (x a).1) k) q.1) ((pop N π).prod lap) :=
    measurePreserving_fst.integrable_comp_of_integrable h0
  have h2 : Integrable (fun q : Pnt N × ℝ => q.2) ((pop N π).prod lap) :=
    measurePreserving_snd.integrable_comp_of_integrable (memLp_lap.integrable one_le_two)
  have m0 : AEStronglyMeasurable (fun z : Pnt N × ℝ × ℝ => hashRule K N (trainSet (fun a => (x a).1) k) z.1) (noisyPop N π s) :=
    h0.aestronglyMeasurable.comp_measurePreserving (mp_point π s)
  have m3 : Measurable fun z : Pnt N × ℝ × ℝ => z.2.2 := by fun_prop
  have m4 : Measurable fun z : Pnt N × ℝ × ℝ => σ * z.2.1 := by fun_prop
  have m : AEStronglyMeasurable (fun z => noisyRule K N σ (trainSet x k) z) (noisyPop N π s) := by
    simp only [noisyRule_new]
    exact m3.aestronglyMeasurable.mul (m0.add m4.aestronglyMeasurable)
  constructor
  · unfold noisyPop at m ⊢
    rw [integrable_map_measure m (measurable_addScale s).aemeasurable]
    have e : ((fun z => noisyRule K N σ (trainSet x k) z) ∘ fun q : Pnt N × ℝ => (q.1, q.2, s))
        = fun q => s * (hashRule K N (trainSet (fun a => (x a).1) k) q.1 + σ * q.2) := funext fun q => noisyRule_new σ x k _
    rw [e]
    exact (h1.add (h2.const_mul σ)).const_mul s
  · have e1 : ∫ q : Pnt N × ℝ, q.2 ∂(pop N π).prod lap = 0 := by
      have := integral_fun_snd (μ := pop N π) (ν := lap) fun u : ℝ => u
      rw [this, mean_lap, smul_zero]
    have e2 : ∫ q : Pnt N × ℝ, hashRule K N (trainSet (fun a => (x a).1) k) q.1 ∂(pop N π).prod lap
        = ∫ z, hashRule K N (trainSet (fun a => (x a).1) k) z ∂pop N π := by
      have := integral_fun_fst (μ := pop N π) (ν := lap) fun z => hashRule K N (trainSet (fun a => (x a).1) k) z
      rw [this, probReal_univ, one_smul]
    unfold foldRisk
    unfold noisyPop at m ⊢
    rw [integral_map (measurable_addScale s).aemeasurable m]
    simp only [noisyRule_new]
    rw [integral_const_mul, integral_add h1 (h2.const_mul σ), integral_const_mul, e1, e2, mul_zero, add_zero]

section Sample

/-- A sample is a sample of points with independent numbers and the scale. -/
lemma mp_noisySample [NeZero N] (π : Par) (s : ℝ) : MeasurePreserving
    (fun (q : (Pt K b → Pnt N) × (Pt K b → ℝ)) a => ((q.1 a, q.2 a, s) : Pnt N × ℝ × ℝ))
    ((sampleLaw K b (pop N π)).prod (Measure.pi fun _ => lap)) (sampleLaw K b (noisyPop N π s)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Pnt N) ℝ (Pt K b) (fun _ => pop N π) fun _ => lap).symm
    (MeasurableEquiv.arrowProdEquivProdArrow (Pnt N) ℝ (Pt K b))
  have h2 : MeasurePreserving (fun (y : Pt K b → Pnt N × ℝ) a => (((y a).1, (y a).2, s) : Pnt N × ℝ × ℝ))
      (Measure.pi fun _ => (pop N π).prod lap) (Measure.pi fun _ => noisyPop N π s) :=
    measurePreserving_pi (fun _ : Pt K b => (pop N π).prod lap) (fun _ : Pt K b => noisyPop N π s) fun _ => ⟨measurable_addScale s, rfl⟩
  exact h2.comp h1

lemma noisy_resid [NeZero N] (hb : 1 ≤ b) (σ : ℝ) (π : Par) (s : ℝ) (q : (Pt K b → Pnt N) × (Pt K b → ℝ)) (p : Pt K b) :
    resid (noisyRule K N σ) (noisyPop N π s) (fun a => (q.1 a, q.2 a, s)) p = s * (resid (hashRule K N) (pop N π) q.1 p + σ * q.2 p) := by
  unfold resid
  rw [noisyRule_loss, (noisy_newLoss hb σ π s _ _).2]
  show s * (lossTable (hashRule K N) q.1 p + σ * q.2 p) - s * foldRisk (hashRule K N) (pop N π) q.1 p.1 = _
  ring

/-- The law of the table is the scaled law of the table with noise. -/
lemma noisy_table [NeZero N] (σ : ℝ) (π : Par) (s : ℝ) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    tableLaw K b (noisyRule K N σ) (noisyPop N π s) S = noisy σ (tableLaw K b (hashRule K N) (pop N π)) {y | (fun p => s * y p) ∈ S} := by
  have mp := mp_noisySample (K := K) (b := b) (N := N) π s
  have m := measurable_noisyTable (K := K) (b := b) (N := N) σ
  have m0 := measurable_lossTable (K := K) (b := b) (N := N)
  have mS : MeasurableSet {y : Pt K b → ℝ | (fun p => s * y p) ∈ S} := (show Measurable fun (y : Pt K b → ℝ) p => s * y p by fun_prop) hS
  have h1 := Measure.map_prod_map (sampleLaw K b (pop N π)) (Measure.pi fun _ : Pt K b => lap) m0 measurable_id
  rw [Measure.map_id] at h1
  have m2 : Measurable (Prod.map (lossTable (K := K) (b := b) (hashRule K N)) (id : (Pt K b → ℝ) → _)) := m0.prodMap measurable_id
  unfold tableLaw noisy
  rw [Measure.map_apply m hS, ← mp.measure_preimage (m hS).nullMeasurableSet, h1, Measure.map_map (measurable_addNoise σ) m2,
    Measure.map_apply ((measurable_addNoise σ).comp m2) mS]
  congr 1
  ext q
  have e : lossTable (noisyRule K N σ) (fun a => (q.1 a, q.2 a, s)) = fun p => s * (lossTable (hashRule K N) q.1 p + σ * q.2 p) :=
    funext fun p => noisyRule_loss σ _ p
  show lossTable (noisyRule K N σ) (fun a => (q.1 a, q.2 a, s)) ∈ S ↔ (fun p => s * (lossTable (hashRule K N) q.1 p + σ * q.2 p)) ∈ S
  rw [e]

end Sample

section Moments

/-- Independent noise adds `2 σ²` to the second moments and nothing to the covariances. -/
lemma noise_cross {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι] {μ : Measure X} [IsProbabilityMeasure μ] {F G : X → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (σ : ℝ) (p q : ι) :
    ∫ ω, (F ω.1 + σ * ω.2 p) * (G ω.1 + σ * ω.2 q) ∂μ.prod (Measure.pi fun _ : ι => lap)
      = ∫ x, F x * G x ∂μ + if p = q then 2 * σ ^ 2 else 0 := by
  have mp : ∀ r : ι, MeasurePreserving (fun u : ι → ℝ => u r) (Measure.pi fun _ => lap) lap := fun r => measurePreserving_eval (fun _ => lap) r
  have lF : MemLp (fun ω : X × (ι → ℝ) => F ω.1) 2 (μ.prod (Measure.pi fun _ => lap)) := hF.comp_measurePreserving measurePreserving_fst
  have lG : MemLp (fun ω : X × (ι → ℝ) => G ω.1) 2 (μ.prod (Measure.pi fun _ => lap)) := hG.comp_measurePreserving measurePreserving_fst
  have lu : ∀ r, MemLp (fun ω : X × (ι → ℝ) => ω.2 r) 2 (μ.prod (Measure.pi fun _ => lap)) := fun r =>
    memLp_lap.comp_measurePreserving ((mp r).comp measurePreserving_snd)
  have z0 : ∀ r : ι, ∫ u : ι → ℝ, u r ∂(Measure.pi fun _ => lap) = 0 := fun r => by
    have h := integral_map (μ := Measure.pi fun _ : ι => lap) (mp r).measurable.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
    rw [(mp r).map_eq, mean_lap] at h
    exact h.symm
  have z : ∀ (H : X → ℝ) (r : ι), ∫ ω : X × (ι → ℝ), H ω.1 * ω.2 r ∂μ.prod (Measure.pi fun _ => lap) = 0 := fun H r => by
    rw [integral_prod_mul H fun u : ι → ℝ => u r, z0, mul_zero]
  have w : ∫ ω : X × (ι → ℝ), ω.2 p * ω.2 q ∂μ.prod (Measure.pi fun _ => lap) = if p = q then 2 else 0 := by
    have h1 := integral_fun_snd (μ := μ) (ν := Measure.pi fun _ : ι => lap) fun u : ι → ℝ => u p * u q
    rw [h1, probReal_univ, one_smul]
    split_ifs with hpq
    · subst hpq
      have h := integral_map (μ := Measure.pi fun _ : ι => lap) (mp p).measurable.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
      rw [(mp p).map_eq, sq_lap] at h
      simp only [← sq]
      exact h.symm
    · have ind : iIndepFun (fun (r : ι) (u : ι → ℝ) => u r) (Measure.pi fun _ => lap) :=
        iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
      have h2 := (ind.indepFun hpq).integral_fun_mul_eq_mul_integral (measurable_pi_apply p).aestronglyMeasurable
        (measurable_pi_apply q).aestronglyMeasurable
      rw [h2, z0, zero_mul]
  have e : ∀ ω : X × (ι → ℝ), (F ω.1 + σ * ω.2 p) * (G ω.1 + σ * ω.2 q)
      = (F ω.1 * G ω.1 + σ * (F ω.1 * ω.2 q)) + (σ * (G ω.1 * ω.2 p) + σ ^ 2 * (ω.2 p * ω.2 q)) := fun ω => by ring
  have i1 : Integrable (fun ω : X × (ι → ℝ) => F ω.1 * G ω.1) (μ.prod (Measure.pi fun _ => lap)) := lF.integrable_mul lG
  have i2 : Integrable (fun ω : X × (ι → ℝ) => σ * (F ω.1 * ω.2 q)) (μ.prod (Measure.pi fun _ => lap)) := (lF.integrable_mul (lu q)).const_mul σ
  have i3 : Integrable (fun ω : X × (ι → ℝ) => σ * (G ω.1 * ω.2 p)) (μ.prod (Measure.pi fun _ => lap)) := (lG.integrable_mul (lu p)).const_mul σ
  have i4 : Integrable (fun ω : X × (ι → ℝ) => σ ^ 2 * (ω.2 p * ω.2 q)) (μ.prod (Measure.pi fun _ => lap)) :=
    ((lu p).integrable_mul (lu q)).const_mul (σ ^ 2)
  have i12 : Integrable (fun ω : X × (ι → ℝ) => F ω.1 * G ω.1 + σ * (F ω.1 * ω.2 q)) (μ.prod (Measure.pi fun _ => lap)) := i1.add i2
  have i34 : Integrable (fun ω : X × (ι → ℝ) => σ * (G ω.1 * ω.2 p) + σ ^ 2 * (ω.2 p * ω.2 q)) (μ.prod (Measure.pi fun _ => lap)) := i3.add i4
  simp only [e]
  rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul,
    integral_const_mul, z, z, w]
  have h3 := integral_fun_fst (μ := μ) (ν := Measure.pi fun _ : ι => lap) fun x => F x * G x
  rw [h3, probReal_univ, one_smul]
  split_ifs <;> ring

/-- Regularity and the two variance parts. -/
theorem noisy_moments [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Par} {D c B A : ℝ} (h : Calib K b π D c B A) (σ s : ℝ) :
    Regular K b (noisyRule K N σ) (noisyPop N π s) ∧ Dn K b (noisyRule K N σ) (noisyPop N π s) = s ^ 2 * (D + 2 * σ ^ 2) ∧
      Cn K b (noisyRule K N σ) (noisyPop N π s) = s ^ 2 * (c * D) := by
  have mp := mp_noisySample (K := K) (b := b) (N := N) π s
  have m1 : Measurable fun (x : Pt K b → Pnt N × ℝ × ℝ) a => (x a).1 := by fun_prop
  have mp1 : MeasurePreserving (fun (x : Pt K b → Pnt N × ℝ × ℝ) a => (x a).1) (sampleLaw K b (noisyPop N π s)) (sampleLaw K b (pop N π)) :=
    measurePreserving_pi (fun _ : Pt K b => noisyPop N π s) (fun _ : Pt K b => pop N π) fun _ => mp_point π s
  have ml : ∀ p, Measurable fun x : Pt K b → Pnt N × ℝ × ℝ => lossTable (noisyRule K N σ) x p := fun p =>
    (measurable_pi_apply p).comp (measurable_noisyTable σ)
  have mk : ∀ k, Measurable fun x : Pt K b → Pnt N × ℝ × ℝ => foldRisk (noisyRule K N σ) (noisyPop N π s) x k := fun k => by
    simp only [fun x => (noisy_newLoss (K := K) (N := N) hb σ π s x k).2]
    exact ((measurable_foldRisk hb π k).comp m1).const_mul s
  have mr : ∀ p, Measurable fun x : Pt K b → Pnt N × ℝ × ℝ => resid (noisyRule K N σ) (noisyPop N π s) x p := fun p => (ml p).sub (mk p.1)
  have l0 := fun p => memLp_resid (N := N) hK hb h p
  have lu : ∀ p : Pt K b, MemLp (fun ω : (Pt K b → Pnt N) × (Pt K b → ℝ) => ω.2 p) 2
      ((sampleLaw K b (pop N π)).prod (Measure.pi fun _ => lap)) := fun p =>
    memLp_lap.comp_measurePreserving ((measurePreserving_eval (fun _ => lap) p).comp measurePreserving_snd)
  have lr : ∀ p, MemLp (fun x => resid (noisyRule K N σ) (noisyPop N π s) x p) 2 (sampleLaw K b (noisyPop N π s)) := fun p => by
    rw [← mp.map_eq, memLp_map_measure_iff (mr p).aestronglyMeasurable mp.measurable.aemeasurable]
    have e : ((fun x => resid (noisyRule K N σ) (noisyPop N π s) x p) ∘ fun (q : (Pt K b → Pnt N) × (Pt K b → ℝ)) a => (q.1 a, q.2 a, s))
        = fun q => s * (resid (hashRule K N) (pop N π) q.1 p + σ * q.2 p) := funext fun q => noisy_resid hb σ π s q p
    rw [e]
    exact (((l0 p).comp_measurePreserving measurePreserving_fst).add ((lu p).const_mul σ)).const_mul s
  have ll : ∀ p, MemLp (fun x => lossTable (noisyRule K N σ) x p) 2 (sampleLaw K b (noisyPop N π s)) := fun p => by
    rw [← mp.map_eq, memLp_map_measure_iff (ml p).aestronglyMeasurable mp.measurable.aemeasurable]
    have e : ((fun x => lossTable (noisyRule K N σ) x p) ∘ fun (q : (Pt K b → Pnt N) × (Pt K b → ℝ)) a => (q.1 a, q.2 a, s))
        = fun q => s * (lossTable (hashRule K N) q.1 p + σ * q.2 p) := funext fun q => noisyRule_loss σ _ p
    rw [e]
    exact (((memLp_lossTable π p).comp_measurePreserving measurePreserving_fst).add ((lu p).const_mul σ)).const_mul s
  have cross : ∀ p q, ∫ x, resid (noisyRule K N σ) (noisyPop N π s) x p * resid (noisyRule K N σ) (noisyPop N π s) x q
      ∂sampleLaw K b (noisyPop N π s) = s ^ 2 * (∫ x, resid (hashRule K N) (pop N π) x p * resid (hashRule K N) (pop N π) x q
        ∂sampleLaw K b (pop N π) + if p = q then 2 * σ ^ 2 else 0) := fun p q => by
    have h1 := integral_map (μ := (sampleLaw K b (pop N π)).prod (Measure.pi fun _ => lap)) mp.measurable.aemeasurable
      (f := fun x => resid (noisyRule K N σ) (noisyPop N π s) x p * resid (noisyRule K N σ) (noisyPop N π s) x q)
      ((mr p).mul (mr q)).aestronglyMeasurable
    rw [mp.map_eq] at h1
    rw [← noise_cross (l0 p) (l0 q) σ p q, ← integral_const_mul, h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show resid (noisyRule K N σ) (noisyPop N π s) (fun a => (ω.1 a, ω.2 a, s)) p
      * resid (noisyRule K N σ) (noisyPop N π s) (fun a => (ω.1 a, ω.2 a, s)) q = _
    rw [noisy_resid hb, noisy_resid hb]; ring
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  refine ⟨⟨fun x k => (noisy_newLoss hb σ π s x k).1, ll, lr, fun k => ?_, ?_⟩, ?_, ?_⟩
  · simp only [fun x => (noisy_newLoss (K := K) (N := N) hb σ π s x k).2]
    exact (mp1.integrable_comp_of_integrable (mean_foldRisk hb π k).1).const_mul s
  · unfold Rbar
    exact (Finset.measurable_fun_sum _ fun k _ => mk k).div_const _
  · unfold Dn
    simp only [sq (resid _ _ _ _), cross, (moment_resid (N := N) hK hb h _ _).2, ite_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  · rw [← Cn_eq (N := N) hK hb h]
    unfold Cn
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p.1 = q.1
    · rw [ite_eq_left hpq, ite_eq_left hpq, mul_zero]
    · rw [ite_eq_right hpq, ite_eq_right hpq, cross, ite_eq_right fun e => hpq (by rw [e]), add_zero]

end Moments

section Pair

/-- One rule and, for every value `D₀`, two populations with `D = D₀`: `C = 0` for the first, `C` almost `μ D₀` for the second, and every
event of the table has almost the same probability. -/
theorem ratio_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (ε : ℝ), Measurable (lossTable (K := K) (b := b) ℓ) ∧ 0 < ε ∧ ε ≤ η ∧
      ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧
        Dn K b ℓ P₀ = D₀ ∧ Dn K b ℓ P₁ = D₀ ∧ Cn K b ℓ P₀ = 0 ∧ (1 + mu K b - η) * (1 + ε) * D₀ ≤ D₀ + Cn K b ℓ P₁ ∧
        ∀ S, MeasurableSet S → (tableLaw K b ℓ P₁).real S ≤ (1 + ε) * (tableLaw K b ℓ P₀).real S ∧
          (tableLaw K b ℓ P₀).real S ≤ (1 + ε) * (tableLaw K b ℓ P₁).real S := by
  have hμ := mu_pos hK hb
  obtain ⟨cs, hcs0, hcs, hcs1⟩ : ∃ cs : ℝ, 0 ≤ cs ∧ cs < mu K b ∧ mu K b - η / 4 ≤ cs :=
    ⟨max 0 (mu K b - η / 4), le_max_left _ _, max_lt hμ (by linarith), le_max_right _ _⟩
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ 2 * σ ^ 2 * mu K b = η / 4 :=
    ⟨√(η / (8 * mu K b)), Real.sqrt_pos.2 (by positivity), by rw [Real.sq_sqrt (by positivity)]; field_simp; norm_num⟩
  obtain ⟨ε, hε, hεη, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ε * (1 + mu K b) ≤ η / 2 :=
    ⟨min η (η / (2 * (1 + mu K b))), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (by field_simp; exact le_rfl)⟩
  have h0 := calib_member (c₀ := 0) (cs := cs) (D := 1) (c := 0) (θ := 0) hK hb (by norm_num) hcs0 hcs one_pos le_rfl hcs0
  have h1 := calib_member (c₀ := 0) (cs := cs) (D := 1) (c := cs) (θ := 0) hK hb (by norm_num) hcs0 hcs one_pos hcs0 le_rfl
  have ht := (shiftB_sum cs cs).trans (shiftB_sum cs 0).symm
  obtain ⟨n, e10, e01⟩ := ((noisy_close hK hb h1 h0 rfl rfl ht hσ hε).and (noisy_close hK hb h0 h1 rfl rfl ht.symm hσ hε)).exists
  refine ⟨Pnt (n + 1) × ℝ × ℝ, inferInstance, noisyRule K (n + 1) σ, ε, measurable_noisyTable σ, hε, hεη, fun D₀ hD₀ => ?_⟩
  have hx : 0 < 1 + 2 * σ ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 * (1 + 2 * σ ^ 2) = D₀ :=
    ⟨√(D₀ / (1 + 2 * σ ^ 2)), by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hx.ne']⟩
  obtain ⟨r0, d0, c0⟩ := noisy_moments (N := n + 1) hK hb h0 σ s
  obtain ⟨r1, d1, c1⟩ := noisy_moments (N := n + 1) hK hb h1 σ s
  refine ⟨noisyPop (n + 1) _ s, noisyPop (n + 1) _ s, inferInstance, inferInstance, r0, r1, d0.trans hs, d1.trans hs, ?_, ?_, fun S hS => ?_⟩
  · rw [c0]; ring
  · have k1 : (1 + mu K b - η) * (1 + ε) ≤ 1 + mu K b - η / 2 := by nlinarith [mul_pos hε hη]
    have k2 : (1 + mu K b - η / 2) * (1 + 2 * σ ^ 2) ≤ 1 + 2 * σ ^ 2 + cs := by nlinarith [mul_pos hη (pow_pos hσ 2)]
    have k3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right k1 hx.le).trans k2) (sq_nonneg s)
    rw [c1, ← hs]; linarith
  · have mS : MeasurableSet {y : Pt K b → ℝ | (fun p => s * y p) ∈ S} := (show Measurable fun (y : Pt K b → ℝ) p => s * y p by fun_prop) hS
    simp only [measureReal_def, noisy_table σ _ s hS]
    exact ⟨e10 _ mS, e01 _ mS⟩

/-- Means of nonnegative functions of the table, not necessarily bounded, compare as the probabilities do. -/
lemma mean_transfer {X T 𝒰 : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace 𝒰] {P P' : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {ρ : Measure 𝒰} [IsProbabilityMeasure ρ] {e : X → T} (he : Measurable e) {V : T × 𝒰 → ℝ} (hV : Measurable V)
    (h0 : ∀ t, 0 ≤ V t) {a : ℝ} (ha : 0 ≤ a) (h : ∀ S, MeasurableSet S → (P.map e).real S ≤ a * (P'.map e).real S)
    (h' : ∀ S, MeasurableSet S → (P'.map e).real S ≤ a * (P.map e).real S) :
    ∫ q, V (e q.1, q.2) ∂P.prod ρ ≤ a * ∫ q, V (e q.1, q.2) ∂P'.prod ρ := by
  have hP : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hP' : IsProbabilityMeasure (P'.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have law : ∀ (R : Measure X) [IsProbabilityMeasure R], ∫ q, V (e q.1, q.2) ∂R.prod ρ = ∫ t, V t ∂(R.map e).prod ρ := fun R _ => by
    have h1 := Measure.map_prod_map R ρ he measurable_id
    rw [Measure.map_id] at h1
    rw [h1, integral_map (he.prodMap measurable_id).aemeasurable hV.aestronglyMeasurable]
    rfl
  have dom : ∀ R R' : Measure X, IsProbabilityMeasure (R.map e) → IsProbabilityMeasure (R'.map e) →
      (∀ S, MeasurableSet S → (R.map e).real S ≤ a * (R'.map e).real S) →
      (R.map e).prod ρ ≤ ENNReal.ofReal a • (R'.map e).prod ρ := fun R R' _ _ hR => by
    have h1 : R.map e ≤ ENNReal.ofReal a • R'.map e := Measure.le_iff.2 fun S hS => by
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := R.map e), ← ofReal_measureReal (μ := R'.map e), ← ENNReal.ofReal_mul ha]
      exact ENNReal.ofReal_le_ofReal (hR S hS)
    exact (Measure.prod_mono h1 le_rfl).trans (Measure.prod_smul_left _).le
  rw [law P, law P']
  by_cases i : Integrable V ((P'.map e).prod ρ)
  · refine (integral_mono_measure (dom P P' hP hP' h) (ae_of_all _ h0) (i.smul_measure ENNReal.ofReal_ne_top)).trans ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul]
  · have i' : ¬ Integrable V ((P.map e).prod ρ) := fun j => i ((j.smul_measure ENNReal.ofReal_ne_top).mono_measure (dom P' P hP' hP h'))
    rw [integral_undef i, integral_undef i', mul_zero]

end Pair

end PriceOfTable
