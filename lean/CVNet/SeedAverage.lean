import CVNet.Unbounded.Seed
import CVNet.TwoFoldIntegrable
/-! # Averaging over a random initialisation and random batches

The randomness of training (initial values, batches, schedules) is a random seed `w` with law `ν` on a measurable space `Ω`, independent of the data: the joint law of the seed and the
sample is the product `ν.prod (sampleLaw K b P)`. `A w` is the `K`-fold procedure run with seed `w` and `D w` is its table of first-order deletion derivatives.

* `SeedMeas A D`: losses and derivative tables are jointly measurable in (seed, sample);
* `SeedError`: a family of errors is integrable with respect to seed and sample, and its mean absolute value is at most `r`;
* `SeedInterval`: the interval `R̂ ± z √(V₊/n)`, averaged over seed and sample. All events are measurable and all integrands are integrable, as part of the conclusion;
* `SeedBars`: this holds for the three variance estimates (deletion retraining, one training run without signs, one training run with one random sign per source);
* `trace_reading_random_seed`: the main theorem for a random seed, for every training procedure of the class. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v

/-! ## Definitions -/

section defs
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {K b : ℕ}

/-- The losses `φ` and the derivative tables `D` are jointly measurable in the seed `w`, the sample `x` and the new point `ζ`. -/
structure SeedMeas (A : Ω → CVArray Z K b) (D : Ω → ReadTab Z K b) : Prop where
  loss : ∀ k B, Measurable fun q : (Ω × (Pt K b → Z)) × Z => (A q.1.1).φ q.1.2 k B q.2
  table : ∀ a i j, Measurable fun q : Ω × (Pt K b → Z) => D q.1 q.2 a i j

/-- The event that the interval `R̂ ± z √(max(V, 0) / n)` contains the target `R̄`, for the seed `q.1` and the sample `q.2`; `V` is an estimate of the variance `s²`. -/
def seedCover (A : Ω → CVArray Z K b) (P : Measure Z) (V : Ω × (Pt K b → Z) → ℝ) (z : ℝ) : Set (Ω × (Pt K b → Z)) :=
  {q | (A q.1).Rbar P q.2 ∈ Set.Icc ((A q.1).Rhat q.2 - z * √(max (V q) 0 / ((K : ℝ) * b))) ((A q.1).Rhat q.2 + z * √(max (V q) 0 / ((K : ℝ) * b)))}

/-- `|width / ideal width - 1|`, where the ideal width is `2 z √(s²/n)` with the true variance `s²` of the procedure with seed `q.1`. -/
noncomputable def seedWidth (A : Ω → CVArray Z K b) (P : Measure Z) (V : Ω × (Pt K b → Z) → ℝ) (q : Ω × (Pt K b → Z)) : ℝ :=
  |√(max (V q) 0) / √((A q.1).s2 P) - 1|

/-- A finite family of errors `F i`, `i ∈ s`: each is integrable with respect to seed and sample, and the mean of `|F i|` over seed, sample and a uniformly drawn `i ∈ s` is at most `r`. -/
structure SeedError {ι : Type*} (ν : Measure Ω) (P : Measure Z) (s : Finset ι) (F : ι → Ω × (Pt K b → Z) → ℝ) (r : ℝ) : Prop where
  int : ∀ i ∈ s, Integrable (F i) (ν.prod (sampleLaw K b P))
  le : (∑ i ∈ s, ∫ q, |F i q| ∂ν.prod (sampleLaw K b P)) / s.card ≤ r

/-- The interval with the variance estimate `V i`, where `i` is drawn uniformly from `s`, averaged over the seed and the sample. `G` is a set of good seeds.
* `cover`: the coverage probability, over seed, sample and `i`, is within `η + P(seed ∉ G)` of `1 - α`;
* `width`: over the good seeds, the mean of `|width / ideal width - 1|` is at most `η`: the integral over `G` is at most `η P(seed ∈ G)`. -/
structure SeedInterval {ι : Type*} (ν : Measure Ω) (A : Ω → CVArray Z K b) (P : Measure Z) (s : Finset ι) (V : ι → Ω × (Pt K b → Z) → ℝ) (G : Set Ω) (z α η : ℝ) : Prop where
  meas : ∀ i ∈ s, MeasurableSet (seedCover A P (V i) z)
  cover : |(∑ i ∈ s, (ν.prod (sampleLaw K b P)).real (seedCover A P (V i) z)) / s.card - (1 - α)| ≤ η + ν.real Gᶜ
  int : ∀ i ∈ s, IntegrableOn (seedWidth A P (V i)) (G ×ˢ Set.univ) (ν.prod (sampleLaw K b P))
  width : (∑ i ∈ s, ∫ q in G ×ˢ Set.univ, seedWidth A P (V i) q ∂ν.prod (sampleLaw K b P)) / s.card ≤ η * ν.real G

/-- Variance estimate of one training run without signs, `D̂ + Ĉ_h`, with sources `a`. -/
noncomputable def seedVar (A : Ω → CVArray Z K b) (D : Ω → ReadTab Z K b) (h : ℕ) (a : Fin K → Finset (Fin b)) (q : Ω × (Pt K b → Z)) : ℝ :=
  (A q.1).Dhat q.2 + chatOf h a (D q.1 q.2 a)

/-- Variance estimate of one training run with random signs, `D̂ + Ĉ_h^ξ`, with sources `aξ.1` and one sign `aξ.2 j` per source `j`. -/
noncomputable def seedVarSign (A : Ω → CVArray Z K b) (D : Ω → ReadTab Z K b) (h : ℕ) (aξ : (Fin K → Finset (Fin b)) × (Pt K b → Bool)) (q : Ω × (Pt K b → Z)) : ℝ :=
  (A q.1).Dhat q.2 + chatSignOf h aξ.1 (fun _ => aξ.2) (D q.1 q.2 aξ.1)

/-- The error bars with a random seed. The set of good seeds is measurable, and `SeedInterval` holds for deletion retraining (`retrain`) and, when `b ^ τ ≤ h ≤ b ^ (1 - τ)`, for both ways
of reading the variance from one training run (`read` without signs, `readSign` with one random sign per source). -/
structure SeedBars (ν : Measure Ω) (A : Ω → CVArray Z K b) (P : Measure Z) (D : Ω → ReadTab Z K b) (G : Set Ω) (τ z α η : ℝ) : Prop where
  good : MeasurableSet G
  retrain : SeedInterval ν A P {()} (fun _ q => (A q.1).Vhat q.2) G z α η
  read : ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → SeedInterval ν A P (srcs K b h) (seedVar A D h) G z α η
  readSign : ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → SeedInterval ν A P (srcs K b h ×ˢ univ) (seedVarSign A D h) G z α η

/-- The error bounds with a random seed, for `h` sources per fold: both corrections against the true correction `C_n` of the procedure with the same seed, and both variance estimates against its
true variance `s²`. -/
structure SeedRead (ν : Measure Ω) (A : Ω → CVArray Z K b) (P : Measure Z) (D : Ω → ReadTab Z K b) (h : ℕ) (r : ℝ) : Prop where
  chat : SeedError ν P (srcs K b h) (fun a q => chatOf h a (D q.1 q.2 a) - (A q.1).Cn P) r
  chatSign : SeedError ν P (srcs K b h ×ˢ univ) (fun (aξ : (Fin K → Finset (Fin b)) × (Pt K b → Bool)) q => chatSignOf h aξ.1 (fun _ => aξ.2) (D q.1 q.2 aξ.1) - (A q.1).Cn P) r
  var : SeedError ν P (srcs K b h) (fun a q => seedVar A D h a q - (A q.1).s2 P) r
  varSign : SeedError ν P (srcs K b h ×ˢ univ) (fun aξ q => seedVarSign A D h aξ q - (A q.1).s2 P) r

end defs

/-! ## Joint measurability of all statistics -/

namespace SeedMeas
variable {Ω : Type*} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {K b : ℕ} {A : Ω → CVArray Z K b} {D : Ω → ReadTab Z K b}
  (H : SeedMeas A D) (P : Measure Z) [IsProbabilityMeasure P]
include H

theorem measurable_loss (p : Pt K b) (B : Finset (Pt K b)) : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).loss q.2 p B :=
  (H.loss p.1 B).comp (measurable_id.prodMk ((measurable_pi_apply p).comp measurable_snd))

theorem measurable_risk (k : Fin K) (B : Finset (Pt K b)) : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).risk P q.2 k B :=
  ((H.loss k B).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

theorem measurable_J (p : Pt K b) (B : Finset (Pt K b)) : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).J P q.2 p B :=
  (H.measurable_loss p B).sub (H.measurable_risk P p.1 B)

theorem measurable_dJ (p q' : Pt K b) (B : Finset (Pt K b)) : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).dJ P q.2 p q' B :=
  (H.measurable_J P p B).sub (H.measurable_J P p (insert q' B))

theorem measurable_Rhat : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).Rhat q.2 :=
  (Finset.measurable_fun_sum _ fun p _ => H.measurable_loss p ∅).div_const _

theorem measurable_Rbar : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).Rbar P q.2 :=
  (Finset.measurable_fun_sum _ fun k _ => H.measurable_risk P k ∅).div_const _

theorem measurable_Dhat : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).Dhat q.2 := by
  unfold CVArray.Dhat
  refine (Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _).div_const _
  exact ((H.measurable_loss (k, i) ∅).sub ((Finset.measurable_fun_sum _ fun u _ => H.measurable_loss (k, u) ∅).div_const _)).pow_const 2

theorem measurable_delTable (p q' : Pt K b) : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).delTable q.2 p q' := by
  unfold CVArray.delTable
  split_ifs
  · exact measurable_const
  · exact (H.measurable_loss p ∅).sub (H.measurable_loss p {q'})

theorem measurable_Vhat : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).Vhat q.2 :=
  H.measurable_Dhat.add (measurable_Qform fun p q' => measurable_center q' (fun p => H.measurable_delTable p q') p)

theorem measurable_chat (h : ℕ) (a : Fin K → Finset (Fin b)) : Measurable fun q : Ω × (Pt K b → Z) => chatOf h a (D q.1 q.2 a) := by
  have h1 := measurable_Fdet (D := fun q : Ω × (Pt K b → Z) => D q.1 q.2 a) h a fun i j => H.table a i j
  simpa only [Fdet_msk] using h1

theorem measurable_chatSign (h : ℕ) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) : Measurable fun q : Ω × (Pt K b → Z) => chatSignOf h a e (D q.1 q.2 a) := by
  have h1 := measurable_Fsign (D := fun q : Ω × (Pt K b → Z) => D q.1 q.2 a) h a e fun i j => H.table a i j
  simpa only [Fsign_msk] using h1

theorem measurable_seedVar (h : ℕ) (a : Fin K → Finset (Fin b)) : Measurable (seedVar A D h a) :=
  H.measurable_Dhat.add (H.measurable_chat h a)

theorem measurable_seedVarSign (h : ℕ) (aξ : (Fin K → Finset (Fin b)) × (Pt K b → Bool)) : Measurable (seedVarSign A D h aξ) :=
  H.measurable_Dhat.add (H.measurable_chatSign h aξ.1 _)

/-- The true variance is a measurable function of the seed. -/
theorem measurable_s2 : Measurable fun w => (A w).s2 P := by
  have h1 : Measurable fun q : Ω × (Pt K b → Z) => ((A q.1).Rhat q.2 - (A q.1).Rbar P q.2) ^ 2 := (H.measurable_Rhat.sub (H.measurable_Rbar P)).pow_const 2
  exact ((h1.stronglyMeasurable.integral_prod_right' (ν := sampleLaw K b P)).measurable).const_mul _

/-- The true correction is a measurable function of the seed. -/
theorem measurable_Cn : Measurable fun w => (A w).Cn P := by
  have h1 : Measurable fun q : Ω × (Pt K b → Z) => Qform (fun p q' => if p.1 = q'.1 then 0 else (A q.1).dJ P q.2 p q' ∅) := by
    refine measurable_Qform fun p q' => ?_
    split_ifs
    · exact measurable_const
    · exact H.measurable_dJ P p q' ∅
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := sampleLaw K b P)).measurable

/-- The expected cross-validated score is a measurable function of the seed. -/
theorem measurable_integral_Rhat : Measurable fun w => ∫ x, (A w).Rhat x ∂sampleLaw K b P :=
  (H.measurable_Rhat.stronglyMeasurable.integral_prod_right' (ν := sampleLaw K b P)).measurable

/-- The set of seeds whose true variance is at least `σ²` is measurable. -/
theorem measurableSet_s2 (σ : ℝ) : MeasurableSet {w | σ ^ 2 ≤ (A w).s2 P} := measurableSet_le measurable_const (H.measurable_s2 P)

/-- The set of seeds with expected cross-validated score at most `c` is measurable. -/
theorem measurableSet_score (c : ℝ) : MeasurableSet {w | ∫ x, (A w).Rhat x ∂sampleLaw K b P ≤ c} := measurableSet_le (H.measurable_integral_Rhat P) measurable_const

theorem measurableSet_cover {V : Ω × (Pt K b → Z) → ℝ} (hV : Measurable V) (z : ℝ) : MeasurableSet (seedCover A P V z) := by
  have h1 : Measurable fun q : Ω × (Pt K b → Z) => z * √(max (V q) 0 / ((K : ℝ) * b)) := ((hV.max measurable_const).div_const _).sqrt.const_mul z
  exact (measurableSet_le (H.measurable_Rhat.sub h1) (H.measurable_Rbar P)).inter (measurableSet_le (H.measurable_Rbar P) (H.measurable_Rhat.add h1))

theorem measurable_width {V : Ω × (Pt K b → Z) → ℝ} (hV : Measurable V) : Measurable (seedWidth A P V) :=
  (((hV.max measurable_const).sqrt.div ((H.measurable_s2 P).comp measurable_fst).sqrt).sub measurable_const).abs

end SeedMeas

/-! ## Averages over the seed of averages over a finite family -/

section fubini
variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- If for almost every seed the family `F i`, `i ∈ s`, is integrable in the sample with average of the integrals at most `r`, then each `F i` is integrable in seed and sample, and the average of the integrals
is at most `r` times the mass of `ν`. -/
theorem seed_fubini (ν : Measure Ω) [IsFiniteMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty) {F : ι → Ω × X → ℝ}
    (hF : ∀ i ∈ s, Measurable (F i)) (h0 : ∀ i ∈ s, ∀ q, 0 ≤ F i q) {r : ℝ} (hi : ∀ᵐ w ∂ν, ∀ i ∈ s, Integrable (fun x => F i (w, x)) μ)
    (hr : ∀ᵐ w ∂ν, (∑ i ∈ s, ∫ x, F i (w, x) ∂μ) / s.card ≤ r) :
    (∀ i ∈ s, Integrable (F i) (ν.prod μ)) ∧ (∑ i ∈ s, ∫ q, F i q ∂ν.prod μ) / s.card ≤ r * ν.real Set.univ := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
  have hm : ∀ i ∈ s, Measurable fun w => ∫ x, F i (w, x) ∂μ := fun i hi' => ((hF i hi').stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hb : ∀ᵐ w ∂ν, ∀ i ∈ s, ‖∫ x, F i (w, x) ∂μ‖ ≤ r * s.card := by
    filter_upwards [hr] with w hw i hi'
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => h0 i hi' _)]
    exact (single_le_sum (f := fun i => ∫ x, F i (w, x) ∂μ) (fun j hj => integral_nonneg fun x => h0 j hj _) hi').trans ((div_le_iff₀ hc).1 hw)
  have hI : ∀ i ∈ s, Integrable (fun w => ∫ x, F i (w, x) ∂μ) ν := fun i hi' =>
    Integrable.of_bound (hm i hi').aestronglyMeasurable (r * s.card) (hb.mono fun w hw => hw i hi')
  have hP : ∀ i ∈ s, Integrable (F i) (ν.prod μ) := fun i hi' => by
    rw [integrable_prod_iff (hF i hi').aestronglyMeasurable]
    refine ⟨hi.mono fun w hw => hw i hi', (hI i hi').congr (ae_of_all _ fun w => ?_)⟩
    exact integral_congr_ae (ae_of_all _ fun x => (abs_of_nonneg (h0 i hi' (w, x))).symm)
  refine ⟨hP, ?_⟩
  rw [sum_congr rfl fun i hi' => integral_prod _ (hP i hi'), ← integral_finsetSum _ hI, ← integral_div]
  refine (integral_mono_ae ((integrable_finsetSum _ hI).div_const _) (integrable_const r) hr).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

/-- The probability of an event under the product law is the mean over the seed of the conditional probabilities. -/
theorem seed_prob (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ] {E : Set (Ω × X)} (hE : MeasurableSet E) :
    (ν.prod μ).real E = ∫ w, μ.real {x | (w, x) ∈ E} ∂ν := by
  have h1 : ∀ w, μ.real {x | (w, x) ∈ E} = (μ (Prod.mk w ⁻¹' E)).toReal := fun _ => rfl
  simp only [h1]
  rw [measureReal_def, Measure.prod_apply hE, integral_toReal (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun w => measure_lt_top _ _)]

/-- Coverage, averaged over the seed. -/
theorem seed_coverage (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty) {E : ι → Set (Ω × X)}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) {G : Set Ω} {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (H : ∀ w ∈ G, |(∑ i ∈ s, μ.real {x | (w, x) ∈ E i}) / s.card - p| ≤ η) :
    |(∑ i ∈ s, (ν.prod μ).real (E i)) / s.card - p| ≤ η + ν.real Gᶜ := by
  classical
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
  have hm : ∀ i ∈ s, Measurable fun w => μ.real {x | (w, x) ∈ E i} := fun i hi => (measurable_measure_prodMk_left (ν := μ) (hE i hi)).ennreal_toReal
  have hI : ∀ i ∈ s, Integrable (fun w => μ.real {x | (w, x) ∈ E i}) ν := fun i hi =>
    Integrable.of_bound (hm i hi).aestronglyMeasurable 1 (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [sum_congr rfl fun i hi => seed_prob ν μ (hE i hi), ← integral_finsetSum _ hI, ← integral_div]
  have h1 := Reading.seed_average ν hη hp0 hp1 (f := fun w => (∑ i ∈ s, μ.real {x | (w, x) ∈ E i}) / s.card) (g := fun w => if w ∈ G then 1 else 0) (s := 1)
    (fun w => div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) hc.le)
    (fun w => (div_le_one hc).2 ((sum_le_sum fun i _ => measureReal_le_one).trans_eq (by simp)))
    ((integrable_finsetSum _ hI).div_const _).aestronglyMeasurable (fun w hw => H w (by
      by_contra h
      rw [ite_eq_right h] at hw
      exact absurd hw (by norm_num)))
  have h2 : {w | (if w ∈ G then (1 : ℝ) else 0) < 1} = Gᶜ := by
    ext w
    by_cases h : w ∈ G <;> simp [h]
  rwa [h2] at h1

end fubini

/-! ## From one seed to the average over the seeds -/

section transfer
variable {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {K b : ℕ} {A : Ω → CVArray Z K b} {D : Ω → ReadTab Z K b}

/-- The average over sources, written as a sum over the finite set of source choices. -/
theorem srcMean_eq_sum (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) : srcMean h f = (∑ a ∈ srcs K b h, f a) / (srcs K b h).card := rfl

/-- The average over sources and signs, written as one sum. -/
theorem srcSignMean_eq_sum (h : ℕ) (f : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ) :
    srcMean h (fun a => signMean fun ξ => f a ξ) = (∑ aξ ∈ srcs K b h ×ˢ (univ : Finset (Pt K b → Bool)), f aξ.1 aξ.2) / (srcs K b h ×ˢ (univ : Finset (Pt K b → Bool))).card := by
  unfold srcMean signMean
  rw [sum_product, ← sum_div, div_div, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm]
  push_cast
  ring

/-- Error bounds seed by seed give the error bound averaged over the seed. -/
theorem SeedError.of_seeds {ι : Type*} (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] {s : Finset ι} (hs : s.Nonempty)
    {F : ι → Ω × (Pt K b → Z) → ℝ} (hF : ∀ i ∈ s, Measurable (F i)) {r : ℝ} (hi : ∀ w, ∀ i ∈ s, Integrable (fun x => F i (w, x)) (sampleLaw K b P))
    (hr : ∀ w, (∑ i ∈ s, ∫ x, |F i (w, x)| ∂sampleLaw K b P) / s.card ≤ r) : SeedError ν P s F r := by
  obtain ⟨h1, h2⟩ := seed_fubini ν (sampleLaw K b P) hs (F := fun i q => |F i q|) (fun i hi' => (hF i hi').abs) (fun _ _ _ => abs_nonneg _) (r := r)
    (ae_of_all _ fun w i hi' => (hi w i hi').abs) (ae_of_all _ hr)
  refine ⟨fun i hi' => ?_, ?_⟩
  · exact (integrable_norm_iff (hF i hi').aestronglyMeasurable).1 (h1 i hi')
  · rwa [probReal_univ, mul_one] at h2

/-- Intervals seed by seed give the interval averaged over the seed: `G` is a measurable set of seeds for which the variance is positive, the variance estimate is integrable, and coverage and width are
within `η`. -/
theorem SeedInterval.of_seeds (H : SeedMeas A D) (hn : 0 < (K : ℝ) * b) {ι : Type*} (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] {s : Finset ι}
    (hs : s.Nonempty) {V : ι → Ω × (Pt K b → Z) → ℝ} (hV : ∀ i ∈ s, Measurable (V i)) {G : Set Ω} (hG : MeasurableSet G) {z α η : ℝ} (hz : IsTwoSided z α) (hη : 0 ≤ η)
    (hpos : ∀ w ∈ G, 0 < (A w).s2 P) (hint : ∀ w ∈ G, ∀ i ∈ s, Integrable (fun x => V i (w, x)) (sampleLaw K b P))
    (hcov : ∀ w ∈ G, |(∑ i ∈ s, (sampleLaw K b P).real {x | |√((K : ℝ) * b) * ((A w).Rhat x - (A w).Rbar P x)| ≤ z * √(V i (w, x))}) / s.card - (1 - α)| ≤ η)
    (hwid : ∀ w ∈ G, (∑ i ∈ s, ∫ x, |√(max (V i (w, x)) 0) / √((A w).s2 P) - 1| ∂sampleLaw K b P) / s.card ≤ η) : SeedInterval ν A P s V G z α η := by
  have hα0 : 0 ≤ 1 - α := by rw [← hz.2]; exact measureReal_nonneg
  have hα1 : 1 - α ≤ 1 := by rw [← hz.2]; exact measureReal_le_one
  have e : (ν.prod (sampleLaw K b P)).restrict (G ×ˢ Set.univ) = (ν.restrict G).prod (sampleLaw K b P) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h1 := seed_fubini (ν.restrict G) (sampleLaw K b P) hs (F := fun i => seedWidth A P (V i)) (fun i hi => H.measurable_width P (hV i hi)) (fun _ _ _ => abs_nonneg _) (r := η)
    ((ae_restrict_iff' hG).2 (ae_of_all _ fun w hw i hi => by
      have h2 := (wid_width_of_L1 (hint w hw i hi) (hpos w hw)).1
      refine h2.congr (ae_of_all _ fun x => ?_)
      show |√(V i (w, x)) / √((A w).s2 P) - 1| = |√(max (V i (w, x)) 0) / √((A w).s2 P) - 1|
      rcases le_total 0 (V i (w, x)) with hv | hv
      · rw [max_eq_left hv]
      · rw [max_eq_right hv, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hv]))
    ((ae_restrict_iff' hG).2 (ae_of_all _ hwid))
  refine ⟨fun i hi => H.measurableSet_cover P (hV i hi) z, ?_, fun i hi => ?_, ?_⟩
  · refine seed_coverage ν (sampleLaw K b P) hs (fun i hi => H.measurableSet_cover P (hV i hi) z) hα0 hα1 hη fun w hw => ?_
    have h3 := hcov w hw
    simp only [abs_le_iff_mem_Icc hn] at h3
    exact h3
  · show Integrable (seedWidth A P (V i)) ((ν.prod (sampleLaw K b P)).restrict (G ×ˢ Set.univ))
    rw [e]
    exact h1.1 i hi
  · rw [e]
    have h4 : (ν.restrict G).real Set.univ = ν.real G := by rw [measureReal_restrict_apply_univ]
    rw [← h4]
    exact h1.2

/-- **From one seed to a random seed.** Suppose losses and derivative tables are jointly measurable, `G` is a measurable set of seeds, and for every `w ∈ G` the procedure with seed `w` has positive variance, integrable
variance estimates, and the four conclusions `BarsOK`. Then the conclusions hold on average over the seed and the sample, with the probability of a bad seed added to the coverage error. -/
theorem SeedBars.of_seeds (H : SeedMeas A D) (hK : 0 < K) (hb : 1 ≤ b) (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] {G : Set Ω} (hG : MeasurableSet G)
    {τ z α η : ℝ} (hτ : 0 < τ) (hz : IsTwoSided z α) (hη : 0 ≤ η) (hpos : ∀ w ∈ G, 0 < (A w).s2 P) (hintV : ∀ w ∈ G, Integrable (fun x => (A w).Vhat x) (sampleLaw K b P))
    (hint : ∀ w ∈ G, ∀ h : ℕ, 1 ≤ h → h ≤ b → ∀ a ∈ srcs K b h, Integrable (fun x => (A w).Dhat x + chatOf h a (D w x a)) (sampleLaw K b P) ∧
      ∀ ξ : Pt K b → Bool, Integrable (fun x => (A w).Dhat x + chatSignOf h a (fun _ => ξ) (D w x a)) (sampleLaw K b P))
    (hbars : ∀ w ∈ G, BarsOK (A w) P (D w) τ z α η) : SeedBars ν A P D G τ z α η := by
  have hn : 0 < (K : ℝ) * b := mul_pos (by exact_mod_cast hK) (by exact_mod_cast hb)
  refine ⟨hG, ?_, fun h h1 h2 => ?_, fun h h1 h2 => ?_⟩
  · refine SeedInterval.of_seeds H hn ν P (singleton_nonempty _) (fun _ _ => H.measurable_Vhat) hG hz hη hpos (fun w hw _ _ => hintV w hw) (fun w hw => ?_) fun w hw => ?_
    · rw [sum_singleton, card_singleton, Nat.cast_one, div_one]
      simp only [abs_le_iff_mem_Icc hn]
      exact (hbars w hw).cover
    · rw [sum_singleton, card_singleton, Nat.cast_one, div_one]
      exact (hbars w hw).width
  · obtain ⟨hh1, hh2⟩ := window_range hb hτ h1 h2
    refine SeedInterval.of_seeds H hn ν P (dsg_srcs_nonempty hh2) (fun a _ => H.measurable_seedVar h a) hG hz hη hpos (fun w hw a ha => (hint w hw h hh1 hh2 a ha).1) (fun w hw => ?_)
      fun w hw => ?_
    · exact ((hbars w hw).read h h1 h2).1.det
    · exact ((hbars w hw).read h h1 h2).2.det
  · obtain ⟨hh1, hh2⟩ := window_range hb hτ h1 h2
    refine SeedInterval.of_seeds H hn ν P ((dsg_srcs_nonempty hh2).product univ_nonempty) (fun aξ _ => H.measurable_seedVarSign h aξ) hG hz hη hpos
      (fun w hw aξ ha => (hint w hw h hh1 hh2 aξ.1 (mem_product.1 ha).1).2 aξ.2) (fun w hw => ?_) fun w hw => ?_
    · have h3 := ((hbars w hw).read h h1 h2).1.sign
      rw [srcSignMean_eq_sum] at h3
      exact h3
    · have h3 := ((hbars w hw).read h h1 h2).2.sign
      rw [srcSignMean_eq_sum] at h3
      exact h3

/-- Error bounds of a single training run, seed by seed, give the bounds averaged over the seed. -/
theorem SeedRead.of_seeds (H : SeedMeas A D) (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] {h : ℕ} (hh : h ≤ b) {r : ℝ}
    (hr : ∀ w, ReadRad (A w) P (D w) h r) : SeedRead ν A P D h r := by
  have hs := dsg_srcs_nonempty (K := K) hh
  have hs2 : (srcs K b h ×ˢ (univ : Finset (Pt K b → Bool))).Nonempty := hs.product univ_nonempty
  have mC : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).Cn P := (H.measurable_Cn P).comp measurable_fst
  have mS : Measurable fun q : Ω × (Pt K b → Z) => (A q.1).s2 P := (H.measurable_s2 P).comp measurable_fst
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine SeedError.of_seeds ν P hs (fun a _ => (H.measurable_chat h a).sub mC) (fun w a ha => ((hr w).intChat a ha).sub (integrable_const ((A w).Cn P))) fun w => ?_
    refine le_trans ?_ (hr w).chat
    refine (le_add_iff_nonneg_right _).2 ?_
    exact dsg_srcMean_nonneg fun _ _ => dsg_signMean_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  · refine SeedError.of_seeds ν P hs2 (fun aξ _ => (H.measurable_chatSign h aξ.1 _).sub mC) (fun w aξ ha => ((hr w).intChatSign aξ.1 (mem_product.1 ha).1 aξ.2).sub (integrable_const ((A w).Cn P))) fun w => ?_
    have h3 := (hr w).chat
    have h4 := srcSignMean_eq_sum h fun a ξ => ∫ x, |chatSignOf h a (fun _ => ξ) (D w x a) - (A w).Cn P| ∂sampleLaw K b P
    have h5 : 0 ≤ srcMean h (fun a => ∫ x, |chatOf h a (D w x a) - (A w).Cn P| ∂sampleLaw K b P) := dsg_srcMean_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
    refine le_trans (le_of_eq h4.symm) ?_
    linarith
  · exact SeedError.of_seeds ν P hs (fun a _ => (H.measurable_seedVar h a).sub mS) (fun w a ha => ((hr w).int a ha).sub (integrable_const ((A w).s2 P))) fun w => (hr w).var
  · refine SeedError.of_seeds ν P hs2 (fun aξ _ => (H.measurable_seedVarSign h aξ).sub mS) (fun w aξ ha => ((hr w).intSign aξ.1 (mem_product.1 ha).1 aξ.2).sub (integrable_const ((A w).s2 P))) fun w => ?_
    have h3 := (hr w).varSign
    rw [srcSignMean_eq_sum] at h3
    exact h3

end transfer

/-! ## The main theorem with a random seed -/

section main

/-- The procedure with one seed, as an instance of the class. -/
noncomputable def seedInst (κ : ConstP) {Z Θ E : Type u} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {b : ℕ} (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] (y : Z → ℝ)
    (S : LSpec Z Θ E κ.K b) (hyp : LHypR S P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstR.{u} κ where
  b := b
  two_le_b := hb
  Z := Z
  Θ := Θ
  E := E
  P := P
  S := S
  y := y
  hyp := hyp

/-- **The main theorem with a random seed.** The law `P` of an observation, the response `y`, the number of folds `κ.K` and the number of steps `κ.T` are fixed; `S w` is the training procedure with seed `w`
(network, loss, score, initial values, history weights, batches), `w` has law `ν` and is independent of the data. Each `S w` satisfies the assumptions with the same constants `κ`, and losses and derivative tables are jointly
measurable in seed and sample.

(1) For every `ε > 0` there is `C`, depending only on `κ` and `ε`: averaged over seed and sample, `E |V̂ - s²| ≤ C n ^ (-1/2 + ε)`, and for `1 ≤ h ≤ b` the errors of both readings of a single training run are at most
`C n ^ ε (h / n + h ^ (-1/2) + n ^ (-1/2))`; all integrands are integrable. The truth `s²`, `C_n` is that of the procedure with the same seed.

(2) For `σ, τ, η > 0` and a normal quantile `z` of two-sided level `α` there is `N`, depending only on `κ` and `σ, z, α, τ, η`, such that for `b ≥ N` the conclusions `SeedBars` hold with the good seeds `{w | σ² ≤ s²(w)}`: this set is measurable; for deletion retraining and for both
readings of a single training run the coverage over seed and sample is within `η + P(s²(w) < σ²)` of `1 - α`, and the mean of `|width / ideal width - 1|` over the good seeds is at most `η`. -/
theorem trace_reading_random_seed (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      {Z Θ E : Type u} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : ℕ), 2 ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (y : Z → ℝ) (S : Ω → LSpec Z Θ E κ.K b),
        (∀ w, LHypR (S w) P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) → SeedMeas (fun w => (S w).toCV κ.T) (fun w => (S w).dfold κ.T) →
          SeedError ν P {()} (fun _ (q : Ω × (Pt κ.K b → Z)) => ((S q.1).toCV κ.T).Vhat q.2 - ((S q.1).toCV κ.T).s2 P) (C * ((κ.K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → SeedRead ν (fun w => (S w).toCV κ.T) P (fun w => (S w).dfold κ.T) h
            (C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      {Z Θ E : Type u} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : ℕ), N ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (y : Z → ℝ) (S : Ω → LSpec Z Θ E κ.K b),
        (∀ w, LHypR (S w) P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) → SeedMeas (fun w => (S w).toCV κ.T) (fun w => (S w).dfold κ.T) →
          SeedBars ν (fun w => (S w).toCV κ.T) P (fun w => (S w).dfold κ.T) {w | σ ^ 2 ≤ ((S w).toCV κ.T).s2 P} τ z α η) := by
  obtain ⟨H1, H2⟩ := trace_reading_history_rad_response.{u} κ
  have hK : 0 < κ.K := lt_of_lt_of_le two_pos κ.two_le_K
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := H1 ε hε
    refine ⟨C, hC0, fun {Ω} _ ν _ {Z Θ E} _ _ _ _ _ _ _ _ _ _ _ b hb P _ y S hyp hm => ⟨?_, fun h hh1 hh2 => ?_⟩⟩
    · refine SeedError.of_seeds ν P (singleton_nonempty _) (fun _ _ => hm.measurable_Vhat.sub ((hm.measurable_s2 P).comp measurable_fst)) (fun w _ _ => ?_) fun w => ?_
      · exact (hC (seedInst κ hb P y (S w) (hyp w))).1.1.sub (integrable_const (((S w).toCV κ.T).s2 P))
      · rw [sum_singleton, card_singleton, Nat.cast_one, div_one]
        exact (hC (seedInst κ hb P y (S w) (hyp w))).1.2
    · exact SeedRead.of_seeds hm ν P hh2 fun w => (hC (seedInst κ hb P y (S w) (hyp w))).2 h hh1 hh2
  · obtain ⟨N, hN⟩ := H2 σ hσ z α hz τ hτ η hη
    obtain ⟨C, hC0, hC⟩ := H1 1 one_pos
    refine ⟨max N 2, fun {Ω} _ ν _ {Z Θ E} _ _ _ _ _ _ _ _ _ _ _ b hb P _ y S hyp hm => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    refine SeedBars.of_seeds hm hK (by omega) ν P (hm.measurableSet_s2 P σ) hτ hz hη.le (fun w hw => lt_of_lt_of_le (by positivity) hw)
      (fun w _ => (hC (seedInst κ hb2 P y (S w) (hyp w))).1.1) (fun w _ h hh1 hh2 a ha => ?_) fun w hw => ?_
    · have h3 := (hC (seedInst κ hb2 P y (S w) (hyp w))).2 h hh1 hh2
      exact ⟨h3.int a ha, h3.intSign a ha⟩
    · exact hN (seedInst κ hb2 P y (S w) (hyp w)) ((le_max_left _ _).trans hb) hw

end main

end CVNet
