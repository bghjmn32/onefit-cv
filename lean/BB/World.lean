import BB.Pad
/-! # Sample law, risks, coverage and width as sums over identifiers -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- Identifiers of the `n` data points: independent and uniform among `N`. -/
noncomputable def idxLaw (K b N : ℕ) : Measure (Pt K b → Fin N) :=
  Measure.pi fun _ => (uniformOn univ : Measure (Fin N))

instance {K b N : ℕ} [NeZero N] : IsProbabilityMeasure (idxLaw K b N) := by
  unfold idxLaw; infer_instance

/-- The target when the identifiers are `i`: average of the `K` fold risks. -/
noncomputable def tgt {N K b : ℕ} (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (i : Pt K b → Fin N) : ℝ :=
  (∑ k, risk θ Λ i k) / K

section Basic
variable {N K b : ℕ} {G : Type*} [MeasurableSpace G]

lemma measurable_row (Y : Book N G) : Measurable fun x : Fin N => (x, Y x) := .of_discrete

instance [NeZero N] (Y : Book N G) : IsProbabilityMeasure (padPop Y) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_row Y).aemeasurable).2 inferInstance

lemma padPop_fst (Y : Book N G) : (padPop Y).map Prod.fst = uniformOn univ := by
  unfold padPop
  rw [Measure.map_map measurable_fst (measurable_row Y)]
  exact Measure.map_id

lemma sampleLaw_pad [NeZero N] (Y : Book N G) :
    sampleLaw K b (padPop Y) = (idxLaw K b N).map fun i => dat i Y := by
  have inst : ∀ _ : Pt K b, SigmaFinite ((uniformOn univ : Measure (Fin N)).map
      fun x => (x, Y x)) := fun _ => by
    have : IsProbabilityMeasure (padPop Y) := inferInstance
    unfold padPop at this; infer_instance
  have h := Measure.pi_map_pi (hμ := inst) (μ := fun _ : Pt K b => (uniformOn univ : Measure (Fin N)))
    (f := fun _ x => (x, Y x)) fun _ => (measurable_row Y).aemeasurable
  exact h.symm

lemma integral_uniform (f : Fin N → ℝ) :
    ∫ x, f x ∂(uniformOn univ : Measure (Fin N)) = (N : ℝ)⁻¹ * ∑ x, f x := by
  have h1 : ∀ x : Fin N, (uniformOn univ : Measure (Fin N)).real {x} = (N : ℝ)⁻¹ := fun x => by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp
  rw [integral_fintype .of_finite]
  simp only [h1, smul_eq_mul, Finset.mul_sum]

end Basic

section Law
variable {N K b : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableSub₂ G]

lemma measurable_evLoss {dec : G → ℝ} (hdec : Measurable dec) :
    Measurable (Function.uncurry (evLoss (N := N) dec)) := by
  have h : Measurable fun q : Finset (Fin N) × Lab N G => q.2 q.1 :=
    measurable_from_prod_countable_right fun A => measurable_pi_apply A
  exact hdec.comp ((measurable_snd.comp measurable_fst).sub
    (h.comp (f := fun q : Out N G × Lab N G => (q.1.1, q.2)) (by fun_prop)))

lemma foldRisk_pad {enc : ℝ → G} {dec : G → ℝ} (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r)
    (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) (d : Pt K b → Fin N × Lab N G)
    (k : Fin K) :
    foldRisk (lossOf (padRule enc θ Λ Y) (evLoss dec)) (padPop Y) d k
      = risk θ Λ (fun p => (d p).1) k := by
  have m0 : Measurable fun x : Fin N => padRule enc θ Λ Y (trainSet d k) x := .of_discrete
  have mf : Measurable fun z : Fin N × Lab N G =>
      lossOf (padRule enc θ Λ Y) (evLoss dec) (trainSet d k) z :=
    (measurable_evLoss hdec).comp ((m0.comp measurable_fst).prodMk measurable_snd)
  unfold foldRisk
  rw [padPop, integral_map (measurable_row Y).aemeasurable mf.aestronglyMeasurable, integral_uniform]
  unfold risk
  simp only [lossOf_pad hed, ids_trainSet']

lemma Rbar_pad {enc : ℝ → G} {dec : G → ℝ} (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r)
    (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) (d : Pt K b → Fin N × Lab N G) :
    Rbar (lossOf (padRule enc θ Λ Y) (evLoss dec)) (padPop Y) d = tgt θ Λ fun p => (d p).1 := by
  unfold Rbar tgt
  simp only [foldRisk_pad hdec hed]

omit [MeasurableSub₂ G] in
lemma measurable_obs_pad (enc : ℝ → G) (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) :
    Measurable (obs (K := K) (b := b) (padRule enc θ Λ Y)) := by
  have m1 : Measurable fun d : Pt K b → Fin N × Lab N G => fun p => (d p).1 := by fun_prop
  have m2 : Measurable fun (i : Pt K b → Fin N) (k : Fin K) (x : Fin N) =>
      ((page i k, Y x (page i k) + enc (hid θ Λ (page i k) x)) : Out N G) := .of_discrete
  have m3 : Measurable fun (i : Pt K b → Fin N) (x : Fin N) =>
      ((Finset.univ.image i, Y x (Finset.univ.image i) + enc (hid θ Λ (Finset.univ.image i) x)) :
        Out N G) := .of_discrete
  refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
  swap
  · have e : (fun d : Pt K b → Fin N × Lab N G => padRule enc θ Λ Y (fullSet d))
        = (fun (i : Pt K b → Fin N) (x : Fin N) =>
          ((Finset.univ.image i, Y x (Finset.univ.image i) + enc (hid θ Λ (Finset.univ.image i) x)) :
            Out N G)) ∘ fun d p => (d p).1 := by
      funext d x
      simp only [padRule, ids_fullSet, Function.comp]
    rw [e]
    exact m3.comp m1
  have e : (fun d : Pt K b → Fin N × Lab N G => fun k => padRule enc θ Λ Y (trainSet d k))
      = (fun (i : Pt K b → Fin N) (k : Fin K) (x : Fin N) =>
      ((page i k, Y x (page i k) + enc (hid θ Λ (page i k) x)) : Out N G)) ∘ fun d p => (d p).1 := by
    funext d k x
    simp only [padRule, ids_trainSet', Function.comp]
  rw [e]
  exact m2.comp m1

lemma measurable_Rbar_pad {enc : ℝ → G} {dec : G → ℝ} (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) :
    Measurable (Rbar (K := K) (b := b) (lossOf (padRule enc θ Λ Y) (evLoss dec)) (padPop Y)) := by
  have m1 : Measurable fun d : Pt K b → Fin N × Lab N G => fun p => (d p).1 := by fun_prop
  have m2 : Measurable fun i : Pt K b → Fin N => tgt θ Λ i := .of_discrete
  have e : Rbar (K := K) (b := b) (lossOf (padRule enc θ Λ Y) (evLoss dec)) (padPop Y)
      = (fun i : Pt K b → Fin N => tgt θ Λ i) ∘ fun d p => (d p).1 := by
    funext d; exact Rbar_pad hdec hed θ Λ Y d
  rw [e]
  exact m2.comp m1

variable [NeZero N] {𝒰 : Type*} [MeasurableSpace 𝒰]

omit [AddCommGroup G] [MeasurableSub₂ G] in
lemma sample_prod (Y : Book N G) (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    (sampleLaw K b (padPop Y)).prod ν
      = ((idxLaw K b N).prod ν).map (Prod.map (fun i => dat i Y) id) := by
  rw [sampleLaw_pad]
  have := Measure.map_prod_map (idxLaw K b N) ν
    (Measurable.of_discrete (f := fun i : Pt K b → Fin N => dat i Y)) measurable_id
  rwa [Measure.map_id] at this

lemma bbCover_pad {enc : ℝ → G} {dec : G → ℝ} (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r)
    (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    bbCover (padRule enc θ Λ Y) (evLoss dec) (padPop Y) ν C
      = ∫⁻ i, ν {u | ((obs (padRule enc θ Λ Y) (dat i Y), u), tgt θ Λ i) ∈ C} ∂idxLaw K b N := by
  have mS : MeasurableSet {q : (Pt K b → Fin N × Lab N G) × 𝒰 |
      ((obs (padRule enc θ Λ Y) q.1, q.2),
        Rbar (lossOf (padRule enc θ Λ Y) (evLoss dec)) (padPop Y) q.1) ∈ C} := by
    have m : Measurable fun q : (Pt K b → Fin N × Lab N G) × 𝒰 =>
        ((obs (padRule enc θ Λ Y) q.1, q.2),
          Rbar (lossOf (padRule enc θ Λ Y) (evLoss dec)) (padPop Y) q.1) :=
      (((measurable_obs_pad enc θ Λ Y).comp measurable_fst).prodMk measurable_snd).prodMk
        ((measurable_Rbar_pad hdec hed θ Λ Y).comp measurable_fst)
    exact m hC
  have mg : Measurable (Prod.map (fun i : Pt K b → Fin N => dat i Y) (id : 𝒰 → 𝒰)) :=
    Measurable.of_discrete.prodMap measurable_id
  unfold bbCover
  rw [sample_prod, Measure.map_apply mg mS, Measure.prod_apply (mg mS)]
  refine lintegral_congr fun i => ?_
  congr 1
  ext u
  simp only [mem_preimage, mem_ofPred_eq, Prod.map, id, Rbar_pad hdec hed]
  rfl

omit [MeasurableSub₂ G] in
lemma bbWidth_pad (enc : ℝ → G) (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    bbWidth (padRule enc θ Λ Y) (padPop Y) ν C
      = ∫⁻ i, ∫⁻ u, volume {r : ℝ | ((obs (padRule enc θ Λ Y) (dat i Y), u), r) ∈ C} ∂ν
          ∂idxLaw K b N := by
  have mV : Measurable fun p : ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰 =>
      volume {r : ℝ | (p, r) ∈ C} := measurable_measure_prodMk_left hC
  have mf : Measurable fun q : (Pt K b → Fin N × Lab N G) × 𝒰 =>
      volume {r : ℝ | ((obs (padRule enc θ Λ Y) q.1, q.2), r) ∈ C} :=
    mV.comp (((measurable_obs_pad enc θ Λ Y).comp measurable_fst).prodMk measurable_snd)
  have mg : Measurable (Prod.map (fun i : Pt K b → Fin N => dat i Y) (id : 𝒰 → 𝒰)) :=
    Measurable.of_discrete.prodMap measurable_id
  unfold bbWidth
  rw [sample_prod, lintegral_map mf mg]
  exact lintegral_prod _ (mf.comp mg).aemeasurable

end Law

section Collision
variable {N K b : ℕ} [NeZero N]

lemma pair_coll {a c : Pt K b} (hac : a ≠ c) :
    (idxLaw K b N) {i | i a = i c} ≤ (N : ℝ≥0∞)⁻¹ := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have one : ∀ x : Fin N, (uniformOn univ : Measure (Fin N)) {x} = (N : ℝ≥0∞)⁻¹ := fun x => by
    rw [uniformOn_univ, Measure.count_singleton]; simp
  have sub : {i : Pt K b → Fin N | i a = i c}
      ⊆ ⋃ x : Fin N, Set.univ.pi fun p => if p = a ∨ p = c then {x} else univ := by
    intro i hi
    refine mem_iUnion.2 ⟨i a, fun p _ => ?_⟩
    by_cases h : p = a ∨ p = c
    · simp only [h, ite_true]
      rcases h with h | h
      · rw [h]; rfl
      · rw [h]; exact (show i a = i c from hi).symm
    · simp only [h, ite_false]; trivial
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  have each : ∀ x : Fin N, (idxLaw K b N)
      (Set.univ.pi fun p => if p = a ∨ p = c then {x} else univ)
        = (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹ := fun x => by
    rw [idxLaw, Measure.pi_pi]
    have : ∀ p : Pt K b, (uniformOn univ : Measure (Fin N)) (if p = a ∨ p = c then {x} else univ)
        = (if p = a then (N : ℝ≥0∞)⁻¹ else 1) * (if p = c then (N : ℝ≥0∞)⁻¹ else 1) := fun p => by
      by_cases h1 : p = a
      · subst h1; simp [hac, one]
      · by_cases h2 : p = c
        · subst h2; simp [h1, one]
        · simp [h1, h2]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [each, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hN hN', one_mul]

theorem idx_collision : (idxLaw K b N) {i | ¬ Function.Injective i}
    ≤ ((K * b).choose 2 : ℝ≥0∞) / N := by
  classical
  have sub : {i : Pt K b → Fin N | ¬ Function.Injective i}
      ⊆ ⋃ E ∈ (Finset.univ : Finset (Pt K b)).powersetCard 2, {i | ∀ a ∈ E, ∀ c ∈ E, i a = i c} := by
    intro i hi
    simp only [Function.Injective, not_forall, mem_ofPred_eq] at hi
    obtain ⟨a, c, h, hac⟩ := hi
    refine mem_iUnion₂.2 ⟨{a, c}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
      Finset.card_pair hac⟩, ?_⟩
    intro p hp q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [h]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have each : ∀ E ∈ (Finset.univ : Finset (Pt K b)).powersetCard 2,
      (idxLaw K b N) {i | ∀ a ∈ E, ∀ c ∈ E, i a = i c} ≤ (N : ℝ≥0∞)⁻¹ := by
    intro E hE
    obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hE).2
    refine le_trans (measure_mono fun i hi => ?_) (pair_coll hac)
    exact hi a (by simp) c (by simp)
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, div_eq_mul_inv]
  simp

end Collision
end PriceOfTable.BB
