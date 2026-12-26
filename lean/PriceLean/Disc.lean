import PriceLean.Gram
/-! # The extremal rule: laws of identifiers and signs, collision probability -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

lemma uniformOn_equiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : Ω ≃ Ω) : MeasurePreserving e (uniformOn univ) (uniformOn univ) := by
  refine ⟨.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply .of_discrete hs, uniformOn_univ, uniformOn_univ,
    Measure.count_apply (.of_discrete), Measure.count_apply hs]
  congr 2
  have : (e ⁻¹' s) = e.symm '' s := by rw [Equiv.image_symm_eq_preimage]
  rw [this, e.symm.injective.encard_image]

/-- Law of the discrete part: the identifier is uniform among `N`, the signs are independent fair
coins, independent of the identifier. -/
noncomputable def discLaw (N : ℕ) : Measure (Disc N) :=
  (uniformOn univ : Measure (Fin N)).prod (uniformOn univ : Measure (Key N → Bool))

instance [NeZero N] : IsProbabilityMeasure (discLaw N) := by unfold discLaw; infer_instance

/-- Flips all signs of a point. -/
def flipD (d : Disc N) : Disc N := (d.1, fun κ => !(d.2 κ))

lemma flipD_mp [NeZero N] : MeasurePreserving (flipD (N := N)) (discLaw N) (discLaw N) := by
  let e : (Key N → Bool) ≃ (Key N → Bool) :=
    ⟨fun s κ => !(s κ), fun s κ => !(s κ), fun s => by simp, fun s => by simp⟩
  exact (MeasurePreserving.id (uniformOn univ : Measure (Fin N))).prod (uniformOn_equiv e)

/-- Flips all signs of the `a`-th point. -/
def flipAt (a : Pt K b) (δ : Pt K b → Disc N) : Pt K b → Disc N := Function.update δ a (flipD (δ a))

lemma flipAt_id (a : Pt K b) (δ : Pt K b → Disc N) (c : Pt K b) : (flipAt a δ c).1 = (δ c).1 := by
  unfold flipAt
  by_cases h : c = a
  · subst h; simp [flipD]
  · simp [h]

lemma key_flipAt (a : Pt K b) (δ : Pt K b → Disc N) (E : Finset (Pt K b)) :
    key (flipAt a δ) E = key δ E := by unfold key; simp only [flipAt_id]

lemma sgn_flipAt_notMem {a : Pt K b} {E : Finset (Pt K b)} (h : a ∉ E) (δ : Pt K b → Disc N) :
    sgn (flipAt a δ) E = sgn δ E := by
  unfold sgn
  rw [key_flipAt]
  refine Finset.prod_congr rfl fun c hc => ?_
  have : c ≠ a := fun t => h (t ▸ hc)
  simp [flipAt, this]

lemma sgn_flipAt_mem {a : Pt K b} {E : Finset (Pt K b)} (h : a ∈ E) (δ : Pt K b → Disc N) :
    sgn (flipAt a δ) E = -sgn δ E := by
  unfold sgn
  rw [key_flipAt, ← Finset.mul_prod_erase _ _ h, ← Finset.mul_prod_erase _ _ h, ← neg_mul]
  congr 1
  · simp [flipAt, flipD, sg_not]
  · refine Finset.prod_congr rfl fun c hc => ?_
    simp [flipAt, (Finset.mem_erase.1 hc).1]

/-- Discrete parts of `n` points, independent and identically distributed. -/
noncomputable def discAll (K b N : ℕ) : Measure (Pt K b → Disc N) := Measure.pi fun _ => discLaw N

instance [NeZero N] : IsProbabilityMeasure (discAll K b N) := by unfold discAll; infer_instance

lemma flipAt_mp [NeZero N] (a : Pt K b) :
    MeasurePreserving (flipAt (N := N) a) (discAll K b N) (discAll K b N) := by
  have h := measurePreserving_pi (fun _ : Pt K b => discLaw N) (fun _ : Pt K b => discLaw N)
    (f := fun c => if c = a then flipD else id) (fun c => by
      by_cases h : c = a
      · simp only [h, ite_true]; exact flipD_mp
      · simp only [h, ite_false]; exact MeasurePreserving.id _)
  have e : (flipAt (N := N) a) = fun δ c => (if c = a then flipD else id) (δ c) := by
    funext δ c
    unfold flipAt
    by_cases h : c = a
    · subst h; simp
    · simp [h]
  rw [e]; exact h

/-- Average over all `δ`. -/
noncomputable def avgAll (K b N : ℕ) [NeZero N] : Avg (Pt K b → Disc N) where
  E f := ∫ δ, f δ ∂(discAll K b N)
  add f g := integral_add .of_finite .of_finite
  mul a f := integral_const_mul a f
  one := by simp

/-- Averaged over all `δ`, different sets of points cancel: flip the sign of a point that belongs
to only one of the two sets. -/
theorem cancel_avgAll [NeZero N] : Cancel (avgAll K b N) := by
  intro E₁ E₂ hc
  by_cases h : E₁ = E₂
  · subst h
    simp only [sgn_mul_self, ite_true, mul_one]
    exact (avgAll K b N).one
  · rw [ite_eq_right h]
    have : ¬ E₁ ⊆ E₂ := fun hs => h (Finset.eq_of_subset_of_card_le hs hc.ge)
    obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.1 this
    set f : (Pt K b → Disc N) → ℝ :=
      fun δ => sgn δ E₁ * sgn δ E₂ * if key δ E₁ = key δ E₂ then 1 else 0 with hf
    have hodd : ∀ δ, f (flipAt a δ) = -f δ := fun δ => by
      simp only [hf, key_flipAt, sgn_flipAt_mem ha₁, sgn_flipAt_notMem ha₂]; ring
    show ∫ δ, f δ ∂(discAll K b N) = 0
    have mp := flipAt_mp (N := N) a
    have e : ∫ δ, f δ ∂(discAll K b N) = ∫ δ, f (flipAt a δ) ∂(discAll K b N) := by
      conv_lhs => rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable .of_discrete
    simp only [hodd, integral_neg] at e
    linarith

/-- All identifiers are distinct. -/
def Good (δ : Pt K b → Disc N) : Prop := Function.Injective fun a => (δ a).1

theorem cancel_at {δ : Pt K b → Disc N} (hδ : Good δ) : Cancel (Avg.at' δ) := by
  intro E₁ E₂ _
  show sgn δ E₁ * sgn δ E₂ * (if key δ E₁ = key δ E₂ then 1 else 0) = _
  by_cases h : E₁ = E₂
  · subst h; simp [sgn_mul_self]
  · have : key δ E₁ ≠ key δ E₂ := fun e => h (Finset.image_injective hδ e)
    simp [h, this]

lemma pair_collision [NeZero N] {a c : Pt K b} (hac : a ≠ c) :
    (discAll K b N) {δ | (δ a).1 = (δ c).1} ≤ (N : ℝ≥0∞)⁻¹ := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have one : ∀ i : Fin N, discLaw N {d | d.1 = i} = (N : ℝ≥0∞)⁻¹ := fun i => by
    have : ({d | d.1 = i} : Set (Disc N)) = {i} ×ˢ univ := by ext d; simp
    rw [this, discLaw, Measure.prod_prod, uniformOn_univ, Measure.count_singleton, measure_univ]
    simp
  have sub : {δ : Pt K b → Disc N | (δ a).1 = (δ c).1}
      ⊆ ⋃ i : Fin N, Set.univ.pi fun x => if x = a ∨ x = c then {d : Disc N | d.1 = i} else univ := by
    intro δ hδ
    refine mem_iUnion.2 ⟨(δ a).1, fun x _ => ?_⟩
    by_cases h : x = a ∨ x = c
    · simp only [h, ite_true]
      rcases h with h | h
      · rw [h]; rfl
      · rw [h]; exact (show (δ a).1 = (δ c).1 from hδ).symm
    · simp only [h, ite_false]; trivial
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  have each : ∀ i : Fin N, (discAll K b N)
      (Set.univ.pi fun x => if x = a ∨ x = c then {d : Disc N | d.1 = i} else univ)
        = (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹ := fun i => by
    rw [discAll, Measure.pi_pi]
    have : ∀ x : Pt K b, discLaw N (if x = a ∨ x = c then {d : Disc N | d.1 = i} else univ)
        = (if x = a then (N : ℝ≥0∞)⁻¹ else 1) * (if x = c then (N : ℝ≥0∞)⁻¹ else 1) := fun x => by
      by_cases h1 : x = a
      · subst h1; simp [hac, one]
      · by_cases h2 : x = c
        · subst h2; simp [h1, one]
        · simp [h1, h2]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [each, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hN hN', one_mul]

theorem collision [NeZero N] : (discAll K b N) {δ | ¬ Good δ} ≤ ((K * b : ℕ) ^ 2 : ℝ≥0∞) / N := by
  have sub : {δ : Pt K b → Disc N | ¬ Good δ}
      ⊆ ⋃ x : {x : Pt K b × Pt K b // x.1 ≠ x.2}, {δ | (δ x.1.1).1 = (δ x.1.2).1} := by
    intro δ hδ
    simp only [Good, Function.Injective, not_forall, mem_ofPred_eq] at hδ
    obtain ⟨a, c, h, hac⟩ := hδ
    exact mem_iUnion.2 ⟨⟨(a, c), hac⟩, h⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun x _ => pair_collision x.2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, div_eq_mul_inv]
  gcongr
  have h : Fintype.card {x : Pt K b × Pt K b // x.1 ≠ x.2} ≤ (K * b) ^ 2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp [sq]
  exact_mod_cast h

end PriceOfTable
