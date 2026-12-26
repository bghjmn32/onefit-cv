import PriceLean.Disc
/-! # The extremal rule: population, measurability, exact fold risks -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- Normal coordinates of one data point: independent `N(0,1)`. -/
noncomputable def coordLaw (N : ℕ) : Measure (Coord N → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (coordLaw N) := by unfold coordLaw; infer_instance

/-- Population parameters: a mean, three coefficients, two amplitudes. -/
structure Par where
  /-- mean risk -/
  θ : ℝ
  /-- `y = θ + r0·ξ` -/
  r0 : ℝ
  /-- `η = r1·ξ + r2·ζ` -/
  r1 : ℝ
  /-- `η = r1·ξ + r2·ζ` -/
  r2 : ℝ
  /-- amplitude of the symmetric kernel -/
  ap : ℝ
  /-- amplitude of the antisymmetric kernel -/
  am : ℝ

/-- Builds a data point from its discrete part and its normal coordinates. -/
def point (π : Par) (d : Disc N) (g : Coord N → ℝ) : Pnt N :=
  ((π.θ + π.r0 * g (Sum.inl false), π.r1 * g (Sum.inl false) + π.r2 * g (Sum.inl true), π.ap, π.am),
    d, fun κ => g (Sum.inr κ))

/-- The population: identifier and signs follow `discLaw`, the normal coordinates are independent
of them. -/
noncomputable def pop (N : ℕ) (π : Par) : Measure (Pnt N) :=
  ((discLaw N).prod (coordLaw N)).map fun q => point π q.1 q.2

lemma measurable_point (π : Par) : Measurable fun q : Disc N × (Coord N → ℝ) => point π q.1 q.2 := by
  unfold point; fun_prop

instance [NeZero N] (π : Par) : IsProbabilityMeasure (pop N π) := by
  unfold pop
  exact (Measure.isProbabilityMeasure_map_iff (measurable_point π).aemeasurable).2 inferInstance

@[fun_prop] lemma measurable_yOf : Measurable (yOf (N := N)) := by unfold yOf; fun_prop
@[fun_prop] lemma measurable_etaOf : Measurable (etaOf (N := N)) := by unfold etaOf; fun_prop
@[fun_prop] lemma measurable_apOf : Measurable (apOf (N := N)) := by unfold apOf; fun_prop
@[fun_prop] lemma measurable_amOf : Measurable (amOf (N := N)) := by unfold amOf; fun_prop
@[fun_prop] lemma measurable_gOf (κ : Key N) : Measurable (gOf (N := N) κ) := by unfold gOf; fun_prop
@[fun_prop] lemma measurable_disc : Measurable (disc (K := K) (b := b) (N := N)) := by
  unfold disc; fun_prop

lemma integrable_finite_prod {𝒟 Γ : Type*} [Finite 𝒟] [MeasurableSpace 𝒟] [MeasurableSingletonClass 𝒟]
    [MeasurableSpace Γ] (μ : Measure 𝒟) [IsFiniteMeasure μ] (ρ : Measure Γ) [SFinite ρ]
    {f : 𝒟 × Γ → ℝ} (hf : Measurable f) (h : ∀ d, Integrable (fun g => f (d, g)) ρ) :
    Integrable f (μ.prod ρ) :=
  (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨ae_of_all _ h, .of_finite⟩

lemma integrable_pop [NeZero N] (π : Par) {f : Pnt N → ℝ} (hf : Measurable f)
    (h : ∀ d, Integrable (fun g => f (point π d g)) (coordLaw N)) : Integrable f (pop N π) := by
  unfold pop
  rw [integrable_map_measure hf.aestronglyMeasurable (measurable_point π).aemeasurable]
  exact integrable_finite_prod _ _ (hf.comp (measurable_point π)) h

lemma integrable_gcoord (c : Coord N) : Integrable (fun g => g c) (coordLaw N) :=
  ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Coord N => gaussianReal 0 1) c)).integrable (by norm_num)

lemma integral_gcoord (c : Coord N) : ∫ g, g c ∂(coordLaw N) = 0 := by
  have h := (measurePreserving_eval (fun _ : Coord N => gaussianReal 0 1) c).map_eq
  have : ∫ g, g c ∂(coordLaw N) = ∫ x, x ∂((coordLaw N).map (fun g => g c)) := by
    rw [integral_map (measurable_pi_apply c).aemeasurable (by fun_prop)]
  rw [this]
  have h' : (coordLaw N).map (fun g => g c) = gaussianReal 0 1 := h
  rw [h', integral_id_gaussianReal]

/-- The contribution of the two kernels, with the discrete part `δ` as a separate argument. -/
noncomputable def kerF (δ : Pt K b → Disc N) (x : Pt K b → Pnt N) (p : Pt K b) : ℝ :=
  apOf (x p) * ((√(((K - 1) * b).choose (K - 1)))⁻¹ *
      ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), sgn δ (insert p G)
        * ((√K)⁻¹ * ∑ a ∈ insert p G, gOf (key δ (insert p G)) (x a)))
  + amOf (x p) * ((√(((K - 1) * b : ℕ) : ℝ))⁻¹ *
      ∑ a ∈ outFold K b p.1, sgn δ {p, a}
        * ((√2)⁻¹ * (gOf (key δ {p, a}) (x p) - gOf (key δ {p, a}) (x a))))

lemma lossTable_eq (x : Pt K b → Pnt N) (p : Pt K b) :
    lossTable (hashRule K N) x p = yOf (x p) + kerF (disc x) x p
      + (∑ a ∈ outFold K b p.1, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ) := by
  rw [lossTable_expand, hPlus_expand, hMinus_expand]; unfold kerF; ring

lemma measurable_kerF_fixed (δ : Pt K b → Disc N) (p : Pt K b) :
    Measurable fun y : Pt K b → Pnt N => kerF δ y p := by
  have hg : ∀ (κ : Key N) (a : Pt K b), Measurable fun y : Pt K b → Pnt N => gOf κ (y a) :=
    fun κ a => (measurable_gOf κ).comp (measurable_pi_apply a)
  have h1 : Measurable fun y : Pt K b → Pnt N => apOf (y p) :=
    measurable_apOf.comp (measurable_pi_apply p)
  have h2 : Measurable fun y : Pt K b → Pnt N => amOf (y p) :=
    measurable_amOf.comp (measurable_pi_apply p)
  have i1 : ∀ G : Finset (Pt K b), Measurable fun y : Pt K b → Pnt N => sgn δ (insert p G)
      * ((√K)⁻¹ * ∑ a ∈ insert p G, gOf (key δ (insert p G)) (y a)) := fun G =>
    ((Finset.measurable_fun_sum _ fun a _ => hg _ a).const_mul _).const_mul _
  have i2 : ∀ a : Pt K b, Measurable fun y : Pt K b → Pnt N => sgn δ {p, a}
      * ((√2)⁻¹ * (gOf (key δ {p, a}) (y p) - gOf (key δ {p, a}) (y a))) := fun a =>
    (((hg _ p).sub (hg _ a)).const_mul _).const_mul _
  unfold kerF
  exact (h1.mul ((Finset.measurable_fun_sum _ fun G _ => i1 G).const_mul _)).add
    (h2.mul ((Finset.measurable_fun_sum _ fun a _ => i2 a).const_mul _))

lemma measurable_kerF_joint (p : Pt K b) : Measurable
    (Function.uncurry fun (δ : Pt K b → Disc N) (x : Pt K b → Pnt N) => kerF δ x p) :=
  measurable_from_prod_countable_right fun δ => measurable_kerF_fixed δ p

lemma measurable_kerF (p : Pt K b) :
    Measurable fun x : Pt K b → Pnt N => kerF (disc x) x p :=
  (measurable_kerF_joint p).comp
    (g := Function.uncurry fun (δ : Pt K b → Disc N) (x : Pt K b → Pnt N) => kerF δ x p)
    (f := fun x => (disc x, x)) (measurable_disc.prodMk measurable_id)

theorem measurable_lossTable : Measurable (lossTable (K := K) (b := b) (hashRule K N)) := by
  refine Measurable.of_eval fun p => ?_
  have e : (fun x : Pt K b → Pnt N => lossTable (hashRule K N) x p)
      = fun x => yOf (x p) + kerF (disc x) x p
        + (∑ a ∈ outFold K b p.1, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ) := by
    ext x; exact lossTable_eq x p
  rw [e]
  have := measurable_kerF (N := N) p
  fun_prop

lemma kerF_flip (δ : Pt K b → Disc N) (x : Pt K b → Pnt N) (p : Pt K b) :
    kerF (flipAt p δ) x p = -kerF δ x p := by
  unfold kerF
  simp only [key_flipAt, sgn_flipAt_mem (Finset.mem_insert_self p _), neg_mul, Finset.sum_neg_distrib,
    mul_neg]
  ring

/-- Flips the signs of a data point. -/
def flipP (z : Pnt N) : Pnt N := (z.1, flipD z.2.1, z.2.2)

lemma flipP_mp [NeZero N] (π : Par) : MeasurePreserving (flipP (N := N)) (pop N π) (pop N π) := by
  have mD : Measurable (flipD (N := N)) := flipD_mp.measurable
  have mP : Measurable (flipP (N := N)) := by unfold flipP; fun_prop
  refine ⟨mP, ?_⟩
  have h : MeasurePreserving (Prod.map (flipD (N := N)) (id : (Coord N → ℝ) → _))
      ((discLaw N).prod (coordLaw N)) ((discLaw N).prod (coordLaw N)) :=
    flipD_mp.prod (MeasurePreserving.id _)
  unfold pop
  rw [Measure.map_map mP (measurable_point π)]
  conv_rhs => rw [← h.map_eq, Measure.map_map (measurable_point π) h.measurable]
  rfl

lemma trainSet_update (x : Pt K b → Pnt N) (p : Pt K b) (z : Pnt N) :
    trainSet (Function.update x p z) p.1 = trainSet x p.1 := by
  unfold trainSet
  refine Multiset.map_congr rfl fun a ha => ?_
  have : a ≠ p := fun t => notMem_outFold p (t ▸ ha)
  simp [this]

lemma integrable_kerF {Γ : Type*} [MeasurableSpace Γ] {ρ : Measure Γ} (δ : Pt K b → Disc N)
    (y : Γ → Pt K b → Pnt N) (p : Pt K b) {c₁ c₂ : ℝ} (h₁ : ∀ g, apOf (y g p) = c₁)
    (h₂ : ∀ g, amOf (y g p) = c₂) (hg : ∀ κ a, Integrable (fun g => gOf κ (y g a)) ρ) :
    Integrable (fun g => kerF δ (y g) p) ρ := by
  have e : (fun g => kerF δ (y g) p) = fun g => c₁ * ((√(((K - 1) * b).choose (K - 1)))⁻¹ *
      ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), sgn δ (insert p G)
        * ((√K)⁻¹ * ∑ a ∈ insert p G, gOf (key δ (insert p G)) (y g a)))
      + c₂ * ((√(((K - 1) * b : ℕ) : ℝ))⁻¹ * ∑ a ∈ outFold K b p.1, sgn δ {p, a}
        * ((√2)⁻¹ * (gOf (key δ {p, a}) (y g p) - gOf (key δ {p, a}) (y g a)))) := by
    funext g; unfold kerF; rw [h₁, h₂]
  rw [e]
  have i1 : ∀ G : Finset (Pt K b), Integrable (fun g => sgn δ (insert p G)
      * ((√K)⁻¹ * ∑ a ∈ insert p G, gOf (key δ (insert p G)) (y g a))) ρ := fun G =>
    ((integrable_finsetSum _ fun a _ => hg _ a).const_mul _).const_mul _
  have i2 : ∀ a : Pt K b, Integrable (fun g => sgn δ {p, a}
      * ((√2)⁻¹ * (gOf (key δ {p, a}) (y g p) - gOf (key δ {p, a}) (y g a)))) ρ := fun a =>
    (((hg _ p).sub (hg _ a)).const_mul _).const_mul _
  exact (((integrable_finsetSum _ fun G _ => i1 G).const_mul _).const_mul _).add
    (((integrable_finsetSum _ fun a _ => i2 a).const_mul _).const_mul _)

lemma integral_kerF [NeZero N] (π : Par) (x : Pt K b → Pnt N) (p : Pt K b) :
    Integrable (fun z => kerF (disc (Function.update x p z)) (Function.update x p z) p) (pop N π) ∧
    ∫ z, kerF (disc (Function.update x p z)) (Function.update x p z) p ∂(pop N π) = 0 := by
  have mu : Measurable fun z : Pnt N => Function.update x p z := measurable_update x
  have mf := (measurable_kerF p).comp mu
  constructor
  · refine integrable_pop π mf fun d => ?_
    have e : ∀ g : Coord N → ℝ, disc (Function.update x p (point π d g))
        = Function.update (disc x) p d := fun g => by
      funext a; unfold disc
      by_cases h : a = p
      · subst h; simp [point]
      · simp [h]
    have hg : ∀ (κ : Key N) (a : Pt K b),
        Integrable (fun g => gOf κ (Function.update x p (point π d g) a)) (coordLaw N) := fun κ a => by
      by_cases h : a = p
      · subst h
        simp only [Function.update_self]
        exact integrable_gcoord (Sum.inr κ)
      · simp only [Function.update_of_ne h]
        exact integrable_const _
    have h := integrable_kerF (ρ := coordLaw N) (Function.update (disc x) p d)
      (fun g => Function.update x p (point π d g)) p (c₁ := π.ap) (c₂ := π.am)
      (fun g => by rw [Function.update_self]; rfl) (fun g => by rw [Function.update_self]; rfl) hg
    refine h.congr (ae_of_all _ fun g => ?_)
    show _ = kerF (disc (Function.update x p (point π d g))) (Function.update x p (point π d g)) p
    rw [e]
  · have mp := flipP_mp (N := N) π
    set f : Pnt N → ℝ := fun z => kerF (disc (Function.update x p z)) (Function.update x p z) p with hf
    have hodd : ∀ z, f (flipP z) = -f z := fun z => by
      have e1 : disc (Function.update x p (flipP z)) = flipAt p (disc (Function.update x p z)) := by
        funext a; unfold flipAt disc
        by_cases h : a = p
        · subst h; simp [flipP]
        · simp [h]
      have e2 : ∀ δ : Pt K b → Disc N,
          kerF δ (Function.update x p (flipP z)) p = kerF δ (Function.update x p z) p := fun δ => by
        have g1 : ∀ (κ : Key N) (a : Pt K b), gOf κ (Function.update x p (flipP z) a)
            = gOf κ (Function.update x p z a) := fun κ a => by
          by_cases h : a = p
          · subst h; simp [flipP, gOf]
          · simp [h]
        unfold kerF
        simp only [g1, Function.update_self]
        rfl
      simp only [hf]
      rw [e1, e2, kerF_flip]
    have e : ∫ z, f z ∂(pop N π) = ∫ z, f (flipP z) ∂(pop N π) := by
      conv_lhs => rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable
    simp only [hodd, integral_neg] at e
    linarith

lemma integral_yOf [NeZero N] (π : Par) :
    Integrable yOf (pop N π) ∧ ∫ z, yOf z ∂(pop N π) = π.θ := by
  have hs : Integrable (fun g : Coord N → ℝ => π.θ + π.r0 * g (Sum.inl false)) (coordLaw N) :=
    (integrable_const _).add ((integrable_gcoord _).const_mul _)
  have hi : Integrable yOf (pop N π) := integrable_pop π measurable_yOf fun d => hs
  refine ⟨hi, ?_⟩
  unfold pop at hi ⊢
  have hi' := (integrable_map_measure measurable_yOf.aestronglyMeasurable
    (measurable_point π).aemeasurable).1 hi
  rw [integral_map (measurable_point π).aemeasurable measurable_yOf.aestronglyMeasurable]
  have e := integral_prod _ hi'
  refine e.trans ?_
  have inner : ∀ d : Disc N, ∫ g, (yOf ∘ fun q : Disc N × (Coord N → ℝ) => point π q.1 q.2) (d, g)
      ∂(coordLaw N) = π.θ := fun d => by
    show ∫ g, (π.θ + π.r0 * g (Sum.inl false)) ∂(coordLaw N) = π.θ
    rw [integral_add (integrable_const _) ((integrable_gcoord _).const_mul _), integral_const_mul,
      integral_gcoord]
    simp
  simp only [inner]; simp

/-- The exact value of the fold risk, `R_k = θ +` the average of `η` over the training set. It
holds for every sample, also when identifiers collide. -/
theorem foldRisk_eq [NeZero N] (hb : 1 ≤ b) (π : Par) (x : Pt K b → Pnt N) (k : Fin K) :
    foldRisk (hashRule K N) (pop N π) x k
      = π.θ + (∑ a ∈ outFold K b k, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ) := by
  set p : Pt K b := (k, ⟨0, hb⟩) with hp
  have hk : p.1 = k := rfl
  have e : ∀ z, hashRule K N (trainSet x k) z
      = (yOf z + kerF (disc (Function.update x p z)) (Function.update x p z) p)
        + (∑ a ∈ outFold K b k, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ) := fun z => by
    have h1 : hashRule K N (trainSet x k) z = lossTable (hashRule K N) (Function.update x p z) p := by
      unfold lossTable
      rw [trainSet_update x p z, Function.update_self]
    rw [h1, lossTable_eq, Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun a ha => ?_
    have : a ≠ p := fun t => notMem_outFold p (by rw [hk, ← t]; exact ha)
    simp [this]
  obtain ⟨i1, v1⟩ := integral_yOf (N := N) π
  obtain ⟨i2, v2⟩ := integral_kerF π x p
  have h1 := integral_add (i1.add i2)
    (integrable_const ((∑ a ∈ outFold K b k, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ)))
  have h2 := integral_add i1 i2
  simp only [Pi.add_apply] at h1
  unfold foldRisk
  simp only [e]
  rw [h1, h2, v1, v2]
  simp

lemma measurable_foldRisk [NeZero N] (hb : 1 ≤ b) (π : Par) (k : Fin K) :
    Measurable fun x : Pt K b → Pnt N => foldRisk (hashRule K N) (pop N π) x k := by
  simp only [foldRisk_eq hb]; fun_prop

theorem measurable_Rbar [NeZero N] (hb : 1 ≤ b) (π : Par) :
    Measurable (Rbar (K := K) (b := b) (hashRule K N) (pop N π)) := by
  unfold Rbar
  have := fun k => measurable_foldRisk (N := N) hb π (K := K) k
  fun_prop

lemma measurable_resid [NeZero N] (hb : 1 ≤ b) (π : Par) (p : Pt K b) :
    Measurable fun x : Pt K b → Pnt N => resid (hashRule K N) (pop N π) x p := by
  unfold resid
  exact ((measurable_pi_apply p).comp measurable_lossTable).sub (measurable_foldRisk hb π p.1)

lemma resid_eq [NeZero N] (hb : 1 ≤ b) (π : Par) (x : Pt K b → Pnt N) (p : Pt K b) :
    resid (hashRule K N) (pop N π) x p = yOf (x p) - π.θ + kerF (disc x) x p := by
  unfold resid; rw [foldRisk_eq hb, lossTable_eq]; ring

end PriceOfTable
