import PolyPrice.Defs
/-! # Functions with finite moments of all orders -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

/-- All moments are finite. -/
def Mo {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop := ∀ p : ℝ≥0, MemLp f p μ

namespace Mo
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f g : α → ℝ}

lemma aes (hf : Mo μ f) : AEStronglyMeasurable f μ := (hf 0).aestronglyMeasurable
lemma const [IsFiniteMeasure μ] (c : ℝ) : Mo μ (fun _ => c) := fun _ => memLp_const c
lemma add (hf : Mo μ f) (hg : Mo μ g) : Mo μ (fun x => f x + g x) := fun p => (hf p).add (hg p)
lemma sub (hf : Mo μ f) (hg : Mo μ g) : Mo μ (fun x => f x - g x) := fun p => (hf p).sub (hg p)
lemma cmul (c : ℝ) (hf : Mo μ f) : Mo μ (fun x => c * f x) := fun p => (hf p).const_mul c

lemma mul (hf : Mo μ f) (hg : Mo μ g) : Mo μ (fun x => f x * g x) := fun p => by
  have h : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := ⟨by
    push_cast
    rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  exact (hf (2 * p)).mul (hg (2 * p))

lemma pow [IsFiniteMeasure μ] (hf : Mo μ f) (n : ℕ) : Mo μ (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const (μ := μ) 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i, Mo μ (f i)) : Mo μ (fun x => ∑ i ∈ s, f i x) :=
  fun p => memLp_finsetSum s fun i _ => h i p

lemma prod [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i, Mo μ (f i)) :
    Mo μ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (μ := μ) 1
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma int [IsFiniteMeasure μ] (hf : Mo μ f) : Integrable f μ := (hf 1).integrable (by simp)
lemma two (hf : Mo μ f) : MemLp f 2 μ := by simpa using hf 2
lemma comp {f : β → ℝ} (hf : Mo ν f) {φ : α → β} (h : MeasurePreserving φ μ ν) : Mo μ (fun x => f (φ x)) :=
  fun p => (hf p).comp_measurePreserving h

lemma dotm {ι : Type*} [Fintype ι] {u v : α → ι → ℝ} (hu : ∀ i, Mo μ (fun x => u x i))
    (hv : ∀ i, Mo μ (fun x => v x i)) : Mo μ (fun x => dot (u x) (v x)) := by
  unfold NetPrice.dot; exact sum _ fun i => (hu i).mul (hv i)

lemma fst [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hf : Mo μ f) : Mo (μ.prod ν) (fun q => f q.1) :=
  hf.comp measurePreserving_fst
lemma snd [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : β → ℝ} (hf : Mo ν f) :
    Mo (μ.prod ν) (fun q => f q.2) := hf.comp measurePreserving_snd
lemma pi {S : Type*} [Fintype S] [IsProbabilityMeasure μ] (hf : Mo μ f) (s : S) :
    Mo (Measure.pi fun _ : S => μ) (fun x => f (x s)) := hf.comp (measurePreserving_eval (fun _ : S => μ) s)

end Mo

lemma mo_gauss : Mo (gaussianReal 0 1) (fun x => x) := fun p => memLp_id_gaussianReal p
lemma mo_gs {ι : Type*} [Fintype ι] (i : ι) : Mo (gs ι) (fun x => x i) := mo_gauss.pi i
lemma mo_gc {ι κ : Type*} [Fintype ι] [Fintype κ] (i : ι) (j : κ) : Mo (gaussCoord ι κ) (fun x => x i j) :=
  (mo_gs j).pi i

lemma mp_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (h : MeasurePreserving φ μ ν) {F : β → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ x, F (φ x) ∂μ = ∫ y, F y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hF)]

section
variable {S X Y ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma mp_unzip : MeasurePreserving (fun G : S → X × Y => ((fun i => (G i).1), fun i => (G i).2))
    (Measure.pi fun _ : S => μ.prod ν) ((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : S => ν)) :=
  measurePreserving_arrowProdEquivProdArrow X Y S (fun _ => μ) (fun _ => ν)

lemma mp_uncurry : MeasurePreserving (fun (x : ι → κ → X) (p : ι × κ) => x p.1 p.2)
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) (Measure.pi fun _ : ι × κ => μ) where
  measurable := by fun_prop
  map_eq := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have : (fun (x : ι → κ → X) (p : ι × κ) => x p.1 p.2) ⁻¹' (Set.univ.pi s)
        = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext x; simp [Set.mem_pi, Prod.forall]
    rw [this, Measure.pi_pi]
    simp only [Measure.pi_pi]
    rw [Fintype.prod_prod_type]

lemma mp_curry : MeasurePreserving (fun (x : ι × κ → X) i j => x (i, j))
    (Measure.pi fun _ : ι × κ => μ) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) where
  measurable := by fun_prop
  map_eq := by
    rw [← (mp_uncurry (ι := ι) (κ := κ) μ).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id

lemma mp_update [DecidableEq S] (s : S) : MeasurePreserving (fun q : (S → X) × X => Function.update q.1 s q.2)
    ((Measure.pi fun _ : S => μ).prod μ) (Measure.pi fun _ : S => μ) := by
  have hm : Measurable fun q : (S → X) × X => Function.update q.1 s q.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = s
    · subst h; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  have : (fun q : (S → X) × X => Function.update q.1 s q.2) ⁻¹' (Set.univ.pi t)
      = (Set.univ.pi (Function.update t s Set.univ)) ×ˢ (t s) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h s⟩
      by_cases hi : i = s
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = s
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase univ (fun i => μ (t i)) (Finset.mem_univ s)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma integral_slots (φ : S → X × Y → ℝ) (hφ : ∀ s, Measurable (φ s)) :
    ∫ q, ∏ s, φ s (q.1 s, q.2 s) ∂((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : S => ν))
      = ∏ s, ∫ x, φ s x ∂(μ.prod ν) := by
  have hm : Measurable fun q : (S → X) × (S → Y) => ∏ s, φ s (q.1 s, q.2 s) :=
    Finset.measurable_fun_prod _ fun s _ => (hφ s).comp (by fun_prop)
  rw [← mp_int (mp_unzip (S := S) μ ν) hm.aestronglyMeasurable]
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) φ

end

section
variable {m r : ℕ} {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- One group: `(X, Y)` in `r` slots and one `Z`. -/
noncomputable def gpM (r : ℕ) : Measure (((Fin r → X) × (Fin r → Y)) × Z) :=
  ((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν)).prod ρ

/-- `m` groups, slots outermost. -/
noncomputable def toM (m r : ℕ) : Measure (((Sl m r → X) × (Sl m r → Y)) × (Fin m → Z)) :=
  ((Measure.pi fun _ : Sl m r => μ).prod (Measure.pi fun _ : Sl m r => ν)).prod (Measure.pi fun _ : Fin m => ρ)

instance : IsProbabilityMeasure (gpM μ ν ρ r) := by unfold gpM; infer_instance
instance : IsProbabilityMeasure (toM μ ν ρ m r) := by unfold toM; infer_instance

/-- Puts the groups together. -/
def zp (ω : Fin m → ((Fin r → X) × (Fin r → Y)) × Z) : ((Sl m r → X) × (Sl m r → Y)) × (Fin m → Z) :=
  (((fun q => (ω q.1).1.1 q.2), (fun q => (ω q.1).1.2 q.2)), fun h => (ω h).2)

/-- Extracts the `h`-th group. -/
def gr (x : ((Sl m r → X) × (Sl m r → Y)) × (Fin m → Z)) (h : Fin m) : ((Fin r → X) × (Fin r → Y)) × Z :=
  (((fun s => x.1.1 (h, s)), fun s => x.1.2 (h, s)), x.2 h)

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] in
lemma gr_zp (ω : Fin m → ((Fin r → X) × (Fin r → Y)) × Z) (h : Fin m) : gr (zp ω) h = ω h := rfl

lemma mp_zp : MeasurePreserving (zp : (Fin m → ((Fin r → X) × (Fin r → Y)) × Z) → _)
    (Measure.pi fun _ : Fin m => gpM μ ν ρ r) (toM μ ν ρ m r) := by
  have h1 := mp_unzip (S := Fin m) ((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν)) ρ
  have h2 := mp_unzip (S := Fin m) (Measure.pi fun _ : Fin r => μ) (Measure.pi fun _ : Fin r => ν)
  have h3 := (mp_uncurry (ι := Fin m) (κ := Fin r) μ).prod (mp_uncurry (ι := Fin m) (κ := Fin r) ν)
  exact ((h3.comp h2).prod (MeasurePreserving.id _)).comp h1

@[fun_prop] lemma measurable_gr (h : Fin m) :
    Measurable fun x : ((Sl m r → X) × (Sl m r → Y)) × (Fin m → Z) => gr x h := by
  unfold gr; fun_prop

lemma mp_gr (h : Fin m) : MeasurePreserving
    (fun x : ((Sl m r → X) × (Sl m r → Y)) × (Fin m → Z) => gr x h) (toM μ ν ρ m r) (gpM μ ν ρ r) := by
  refine ⟨measurable_gr h, ?_⟩
  rw [← (mp_zp μ ν ρ).map_eq, Measure.map_map (measurable_gr h) (mp_zp μ ν ρ).measurable]
  exact (measurePreserving_eval (fun _ : Fin m => gpM μ ν ρ r) h).map_eq

lemma avg_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hm : 1 ≤ m) {R : Ω → ℝ}
    (hR : Mo P R) (h0 : ∫ ω, R ω ∂P = 0) {C : ℝ} (hC : ∫ ω, R ω ^ 2 ∂P ≤ C) :
    ∫ ω : Fin m → Ω, ((m : ℝ)⁻¹ * ∑ h, R (ω h)) ^ 2 ∂(Measure.pi fun _ : Fin m => P) ≤ C / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv := variance_sum_pi (ι := Fin m) (μ := fun _ => P) (X := fun _ => R) fun _ => hR.two
  have e : (∑ i : Fin m, fun ω : Fin m → Ω => R (ω i)) = fun ω => ∑ h, R (ω h) := by ext ω; simp
  rw [e] at hv
  have hS : Mo (Measure.pi fun _ : Fin m => P) (fun ω : Fin m → Ω => ∑ h, R (ω h)) := Mo.sum _ fun h => hR.pi h
  have hz : ∫ ω : Fin m → Ω, ∑ h, R (ω h) ∂(Measure.pi fun _ : Fin m => P) = 0 := by
    rw [integral_finsetSum _ fun h _ => (hR.pi h).int]
    refine Finset.sum_eq_zero fun h _ => ?_
    exact (mp_int (measurePreserving_eval (fun _ : Fin m => P) h) hR.aes).trans h0
  rw [variance_of_integral_eq_zero hS.aes.aemeasurable hz, variance_of_integral_eq_zero hR.aes.aemeasurable h0] at hv
  simp only [mul_pow]
  rw [integral_const_mul]
  have h1 : ∫ ω : Fin m → Ω, (∑ h, R (ω h)) ^ 2 ∂(Measure.pi fun _ : Fin m => P) = m * ∫ ω, R ω ^ 2 ∂P := by
    refine hv.trans ?_
    simp
  rw [h1, le_div_iff₀ hm']
  have : ((m : ℝ)⁻¹) ^ 2 * (m * ∫ ω, R ω ^ 2 ∂P) * m = ∫ ω, R ω ^ 2 ∂P := by field_simp
  rw [this]; exact hC

lemma avg_sq_gr (hm : 1 ≤ m) {R : ((Fin r → X) × (Fin r → Y)) × Z → ℝ} (hR : Mo (gpM μ ν ρ r) R)
    (h0 : ∫ ω, R ω ∂gpM μ ν ρ r = 0) {C : ℝ} (hC : ∫ ω, R ω ^ 2 ∂gpM μ ν ρ r ≤ C) :
    Mo (toM μ ν ρ m r) (fun x => (m : ℝ)⁻¹ * ∑ h, R (gr x h)) ∧
      ∫ x, ((m : ℝ)⁻¹ * ∑ h, R (gr x h)) ^ 2 ∂toM μ ν ρ m r ≤ C / m := by
  have h1 : Mo (toM μ ν ρ m r) (fun x => (m : ℝ)⁻¹ * ∑ h, R (gr x h)) :=
    (Mo.sum _ fun h => hR.comp (mp_gr μ ν ρ h)).cmul _
  refine ⟨h1, ?_⟩
  rw [← mp_int (mp_zp μ ν ρ) (h1.pow 2).aes]
  exact avg_sq _ hm hR h0 hC

end
end PolyPrice
