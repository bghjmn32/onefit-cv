import PriceLean.AnyRule
import PriceLean.CV
/-! # Learners with an exogenous state -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section General
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

lemma sq_integral_le {ν : Measure B} [IsProbabilityMeasure ν] {h : B → ℝ} (hh : MemLp h 2 ν) :
    (∫ y, h y ∂ν) ^ 2 ≤ ∫ y, h y ^ 2 ∂ν := by
  have h1 := variance_nonneg h ν
  rw [variance_eq_sub hh] at h1
  have h2 : ∫ y, (h ^ 2) y ∂ν = ∫ y, h y ^ 2 ∂ν := rfl
  linarith

lemma sq_section {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {f : A × B → ℝ} (hm : Measurable f)
    (h2 : MemLp f 2 (μ.prod ν)) : ∀ᵐ a ∂μ, MemLp (fun y => f (a, y)) 2 ν := by
  have hs : Integrable (fun q => f q ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 h2
  filter_upwards [hs.prod_right_ae] with a ha
  exact (memLp_two_iff_integrable_sq (hm.comp measurable_prodMk_left).aestronglyMeasurable).2 ha

lemma memLp_integral_right {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {f : A × B → ℝ} (hm : Measurable f) (h2 : MemLp f 2 (μ.prod ν)) :
    MemLp (fun a => ∫ y, f (a, y) ∂ν) 2 μ := by
  have hs : Integrable (fun q => f q ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 h2
  have m : StronglyMeasurable fun a => ∫ y, f (a, y) ∂ν := hm.stronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 ?_
  refine hs.integral_prod_left.mono (m.pow 2).aestronglyMeasurable ?_
  filter_upwards [sq_section hm h2] with a ha
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (integral_nonneg fun y => sq_nonneg _)]
  exact sq_integral_le ha

lemma rearr_mp (ω : Measure A) (P : Measure B) (ν : Measure C) [IsProbabilityMeasure ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (A × B) × C => ((q.1.1, q.2), q.1.2)) ((ω.prod P).prod ν)
      ((ω.prod ν).prod P) :=
  ((measurePreserving_prodAssoc ω ν P).symm _).comp
    (((MeasurePreserving.id ω).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc ω P ν))

theorem jensen_outer {ω : Measure A} {ν : Measure C} {P : Measure B} [IsProbabilityMeasure ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {f : (A × C) × B → ℝ} (hm : Measurable f)
    (h2 : MemLp f 2 ((ω.prod ν).prod P)) :
    ∫ z, (∫ u, f (u, z) ∂ω.prod ν) ^ 2 ∂P ≤ ∫ w, ∫ z, (∫ x, f ((w, x), z) ∂ν) ^ 2 ∂P ∂ω := by
  have mp := rearr_mp ω P ν
  let h : A × B → ℝ := fun q => ∫ x, f ((q.1, x), q.2) ∂ν
  have hL : MemLp h 2 (ω.prod P) :=
    memLp_integral_right (f := fun q : (A × B) × C => f ((q.1.1, q.2), q.1.2)) (hm.comp mp.measurable)
      (h2.comp_measurePreserving mp)
  have mh : Measurable h := ((hm.comp mp.measurable).stronglyMeasurable.integral_prod_right').measurable
  have hs : Integrable (fun q => h q ^ 2) (ω.prod P) :=
    (memLp_two_iff_integrable_sq mh.aestronglyMeasurable).1 hL
  have e : ∫ w, ∫ z, (∫ x, f ((w, x), z) ∂ν) ^ 2 ∂P ∂ω = ∫ z, ∫ w, h (w, z) ^ 2 ∂ω ∂P := by
    rw [← integral_prod_symm (fun q => h q ^ 2) hs, integral_prod _ hs]
  rw [e]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hs.integral_prod_right ?_
  have i1 : ∀ᵐ z ∂P, Integrable (fun u => f (u, z)) (ω.prod ν) := (h2.integrable one_le_two).prod_left_ae
  filter_upwards [i1, hs.prod_left_ae] with z h1 h3
  show (∫ u, f (u, z) ∂ω.prod ν) ^ 2 ≤ ∫ w, h (w, z) ^ 2 ∂ω
  rw [integral_prod _ h1]
  exact sq_integral_le ((memLp_two_iff_integrable_sq
    (mh.comp measurable_prodMk_right).aestronglyMeasurable).2 h3)

lemma integrable_two_param {ι : Type*} [Fintype ι] [DecidableEq ι] {ω : Measure A} [IsProbabilityMeasure ω]
    {P : Measure B} [IsProbabilityMeasure P] {F : A × (ι → B) → ℝ}
    (h2 : MemLp F 2 (ω.prod (Measure.pi fun _ => P))) (S : Finset ι) :
    Integrable (fun w => two P (fun x => F (w, x)) (fun x => F (w, x)) S) ω := by
  have m1 : MeasurePreserving (fun u : A × (ι ⊕ ι → B) => (u.1, u.2 ∘ Sum.inl))
      (ω.prod (Measure.pi fun _ => P)) (ω.prod (Measure.pi fun _ => P)) :=
    (MeasurePreserving.id ω).prod (mp_comp_inj P Sum.inl_injective)
  have m2 : MeasurePreserving (fun u : A × (ι ⊕ ι → B) => (u.1, u.2 ∘ gl S))
      (ω.prod (Measure.pi fun _ => P)) (ω.prod (Measure.pi fun _ => P)) :=
    (MeasurePreserving.id ω).prod (mp_comp_inj P (gl_injective S))
  have a1 : MemLp (fun u : A × (ι ⊕ ι → B) => F (u.1, u.2 ∘ Sum.inl)) 2 (ω.prod (Measure.pi fun _ => P)) :=
    h2.comp_measurePreserving m1
  have a2 : MemLp (fun u : A × (ι ⊕ ι → B) => F (u.1, u.2 ∘ gl S)) 2 (ω.prod (Measure.pi fun _ => P)) :=
    h2.comp_measurePreserving m2
  exact (a1.integrable_mul a2).integral_prod_left

lemma two_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure B} [IsProbabilityMeasure P]
    {F : (ι → B) → ℝ} (hF : Measurable F) (h2 : MemLp F 2 (Measure.pi fun _ => P)) (p : ι) :
    two P F F {p} = ∫ z, (∫ x, F (Function.update x p z) ∂(Measure.pi fun _ => P)) ^ 2 ∂P := by
  let c₀ : ι → Unit ⊕ ι := fun i => if i = p then .inl () else .inr i
  have hp : c₀ p = .inl () := ite_eq_left rfl
  have hne : ∀ i, i ≠ p → c₀ i = .inr i := fun i hi => ite_eq_right hi
  have ic : Function.Injective c₀ := fun i j hij => by
    by_cases hi : i = p <;> by_cases hj : j = p
    · rw [hi, hj]
    · subst hi; rw [hp, hne j hj] at hij; cases hij
    · subst hj; rw [hp, hne i hi] at hij; cases hij
    · rw [hne i hi, hne j hj] at hij; exact Sum.inr_injective hij
  have t := two_copy (P := P) (ι₀ := Unit) (ι₁ := ι) (f := fun s => F (s ∘ c₀))
    (hF.comp (measurable_comp_idx _)) (h2.comp_measurePreserving (mp_comp_inj P ic))
  have e1 : two P F F {p} = ∫ x : Unit ⊕ (ι ⊕ ι) → B, F ((x ∘ cp1 Unit ι) ∘ c₀) * F ((x ∘ cp2 Unit ι) ∘ c₀)
      ∂(Measure.pi fun _ => P) := by
    unfold two
    refine int_pattern (c := cp1 Unit ι ∘ c₀) (c' := cp2 Unit ι ∘ c₀) hF hF
      Sum.inl_injective (gl_injective _) ((cp1 _ _).injective.comp ic) ((cp2 _ _).injective.comp ic) fun i j => ?_
    rw [inl_eq_gl]
    show i = j ∧ j ∈ ({p} : Finset ι) ↔ cp1 Unit ι (c₀ i) = cp2 Unit ι (c₀ j)
    by_cases hi : i = p <;> by_cases hj : j = p
    · subst hi; subst hj; rw [hp]; exact ⟨fun _ => rfl, fun _ => ⟨rfl, by simp⟩⟩
    · subst hi; rw [hp, hne j hj]
      constructor
      · rintro ⟨rfl, -⟩; exact absurd rfl hj
      · intro hc; simp [cp1, cp2] at hc
    · subst hj; rw [hp, hne i hi]
      constructor
      · rintro ⟨rfl, -⟩; exact absurd rfl hi
      · intro hc; simp [cp1, cp2] at hc
    · rw [hne i hi, hne j hj]
      constructor
      · rintro ⟨-, hc⟩; exact absurd (by simpa using hc) hj
      · intro hc; simp [cp1, cp2] at hc
  rw [e1, t, ← (measurePreserving_funUnique P Unit).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show (∫ v, F ((Sum.elim u v) ∘ c₀) ∂(Measure.pi fun _ => P)) ^ 2
    = (∫ x, F (Function.update x p (u default)) ∂(Measure.pi fun _ => P)) ^ 2
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show F ((Sum.elim u v) ∘ c₀) = F (Function.update v p (u default))
  congr 1
  funext i
  show Sum.elim u v (c₀ i) = _
  by_cases hi : i = p
  · subst hi; rw [hp, Function.update_self]; rfl
  · rw [hne i hi, Function.update_of_ne hi]; rfl

end General

/-- A learner with an exogenous state: exogenous state, fold number, whole data set and test
point ↦ loss. -/
abbrev Learner (𝒲 Z : Type*) (K b : ℕ) := 𝒲 → Fin K → (Pt K b → Z) → Z → ℝ

section Defs
variable {𝒲 Z : Type*} {K b : ℕ}

/-- The loss table. -/
def gTable (g : Learner 𝒲 Z K b) (w : 𝒲) (x : Pt K b → Z) (p : Pt K b) : ℝ := g w p.1 x (x p)

variable [MeasurableSpace Z]

/-- Risk of the fold-`k` model at a new point. -/
noncomputable def gRisk (g : Learner 𝒲 Z K b) (P : Measure Z) (w : 𝒲) (x : Pt K b → Z) (k : Fin K) : ℝ :=
  ∫ z, g w k x z ∂P

/-- Centred loss `J_p = e_p - R_{k(p)}`. -/
noncomputable def gResid (g : Learner 𝒲 Z K b) (P : Measure Z) (w : 𝒲) (p : Pt K b) (x : Pt K b → Z) : ℝ :=
  gTable g w x p - gRisk g P w x p.1

variable [MeasurableSpace 𝒲]

/-- Average within-fold variance `D = n⁻¹∑E J_p²`; the expectation is over the exogenous state
and the data. -/
noncomputable def gD (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : ℝ :=
  (∑ p, ∫ u, gResid g P u.1 p u.2 ^ 2 ∂ω.prod (sampleLaw K b P)) / ((K : ℝ) * b)

/-- Cross-fold covariance term `C = n⁻¹∑_{different folds}E J_pJ_q`. -/
noncomputable def gC (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : ℝ :=
  (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
    ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)) / ((K : ℝ) * b)

/-- `D⁰ = n⁻¹∑E[(E[J_p | Z_p])²]`: given the test point, average over the other data and the
exogenous state, then square. -/
noncomputable def gD0 (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : ℝ :=
  (∑ p : Pt K b, ∫ z, (∫ u, (g u.1 p.1 u.2 z - gRisk g P u.1 u.2 p.1) ∂ω.prod (sampleLaw K b P)) ^ 2 ∂P)
    / ((K : ℝ) * b)

/-- `Γ₀ = n⁻¹∑E[(E[J_p | Z_p, w])²]`: given the test point and the exogenous state, average over
the other data, square, then average. -/
noncomputable def gG0 (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : ℝ :=
  (∑ p : Pt K b, ∫ w, ∫ z, (∫ x, (g w p.1 x z - gRisk g P w x p.1) ∂sampleLaw K b P) ^ 2 ∂P ∂ω)
    / ((K : ℝ) * b)

/-- The general condition: the held-out fold does not take part in building its own model, and
every entry of the loss table is measurable and square integrable. -/
structure Held (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : Prop where
  hold : ∀ w k x x', (∀ q : Pt K b, q.1 ≠ k → x q = x' q) → g w k x = g w k x'
  meas : ∀ p, Measurable fun u : 𝒲 × (Pt K b → Z) => gTable g u.1 u.2 p
  sq : ∀ p, MemLp (fun u : 𝒲 × (Pt K b → Z) => gTable g u.1 u.2 p) 2 (ω.prod (sampleLaw K b P))

/-- `g_p(A) = E[(E[J_p | x_p, x_A, w])²]` averaged over the exogenous state. -/
noncomputable def gGam (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) (p : Pt K b)
    (A : Finset (Pt K b)) : ℝ := ∫ w, gam P (gResid g P w) p A ∂ω

end Defs

section Reg
variable {𝒲 Z : Type*} [MeasurableSpace 𝒲] [MeasurableSpace Z] {K b : ℕ} {ω : Measure 𝒲}
  [IsProbabilityMeasure ω] {P : Measure Z} [IsProbabilityMeasure P] {g : Learner 𝒲 Z K b}

omit [IsProbabilityMeasure ω] [IsProbabilityMeasure P] [MeasurableSpace 𝒲] [MeasurableSpace Z] in
lemma hold_update (hh : ∀ w k x x', (∀ q : Pt K b, q.1 ≠ k → x q = x' q) → g w k x = g w k x')
    (w : 𝒲) (p : Pt K b) (x : Pt K b → Z) (z : Z) : g w p.1 (Function.update x p z) = g w p.1 x :=
  hh w p.1 _ _ fun q hq => Function.update_of_ne (fun e => hq (by rw [e])) _ _

omit [IsProbabilityMeasure ω] [IsProbabilityMeasure P] in
lemma Held.table_update (h : Held ω P g) (w : 𝒲) (p : Pt K b) (x : Pt K b → Z) (z : Z) :
    gTable g w (Function.update x p z) p = g w p.1 x z := by
  unfold gTable; rw [hold_update h.hold, Function.update_self]

lemma swapIn_mp (p : Pt K b) : MeasurePreserving
    (fun t : (𝒲 × (Pt K b → Z)) × Z => (t.1.1, Function.update t.1.2 p t.2))
    ((ω.prod (sampleLaw K b P)).prod P) (ω.prod (sampleLaw K b P)) :=
  ((MeasurePreserving.id ω).prod (update_mp' (ι := Pt K b) P p)).comp
    (measurePreserving_prodAssoc ω (sampleLaw K b P) P)

lemma Held.loss (h : Held ω P g) (p : Pt K b) :
    Measurable (fun t : (𝒲 × (Pt K b → Z)) × Z => g t.1.1 p.1 t.1.2 t.2) ∧
      MemLp (fun t : (𝒲 × (Pt K b → Z)) × Z => g t.1.1 p.1 t.1.2 t.2) 2 ((ω.prod (sampleLaw K b P)).prod P) := by
  have mp := swapIn_mp (ω := ω) (P := P) p
  have e : (fun t : (𝒲 × (Pt K b → Z)) × Z => g t.1.1 p.1 t.1.2 t.2)
      = (fun u : 𝒲 × (Pt K b → Z) => gTable g u.1 u.2 p) ∘ fun t => (t.1.1, Function.update t.1.2 p t.2) :=
    funext fun t => (h.table_update t.1.1 p t.1.2 t.2).symm
  rw [e]
  exact ⟨(h.meas p).comp mp.measurable, (h.sq p).comp_measurePreserving mp⟩

lemma Held.risk (h : Held ω P g) (p : Pt K b) :
    Measurable (fun u : 𝒲 × (Pt K b → Z) => gRisk g P u.1 u.2 p.1) ∧
      MemLp (fun u : 𝒲 × (Pt K b → Z) => gRisk g P u.1 u.2 p.1) 2 (ω.prod (sampleLaw K b P)) :=
  ⟨((h.loss p).1.stronglyMeasurable.integral_prod_right').measurable,
    memLp_integral_right (h.loss p).1 (h.loss p).2⟩

lemma Held.resid (h : Held ω P g) (p : Pt K b) :
    Measurable (fun u : 𝒲 × (Pt K b → Z) => gResid g P u.1 p u.2) ∧
      MemLp (fun u : 𝒲 × (Pt K b → Z) => gResid g P u.1 p u.2) 2 (ω.prod (sampleLaw K b P)) :=
  ⟨(h.meas p).sub (h.risk p).1, (h.sq p).sub (h.risk p).2⟩

omit [IsProbabilityMeasure ω] [IsProbabilityMeasure P] in
lemma Held.resid_update (h : Held ω P g) (w : 𝒲) (p : Pt K b) (x : Pt K b → Z) (z : Z) :
    gResid g P w p (Function.update x p z) = g w p.1 x z - gRisk g P w x p.1 := by
  unfold gResid gRisk
  rw [h.table_update, hold_update h.hold]

theorem Held.cent (h : Held ω P g) : ∀ᵐ w ∂ω, Cent P (gResid g P w) := by
  have h1 : ∀ᵐ w ∂ω, ∀ p : Pt K b, MemLp (fun x => gResid g P w p x) 2 (sampleLaw K b P) :=
    ae_all_iff.2 fun p => sq_section (h.resid p).1 (h.resid p).2
  filter_upwards [h1] with w hw
  refine ⟨fun p => (h.resid p).1.comp measurable_prodMk_left, hw, fun p x x' hx => ?_, fun p x => ?_⟩
  · have e : g w p.1 x = g w p.1 x' := h.hold w p.1 x x' fun q hq => hx q (.inr hq)
    unfold gResid gTable gRisk
    rw [e, hx p (.inl rfl)]
  · simp only [h.resid_update]
    exact integral_center _

lemma Held.integrable_mul (h : Held ω P g) (p q : Pt K b) :
    Integrable (fun u : 𝒲 × (Pt K b → Z) => gResid g P u.1 p u.2 * gResid g P u.1 q u.2)
      (ω.prod (sampleLaw K b P)) := (h.resid p).2.integrable_mul (h.resid q).2

lemma Held.fubini (h : Held ω P g) (p q : Pt K b) :
    ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)
      = ∫ w, ∫ x, gResid g P w p x * gResid g P w q x ∂sampleLaw K b P ∂ω := integral_prod _ (h.integrable_mul p q)

lemma Held.integrable_gam (h : Held ω P g) (p : Pt K b) (A : Finset (Pt K b)) :
    Integrable (fun w => gam P (gResid g P w) p A) ω :=
  integrable_two_param (F := fun u : 𝒲 × (Pt K b → Z) => gResid g P u.1 p u.2) (h.resid p).2 (insert p A)

lemma Held.gGam_full (h : Held ω P g) (p : Pt K b) :
    gGam ω P g p (outFold K b p.1) = ∫ u, gResid g P u.1 p u.2 ^ 2 ∂ω.prod (sampleLaw K b P) := by
  have e : ∫ u, gResid g P u.1 p u.2 ^ 2 ∂ω.prod (sampleLaw K b P)
      = ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 p u.2 ∂ω.prod (sampleLaw K b P) :=
    integral_congr_ae (ae_of_all _ fun u => pow_two _)
  rw [e, h.fubini]
  unfold gGam
  refine integral_congr_ae ?_
  filter_upwards [h.cent] with w hw
  exact (hw.self p).symm

omit [IsProbabilityMeasure ω] in
lemma Held.gam_empty (h : Held ω P g) {w : 𝒲} (hw : Cent P (gResid g P w)) (p : Pt K b) :
    gam P (gResid g P w) p ∅
      = ∫ z, (∫ x, (g w p.1 x z - gRisk g P w x p.1) ∂sampleLaw K b P) ^ 2 ∂P := by
  have t := two_singleton (hw.meas p) (hw.sq p) p
  simp only [h.resid_update] at t
  exact t

lemma Held.gGam_empty (h : Held ω P g) (p : Pt K b) : gGam ω P g p ∅
    = ∫ w, ∫ z, (∫ x, (g w p.1 x z - gRisk g P w x p.1) ∂sampleLaw K b P) ^ 2 ∂P ∂ω := by
  unfold gGam
  refine integral_congr_ae ?_
  filter_upwards [h.cent] with w hw
  exact h.gam_empty hw p

theorem Held.D0_term_le (h : Held ω P g) (p : Pt K b) :
    ∫ z, (∫ u, (g u.1 p.1 u.2 z - gRisk g P u.1 u.2 p.1) ∂ω.prod (sampleLaw K b P)) ^ 2 ∂P
      ≤ gGam ω P g p ∅ := by
  have mf : Measurable fun t : (𝒲 × (Pt K b → Z)) × Z => g t.1.1 p.1 t.1.2 t.2 - gRisk g P t.1.1 t.1.2 p.1 :=
    (h.loss p).1.sub ((h.risk p).1.comp measurable_fst)
  have f2 : MemLp (fun t : (𝒲 × (Pt K b → Z)) × Z => g t.1.1 p.1 t.1.2 t.2 - gRisk g P t.1.1 t.1.2 p.1) 2
      ((ω.prod (sampleLaw K b P)).prod P) :=
    (h.loss p).2.sub ((h.risk p).2.comp_measurePreserving measurePreserving_fst)
  refine (jensen_outer mf f2).trans (le_of_eq ?_)
  exact (h.gGam_empty p).symm

theorem Held.gD0_le (h : Held ω P g) : gD0 ω P g ≤ gG0 ω P g := by
  unfold gD0 gG0
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by positivity)
  exact (h.D0_term_le p).trans (h.gGam_empty p).le

end Reg

end PriceOfTable
