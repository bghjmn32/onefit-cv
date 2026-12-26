import CVNet.StatD
/-! # Exchanging points one at a time, and a Bessel inequality -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace NetPrice
open CVNet
universe u

section Mix
variable {Z : Type u} {K b : ℕ}

/-- Replaces the coordinates with index in `S` by those of a second sample. -/
def mix (S : Finset (Pt K b)) (x y : Pt K b → Z) : Pt K b → Z := fun p => if p ∈ S then y p else x p

theorem mix_mem {S : Finset (Pt K b)} {p : Pt K b} (h : p ∈ S) (x y : Pt K b → Z) : mix S x y p = y p := by
  simp [mix, h]
theorem mix_not {S : Finset (Pt K b)} {p : Pt K b} (h : p ∉ S) (x y : Pt K b → Z) : mix S x y p = x p := by
  simp [mix, h]

theorem mix_empty (x y : Pt K b → Z) : mix ∅ x y = x := by
  funext p; simp [mix]

theorem mix_update (S : Finset (Pt K b)) (x y : Pt K b → Z) (q : Pt K b) (u v : Z) :
    mix S (Function.update x q u) (Function.update y q v)
      = Function.update (mix S x y) q (if q ∈ S then v else u) := by
  funext p
  by_cases h : p = q
  · subst h; simp only [mix, Function.update_self]
  · simp only [mix, Function.update_of_ne h]

theorem update_mix_insert (S : Finset (Pt K b)) (x y : Pt K b → Z) (q : Pt K b) (z : Z) :
    Function.update (mix (insert q S) x y) q z = Function.update (mix S x y) q z := by
  funext p
  by_cases h : p = q
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h, mix, Finset.mem_insert, h, false_or]

theorem mix_mix {S S' : Finset (Pt K b)} (h : S ⊆ S') (x y y' : Pt K b → Z) :
    mix S' (mix S x y) y' = mix S' x y' := by
  funext p
  by_cases hp : p ∈ S'
  · simp only [mix, hp, ite_true]
  · have : p ∉ S := fun hh => hp (h hh)
    simp only [mix, hp, this, ite_false]

theorem mix_update_left {S : Finset (Pt K b)} {j : Pt K b} (h : j ∈ S) (x y : Pt K b → Z) (z : Z) :
    mix S (Function.update x j z) y = mix S x y := by
  funext p
  by_cases hp : p ∈ S
  · simp only [mix, hp, ite_true]
  · have : p ≠ j := fun e => hp (e ▸ h)
    simp only [mix, hp, ite_false, Function.update_of_ne this]

theorem mix_update_left' {S : Finset (Pt K b)} {j : Pt K b} (h : j ∉ S) (x y : Pt K b → Z) (z : Z) :
    mix S (Function.update x j z) y = Function.update (mix S x y) j z := by
  have := mix_update S x y j z (y j)
  rw [Function.update_eq_self] at this
  simpa [h] using this

theorem mix_update_right {S : Finset (Pt K b)} {j : Pt K b} (h : j ∈ S) (x y : Pt K b → Z) (z : Z) :
    mix S x (Function.update y j z) = Function.update (mix S x y) j z := by
  have := mix_update S x y j (x j) z
  rw [Function.update_eq_self] at this
  simpa [h] using this

variable [MeasurableSpace Z]

theorem measurable_mix (S : Finset (Pt K b)) :
    Measurable fun p : (Pt K b → Z) × (Pt K b → Z) => mix S p.1 p.2 := by
  refine Measurable.of_eval fun p => ?_
  by_cases h : p ∈ S
  · simp only [mix, h, ite_true]; exact (measurable_pi_apply p).comp measurable_snd
  · simp only [mix, h, ite_false]; exact (measurable_pi_apply p).comp measurable_fst

variable (P : Measure Z) [IsProbabilityMeasure P]

theorem mp_mix (S : Finset (Pt K b)) :
    MeasurePreserving (fun p : (Pt K b → Z) × (Pt K b → Z) => mix S p.1 p.2)
      ((sampleLaw K b P).prod (sampleLaw K b P)) (sampleLaw K b P) := by
  refine ⟨measurable_mix S, ?_⟩
  unfold sampleLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_mix S) (MeasurableSet.univ_pi hs)]
  have h : (fun p : (Pt K b → Z) × (Pt K b → Z) => mix S p.1 p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi fun p => if p ∈ S then Set.univ else s p)
        ×ˢ (Set.univ.pi fun p => if p ∈ S then s p else Set.univ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun p => ?_, fun p => ?_⟩
      · by_cases hp : p ∈ S
        · simp [hp]
        · have := h p; simpa [mix, hp] using this
      · by_cases hp : p ∈ S
        · have := h p; simpa [mix, hp] using this
        · simp [hp]
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p ∈ S
      · have := h2 p; simpa [mix, hp] using this
      · have := h1 p; simpa [mix, hp] using this
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [hp]

theorem lint_up (q : Pt K b) {f : (Pt K b → Z) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ u, f (Function.update x q u) ∂P ∂sampleLaw K b P = ∫⁻ x, f x ∂sampleLaw K b P := by
  conv_rhs => rw [← map_update_sampleLaw P q]
  rw [lintegral_map hf measurable_update']
  exact (lintegral_prod (μ := sampleLaw K b P) (ν := P)
    (fun a : (Pt K b → Z) × Z => f (Function.update a.1 q a.2)) (hf.comp measurable_update').aemeasurable).symm

theorem mp_up (q : Pt K b) :
    MeasurePreserving (fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) =>
      (Function.update r.1.1 q r.2.1, Function.update r.1.2 q r.2.2))
      (((sampleLaw K b P).prod (sampleLaw K b P)).prod (P.prod P))
      ((sampleLaw K b P).prod (sampleLaw K b P)) := by
  have m1 : Measurable fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) => Function.update r.1.1 q r.2.1 :=
    (measurable_update' (a := q)).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have m2 : Measurable fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) => Function.update r.1.2 q r.2.2 :=
    (measurable_update' (a := q)).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hm := m1.prodMk m2
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  have fs : Measurable (s.indicator (1 : (Pt K b → Z) → ℝ≥0∞)) := measurable_one.indicator hs
  have ft : Measurable (t.indicator (1 : (Pt K b → Z) → ℝ≥0∞)) := measurable_one.indicator ht
  rw [Measure.map_apply hm (hs.prod ht), ← lintegral_indicator_one (hm (hs.prod ht))]
  have e : ∀ r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z),
      ((fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) =>
        (Function.update r.1.1 q r.2.1, Function.update r.1.2 q r.2.2)) ⁻¹' (s ×ˢ t)).indicator
          (1 : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) → ℝ≥0∞) r
        = s.indicator 1 (Function.update r.1.1 q r.2.1) * t.indicator 1 (Function.update r.1.2 q r.2.2) := by
    intro r
    by_cases h1 : Function.update r.1.1 q r.2.1 ∈ s <;> by_cases h2 : Function.update r.1.2 q r.2.2 ∈ t <;>
      simp [Set.indicator, h1, h2]
  simp_rw [e]
  have hst : Measurable fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) =>
      s.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update r.1.1 q r.2.1)
        * t.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update r.1.2 q r.2.2) := (fs.comp m1).mul (ft.comp m2)
  rw [lintegral_prod (fun r : ((Pt K b → Z) × (Pt K b → Z)) × (Z × Z) =>
      s.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update r.1.1 q r.2.1)
        * t.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update r.1.2 q r.2.2)) hst.aemeasurable]
  have i1 : ∀ w : (Pt K b → Z) × (Pt K b → Z),
      ∫⁻ r : Z × Z, s.indicator 1 (Function.update w.1 q r.1) * t.indicator 1 (Function.update w.2 q r.2)
          ∂(P.prod P)
        = (∫⁻ u, s.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update w.1 q u) ∂P)
          * (∫⁻ v, t.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update w.2 q v) ∂P) := by
    intro w
    exact lintegral_prod_mul (f := fun u => s.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update w.1 q u))
      (g := fun v => t.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update w.2 q v))
      (fs.comp (measurable_update w.1)).aemeasurable (ft.comp (measurable_update w.2)).aemeasurable
  simp_rw [i1]
  have g1 : ∀ {f : (Pt K b → Z) → ℝ≥0∞}, Measurable f →
      Measurable fun x : Pt K b → Z => ∫⁻ u, f (Function.update x q u) ∂P := fun hf =>
    (hf.comp measurable_update').lintegral_prod_right'
  rw [lintegral_prod_mul (f := fun x => ∫⁻ u, s.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update x q u) ∂P)
    (g := fun x => ∫⁻ u, t.indicator (1 : (Pt K b → Z) → ℝ≥0∞) (Function.update x q u) ∂P)
    (g1 fs).aemeasurable (g1 ft).aemeasurable, lint_up P q fs, lint_up P q ft,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

theorem int_up (q : Pt K b) {H : (Pt K b → Z) × (Pt K b → Z) → ℝ} (hH : BM H) :
    ∫ p, H p ∂((sampleLaw K b P).prod (sampleLaw K b P))
      = ∫ p, (∫ w : Z × Z, H (Function.update p.1 q w.1, Function.update p.2 q w.2) ∂(P.prod P))
          ∂((sampleLaw K b P).prod (sampleLaw K b P)) := by
  have h := mp_up (K := K) (b := b) P q
  conv_lhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hH.1.aestronglyMeasurable, integral_prod]
  exact (hH.comp h.measurable).integrable

/-- Average over the coordinate `i`. -/
noncomputable def avg (i : Pt K b) (F : (Pt K b → Z) → ℝ) (x : Pt K b → Z) : ℝ :=
  ∫ ζ, F (Function.update x i ζ) ∂P

/-- Average over all coordinates in `S` together. -/
noncomputable def cav (S : Finset (Pt K b)) (F : (Pt K b → Z) → ℝ) (x : Pt K b → Z) : ℝ :=
  ∫ y, F (mix S x y) ∂sampleLaw K b P

omit [MeasurableSpace Z] in
/-- Does not depend on the coordinate `i`. -/
def Free (i : Pt K b) (F : (Pt K b → Z) → ℝ) : Prop := ∀ x z, F (Function.update x i z) = F x

variable {P} {F G H : (Pt K b → Z) → ℝ} {i j q : Pt K b} {A S : Finset (Pt K b)}

theorem bm_avg (hF : BM F) : BM (avg P i F) := by
  have h : BM fun r : (Pt K b → Z) × Z => F (Function.update r.1 i r.2) := hF.comp measurable_update'
  exact h.integral_right P

theorem bm_cav (hF : BM F) : BM (cav P S F) :=
  (hF.comp (measurable_mix S)).integral_right (sampleLaw K b P)

omit [IsProbabilityMeasure P] in
theorem free_avg : Free i (avg P i F) := fun x z => by
  unfold avg; simp only [Function.update_idem]

theorem int_avg (hF : BM F) : ∫ x, avg P i F x ∂sampleLaw K b P = ∫ x, F x ∂sampleLaw K b P := by
  unfold sampleLaw avg; exact (integral_resample P i hF).symm

omit [IsProbabilityMeasure P] in
theorem avg_mul (hF : Free i F) (x : Pt K b → Z) : avg P i (fun x => F x * G x) x = F x * avg P i G x := by
  unfold avg
  simp only [hF x]
  exact integral_const_mul _ _

theorem avg_sub (hF : BM F) (hG : BM G) (x : Pt K b → Z) :
    avg P i (fun x => F x - G x) x = avg P i F x - avg P i G x := by
  unfold avg
  exact integral_sub (hF.comp (measurable_update x)).integrable (hG.comp (measurable_update x)).integrable

theorem avg_free (hF : Free i F) (x : Pt K b → Z) : avg P i F x = F x := by
  unfold avg; simp [hF x]

theorem int_zero (hF : BM F) (hG : BM G) (h1 : Free i F) (h2 : ∀ x, avg P i G x = 0) :
    ∫ x, F x * G x ∂sampleLaw K b P = 0 := by
  rw [← int_avg (i := i) (hF.mul hG)]
  simp only [avg_mul h1, h2, mul_zero, integral_zero]

omit [IsProbabilityMeasure P] in
theorem free_cav (h : j ∈ S) : Free j (cav P S F) := fun x z => by
  unfold cav; simp only [mix_update_left h]

omit [IsProbabilityMeasure P] in
theorem cav_out {S' : Finset (Pt K b)} (h : S ⊆ S') (x y : Pt K b → Z) : cav P S' F (mix S x y) = cav P S' F x := by
  unfold cav; simp only [mix_mix h]

theorem cav_avg (hF : BM F) (h : j ∈ S) (x : Pt K b → Z) : cav P S (avg P j F) x = cav P S F x := by
  have h1 : BM fun y => F (mix S x y) :=
    hF.comp ((measurable_mix S).comp (measurable_const.prodMk measurable_id))
  have h2 := int_avg (P := P) (i := j) h1
  unfold cav
  rw [← h2]
  unfold avg
  simp only [mix_update_right h]

theorem avg_cav (hF : BM F) (x : Pt K b → Z) (h : j ∉ S) : avg P j (cav P S F) x = cav P (insert j S) F x := by
  rw [← cav_avg hF (Finset.mem_insert_self j S)]
  unfold avg cav
  simp only [mix_update_left' h, update_mix_insert]
  refine integral_integral_swap ?_
  have hm : Measurable fun r : Z × (Pt K b → Z) => Function.update (mix S x r.2) j r.1 :=
    (measurable_update' (a := j)).comp
      (((measurable_mix S).comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
  exact (hF.comp hm).integrable

theorem int_cav (hF : BM F) (hH : BM H) (h : ∀ x y, H (mix S x y) = H x) :
    ∫ x, F x * H x ∂sampleLaw K b P = ∫ x, cav P S F x * H x ∂sampleLaw K b P := by
  have hm := mp_mix (K := K) (b := b) P S
  conv_lhs => rw [← hm.map_eq]
  rw [integral_map hm.measurable.aemeasurable (hF.mul hH).1.aestronglyMeasurable,
    integral_prod _ ((hF.mul hH).comp hm.measurable).integrable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [h]
  exact integral_mul_const _ _

variable (P) in
/-- `E[F(mix A x y) G(mix S x y)]`. -/
noncomputable def br (A S : Finset (Pt K b)) (F G : (Pt K b → Z) → ℝ) : ℝ :=
  ∫ p : (Pt K b → Z) × (Pt K b → Z), F (mix A p.1 p.2) * G (mix S p.1 p.2)
    ∂((sampleLaw K b P).prod (sampleLaw K b P))

theorem br_bm (hF : BM F) (hG : BM G) :
    BM fun p : (Pt K b → Z) × (Pt K b → Z) => F (mix A p.1 p.2) * G (mix S p.1 p.2) :=
  (hF.comp (measurable_mix A)).mul (hG.comp (measurable_mix S))

omit [IsProbabilityMeasure P] in
theorem br_comm : br P A S F G = br P S A G F := by
  unfold br; simp only [mul_comm]

theorem br_sub_left {F' : (Pt K b → Z) → ℝ} (hF : BM F) (hF' : BM F') (hG : BM G) :
    br P A S (fun x => F x - F' x) G = br P A S F G - br P A S F' G := by
  unfold br
  rw [← integral_sub (br_bm hF hG).integrable (br_bm hF' hG).integrable]
  simp only [sub_mul]

theorem br_sub_right {G' : (Pt K b → Z) → ℝ} (hF : BM F) (hG : BM G) (hG' : BM G') :
    br P A S F (fun x => G x - G' x) = br P A S F G - br P A S F G' := by
  rw [br_comm, br_sub_left hG hG' hF, br_comm (F := G), br_comm (F := G')]

theorem int_marg (c : Prop) [Decidable c] (g : Z → ℝ) :
    ∫ w : Z × Z, g (if c then w.2 else w.1) ∂(P.prod P) = ∫ ζ, g ζ ∂P := by
  by_cases h : c
  · simp only [h, ite_true]; rw [integral_fun_snd]; simp
  · simp only [h, ite_false]; rw [integral_fun_fst]; simp

theorem br_free (hF : BM F) (hG : BM G) (h : Free q F) :
    br P A S F G = ∫ p : (Pt K b → Z) × (Pt K b → Z), F (mix A p.1 p.2) * avg P q G (mix S p.1 p.2)
      ∂((sampleLaw K b P).prod (sampleLaw K b P)) := by
  unfold br
  rw [int_up P q (br_bm hF hG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [mix_update, h _ _]
  rw [integral_const_mul]
  congr 1
  exact int_marg (q ∈ S) fun ζ => G (Function.update (mix S p.1 p.2) q ζ)

omit [MeasurableSpace Z] in
theorem free_mix (h : Free q F) (x y : Pt K b → Z) : F (mix (insert q A) x y) = F (mix A x y) := by
  rw [← h (mix (insert q A) x y) (x q), update_mix_insert, h]

theorem br_free_left (hF : BM F) (hG : BM G) (h : Free q F) : br P A S F G = br P A (insert q S) F G := by
  have e : ∀ x y : Pt K b → Z, avg P q G (mix (insert q S) x y) = avg P q G (mix S x y) :=
    fun x y => free_mix free_avg x y
  rw [br_free hF hG h, br_free hF hG h]
  simp only [e]

omit [IsProbabilityMeasure P] in
theorem br_free_right (h : Free q G) : br P A S F G = br P A (insert q S) F G := by
  unfold br
  simp only [free_mix h]

theorem br_zero (hF : BM F) (hG : BM G) (h : Free q F) (h2 : ∀ x, avg P q G x = 0) : br P A S F G = 0 := by
  rw [br_free hF hG h]; simp only [h2, mul_zero, integral_zero]

theorem br_indep (hF : BM F) (hG : BM G) (h1 : q ∈ A) (h2 : q ∉ S) :
    br P A S F G = ∫ p : (Pt K b → Z) × (Pt K b → Z), avg P q F (mix A p.1 p.2) * avg P q G (mix S p.1 p.2)
      ∂((sampleLaw K b P).prod (sampleLaw K b P)) := by
  unfold br
  rw [int_up P q (br_bm hF hG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [mix_update, h1, h2, ite_true, ite_false]
  have h := integral_prod_mul (μ := P) (ν := P) (fun u => G (Function.update (mix S p.1 p.2) q u))
    (fun v => F (Function.update (mix A p.1 p.2) q v))
  unfold avg
  rw [mul_comm (∫ ζ, F _ ∂P), ← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm _ _)

theorem br_ghost_left (hF : BM F) (hG : BM G) (hS : i ∉ S) :
    br P A S (avg P i F) G = br P (insert i A) S F G := by
  rw [br_free (bm_avg hF) hG free_avg, br_indep hF hG (Finset.mem_insert_self i A) hS]
  have e : ∀ x y : Pt K b → Z, avg P i F (mix (insert i A) x y) = avg P i F (mix A x y) :=
    fun x y => free_mix free_avg x y
  simp only [e]

theorem br_ghost_right (hF : BM F) (hG : BM G) (hA : j ∉ A) :
    br P A S F (avg P j G) = br P A (insert j S) F G := by
  rw [br_comm, br_ghost_left hG hF hA, br_comm]

theorem br_cav (hF : BM F) (hG : BM G) :
    br P ∅ S F G = ∫ x, F x * cav P S G x ∂sampleLaw K b P := by
  unfold br
  rw [integral_prod _ (br_bm hF hG).integrable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mix_empty]
  exact integral_const_mul _ _

theorem br_cav' (hF : BM F) (hG : BM G) :
    br P ∅ S F G = ∫ x, cav P S F x * cav P S G x ∂sampleLaw K b P := by
  rw [br_cav hF hG]
  exact int_cav hF (bm_cav hG) fun x y => cav_out (Finset.Subset.refl S) x y

omit [IsProbabilityMeasure P] in
theorem br_tele {τ : ℝ} (W : Finset (Pt K b))
    (h : ∀ q ∈ W, ∀ S ⊆ W, q ∉ S → |br P ∅ S F G - br P ∅ (insert q S) F G| ≤ τ) :
    ∀ S ⊆ W, |br P ∅ ∅ F G - br P ∅ S F G| ≤ S.card * τ := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert q S hq ih =>
    intro hS
    have hSW : S ⊆ W := fun p hp => hS (Finset.mem_insert_of_mem hp)
    have h1 := ih hSW
    have h2 := h q (hS (Finset.mem_insert_self q S)) S hSW hq
    rw [Finset.card_insert_of_notMem hq]
    push_cast
    calc |br P ∅ ∅ F G - br P ∅ (insert q S) F G|
        = |(br P ∅ ∅ F G - br P ∅ S F G) + (br P ∅ S F G - br P ∅ (insert q S) F G)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ S.card * τ + τ := add_le_add h1 h2
      _ = _ := by ring

end Mix

section CV
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)

theorem free_J {p j : Pt K b} {B : Finset (Pt K b)} (hjp : j ≠ p) (h : j.1 = p.1 ∨ j ∈ B) :
    Free j fun x => A.J P x p B := fun x z => A.J_update P x p B j z hjp h

theorem Free.sub' {Z : Type u} {K b : ℕ} {F G : (Pt K b → Z) → ℝ} {i : Pt K b} (h1 : Free i F) (h2 : Free i G) :
    Free i fun x => F x - G x := fun x z => by simp only [h1 x z, h2 x z]

include hM

theorem avg_J (p : Pt K b) (B : Finset (Pt K b)) (x : Pt K b → Z) : avg P p (fun x => A.J P x p B) x = 0 := by
  unfold avg
  simp only [A.J_update_self P]
  rw [integral_sub (A.bm_phi hM x p.1 B).integrable (integrable_const _)]
  simp [CVArray.risk]

theorem avg_dJ (p j : Pt K b) (B : Finset (Pt K b)) (x : Pt K b → Z) :
    avg P p (fun x => A.dJ P x p j B) x = 0 := by
  unfold CVArray.dJ
  rw [avg_sub (A.bm_J P hM p B) (A.bm_J P hM p _), avg_J A P hM, avg_J A P hM, sub_zero]

/-- Expectation of the product of second differences under partial resampling. -/
noncomputable def pairT (i j q : Pt K b) (S : Finset (Pt K b)) : ℝ :=
  br P ∅ S (fun x => A.ddJ P x i q j ∅) (fun x => A.ddJ P x j q i ∅)

theorem br_step {i j q : Pt K b} (hij : i ≠ j) (hqi : q ≠ i) (hqj : q ≠ j) (S : Finset (Pt K b)) :
    br P ∅ S (fun x => A.J P x i ∅) (fun x => A.J P x j ∅)
        - br P ∅ (insert q S) (fun x => A.J P x i ∅) (fun x => A.J P x j ∅)
      = pairT A P i j q S - pairT A P i j q (insert q S) := by
  have bJ := fun p B => A.bm_J P hM p B
  have bd := fun p r B => A.bm_dJ P hM p r B
  have s1 : ∀ S : Finset (Pt K b), br P ∅ S (fun x => A.J P x i ∅) (fun x => A.J P x j ∅)
      - br P ∅ (insert q S) (fun x => A.J P x i ∅) (fun x => A.J P x j ∅)
      = br P ∅ S (fun x => A.dJ P x i q ∅) (fun x => A.dJ P x j q ∅)
        - br P ∅ (insert q S) (fun x => A.dJ P x i q ∅) (fun x => A.dJ P x j q ∅) := by
    intro S
    have f1 : Free q fun x => A.J P x i (insert q ∅) := free_J A P hqi (Or.inr (Finset.mem_insert_self _ _))
    have f2 : Free q fun x => A.J P x j (insert q ∅) := free_J A P hqj (Or.inr (Finset.mem_insert_self _ _))
    have e1 := br_free_left (P := P) (A := ∅) (S := S) (bJ i (insert q ∅)) (bJ j ∅) f1
    have e2 := br_free_right (P := P) (A := ∅) (S := S) (F := fun x => A.dJ P x i q ∅) f2
    have l1 : ∀ S : Finset (Pt K b), br P ∅ S (fun x => A.dJ P x i q ∅) (fun x => A.J P x j ∅)
        = br P ∅ S (fun x => A.J P x i ∅) (fun x => A.J P x j ∅)
          - br P ∅ S (fun x => A.J P x i (insert q ∅)) (fun x => A.J P x j ∅) :=
      fun S => br_sub_left (bJ i ∅) (bJ i _) (bJ j ∅)
    have l2 : ∀ S : Finset (Pt K b), br P ∅ S (fun x => A.dJ P x i q ∅) (fun x => A.dJ P x j q ∅)
        = br P ∅ S (fun x => A.dJ P x i q ∅) (fun x => A.J P x j ∅)
          - br P ∅ S (fun x => A.dJ P x i q ∅) (fun x => A.J P x j (insert q ∅)) :=
      fun S => br_sub_right (bd i q ∅) (bJ j ∅) (bJ j _)
    rw [l2, l2, l1, l1]
    linarith
  have s2 : ∀ S : Finset (Pt K b), br P ∅ S (fun x => A.dJ P x i q ∅) (fun x => A.dJ P x j q ∅)
      = pairT A P i j q S := by
    intro S
    have f1 : Free j fun x => A.dJ P x i q (insert j ∅) :=
      Free.sub' (free_J A P hij.symm (Or.inr (Finset.mem_insert_self _ _)))
        (free_J A P hij.symm (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have f2 : Free i fun x => A.dJ P x j q (insert i ∅) :=
      Free.sub' (free_J A P hij (Or.inr (Finset.mem_insert_self _ _)))
        (free_J A P hij (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have z1 := br_zero (P := P) (A := ∅) (S := S) (bd i q (insert j ∅)) (bd j q ∅) f1 (avg_dJ A P hM j q ∅)
    have g1 : (fun x => A.ddJ P x i q j ∅) = fun x => A.dJ P x i q ∅ - A.dJ P x i q (insert j ∅) := by
      funext x; unfold CVArray.ddJ CVArray.dJ; ring
    have g2 : (fun x => A.ddJ P x j q i ∅) = fun x => A.dJ P x j q ∅ - A.dJ P x j q (insert i ∅) := by
      funext x; unfold CVArray.ddJ CVArray.dJ; ring
    have c1 : ∀ x, avg P i (fun x => A.ddJ P x i q j ∅) x = 0 := by
      intro x
      rw [g1, avg_sub (bd i q ∅) (bd i q _), avg_dJ A P hM, avg_dJ A P hM, sub_zero]
    have z2 := br_zero (P := P) (A := S) (S := ∅) (bd j q (insert i ∅)) (A.bm_ddJ P hM i q j ∅) f2 c1
    rw [br_comm] at z2
    unfold pairT
    conv_rhs => rw [g2]
    rw [br_sub_right (A.bm_ddJ P hM i q j ∅) (bd j q ∅) (bd j q _), z2, sub_zero, g1,
      br_sub_left (bd i q ∅) (bd i q _) (bd j q ∅), z1, sub_zero]
  rw [s1, s2, s2]

/-- All points other than `i` and `j`. -/
def others (i j : Pt K b) : Finset (Pt K b) := (univ.erase i).erase j

omit hM in
theorem not_others_left (i j : Pt K b) : i ∉ others i j := by simp [others]
omit hM in
theorem not_others_right (i j : Pt K b) : j ∉ others i j := by simp [others]
omit hM in
theorem insert_others {i j : Pt K b} (h : i ≠ j) : insert j (others i j) = univ.erase i := by
  unfold others; exact Finset.insert_erase (by simp [h.symm])
omit hM in
theorem mem_others {i j q : Pt K b} : q ∈ others i j ↔ q ≠ j ∧ q ≠ i := by simp [others]

/-- `P_ij = E[J_i | z_i, z_j] - E[J_i | z_i]`. -/
noncomputable def Pij (i j : Pt K b) (x : Pt K b → Z) : ℝ :=
  cav P (others i j) (fun x => A.J P x i ∅) x - cav P (univ.erase i) (fun x => A.J P x i ∅) x

theorem bm_Pij (i j : Pt K b) : BM (Pij A P i j) := (bm_cav (A.bm_J P hM i ∅)).sub (bm_cav (A.bm_J P hM i ∅))

omit [IsProbabilityMeasure P] hM in
theorem free_Pij {i j r : Pt K b} (hri : r ≠ i) (hrj : r ≠ j) : Free r (Pij A P i j) :=
  Free.sub' (free_cav (mem_others.2 ⟨hrj, hri⟩)) (free_cav (by simp [hri]))

theorem avg_Pij {i j : Pt K b} (hij : i ≠ j) (x : Pt K b → Z) : avg P j (Pij A P i j) x = 0 := by
  have b1 := A.bm_J P hM i ∅
  unfold Pij
  rw [avg_sub (bm_cav b1) (bm_cav b1), avg_cav b1 x (not_others_right i j), insert_others hij,
    avg_free (free_cav (by simp [hij.symm]))]
  exact sub_self _

theorem int_J_Pij {i j : Pt K b} (hij : i ≠ j) :
    ∫ x, A.J P x i ∅ * Pij A P i j x ∂sampleLaw K b P = ∫ x, Pij A P i j x ^ 2 ∂sampleLaw K b P := by
  have b1 := A.bm_J P hM i ∅
  have bP := bm_Pij A P hM i j
  have bA : BM (cav P (univ.erase i) (fun x => A.J P x i ∅)) := bm_cav b1
  have hsub : others i j ⊆ univ.erase i := Finset.erase_subset _ _
  have h1 := int_cav (P := P) (S := others i j) b1 bP fun x y => by
    unfold Pij; rw [cav_out (Finset.Subset.refl _), cav_out hsub]
  have h2 : ∫ x, cav P (univ.erase i) (fun x => A.J P x i ∅) x * Pij A P i j x ∂sampleLaw K b P = 0 :=
    int_zero (i := j) bA bP (free_cav (by simp [hij.symm])) (avg_Pij A P hM hij)
  have h3 : ∀ x, cav P (others i j) (fun x => A.J P x i ∅) x * Pij A P i j x
      = Pij A P i j x ^ 2 + cav P (univ.erase i) (fun x => A.J P x i ∅) x * Pij A P i j x := by
    intro x; unfold Pij; ring
  rw [h1]
  simp only [h3]
  rw [integral_add (bP.pow 2).integrable (bA.mul bP).integrable, h2, add_zero]

theorem bessel (i : Pt K b) (T : Finset (Pt K b)) (hT : i ∉ T) :
    ∑ j ∈ T, ∫ x, Pij A P i j x ^ 2 ∂sampleLaw K b P ≤ ∫ x, A.J P x i ∅ ^ 2 ∂sampleLaw K b P := by
  have b1 := A.bm_J P hM i ∅
  have bP := fun j => bm_Pij A P hM i j
  have bS : BM fun x => ∑ j ∈ T, Pij A P i j x := BM.sum _ fun j _ => bP j
  have hne : ∀ j ∈ T, i ≠ j := fun j hj e => hT (e ▸ hj)
  have h0 : 0 ≤ ∫ x, (A.J P x i ∅ - ∑ j ∈ T, Pij A P i j x) ^ 2 ∂sampleLaw K b P :=
    integral_nonneg fun x => sq_nonneg _
  have h1 : ∀ x, (A.J P x i ∅ - ∑ j ∈ T, Pij A P i j x) ^ 2
      = A.J P x i ∅ ^ 2 - 2 * (∑ j ∈ T, A.J P x i ∅ * Pij A P i j x) + (∑ j ∈ T, Pij A P i j x) ^ 2 := by
    intro x; rw [← Finset.mul_sum]; ring
  have bX : BM fun x => ∑ j ∈ T, A.J P x i ∅ * Pij A P i j x := BM.sum _ fun j _ => b1.mul (bP j)
  have h2 : ∫ x, (∑ j ∈ T, Pij A P i j x) ^ 2 ∂sampleLaw K b P
      = ∑ j ∈ T, ∫ x, Pij A P i j x ^ 2 ∂sampleLaw K b P := by
    refine integral_sq_sum_orth T (fun j _ => bP j) fun j hj j' hj' hjj => ?_
    have := int_zero (P := P) (i := j') (bP j) (bP j') (free_Pij A P (hne j' hj').symm (Ne.symm hjj))
      (avg_Pij A P hM (hne j' hj'))
    exact this
  have h3 : ∫ x, (∑ j ∈ T, A.J P x i ∅ * Pij A P i j x) ∂sampleLaw K b P
      = ∑ j ∈ T, ∫ x, Pij A P i j x ^ 2 ∂sampleLaw K b P := by
    rw [integral_finsetSum _ fun j _ => (b1.mul (bP j)).integrable]
    exact Finset.sum_congr rfl fun j hj => int_J_Pij A P hM (hne j hj)
  simp only [h1] at h0
  rw [integral_add ((b1.pow 2).sub (bX.const_mul 2)).integrable (bS.pow 2).integrable,
    integral_sub (b1.pow 2).integrable (bX.const_mul 2).integrable, integral_const_mul, h2, h3] at h0
  linarith

theorem br_others {i j : Pt K b} (hij : i ≠ j) :
    br P ∅ (others i j) (fun x => A.J P x i ∅) (fun x => A.J P x j ∅)
      = ∫ x, Pij A P i j x * Pij A P j i x ∂sampleLaw K b P := by
  have bi := A.bm_J P hM i ∅
  have bj := A.bm_J P hM j ∅
  have hoo : others j i = others i j := by ext q; simp [mem_others, and_comm]
  have bAi : BM (cav P (univ.erase i) (fun x => A.J P x i ∅)) := bm_cav bi
  have bAj : BM (cav P (univ.erase j) (fun x => A.J P x j ∅)) := bm_cav bj
  have bCi : BM (cav P (others i j) (fun x => A.J P x i ∅)) := bm_cav bi
  have bCj : BM (cav P (others i j) (fun x => A.J P x j ∅)) := bm_cav bj
  have fAi : Free j (cav P (univ.erase i) (fun x => A.J P x i ∅)) := free_cav (by simp [hij.symm])
  have fAj : Free i (cav P (univ.erase j) (fun x => A.J P x j ∅)) := free_cav (by simp [hij])
  have z1 : ∫ x, cav P (univ.erase i) (fun x => A.J P x i ∅) x * Pij A P j i x ∂sampleLaw K b P
      = - ∫ x, cav P (univ.erase i) (fun x => A.J P x i ∅) x * cav P (univ.erase j) (fun x => A.J P x j ∅) x
          ∂sampleLaw K b P + ∫ x, cav P (univ.erase i) (fun x => A.J P x i ∅) x
            * cav P (others i j) (fun x => A.J P x j ∅) x ∂sampleLaw K b P := by
    rw [← integral_neg, ← integral_add (bAi.mul bAj).neg.integrable (bAi.mul bCj).integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pij, hoo]; ring
  have cj : ∀ x, avg P j (cav P (others i j) (fun x => A.J P x j ∅)) x = 0 := by
    intro x
    rw [avg_cav bj x (not_others_right i j), insert_others hij,
      ← cav_avg bj (S := univ.erase i) (j := j) (by simp [hij.symm])]
    unfold cav; simp only [avg_J A P hM, integral_zero]
  have ci : ∀ x, avg P i (cav P (others i j) (fun x => A.J P x i ∅)) x = 0 := by
    intro x
    have := avg_cav (P := P) (S := others j i) (j := i) bi x (not_others_right j i)
    rw [hoo] at this
    rw [this, ← hoo, insert_others hij.symm, ← cav_avg bi (S := univ.erase j) (j := i) (by simp [hij])]
    unfold cav; simp only [avg_J A P hM, integral_zero]
  have w1 : ∫ x, cav P (univ.erase i) (fun x => A.J P x i ∅) x * cav P (others i j) (fun x => A.J P x j ∅) x
      ∂sampleLaw K b P = 0 := int_zero (i := j) bAi bCj fAi cj
  have w2 : ∫ x, cav P (univ.erase j) (fun x => A.J P x j ∅) x * cav P (others i j) (fun x => A.J P x i ∅) x
      ∂sampleLaw K b P = 0 := int_zero (i := i) bAj bCi fAj ci
  have cAj : ∀ x, avg P j (cav P (univ.erase j) (fun x => A.J P x j ∅)) x = 0 := by
    intro x
    rw [avg_cav bj x (by simp), ← cav_avg bj (S := insert j (univ.erase j)) (j := j) (by simp)]
    unfold cav; simp only [avg_J A P hM, integral_zero]
  have w3 : ∫ x, cav P (univ.erase i) (fun x => A.J P x i ∅) x * cav P (univ.erase j) (fun x => A.J P x j ∅) x
      ∂sampleLaw K b P = 0 := int_zero (i := j) bAi bAj fAi cAj
  have e : ∀ x, Pij A P i j x * Pij A P j i x
      = cav P (others i j) (fun x => A.J P x i ∅) x * cav P (others i j) (fun x => A.J P x j ∅) x
        - (cav P (univ.erase j) (fun x => A.J P x j ∅) x * cav P (others i j) (fun x => A.J P x i ∅) x
          + cav P (univ.erase i) (fun x => A.J P x i ∅) x * Pij A P j i x) := by
    intro x; simp only [Pij, hoo]; ring
  rw [br_cav' bi bj]
  simp only [e]
  rw [integral_sub (bCi.mul bCj).integrable ((bAj.mul bCi).add (bAi.mul (bm_Pij A P hM j i))).integrable,
    integral_add (bAj.mul bCi).integrable (bAi.mul (bm_Pij A P hM j i)).integrable, w2, z1, w1, w3]
  ring

theorem pair_le {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ i j q : Pt K b, i.1 ≠ j.1 → q ≠ i → q ≠ j → ∀ S : Finset (Pt K b), i ∉ S → j ∉ S →
      |pairT A P i j q S| ≤ τ) {i j : Pt K b} (hij : i.1 ≠ j.1) :
    ∫ x, A.J P x i ∅ * A.J P x j ∅ ∂sampleLaw K b P
      ≤ (∫ x, Pij A P i j x ^ 2 ∂sampleLaw K b P + ∫ x, Pij A P j i x ^ 2 ∂sampleLaw K b P) / 2
        + 2 * ((K : ℝ) * b) * τ := by
  have hne : i ≠ j := fun e => hij (congrArg Prod.fst e)
  have bi := A.bm_J P hM i ∅
  have bj := A.bm_J P hM j ∅
  have h0 : ∫ x, A.J P x i ∅ * A.J P x j ∅ ∂sampleLaw K b P
      = br P ∅ ∅ (fun x => A.J P x i ∅) (fun x => A.J P x j ∅) := by
    rw [br_cav bi bj]
    unfold cav
    simp only [mix_empty]
    simp
  have h1 := br_tele (P := P) (F := fun x => A.J P x i ∅) (G := fun x => A.J P x j ∅) (τ := 2 * τ) (others i j)
    (fun q hq S hS hqS => by
      obtain ⟨hqj, hqi⟩ := mem_others.1 hq
      rw [br_step A P hM hne hqi hqj S]
      have hi : i ∉ S := fun hh => not_others_left i j (hS hh)
      have hj : j ∉ S := fun hh => not_others_right i j (hS hh)
      have a1 := h i j q hij hqi hqj S hi hj
      have a2 := h i j q hij hqi hqj (insert q S) (by simp [Ne.symm hqi, hi]) (by simp [Ne.symm hqj, hj])
      refine (abs_sub _ _).trans ?_
      linarith) (others i j) (Finset.Subset.refl _)
  rw [br_others A P hM hne, ← h0] at h1
  have hc : ((others i j).card : ℝ) ≤ (K : ℝ) * b := by
    have : (others i j).card ≤ (univ : Finset (Pt K b)).card := Finset.card_le_card (Finset.subset_univ _)
    have h2 : (univ : Finset (Pt K b)).card = K * b := by simp [Pt]
    rw [h2] at this
    exact_mod_cast this
  have h2 : ∫ x, Pij A P i j x * Pij A P j i x ∂sampleLaw K b P
      ≤ (∫ x, Pij A P i j x ^ 2 ∂sampleLaw K b P + ∫ x, Pij A P j i x ^ 2 ∂sampleLaw K b P) / 2 := by
    have b1 := bm_Pij A P hM i j
    have b2 := bm_Pij A P hM j i
    rw [← integral_add (b1.pow 2).integrable (b2.pow 2).integrable, ← integral_div]
    refine integral_mono (b1.mul b2).integrable (((b1.pow 2).add (b2.pow 2)).div_const 2).integrable fun x => ?_
    simp only
    nlinarith [sq_nonneg (Pij A P i j x - Pij A P j i x)]
  have h3 := (abs_le.1 h1).2
  have h4 : ((others i j).card : ℝ) * (2 * τ) ≤ ((K : ℝ) * b) * (2 * τ) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  linarith

theorem Cn_le_of_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ i j q : Pt K b, i.1 ≠ j.1 → q ≠ i → q ≠ j → ∀ S : Finset (Pt K b), i ∉ S → j ∉ S →
      |pairT A P i j q S| ≤ τ) :
    A.Cn P ≤ A.Dn P + 2 * ((K : ℝ) * b) ^ 2 * τ := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hn : (0 : ℝ) < (K : ℝ) * b := mul_pos hKr hbr
  have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  set μ := sampleLaw K b P with hμ
  have e1 : ∀ p q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else ∫ x, A.dJ P x p q ∅ * A.dJ P x q p ∅ ∂μ)
      ≤ ((if p.1 = q.1 then (0 : ℝ) else ∫ x, Pij A P p q x ^ 2 ∂μ)
        + (if q.1 = p.1 then (0 : ℝ) else ∫ x, Pij A P q p x ^ 2 ∂μ)) / 2 + 2 * ((K : ℝ) * b) * τ := by
    intro p q
    by_cases hpq : p.1 = q.1
    · simp only [hpq, ite_true]
      have : 0 ≤ 2 * ((K : ℝ) * b) * τ := by positivity
      simpa using this
    · simp only [hpq, Ne.symm hpq, ite_false]
      rw [hμ, ← A.integral_J_mul_diff P hM hpq]
      exact pair_le A P hM hτ h hpq
  have e2 : ∑ p : Pt K b, ∑ q : Pt K b,
      (((if p.1 = q.1 then (0 : ℝ) else ∫ x, Pij A P p q x ^ 2 ∂μ)
        + (if q.1 = p.1 then (0 : ℝ) else ∫ x, Pij A P q p x ^ 2 ∂μ)) / 2 + 2 * ((K : ℝ) * b) * τ)
      = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then (0 : ℝ) else ∫ x, Pij A P p q x ^ 2 ∂μ)
        + ((K : ℝ) * b) ^ 2 * (2 * ((K : ℝ) * b) * τ) := by
    have s1 : ∑ p : Pt K b, ∑ q : Pt K b, (if q.1 = p.1 then (0 : ℝ) else ∫ x, Pij A P q p x ^ 2 ∂μ)
        = ∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then (0 : ℝ) else ∫ x, Pij A P p q x ^ 2 ∂μ :=
      Finset.sum_comm
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, s1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    ring
  have e3 : ∀ p : Pt K b, (∑ q : Pt K b, if p.1 = q.1 then (0 : ℝ) else ∫ x, Pij A P p q x ^ 2 ∂μ)
      ≤ ∫ x, A.condVar P x p.1 ∅ ∂μ := by
    intro p
    have h1 := bessel A P hM p (univ.filter fun q : Pt K b => ¬ p.1 = q.1) (by simp)
    rw [A.integral_J_sq P hM p ∅, Finset.sum_filter] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) h1
    by_cases hpq : p.1 = q.1 <;> simp [hpq, hμ]
  have e4 : ∑ p : Pt K b, ∫ x, A.condVar P x p.1 ∅ ∂μ = ((K : ℝ) * b) * A.Dn P := by
    unfold CVArray.Dn
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hμ]
    rw [← Finset.mul_sum]
    field_simp
  rw [A.Cn_eq P hM, div_le_iff₀ hn]
  calc _ ≤ _ := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => e1 p q
    _ = _ := e2
    _ ≤ ((K : ℝ) * b) * A.Dn P + ((K : ℝ) * b) ^ 2 * (2 * ((K : ℝ) * b) * τ) := by
        refine add_le_add_left ?_ _ |>.trans (le_of_eq rfl)
        rw [← e4]
        exact Finset.sum_le_sum fun p _ => e3 p
    _ = _ := by ring

end CV
end NetPrice
