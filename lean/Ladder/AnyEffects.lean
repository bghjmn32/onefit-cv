import Ladder.AnyResample
/-! # What one fold does to the model scored on another

`smooth k l` is the centred loss of the model of fold `k` averaged over the observations of fold `l`; the rest, `U k l`, is the part
fold `l` is responsible for. For two held-out observations in different folds only the product of these mutual effects contributes
to the covariance (`J_cross`). -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder

/-- The observations of fold `k`. -/
def foldSet (K b : ℕ) (k : Fin K) : Finset (Pt K b) := univ.filter fun p => p.1 = k

lemma mem_foldSet {K b : ℕ} {k : Fin K} {p : Pt K b} : p ∈ foldSet K b k ↔ p.1 = k := by simp [foldSet]

namespace KFold
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b) (P : Measure Z) (ν : Measure Ω)

/-- Centred loss of the model scored on fold `k`, averaged over the observations of fold `l` it was trained on. -/
noncomputable def smooth (k l : Fin K) (x : Pt K b → Z) (ω : Ω) (z : Z) : ℝ :=
  ∫ y, A.cent P k (put (foldSet K b l) x y) ω z ∂dataLaw K b P

/-- First dropped term: the difference between the two models that neither of the two folds explains. -/
noncomputable def common (k l : Fin K) : ℝ :=
  ∫ q, (A.smooth P k l q.1 q.2.1 q.2.2 - A.smooth P l k q.1 q.2.1 q.2.2) ^ 2 ∂(dataLaw K b P).prod (ν.prod P)

/-- The effect of the observations of fold `l` on the held-out total of fold `k`. -/
noncomputable def infl (k l : Fin K) (x : Pt K b → Z) (ω : Ω) : ℝ :=
  ∑ i : Fin b, (A.J P x ω (k, i) - A.smooth P k l x ω (x (k, i)))

/-- Second dropped term: how far the effect of `l` on `k` is from the effect of `k` on `l`. -/
noncomputable def asym (k l : Fin K) : ℝ :=
  ∫ s, (A.infl P k l s.1 s.2 - A.infl P l k s.1 s.2) ^ 2 ∂(dataLaw K b P).prod ν

/-! ## Measurability, integrability, and what each function ignores -/

/-- The centred loss as one function of data, randomness and fresh observation. -/
noncomputable def F (k : Fin K) (q : (Pt K b → Z) × (Ω × Z)) : ℝ := A.cent P k q.1 q.2.1 q.2.2

/-- Its average over fold `l`. -/
noncomputable def M (k l : Fin K) : (Pt K b → Z) × (Ω × Z) → ℝ := avgOver P (foldSet K b l) (A.F P k)

/-- The part of the centred loss that fold `l` is responsible for. -/
noncomputable def U (k l : Fin K) (q : (Pt K b → Z) × (Ω × Z)) : ℝ := A.F P k q - A.M P k l q

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure P] in
lemma cent_mean (k : Fin K) (x : Pt K b → Z) (ω : Ω) [IsProbabilityMeasure P] : ∫ z, A.cent P k x ω z ∂P = 0 := by
  unfold cent
  by_cases h : Integrable (A.loss k x ω) P
  · rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul]; exact sub_self _
  · refine integral_undef fun h' => h ?_
    refine (h'.add (integrable_const (A.risk P k x ω))).congr (Filter.Eventually.of_forall fun z => ?_)
    show A.loss k x ω z - A.risk P k x ω + A.risk P k x ω = A.loss k x ω z
    ring

lemma measurable_risk (k : Fin K) : Measurable fun s : (Pt K b → Z) × Ω => A.risk P k s.1 s.2 := by
  have h : Measurable fun q : ((Pt K b → Z) × Ω) × Z => A.loss k q.1.1 q.1.2 q.2 :=
    (A.meas k).comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma measurable_F (k : Fin K) : Measurable (A.F P k) := by
  unfold F cent
  exact (A.meas k).sub ((A.measurable_risk P k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

lemma measurable_M (k l : Fin K) : Measurable (A.M P k l) := measurable_avgOver P _ (A.measurable_F P k)
lemma measurable_U (k l : Fin K) : Measurable (A.U P k l) := (A.measurable_F P k).sub (A.measurable_M P k l)

section Free
variable {P}
omit [IsProbabilityMeasure P]

lemma cent_blind (k : Fin K) {x x' : Pt K b → Z} (ω : Ω) (h : ∀ p : Pt K b, p.1 ≠ k → x p = x' p) :
    A.cent P k x ω = A.cent P k x' ω := by
  unfold cent risk; rw [A.blind k x x' ω h]

lemma F_free {k : Fin K} {p : Pt K b} (hp : p.1 = k) : Free p (A.F P k) := fun x z r z' => by
  show A.cent P k (Function.update x p z) r z' = A.cent P k x r z'
  rw [A.cent_blind k (x' := x) r fun q hq => Function.update_of_ne (fun e => hq (by rw [e]; exact hp)) _ _]

lemma F_put {k : Fin K} (x y : Pt K b → Z) (r : Ω × Z) : A.F P k (put (foldSet K b k) x y, r) = A.F P k (x, r) := by
  show A.cent P k (put (foldSet K b k) x y) r.1 r.2 = A.cent P k x r.1 r.2
  rw [A.cent_blind k (x' := x) r.1 fun q hq => put_not_mem (fun e => hq (mem_foldSet.1 e)) x y]

lemma M_blind {k l : Fin K} {x x' : Pt K b → Z} (h : ∀ p : Pt K b, p.1 ≠ k → p.1 ≠ l → x p = x' p) (r : Ω × Z) :
    A.M P k l (x, r) = A.M P k l (x', r) := by
  unfold M avgOver
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show A.cent P k (put (foldSet K b l) x y) r.1 r.2 = A.cent P k (put (foldSet K b l) x' y) r.1 r.2
  rw [A.cent_blind k (x' := put (foldSet K b l) x' y) r.1 fun q hq => ?_]
  by_cases hl : q.1 = l
  · rw [put_mem (mem_foldSet.2 hl), put_mem (mem_foldSet.2 hl)]
  · rw [put_not_mem (fun e => hl (mem_foldSet.1 e)), put_not_mem (fun e => hl (mem_foldSet.1 e))]
    exact h q hq hl

lemma M_free {k l : Fin K} {p : Pt K b} (hp : p.1 = k ∨ p.1 = l) : Free p (A.M P k l) := fun x z r z' =>
  A.M_blind (fun q hk hl => Function.update_of_ne (fun e => by subst e; exact hp.elim hk hl) _ _) _

lemma M_put {k l m : Fin K} (hm : m = k ∨ m = l) (x y : Pt K b → Z) (r : Ω × Z) :
    A.M P k l (put (foldSet K b m) x y, r) = A.M P k l (x, r) :=
  A.M_blind (fun q hk hl => put_not_mem (fun e => by
    have := mem_foldSet.1 e; subst this; exact hm.elim hk hl) x y) _

lemma U_free {k l : Fin K} {p : Pt K b} (hp : p.1 = k) : Free p (A.U P k l) := fun x z r z' => by
  unfold U; rw [A.F_free hp x z r z', A.M_free (Or.inl hp) x z r z']

lemma U_put {k l : Fin K} (x y : Pt K b → Z) (r : Ω × Z) : A.U P k l (put (foldSet K b k) x y, r) = A.U P k l (x, r) := by
  unfold U; rw [A.F_put, A.M_put (Or.inl rfl)]

end Free

variable {P ν}
variable (hA : A.SqInt P ν)
include hA

lemma memLp_loss (k : Fin K) :
    MemLp (fun q : (Pt K b → Z) × (Ω × Z) => A.loss k q.1 q.2.1 q.2.2) 2 ((dataLaw K b P).prod (ν.prod P)) :=
  (memLp_two_iff_integrable_sq (A.meas k).aestronglyMeasurable).2 (hA k)

lemma memLp_risk (k : Fin K) : MemLp (fun s : (Pt K b → Z) × Ω => A.risk P k s.1 s.2) 2 ((dataLaw K b P).prod ν) :=
  memLp_integral_right ((A.meas k).comp (mp_assoc (dataLaw K b P) ν P).measurable)
    ((A.memLp_loss hA k).comp_measurePreserving (mp_assoc (dataLaw K b P) ν P))

lemma memLp_F (k : Fin K) : MemLp (A.F P k) 2 ((dataLaw K b P).prod (ν.prod P)) := by
  have h : MemLp (fun q : (Pt K b → Z) × (Ω × Z) => A.risk P k q.1 q.2.1) 2 ((dataLaw K b P).prod (ν.prod P)) :=
    ((A.memLp_risk hA k).comp_measurePreserving measurePreserving_fst).comp_measurePreserving (mp_assoc' (dataLaw K b P) ν P)
  exact (A.memLp_loss hA k).sub h

lemma memLp_M (k l : Fin K) : MemLp (A.M P k l) 2 ((dataLaw K b P).prod (ν.prod P)) :=
  memLp_avgOver P (ν.prod P) _ (A.measurable_F P k) (A.memLp_F hA k)

lemma memLp_U (k l : Fin K) : MemLp (A.U P k l) 2 ((dataLaw K b P).prod (ν.prod P)) :=
  (A.memLp_F hA k).sub (A.memLp_M hA k l)

/-- For almost every data set the section in the fresh observation is integrable. -/
lemma section_int {φ : (Pt K b → Z) × (Ω × Z) → ℝ} (hφ : MemLp φ 2 ((dataLaw K b P).prod (ν.prod P))) :
    ∀ᵐ s ∂(dataLaw K b P).prod ν, Integrable (fun z => φ (s.1, (s.2, z))) P :=
  ((mp_assoc (dataLaw K b P) ν P).integrable_comp_of_integrable (hφ.integrable one_le_two)).prod_right_ae

lemma M_mean (k l : Fin K) : ∀ᵐ s ∂(dataLaw K b P).prod ν, ∫ z, A.M P k l (s.1, (s.2, z)) ∂P = 0 := by
  have h1 : MeasurePreserving
      (fun q : ((Pt K b → Z) × Ω) × (Z × (Pt K b → Z)) => (put (foldSet K b l) q.1.1 q.2.2, (q.1.2, q.2.1)))
      (((dataLaw K b P).prod ν).prod (P.prod (dataLaw K b P))) ((dataLaw K b P).prod (ν.prod P)) :=
    ((mp_putR P (ν.prod P) (foldSet K b l)).comp ((mp_assoc (dataLaw K b P) ν P).prod (MeasurePreserving.id (dataLaw K b P)))).comp
      (mp_assoc' ((dataLaw K b P).prod ν) P (dataLaw K b P))
  have h2 := h1.integrable_comp_of_integrable ((A.memLp_F hA k).integrable one_le_two)
  filter_upwards [h2.prod_right_ae] with s hs
  have h3 : ∫ z, A.M P k l (s.1, (s.2, z)) ∂P
      = ∫ y, ∫ z, A.F P k (put (foldSet K b l) s.1 y, (s.2, z)) ∂P ∂dataLaw K b P := integral_integral_swap hs
  rw [h3]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  exact A.cent_mean P k _ _

lemma U_mean (k l : Fin K) : ∀ᵐ s ∂(dataLaw K b P).prod ν, ∫ z, A.U P k l (s.1, (s.2, z)) ∂P = 0 := by
  filter_upwards [A.M_mean hA k l, A.section_int hA (A.memLp_F hA k), A.section_int hA (A.memLp_M hA k l)] with s h1 h2 h3
  unfold U
  rw [integral_sub h2 h3, h1, sub_zero]
  exact A.cent_mean P k _ _

lemma memLp_J (p : Pt K b) : MemLp (fun s : (Pt K b → Z) × Ω => A.J P s.1 s.2 p) 2 ((dataLaw K b P).prod ν) :=
  memLp_diag P ν (A.F_free rfl) (A.measurable_F P p.1) (A.memLp_F hA p.1)

/-! ## Two observations -/

/-- Two different observations of the same fold are uncorrelated. -/
lemma J_same {p q : Pt K b} (hpq : p ≠ q) (h : p.1 = q.1) :
    ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν = 0 := by
  refine orth_diag P ν (p := p) (φ := A.F P p.1) (H := fun s => A.J P s.1 s.2 q) (A.F_free rfl)
    (int_mul (A.memLp_J hA p) (A.memLp_J hA q)) (Filter.Eventually.of_forall fun s => A.cent_mean P p.1 _ _) fun x z r => ?_
  show A.F P q.1 (Function.update x p z, (r, Function.update x p z q)) = A.F P q.1 (x, (r, x q))
  rw [Function.update_of_ne (Ne.symm hpq), A.F_free h]

lemma J_sq (p : Pt K b) : ∫ s, A.J P s.1 s.2 p ^ 2 ∂(dataLaw K b P).prod ν
    = ∫ q, A.F P p.1 q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) :=
  integral_diag_sq P ν (A.F_free rfl) (A.measurable_F P p.1)

/-- For observations in different folds only the mutual effects matter. -/
lemma J_cross {p q : Pt K b} (h : p.1 ≠ q.1) :
    ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν
      = ∫ s, diag p (A.U P p.1 q.1) s * diag q (A.U P q.1 p.1) s ∂(dataLaw K b P).prod ν := by
  have hpq : p ≠ q := fun e => h (congrArg Prod.fst e)
  have mJp := A.memLp_J hA p
  have mJq := A.memLp_J hA q
  have mp' : MemLp (diag p (A.M P p.1 q.1)) 2 ((dataLaw K b P).prod ν) :=
    memLp_diag P ν (A.M_free (Or.inl rfl)) (A.measurable_M P _ _) (A.memLp_M hA _ _)
  have mq' : MemLp (diag q (A.M P q.1 p.1)) 2 ((dataLaw K b P).prod ν) :=
    memLp_diag P ν (A.M_free (Or.inl rfl)) (A.measurable_M P _ _) (A.memLp_M hA _ _)
  have fp : ∀ x z r, diag p (A.M P p.1 q.1) (Function.update x q z, r) = diag p (A.M P p.1 q.1) (x, r) := fun x z r => by
    unfold diag; simp only [Function.update_of_ne hpq]; exact A.M_free (Or.inr rfl) x z r _
  have fq : ∀ x z r, diag q (A.M P q.1 p.1) (Function.update x p z, r) = diag q (A.M P q.1 p.1) (x, r) := fun x z r => by
    unfold diag; simp only [Function.update_of_ne hpq.symm]; exact A.M_free (Or.inr rfl) x z r _
  have z1 : ∫ s, A.J P s.1 s.2 q * diag p (A.M P p.1 q.1) s ∂(dataLaw K b P).prod ν = 0 :=
    orth_diag P ν (p := q) (φ := A.F P q.1) (A.F_free rfl) (int_mul mJq mp')
      (Filter.Eventually.of_forall fun s => A.cent_mean P q.1 _ _) fp
  have z2 : ∫ s, A.J P s.1 s.2 p * diag q (A.M P q.1 p.1) s ∂(dataLaw K b P).prod ν = 0 :=
    orth_diag P ν (p := p) (φ := A.F P p.1) (A.F_free rfl) (int_mul mJp mq')
      (Filter.Eventually.of_forall fun s => A.cent_mean P p.1 _ _) fq
  have z3 : ∫ s, diag q (A.M P q.1 p.1) s * diag p (A.M P p.1 q.1) s ∂(dataLaw K b P).prod ν = 0 :=
    orth_diag P ν (p := q) (φ := A.M P q.1 p.1) (A.M_free (Or.inl rfl)) (int_mul mq' mp') (A.M_mean hA q.1 p.1) fp
  have e : ∀ s : (Pt K b → Z) × Ω, diag p (A.U P p.1 q.1) s * diag q (A.U P q.1 p.1) s
      = A.J P s.1 s.2 p * A.J P s.1 s.2 q - A.J P s.1 s.2 q * diag p (A.M P p.1 q.1) s
        - A.J P s.1 s.2 p * diag q (A.M P q.1 p.1) s + diag q (A.M P q.1 p.1) s * diag p (A.M P p.1 q.1) s := fun s => by
    have e1 : diag p (A.U P p.1 q.1) s = A.J P s.1 s.2 p - diag p (A.M P p.1 q.1) s := rfl
    have e2 : diag q (A.U P q.1 p.1) s = A.J P s.1 s.2 q - diag q (A.M P q.1 p.1) s := rfl
    rw [e1, e2]; ring
  simp only [e]
  rw [integral_comb4 (int_mul mJp mJq) (int_mul mJq mp') (int_mul mJp mq') (int_mul mq' mp'), z1, z2, z3]
  ring

end KFold
end Ladder
