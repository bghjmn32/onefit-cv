import Reciprocity.Rows
/-! # What one more fit reads

Score two models at rows that neither has seen. The sample variance of the differences of their losses is unbiased for the mean
squared difference of the two centred losses at a fresh row. For two models on `n` rows that share `c` rows this is
`2 (ov n n - ov n c)`; for a model and the same model with some of its rows removed it is at least `ov n n - ov n c`. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Reading
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {B : Finset ι}
  {F : (ι → Z) × (𝒰 × Z) → ℝ} {p q : ι}

/-- `F` is square integrable, does not depend on the rows in `B`, and has mean zero over the fresh row. -/
structure Unseen (P : Measure Z) (ν : Measure 𝒰) (B : Finset ι) (F : (ι → Z) × (𝒰 × Z) → ℝ) : Prop where
  meas : Measurable F
  sq : MemLp F 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P))
  mean : ∀ᵐ w : (ι → Z) × 𝒰 ∂(Measure.pi fun _ : ι => P).prod ν, ∫ z, F (w.1, (w.2, z)) ∂P = 0
  free : ∀ p ∈ B, ∀ x y w, F (Function.update x p y, w) = F (x, w)

/-- `F` with the row `p` of the sample in place of the fresh row. -/
def atRow (F : (ι → Z) × (𝒰 × Z) → ℝ) (p : ι) (w : (ι → Z) × 𝒰) : ℝ := F (w.1, (w.2, w.1 p))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma Unseen.self (hF : Unseen P ν B F) (hp : p ∈ B) (w : (ι → Z) × (𝒰 × Z)) :
    atRow F p (Function.update w.1 p w.2.2, w.2.1) = F w := by
  show F (Function.update w.1 p w.2.2, (w.2.1, Function.update w.1 p w.2.2 p)) = _
  rw [hF.free p hp, Function.update_self]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma Unseen.other (hF : Unseen P ν B F) (hp : p ∈ B) (hpq : q ≠ p) (w : (ι → Z) × (𝒰 × Z)) :
    atRow F q (Function.update w.1 p w.2.2, w.2.1) = atRow F q (w.1, w.2.1) := by
  show F (Function.update w.1 p w.2.2, (w.2.1, Function.update w.1 p w.2.2 q)) = _
  rw [hF.free p hp, Function.update_of_ne hpq]; rfl

lemma Unseen.atRow_sq (hF : Unseen P ν B F) (hp : p ∈ B) :
    MemLp (atRow F p) 2 ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w, atRow F p w ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν = ∫ w, F w ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  have m : Measurable (atRow F p) :=
    hF.meas.comp (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_fst)))
  have m2 : MemLp (atRow F p) 2 ((Measure.pi fun _ : ι => P).prod ν) :=
    Ladder.mp_memLp (mp_upd p) m (by simp only [hF.self hp]; exact hF.sq)
  refine ⟨m2, ?_⟩
  rw [← Ladder.mp_integral (mp_upd p) m2.integrable_sq.aestronglyMeasurable]
  simp only [hF.self hp]

lemma Unseen.orth (hF : Unseen P ν B F) (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q) :
    ∫ w, atRow F p w * atRow F q w ∂(Measure.pi fun _ : ι => P).prod ν = 0 := by
  have I := Ladder.int_mul (hF.atRow_sq hp).1 (hF.atRow_sq hq).1
  have I' : Integrable (fun w : (ι → Z) × (𝒰 × Z) => F w * atRow F q (w.1, w.2.1)) ((Measure.pi fun _ : ι => P).prod (ν.prod P)) :=
    ((mp_upd (P := P) (ν := ν) p).integrable_comp_of_integrable I).congr
      (Filter.Eventually.of_forall fun w => by
        show atRow F p _ * atRow F q _ = _
        rw [hF.self hp, hF.other hp hpq.symm])
  rw [← Ladder.mp_integral (mp_upd p) I.aestronglyMeasurable]
  simp only [hF.self hp, hF.other hp hpq.symm]
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P
  have I2 : Integrable (fun w : ((ι → Z) × 𝒰) × Z => F (w.1.1, (w.1.2, w.2)) * atRow F q w.1)
      (((Measure.pi fun _ : ι => P).prod ν).prod P) := a.integrable_comp_of_integrable I'
  rw [← Ladder.mp_integral a I'.aestronglyMeasurable]
  refine (integral_prod _ I2).trans (integral_eq_zero_of_ae ?_)
  filter_upwards [hF.mean] with w hw
  show ∫ z, F (w.1, (w.2, z)) * atRow F q w ∂P = 0
  rw [integral_mul_const, hw, zero_mul]

/-- The sample variance over rows in `B` is unbiased. -/
theorem Unseen.reading (hF : Unseen P ν B F) (hB : 2 ≤ B.card) {d : ι → (ι → Z) × 𝒰 → ℝ} {s : (ι → Z) × 𝒰 → ℝ}
    (hd : ∀ p ∈ B, ∀ w, d p w = atRow F p w + s w) :
    Integrable (fun w => svar B fun p => d p w) ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w, svar B (fun p => d p w) ∂(Measure.pi fun _ : ι => P).prod ν
      = ∫ w, F w ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  have e : (fun w => svar B fun p => d p w) = fun w => svar B fun p => atRow F p w :=
    funext fun w => svar_shift (by omega) (s w) fun p hp => hd p hp w
  rw [e]
  exact svar_mean hB (fun p hp => (hF.atRow_sq hp).1) (fun p hp => (hF.atRow_sq hp).2) fun p hp q hq => hF.orth hp hq

variable {T T' : 𝒰 → Multiset Z → Z → ℝ} {n n' : ℕ} {A A' : Finset ι}

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [Fintype ι] in
lemma fresh_upd (hp : p ∉ A) (x : ι → Z) (y : Z) (w : 𝒰 × Z) : fresh T P A (Function.update x p y, w) = fresh T P A (x, w) := by
  show gl T P w.1 (A.val.map (Function.update x p y)) w.2 = gl T P w.1 (A.val.map x) w.2
  rw [Multiset.map_congr rfl fun k hk => Function.update_of_ne (fun h : k = p => hp (h ▸ hk)) _ _]

lemma unseen_one (h : SqAt T P ν n) (hA : A.card = n) (hB : ∀ p ∈ B, p ∉ A) : Unseen P ν B (fresh T P A) where
  meas := (h.train A hA).1
  sq := (h.train A hA).2
  mean := Filter.Eventually.of_forall fun w => by
    show ∫ z, gl T P w.2 (A.val.map w.1) z ∂P = 0
    exact gl_mean _ _
  free p hp x y w := fresh_upd (hB p hp) x y w

omit [DecidableEq ι] in
/-- For almost every sample and seed the loss is integrable over a fresh row. -/
lemma fresh_ae (h : SqAt T P ν n) (hA : A.card = n) :
    ∀ᵐ w : (ι → Z) × 𝒰 ∂(Measure.pi fun _ : ι => P).prod ν, Integrable (gl T P w.2 (A.val.map w.1)) P :=
  ((measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P).integrable_comp_of_integrable
    ((h.train A hA).2.integrable one_le_two)).prod_right_ae

lemma unseen_diff (h : SqAt T P ν n) (h' : SqAt T' P ν n') (hA : A.card = n) (hA' : A'.card = n') (hB : ∀ p ∈ B, p ∉ A)
    (hB' : ∀ p ∈ B, p ∉ A') : Unseen P ν B fun w => fresh T P A w - fresh T' P A' w where
  meas := (h.train A hA).1.sub (h'.train A' hA').1
  sq := (h.train A hA).2.sub (h'.train A' hA').2
  mean := by
    filter_upwards [fresh_ae h hA, fresh_ae h' hA'] with w h1 h2
    show ∫ z, (gl T P w.2 (A.val.map w.1) z - gl T' P w.2 (A'.val.map w.1) z) ∂P = 0
    rw [integral_sub h1 h2, gl_mean, gl_mean, sub_zero]
  free p hp x y w := by
    show fresh T P A _ - fresh T' P A' _ = fresh T P A _ - fresh T' P A' _
    rw [fresh_upd (hB p hp), fresh_upd (hB' p hp)]

lemma fresh_sq (h : SqAt T P ν n) (hA : A.card = n) :
    ∫ w, fresh T P A w ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) = ov T P ν n n := by
  simp only [sq]
  exact ov_sets h hA hA (by rw [Finset.inter_self, hA])

/-- The sample variance of the held-out losses of one model. -/
theorem one_reading (h : SqAt T P ν n) (hA : A.card = n) (hB2 : 2 ≤ B.card) (hB : ∀ p ∈ B, p ∉ A) :
    Integrable (fun w : (ι → Z) × 𝒰 => svar B fun p => T w.2 (A.val.map w.1) (w.1 p)) ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w : (ι → Z) × 𝒰, svar B (fun p => T w.2 (A.val.map w.1) (w.1 p)) ∂(Measure.pi fun _ : ι => P).prod ν = ov T P ν n n := by
  rw [← fresh_sq h hA]
  refine (unseen_one h hA hB).reading hB2 (d := fun p w => T w.2 (A.val.map w.1) (w.1 p))
    (s := fun w => ∫ ζ, T w.2 (A.val.map w.1) ζ ∂P) fun p _ w => ?_
  show _ = (T w.2 (A.val.map w.1) (w.1 p) - ∫ ζ, T w.2 (A.val.map w.1) ζ ∂P) + _
  ring

/-- The sample variance of the differences of the held-out losses of two models; they may come from two learners. -/
theorem two_reading (h : SqAt T P ν n) (h' : SqAt T' P ν n') (hA : A.card = n) (hA' : A'.card = n') (hB2 : 2 ≤ B.card)
    (hB : ∀ p ∈ B, p ∉ A) (hB' : ∀ p ∈ B, p ∉ A') :
    Integrable (fun w : (ι → Z) × 𝒰 => svar B fun p => T w.2 (A.val.map w.1) (w.1 p) - T' w.2 (A'.val.map w.1) (w.1 p))
      ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w : (ι → Z) × 𝒰, svar B (fun p => T w.2 (A.val.map w.1) (w.1 p) - T' w.2 (A'.val.map w.1) (w.1 p))
        ∂(Measure.pi fun _ : ι => P).prod ν
      = ∫ w, (fresh T P A w - fresh T' P A' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  refine (unseen_diff h h' hA hA' hB hB').reading hB2
    (d := fun p w => T w.2 (A.val.map w.1) (w.1 p) - T' w.2 (A'.val.map w.1) (w.1 p))
    (s := fun w => ∫ ζ, T w.2 (A.val.map w.1) ζ ∂P - ∫ ζ, T' w.2 (A'.val.map w.1) ζ ∂P) fun p _ w => ?_
  show _ = (T w.2 (A.val.map w.1) (w.1 p) - ∫ ζ, T w.2 (A.val.map w.1) ζ ∂P)
    - (T' w.2 (A'.val.map w.1) (w.1 p) - ∫ ζ, T' w.2 (A'.val.map w.1) ζ ∂P) + _
  ring

/-- Two models on `n` rows each that share `c` rows. -/
theorem diff_sq (h : SqAt T P ν n) (hA : A.card = n) (hA' : A'.card = n) {c : ℕ} (hc : (A ∩ A').card = c) :
    ∫ w, (fresh T P A w - fresh T P A' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P)
      = 2 * (ov T P ν n n - ov T P ν n c) := by
  have a : MemLp (fresh T P A) 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := (h.train A hA).2
  have a' : MemLp (fresh T P A') 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := (h.train A' hA').2
  have e : ∀ w, (fresh T P A w - fresh T P A' w) ^ 2
      = fresh T P A w ^ 2 + fresh T P A' w ^ 2 + (-2) * (fresh T P A w * fresh T P A' w) := fun w => by ring
  simp only [e]
  rw [Ladder.integral_comb3 a.integrable_sq a'.integrable_sq ((Ladder.int_mul a a').const_mul _), integral_const_mul,
    fresh_sq h hA, fresh_sq h hA', show ∫ w, fresh T P A w * fresh T P A' w ∂(Measure.pi fun _ : ι => P).prod (ν.prod P)
      = ov T P ν n c from ov_sets h hA hA' hc]
  ring

end Reading

end Reciprocity
