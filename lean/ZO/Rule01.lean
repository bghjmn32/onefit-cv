import ZO.Haar
/-! # A classification rule without random seed -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- The random part of a data point: identifier and random numbers. -/
abbrev Dat (N : ℕ) := Fin N × Rnd N

/-- Uniform identifier and uniform random numbers, all independent. -/
noncomputable def datLaw (N : ℕ) : Measure (Dat N) := (uniformOn (univ : Set (Fin N))).prod volume

instance {N : ℕ} [NeZero N] : IsProbabilityMeasure (uniformOn (univ : Set (Fin N))) :=
  isProbabilityMeasure_uniformOn finite_univ univ_nonempty

instance {N : ℕ} [NeZero N] : IsProbabilityMeasure (datLaw N) := by unfold datLaw; infer_instance

section defs
variable {N : ℕ}

def vOf (z : Dat N) : 𝕋 := z.2.1.1
def cOf (z : Dat N) : 𝕋 := z.2.1.2
def xOf (z : Dat N) : Pad N := z.2.2.1
def uOf (z : Dat N) : Pad N := z.2.2.2

/-- The random number of a fold: the sum over the training points of their fold code tables at
the set of all identifiers. -/
noncomputable def foldU (S : Multiset (Dat N)) : 𝕋 := (S.map fun a => uOf a (S.map Prod.fst).toFinset).sum

/-- The set of identifiers formed by the test point and `A`. -/
def keyOf (z : Dat N) (A : Multiset (Dat N)) : Finset (Fin N) := insert z.1 (A.map Prod.fst).toFinset

/-- The switch formed by the test point and some `K-1` training points is on. -/
def swOn (K : ℕ) (q : ℝ) (S : Multiset (Dat N)) (z : Dat N) : Prop :=
  ∃ A ∈ S.powersetCard (K - 1), rep (xOf z (keyOf z A) + (A.map fun a => xOf a (keyOf z A)).sum) < q

open Classical in
/-- The error rule (1 = misclassified). `m` is the mode: true = hard, false = easy. -/
noncomputable def errR (K : ℕ) (m : Bool) (q p δ : ℝ) (S : Multiset (Dat N)) (z : Dat N) : ℝ :=
  if rep (vOf z) ≤ δ * rep (foldU S) then 1
  else if m = true ∧ (z.1 ::ₘ S.map Prod.fst).Nodup then (if swOn K q S z then 1 else 0)
  else if rep (cOf z) < p then 1 else 0

lemma errR_01 (K : ℕ) (m : Bool) (q p δ : ℝ) (S : Multiset (Dat N)) (z : Dat N) :
    errR K m q p δ S z = 0 ∨ errR K m q p δ S z = 1 := by
  unfold errR; split_ifs <;> simp

end defs

section sample
variable {K b N : ℕ}

lemma foldU_map (x : Pt K b → Dat N) (O : Finset (Pt K b)) :
    foldU (O.val.map x) = hsh (fun a => uOf (x a)) (fun a => (x a).1) O := by
  unfold foldU hsh
  rw [Multiset.map_map, Multiset.map_map]
  rfl

lemma swOn_map (x : Pt K b → Dat N) (O : Finset (Pt K b)) (q : ℝ) (z : Dat N) :
    swOn K q (O.val.map x) z ↔ ∃ A ∈ O.powersetCard (K - 1),
      rep (xOf z (insert z.1 (A.image fun a => (x a).1))
        + ∑ a ∈ A, xOf (x a) (insert z.1 (A.image fun a => (x a).1))) < q := by
  have key : ∀ A : Finset (Pt K b), keyOf z (A.val.map x) = insert z.1 (A.image fun a => (x a).1) := fun A => by
    unfold keyOf; rw [Multiset.map_map]; rfl
  have sm : ∀ A : Finset (Pt K b), ∀ T, ((A.val.map x).map fun a => xOf a T).sum = ∑ a ∈ A, xOf (x a) T := fun A T => by
    rw [Multiset.map_map]; rfl
  unfold swOn
  rw [Multiset.powersetCard_map]
  constructor
  · rintro ⟨_, hA, h⟩
    obtain ⟨A', hA', rfl⟩ := Multiset.mem_map.1 hA
    obtain ⟨le, hc⟩ := Multiset.mem_powersetCard.1 hA'
    let A : Finset (Pt K b) := ⟨A', Multiset.nodup_of_le le O.nodup⟩
    refine ⟨A, Finset.mem_powersetCard.2 ⟨Finset.val_le_iff.1 le, hc⟩, ?_⟩
    rw [← key A, ← sm A]; exact h
  · rintro ⟨A, hA, h⟩
    obtain ⟨le, hc⟩ := Finset.mem_powersetCard.1 hA
    refine ⟨A.val.map x, Multiset.mem_map.2 ⟨A.val, Multiset.mem_powersetCard.2 ⟨Finset.val_le_iff.2 le, hc⟩, rfl⟩, ?_⟩
    rw [key A, sm A]; exact h

lemma nodup_map (x : Pt K b → Dat N) (O : Finset (Pt K b)) (z : Dat N) :
    (z.1 ::ₘ (O.val.map x).map Prod.fst).Nodup ↔ z.1 ∉ O.image (fun a => (x a).1) ∧ InjOn (fun a => (x a).1) O := by
  rw [Multiset.map_map, Multiset.nodup_cons]
  refine and_congr ?_ ?_
  · simp
  · rw [Multiset.nodup_map_iff_inj_on O.nodup]
    exact ⟨fun h a ha c hc e => h a ha c hc e, fun h a ha c hc e => h ha hc e⟩

end sample

section risk
variable {K b N : ℕ}

lemma vol_gt {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : (volume : Measure 𝕋) {v | ¬ rep v ≤ s} = ENNReal.ofReal (1 - s) := by
  have ms : MeasurableSet {v : 𝕋 | rep v ≤ s} := measurable_rep measurableSet_Iic
  have e : {v : 𝕋 | ¬ rep v ≤ s} = {v | rep v ≤ s}ᶜ := rfl
  have h : (volume : Measure 𝕋) {v | rep v ≤ s} = ENNReal.ofReal s := by
    have := rep_mp.measure_preimage (s := Iic s) measurableSet_Iic.nullMeasurableSet
    rw [show rep ⁻¹' Iic s = {v | rep v ≤ s} from rfl] at this
    rw [this, ← ENNReal.ofReal_toReal (measure_ne_top unif _), ← measureReal_def, unif_Iic s0 s1]
  rw [e, prob_compl_eq_one_sub ms, h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ s0]

lemma vol_ge {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : (volume : Measure 𝕋) {v | ¬ rep v < p} = ENNReal.ofReal (1 - p) := by
  have ms : MeasurableSet {v : 𝕋 | rep v < p} := measurable_rep measurableSet_Iio
  have e : {v : 𝕋 | ¬ rep v < p} = {v | rep v < p}ᶜ := rfl
  have h : (volume : Measure 𝕋) {v | rep v < p} = ENNReal.ofReal p := by
    have := rep_mp.measure_preimage (s := Iio p) measurableSet_Iio.nullMeasurableSet
    rw [show rep ⁻¹' Iio p = {v | rep v < p} from rfl] at this
    rw [this, ← ENNReal.ofReal_toReal (measure_ne_top unif _), ← measureReal_def, unif_Iio p0 p1]
  rw [e, prob_compl_eq_one_sub ms, h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p0]

lemma vol_noSwitch {κ : Type*} (𝒜 : Finset κ) (T : κ → Finset (Fin N)) (hT : InjOn T 𝒜) (c : κ → 𝕋) {q : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (volume : Measure (Pad N)) {F | ∀ A ∈ 𝒜, ¬ rep (F (T A) + c A) < q} = ENNReal.ofReal ((1 - q) ^ 𝒜.card) := by
  let e : 𝒜 → Finset (Fin N) := fun A => T A.1
  have he : Function.Injective e := fun A A' h => Subtype.ext (hT A.2 A'.2 h)
  have mp : MeasurePreserving (fun F : Pad N => F ∘ e) volume (volume : Measure (𝒜 → 𝕋)) :=
    mp_comp_inj (volume : Measure 𝕋) he
  have mD : ∀ A : 𝒜, MeasurableSet {s : 𝕋 | ¬ rep (s + c A.1) < q} := fun A => by
    have : Measurable fun s : 𝕋 => rep (s + c A.1) := measurable_rep.comp (measurable_id.add_const _)
    exact (this measurableSet_Iio).compl
  have e1 : {F : Pad N | ∀ A ∈ 𝒜, ¬ rep (F (T A) + c A) < q}
      = (fun F : Pad N => F ∘ e) ⁻¹' (univ.pi fun A : 𝒜 => {s : 𝕋 | ¬ rep (s + c A.1) < q}) := by
    ext F
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h A => h A.1 A.2, fun h A hA => h ⟨A, hA⟩⟩
  rw [e1, mp.measure_preimage (MeasurableSet.univ_pi mD).nullMeasurableSet, volume_pi, Measure.pi_pi]
  have one : ∀ A : 𝒜, (volume : Measure 𝕋) {s : 𝕋 | ¬ rep (s + c A.1) < q} = ENNReal.ofReal (1 - q) := fun A => by
    rw [← vol_ge q0 q1]
    exact measure_preimage_add_right (volume : Measure 𝕋) (c A.1) {v | ¬ rep v < q}
  simp_rw [one]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.ofReal_pow (by linarith)]

/-- For a given training set and a given identifier of the new point, the set of random numbers
with no error. -/
def okSet (K : ℕ) (m : Bool) (q p δ : ℝ) (S : Multiset (Dat N)) (i : Fin N) : Set (Rnd N) :=
  {g | errR K m q p δ S (i, g) = 0}

lemma okSet_eq (m : Bool) (q p δ : ℝ) (x : Pt K b → Dat N) (O : Finset (Pt K b)) (i : Fin N) :
    okSet K m q p δ (O.val.map x) i =
      if m = true ∧ i ∉ O.image (fun a => (x a).1) ∧ InjOn (fun a => (x a).1) O then
        ({v | ¬ rep v ≤ δ * rep (foldU (O.val.map x))} ×ˢ univ) ×ˢ
          ({F : Pad N | ∀ A ∈ O.powersetCard (K - 1), ¬ rep (F (insert i (A.image fun a => (x a).1))
            + ∑ a ∈ A, xOf (x a) (insert i (A.image fun a => (x a).1))) < q} ×ˢ univ)
      else ({v | ¬ rep v ≤ δ * rep (foldU (O.val.map x))} ×ˢ {y | ¬ rep y < p}) ×ˢ (univ ×ˢ univ) := by
  classical
  ext ⟨⟨v, y⟩, ⟨F, F'⟩⟩
  have nd := nodup_map x O (i, ((v, y), (F, F')))
  have so := swOn_map x O q (i, ((v, y), (F, F')))
  have so' : ¬ swOn K q (O.val.map x) (i, ((v, y), (F, F'))) ↔ ∀ A ∈ O.powersetCard (K - 1),
      ¬ rep (F (insert i (A.image fun a => (x a).1)) + ∑ a ∈ A, xOf (x a) (insert i (A.image fun a => (x a).1))) < q := by
    rw [so]; push Not; exact Iff.rfl
  unfold okSet errR
  rw [mem_ofPred_eq]
  by_cases h1 : rep v ≤ δ * rep (foldU (O.val.map x))
  · have h1' : rep (vOf ((i, ((v, y), (F, F'))) : Dat N)) ≤ δ * rep (foldU (O.val.map x)) := h1
    rw [ite_eq_left h1']
    split_ifs <;> simp [h1]
  · have h1' : ¬ rep (vOf ((i, ((v, y), (F, F'))) : Dat N)) ≤ δ * rep (foldU (O.val.map x)) := h1
    rw [ite_eq_right h1']
    by_cases h2 : m = true ∧ i ∉ O.image (fun a => (x a).1) ∧ InjOn (fun a => (x a).1) O
    · have h2' : m = true ∧ (((i, ((v, y), (F, F'))) : Dat N).1 ::ₘ (O.val.map x).map Prod.fst).Nodup := ⟨h2.1, nd.2 h2.2⟩
      rw [ite_eq_left h2', ite_eq_left h2]
      constructor
      · intro h
        have hs : ¬ swOn K q (O.val.map x) (i, ((v, y), (F, F'))) := fun hs => by rw [ite_eq_left hs] at h; norm_num at h
        exact ⟨⟨h1, trivial⟩, ⟨so'.1 hs, trivial⟩⟩
      · rintro ⟨_, ⟨h, _⟩⟩
        rw [ite_eq_right (so'.2 h)]
    · have h2' : ¬ (m = true ∧ (((i, ((v, y), (F, F'))) : Dat N).1 ::ₘ (O.val.map x).map Prod.fst).Nodup) :=
        fun h => h2 ⟨h.1, nd.1 h.2⟩
      rw [ite_eq_right h2', ite_eq_right h2]
      constructor
      · intro h
        have hs : ¬ rep y < p := fun hs => by
          have hs' : rep (cOf ((i, ((v, y), (F, F'))) : Dat N)) < p := hs
          rw [ite_eq_left hs'] at h; norm_num at h
        exact ⟨⟨h1, hs⟩, ⟨trivial, trivial⟩⟩
      · rintro ⟨⟨_, h⟩, _⟩
        have hs' : ¬ rep (cOf ((i, ((v, y), (F, F'))) : Dat N)) < p := h
        rw [ite_eq_right hs']

lemma key_inj (x : Pt K b → Dat N) (O : Finset (Pt K b)) {i : Fin N} (hi : i ∉ O.image (fun a => (x a).1))
    (hx : InjOn (fun a => (x a).1) O) (k : ℕ) :
    InjOn (fun A : Finset (Pt K b) => insert i (A.image fun a => (x a).1)) (O.powersetCard k) := by
  intro A hA A' hA' h
  have sA := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)).1
  have sA' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA')).1
  have nA : i ∉ A.image (fun a => (x a).1) := fun h => hi (Finset.image_subset_image sA h)
  have nA' : i ∉ A'.image (fun a => (x a).1) := fun h => hi (Finset.image_subset_image sA' h)
  have h2 : A.image (fun a => (x a).1) = A'.image (fun a => (x a).1) := by
    rw [← Finset.erase_insert nA, ← Finset.erase_insert nA']; exact congrArg (Finset.erase · i) h
  ext a
  constructor
  · intro ha
    have : (x a).1 ∈ A'.image (fun a => (x a).1) := by rw [← h2]; exact Finset.mem_image_of_mem _ ha
    obtain ⟨a', ha', e⟩ := Finset.mem_image.1 this
    rwa [← hx (sA' ha') (sA ha) e]
  · intro ha
    have : (x a).1 ∈ A.image (fun a => (x a).1) := by rw [h2]; exact Finset.mem_image_of_mem _ ha
    obtain ⟨a', ha', e⟩ := Finset.mem_image.1 this
    rwa [← hx (sA ha') (sA' ha) e]

lemma measurableSet_okSet (m : Bool) (q p δ : ℝ) (x : Pt K b → Dat N) (O : Finset (Pt K b)) (i : Fin N) :
    MeasurableSet (okSet K m q p δ (O.val.map x) i) := by
  classical
  rw [okSet_eq]
  have mv : MeasurableSet {v : 𝕋 | ¬ rep v ≤ δ * rep (foldU (O.val.map x))} := (measurable_rep measurableSet_Iic).compl
  have my : MeasurableSet {y : 𝕋 | ¬ rep y < p} := (measurable_rep measurableSet_Iio).compl
  split_ifs
  · refine (mv.prod .univ).prod (MeasurableSet.prod ?_ .univ)
    have : {F : Pad N | ∀ A ∈ O.powersetCard (K - 1), ¬ rep (F (insert i (A.image fun a => (x a).1))
            + ∑ a ∈ A, xOf (x a) (insert i (A.image fun a => (x a).1))) < q}
        = ⋂ A ∈ O.powersetCard (K - 1), {F : Pad N | ¬ rep (F (insert i (A.image fun a => (x a).1))
            + ∑ a ∈ A, xOf (x a) (insert i (A.image fun a => (x a).1))) < q} := by
      ext F; simp only [mem_ofPred_eq, mem_iInter]
    rw [this]
    refine Finset.measurableSet_biInter _ fun A _ => ?_
    have mm : Measurable fun F : Pad N => rep (F (insert i (A.image fun a => (x a).1))
            + ∑ a ∈ A, xOf (x a) (insert i (A.image fun a => (x a).1))) :=
      measurable_rep.comp ((measurable_pi_apply _).add_const _)
    exact (mm measurableSet_Iio).compl
  · exact (mv.prod my).prod (MeasurableSet.univ.prod .univ)

lemma vol_okSet (m : Bool) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (x : Pt K b → Dat N)
    (O : Finset (Pt K b)) {p : ℝ} (hp : p = 1 - (1 - q) ^ (O.card.choose (K - 1))) (i : Fin N) :
    (volume : Measure (Rnd N)) (okSet K m q p δ (O.val.map x) i)
      = ENNReal.ofReal ((1 - δ * rep (foldU (O.val.map x))) * (1 - p)) := by
  classical
  have s0 : 0 ≤ δ * rep (foldU (O.val.map x)) := mul_nonneg d0 (rep_nonneg _)
  have s1 : δ * rep (foldU (O.val.map x)) ≤ 1 :=
    (mul_le_mul d1 (rep_lt_one _).le (rep_nonneg _) zero_le_one).trans (by norm_num)
  have pw0 : 0 ≤ (1 - q) ^ (O.card.choose (K - 1)) := pow_nonneg (by linarith) _
  have pw1 : (1 - q) ^ (O.card.choose (K - 1)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have p0 : 0 ≤ p := by rw [hp]; linarith
  have p1 : p ≤ 1 := by rw [hp]; linarith
  rw [okSet_eq]
  split_ifs with h
  · obtain ⟨_, hi, hx⟩ := h
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, vol_gt s0 s1, measure_univ, measure_univ, mul_one, mul_one,
      vol_noSwitch (O.powersetCard (K - 1)) (fun A => insert i (A.image fun a => (x a).1)) (key_inj x O hi hx _)
        (fun A => ∑ a ∈ A, xOf (x a) (insert i (A.image fun a => (x a).1))) q0 q1,
      Finset.card_powersetCard, ← ENNReal.ofReal_mul (by linarith)]
    congr 2; rw [hp]; ring
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, vol_gt s0 s1, vol_ge p0 p1]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_mul (by linarith)]

theorem risk_exact [NeZero N] (m : Bool) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (x : Pt K b → Dat N) (O : Finset (Pt K b)) {p : ℝ} (hp : p = 1 - (1 - q) ^ (O.card.choose (K - 1))) :
    ∫ z, errR K m q p δ (O.val.map x) z ∂datLaw N
      = δ * rep (foldU (O.val.map x)) + (1 - δ * rep (foldU (O.val.map x))) * p := by
  set s := δ * rep (foldU (O.val.map x)) with hs
  have s0 : 0 ≤ s := mul_nonneg d0 (rep_nonneg _)
  have s1 : s ≤ 1 := (mul_le_mul d1 (rep_lt_one _).le (rep_nonneg _) zero_le_one).trans (by norm_num)
  have p1 : p ≤ 1 := by
    have : 0 ≤ (1 - q) ^ (O.card.choose (K - 1)) := pow_nonneg (by linarith) _
    rw [hp]; linarith
  let Z0 : Set (Dat N) := {z | errR K m q p δ (O.val.map x) z = 0}
  have mZ : MeasurableSet Z0 := by
    have : Z0 = ⋃ i : Fin N, {i} ×ˢ okSet K m q p δ (O.val.map x) i := by
      ext ⟨i, g⟩; simp [Z0, okSet]
    rw [this]
    exact .iUnion fun i => (measurableSet_singleton i).prod (measurableSet_okSet m q p δ x O i)
  have e : ∀ z, errR K m q p δ (O.val.map x) z = 1 - Z0.indicator 1 z := fun z => by
    rcases errR_01 K m q p δ (O.val.map x) z with h | h
    · rw [indicator_of_mem (show z ∈ Z0 from h), h]; simp
    · rw [indicator_of_notMem (show z ∉ Z0 from fun h' => by
        have h'' : errR K m q p δ (O.val.map x) z = 0 := h'
        rw [h''] at h; norm_num at h), h]; simp
  have vZ : datLaw N Z0 = ENNReal.ofReal ((1 - s) * (1 - p)) := by
    rw [datLaw, Measure.prod_apply mZ]
    have : ∀ i : Fin N, (volume : Measure (Rnd N)) (Prod.mk i ⁻¹' Z0) = ENNReal.ofReal ((1 - s) * (1 - p)) := fun i =>
      vol_okSet m q0 q1 d0 d1 x O hp i
    simp_rw [this]
    simp
  simp_rw [e]
  have i1 : Integrable (Z0.indicator (1 : Dat N → ℝ)) (datLaw N) := (integrable_const (1 : ℝ)).indicator mZ
  rw [integral_sub (integrable_const _) i1, integral_indicator_one mZ,
    measureReal_def, vZ, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
  simp; ring

end risk

end PriceOfTable.ZO
