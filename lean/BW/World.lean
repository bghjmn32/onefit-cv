import BB.Protocol
import BW.Plant
import ZO.Wrap01
/-! # The black-box world with blocks and decoys -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- The input: block number and position inside the block. -/
abbrev Xin (M H : ℕ) := Fin M × Fin H
/-- The secret of one block: the true position and the decoy bits (position × set of training
blocks). -/
abbrev Dec (M H : ℕ) := Fin H × (Fin H → Finset (Fin M) → Bool)
/-- The hidden table: hidden features, labels and the secrets of the blocks. -/
abbrev Om (M H : ℕ) (𝒵 : Type*) := (Fin M → 𝒵) × (Fin M → Bool) × (Fin M → Dec M H)
/-- Index of a model: `some k` is the model of fold `k`, `none` the final model. -/
abbrev Md (K : ℕ) := Option (Fin K)

/-- Training index set of every model. -/
def setO (K b : ℕ) : Md K → Finset (Pt K b)
  | none => Finset.univ
  | some k => outFold K b k

/-- The blocks that occur in a training set. -/
def blk {M H : ℕ} (S : Multiset (Xin M H × Bool)) : Finset (Fin M) := (S.map fun z => z.1.1).toFinset

/-- Conversion to 0/1. -/
def bit (c : Bool) : ℝ := if c = true then 1 else 0

lemma bit_01 (c : Bool) : bit c = 0 ∨ bit c = 1 := by cases c <;> simp [bit]
lemma bit_nonneg (c : Bool) : 0 ≤ bit c := by cases c <;> simp [bit]
lemma bit_le (c : Bool) : bit c ≤ 1 := by cases c <;> simp [bit]

section defs
variable {M H : ℕ} {𝒵 : Type*} {K b : ℕ}

/-- The black-box rule. -/
def bbR (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) : Clf (Xin M H) := fun S x =>
  if x.2 = (ω.2.2 x.1).1 then
    (if x.1 ∈ blk S then ω.2.1 x.1 else xor (ω.2.1 x.1) (β (S.map fun z => ω.1 z.1.1) (ω.1 x.1)))
  else (ω.2.2 x.1).2 x.2 (blk S)

/-- The true point of block `i` with its label. -/
def pt (ω : Om M H 𝒵) (i : Fin M) : Xin M H × Bool := ((i, (ω.2.2 i).1), ω.2.1 i)

/-- The population: picks a block uniformly. -/
noncomputable def popB (ω : Om M H 𝒵) : Measure (Xin M H × Bool) := (unf M).map (pt ω)

lemma measurable_pt (ω : Om M H 𝒵) : Measurable (pt ω) := Measurable.of_discrete

instance [NeZero M] (ω : Om M H 𝒵) : IsProbabilityMeasure (popB ω) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pt ω).aemeasurable).2 inferInstance

/-- The base error bit of every model at the true point of every block. -/
def bZ (β : Multiset 𝒵 → 𝒵 → Bool) (Z : Fin M → 𝒵) (j : Pt K b → Fin M) : Md K → Fin M → Bool :=
  fun m i => β ((setO K b m).val.map fun t => Z (j t)) (Z i)

/-- The outputs of the models at the true point of block `i`. -/
def code (j : Pt K b → Fin M) (Y : Fin M → Bool) (B : Md K → Fin M → Bool) (i : Fin M) : Md K → Bool :=
  fun m => if i ∈ (setO K b m).image j then Y i else xor (Y i) (B m i)

/-- The visible part of a block: the true position (if the block is drawn) and the outputs of all
models at all positions. -/
abbrev Vis (K H : ℕ) := Fin H × (Fin H → Md K → Bool)

/-- The observation as a function of (blocks of the sample, labels, visible parts). -/
def Ob (j : Pt K b → Fin M) (Y : Fin M → Bool) (v : Fin M → Vis K H) : ObsSpace K b (Xin M H) Bool Bool :=
  (fun t => ((j t, (v (j t)).1), Y (j t)), fun k x => (v x.1).2 x.2 (some k), fun x => (v x.1).2 x.2 none)

variable [NeZero H]

/-- The visible part of a block in the actual problem. -/
def visR1 (j : Pt K b → Fin M) (Y : Fin M → Bool) (B : Md K → Fin M → Bool) (i : Fin M) (d : Dec M H) : Vis K H :=
  (if i ∈ Finset.univ.image j then d.1 else 0,
    Function.update (fun h m => d.2 h ((setO K b m).image j)) d.1 (code j Y B i))

/-- The outputs in the ideal world: they use only the loss table `τ` and the labels. -/
def codeI (j : Pt K b → Fin M) (Y : Fin M → Bool) (τ : Pt K b → Bool) (i : Fin M) : Md K → Bool :=
  fun m => xor (Y i) (decide (∃ t, j t = i ∧ m = some t.1 ∧ τ t = true))

/-- The visible part of a block in the ideal world: blocks that were not drawn consist of uniform
random bits. -/
def visI1 (j : Pt K b → Fin M) (Y : Fin M → Bool) (τ : Pt K b → Bool) (i : Fin M) (d : Vis K H) : Vis K H :=
  if i ∈ Finset.univ.image j then (d.1, Function.update d.2 d.1 (codeI j Y τ i)) else (0, d.2)

lemma blk_map (ω : Om M H 𝒵) (j : Pt K b → Fin M) (O : Finset (Pt K b)) :
    blk (O.val.map fun t => pt ω (j t)) = O.image j := by
  unfold blk
  rw [Multiset.map_map]
  rfl

lemma mdl_eq (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) (j : Pt K b → Fin M) (m : Md K) (x : Xin M H) :
    bbR β ω ((setO K b m).val.map fun t => pt ω (j t)) x
      = (visR1 j ω.2.1 (bZ β ω.1 j) x.1 (ω.2.2 x.1)).2 x.2 m := by
  unfold bbR visR1
  rw [blk_map, Multiset.map_map]
  dsimp only
  by_cases hx : x.2 = (ω.2.2 x.1).1
  · rw [ite_eq_left hx, hx, Function.update_self]; rfl
  · rw [ite_eq_right hx, Function.update_of_ne hx]

theorem obs_eq (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) (j : Pt K b → Fin M) :
    obs (bbR β ω) (fun t => pt ω (j t)) = Ob j ω.2.1 fun i => visR1 j ω.2.1 (bZ β ω.1 j) i (ω.2.2 i) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext t
    have h : j t ∈ Finset.univ.image j := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    show pt ω (j t) = ((j t, (visR1 j ω.2.1 (bZ β ω.1 j) (j t) (ω.2.2 (j t))).1), ω.2.1 (j t))
    unfold visR1
    rw [ite_eq_left h]; rfl
  · funext k x; exact mdl_eq β ω j (some k) x
  · funext x; exact mdl_eq β ω j none x

/-- The loss at the true point (block `i`, model `m`). -/
def rb (j : Pt K b → Fin M) (B : Md K → Fin M → Bool) (m : Md K) (i : Fin M) : ℝ :=
  if i ∈ (setO K b m).image j then 0 else bit (B m i)

lemma rb_nonneg (j : Pt K b → Fin M) (B : Md K → Fin M → Bool) (m : Md K) (i : Fin M) : 0 ≤ rb j B m i := by
  unfold rb; split_ifs
  · exact le_rfl
  · exact bit_nonneg _

lemma rb_le (j : Pt K b → Fin M) (B : Md K → Fin M → Bool) (m : Md K) (i : Fin M) : rb j B m i ≤ 1 := by
  unfold rb; split_ifs
  · exact zero_le_one
  · exact bit_le _

lemma err_pt (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) (j : Pt K b → Fin M) (m : Md K) (i : Fin M) :
    err01 (bbR β ω) ((setO K b m).val.map fun t => pt ω (j t)) (pt ω i) = rb j (bZ β ω.1 j) m i := by
  have hm : bbR β ω ((setO K b m).val.map fun t => pt ω (j t)) (pt ω i).1 = code j ω.2.1 (bZ β ω.1 j) i m := by
    rw [mdl_eq]
    show (visR1 j ω.2.1 (bZ β ω.1 j) i (ω.2.2 i)).2 (ω.2.2 i).1 m = _
    unfold visR1
    dsimp only
    rw [Function.update_self]
  show (if bbR β ω ((setO K b m).val.map fun t => pt ω (j t)) (pt ω i).1 = ω.2.1 i then (0 : ℝ) else 1) = _
  simp only [hm]
  unfold rb code
  by_cases h : i ∈ (setO K b m).image j
  · simp only [ite_eq_left h, ite_true]
  · simp only [ite_eq_right h]
    unfold bit
    cases bZ β ω.1 j m i <;> cases ω.2.1 i <;> simp

/-- The loss table and the fold risks of a member when the sample blocks are `j`. -/
def tabB (j : Pt K b → Fin M) (B : Md K → Fin M → Bool) : Pt K b → ℝ := fun t => rb j B (some t.1) (j t)
noncomputable def rskB (j : Pt K b → Fin M) (B : Md K → Fin M → Bool) : Fin K → ℝ := fun k => ∫ i, rb j B (some k) i ∂unf M

lemma table_pt (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) (j : Pt K b → Fin M) :
    lossTable (err01 (bbR β ω)) (fun t => pt ω (j t)) = tabB j (bZ β ω.1 j) := by
  funext t; exact err_pt β ω j (some t.1) (j t)

lemma risk_pt (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) (j : Pt K b → Fin M) :
    foldRisk (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t)) = rskB j (bZ β ω.1 j) := by
  funext k
  show ∫ z, err01 (bbR β ω) ((setO K b (some k)).val.map fun t => pt ω (j t)) z ∂popB ω = _
  unfold popB
  rw [integral_map (measurable_pt ω).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  simp_rw [err_pt]
  rfl

/-- The base loss: the 0/1 value of the error bit. -/
def ellB (β : Multiset 𝒵 → 𝒵 → Bool) : Rule 𝒵 := fun S z => bit (β S z)

/-- The 0/1 bits of the base loss table. -/
def tauB (β : Multiset 𝒵 → 𝒵 → Bool) (s : Pt K b → 𝒵) : Pt K b → Bool := fun t => β (trainSet s t.1) (s t)

lemma self_notMem_setO (t : Pt K b) : t ∉ setO K b (some t.1) := by simp [setO, outFold]

lemma mem_setO_some {t : Pt K b} {k : Fin K} : t ∈ setO K b (some k) ↔ t.1 ≠ k := by simp [setO, outFold]

lemma tabB_inj (β : Multiset 𝒵 → 𝒵 → Bool) (Z : Fin M → 𝒵) {j : Pt K b → Fin M} (hj : Function.Injective j) :
    tabB j (bZ β Z j) = lossTable (ellB β) fun t => Z (j t) := by
  funext t
  unfold tabB rb
  rw [ite_eq_right fun h => self_notMem_setO t (hj.mem_finset_image.1 h)]
  rfl

lemma code_inj (Y : Fin M → Bool) (B : Md K → Fin M → Bool) {j : Pt K b → Fin M} (hj : Function.Injective j)
    {τ : Pt K b → Bool} (hτ : ∀ t, τ t = B (some t.1) (j t)) {i : Fin M} (hi : i ∈ Finset.univ.image j) :
    code j Y B i = codeI j Y τ i := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  funext m
  unfold code codeI
  have e : (∃ t', j t' = j t ∧ m = some t'.1 ∧ τ t' = true) ↔ (m = some t.1 ∧ τ t = true) := by
    constructor
    · rintro ⟨t', h1, h2⟩; rw [hj h1] at h2; exact h2
    · exact fun h => ⟨t, rfl, h⟩
  simp only [hj.mem_finset_image, e]
  cases m with
  | none => simp [setO]
  | some k =>
    by_cases hk : t.1 = k
    · subst hk
      rw [ite_eq_right (self_notMem_setO t), ← hτ t]
      simp
    · rw [ite_eq_left (mem_setO_some.2 hk)]
      have hk' : ¬ k = t.1 := fun h => hk h.symm
      simp [hk']

lemma setO_inj (hb : 0 < b) : Function.Injective (setO K b) := by
  intro m m' h
  have key : ∀ k, ((k, ⟨0, hb⟩) : Pt K b) ∉ setO K b (some k) := fun k => self_notMem_setO _
  cases m with
  | none => cases m' with
    | none => rfl
    | some k => exact absurd (h ▸ Finset.mem_univ _) (key k)
  | some k => cases m' with
    | none => exact absurd (h.symm ▸ Finset.mem_univ _) (key k)
    | some k' =>
      by_contra hne
      refine key k ?_
      rw [h]
      exact mem_setO_some.2 fun e => hne (congrArg some e)

end defs

section law
variable {M H K b : ℕ} [NeZero H]

/-- Law of the secret of a block: uniform position, independent fair decoy bits. -/
noncomputable def decLaw (M H : ℕ) : Measure (Dec M H) :=
  (unf H).prod (Measure.pi fun _ : Fin H => Measure.pi fun _ : Finset (Fin M) => coin)

/-- The seed of a block in the ideal world: uniform position, and independent fair bits as
outputs of the `K+1` models. -/
noncomputable def visLaw (K H : ℕ) : Measure (Vis K H) :=
  (unf H).prod (Measure.pi fun _ : Fin H => Measure.pi fun _ : Md K => coin)

instance : IsProbabilityMeasure (decLaw M H) := by unfold decLaw; infer_instance
instance : IsProbabilityMeasure (visLaw K H) := by unfold visLaw; infer_instance

lemma coin_real (c : Bool) : coin.real {c} = 2⁻¹ := by
  unfold coin
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp

lemma code_real (c : Md K → Bool) : (Measure.pi fun _ : Md K => coin).real {c} = (2 ^ (K + 1))⁻¹ := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have : ∀ m, (coin {c m}).toReal = 2⁻¹ := fun m => coin_real (c m)
  simp_rw [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, inv_pow]

theorem vis_tv (hb : 0 < b) (Y : Fin M → Bool) (B : Md K → Fin M → Bool) {j : Pt K b → Fin M}
    (hj : Function.Injective j) {τ : Pt K b → Bool} (hτ : ∀ t, τ t = B (some t.1) (j t)) :
    TVLe ((Measure.pi fun _ : Fin M => decLaw M H).map fun d i => visR1 j Y B i (d i))
      ((Measure.pi fun _ : Fin M => visLaw K H).map fun d i => visI1 j Y τ i (d i)) (M * √(2 ^ (K + 1) / H)) := by
  have mR : ∀ i, Measurable (visR1 (H := H) j Y B i) := fun i => Measurable.of_discrete
  have mI : ∀ i, Measurable (visI1 (H := H) j Y τ i) := fun i => Measurable.of_discrete
  have pR : ∀ i, IsProbabilityMeasure ((decLaw M H).map (visR1 j Y B i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (mR i).aemeasurable).2 inferInstance
  have pI : ∀ i, IsProbabilityMeasure ((visLaw K H).map (visI1 j Y τ i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (mI i).aemeasurable).2 inferInstance
  rw [(measurePreserving_pi (fun _ : Fin M => decLaw M H) (fun i => (decLaw M H).map (visR1 j Y B i))
      fun i => ⟨mR i, rfl⟩).map_eq,
    (measurePreserving_pi (fun _ : Fin M => visLaw K H) (fun i => (visLaw K H).map (visI1 j Y τ i))
      fun i => ⟨mI i, rfl⟩).map_eq]
  have key : ∀ i, TVLe ((decLaw M H).map (visR1 j Y B i)) ((visLaw K H).map (visI1 j Y τ i)) √(2 ^ (K + 1) / H) := by
    intro i
    have inj : Function.Injective fun m : Md K => (setO K b m).image j := fun m m' h =>
      setO_inj hb (Finset.image_injective hj h)
    have mp1 : MeasurePreserving (fun (d : Fin H → Finset (Fin M) → Bool) h (m : Md K) => d h ((setO K b m).image j))
        (Measure.pi fun _ : Fin H => Measure.pi fun _ : Finset (Fin M) => coin)
        (Measure.pi fun _ : Fin H => Measure.pi fun _ : Md K => coin) :=
      measurePreserving_pi _ _ fun _ => mp_comp_inj coin inj
    have mp2 : MeasurePreserving (fun d : Dec M H => ((d.1, fun h m => d.2 h ((setO K b m).image j)) : Vis K H))
        (decLaw M H) (visLaw K H) := (MeasurePreserving.id (unf H)).prod mp1
    have e1 : (decLaw M H).map (visR1 j Y B i) = (visLaw K H).map fun w : Vis K H =>
        ((if i ∈ Finset.univ.image j then w.1 else 0, Function.update w.2 w.1 (code j Y B i)) : Vis K H) := by
      rw [← mp2.map_eq, Measure.map_map Measurable.of_discrete mp2.measurable]; rfl
    rw [e1]
    by_cases hi : i ∈ Finset.univ.image j
    · have : visI1 (H := H) j Y τ i = fun w : Vis K H =>
          ((if i ∈ Finset.univ.image j then w.1 else 0, Function.update w.2 w.1 (code j Y B i)) : Vis K H) := by
        funext w
        unfold visI1
        rw [ite_eq_left hi, ite_eq_left hi, code_inj Y B hj hτ hi]
      rw [this]
      exact TVLe.refl _ (Real.sqrt_nonneg _)
    · have h1 : (fun w : Vis K H => ((if i ∈ Finset.univ.image j then w.1 else 0, Function.update w.2 w.1 (code j Y B i)) : Vis K H))
          = (fun v => ((0, v) : Vis K H)) ∘ fun w : Vis K H => Function.update w.2 w.1 (code j Y B i) := by
        funext w; simp only [ite_eq_right hi, Function.comp]
      have h2 : visI1 (H := H) j Y τ i = (fun v => ((0, v) : Vis K H)) ∘ Prod.snd := by
        funext w; unfold visI1; rw [ite_eq_right hi]; rfl
      rw [h1, h2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        ← Measure.map_map Measurable.of_discrete measurable_snd]
      refine TVLe.map ?_ Measurable.of_discrete
      have h3 : (visLaw K H).map Prod.snd = Measure.pi fun _ : Fin H => Measure.pi fun _ : Md K => coin :=
        measurePreserving_snd.map_eq
      rw [h3]
      have pl := plant_tv (ρ := Measure.pi fun _ : Md K => coin) (H := H) (c := code j Y B i)
        (by rw [code_real]; positivity)
      rw [code_real, inv_inv] at pl
      exact pl
  have := tvLe_pi _ _ key
  rwa [Fintype.card_fin] at this

end law
end PriceOfTable.BW
