import CVNet.StatBase
/-! # Symmetric learners, and the covariance of two models at each other's training points

`Learner`: a symmetric learner with bounded loss. `Learner.crossCov`: for two training sets `S`,
`S'` and two test points `i`, `j`, the number `c(S,S') = E J_S(Z_i) J_{S'}(Z_j)`, where `J_S` is the
loss of the model trained on `S` minus the risk of that model. It is of interest for `i ∈ S' \ S` and
`j ∈ S \ S'`: each model is tested at a training point of the other one. It then depends only on the
sizes of `S`, `S'` and `S ∩ S'` (`Learner.crossCov_eq_of_card`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- A symmetric learner with bounded loss. `loss S z` is the loss at the test point `z` of the model
trained on the points of `S`. The training sample is a multiset of points, so the model depends on
nothing but the values of the training points, and not on their order. The rules for different sizes
are unrelated to each other, and the bound may depend on the size. -/
structure Learner (Z : Type u) [MeasurableSpace Z] where
  loss : Multiset Z → Z → ℝ
  meas : ∀ s : ℕ, Measurable fun q : (Fin s → Z) × Z => loss (univ.val.map q.1) q.2
  bdd : ∀ s : ℕ, ∃ M : ℝ, ∀ S : Multiset Z, S.card = s → ∀ z, |loss S z| ≤ M

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) {ι : Type v}

/-- Loss at `z` of the model trained on the observations of the sample `x` with index in `S`. -/
def fit (x : ι → Z) (S : Finset ι) (z : Z) : ℝ := A.loss (S.val.map x) z

/-- Risk of the model trained on `S`: its expected loss at an independent new point. -/
noncomputable def risk (x : ι → Z) (S : Finset ι) : ℝ := ∫ z, A.fit x S z ∂P

/-- Centred loss `J_S(z) = ℓ_S(z) - R_S`. -/
noncomputable def J (x : ι → Z) (S : Finset ι) (z : Z) : ℝ := A.fit x S z - A.risk P x S

/-- `c(S,S') = E J_S(Z_i) J_{S'}(Z_j)` for an i.i.d. sample from `P` indexed by `ι`. -/
noncomputable def crossCov [Fintype ι] (S S' : Finset ι) (i j : ι) : ℝ :=
  ∫ x, A.J P x S (x i) * A.J P x S' (x j) ∂Measure.pi fun _ : ι => P

/-! ## Measurability and bounds -/

omit [MeasurableSpace Z] in
/-- The training sample as a list of `S.card` points. -/
theorem val_map_enum (S : Finset ι) (x : ι → Z) :
    (univ : Finset (Fin S.card)).val.map (fun k => x (S.equivFin.symm k)) = S.val.map x := by
  have h1 : (univ : Finset (Fin S.card)).map S.equivFin.symm.toEmbedding = (univ : Finset S) :=
    Finset.map_univ_equiv _
  have h2 : (univ : Finset (Fin S.card)).val.map (fun k => x (S.equivFin.symm k))
      = ((univ : Finset (Fin S.card)).map S.equivFin.symm.toEmbedding).val.map (fun v : S => x v) := by
    rw [Finset.map_val, Multiset.map_map]; rfl
  rw [h2, h1, ← Finset.attach_eq_univ]
  exact Multiset.attach_map_val' S.val x

theorem measurable_fit (S : Finset ι) : Measurable fun q : (ι → Z) × Z => A.fit q.1 S q.2 := by
  have h : (fun q : (ι → Z) × Z => A.fit q.1 S q.2) = (fun q : (Fin S.card → Z) × Z =>
      A.loss (univ.val.map q.1) q.2) ∘ fun q : (ι → Z) × Z => (fun k => q.1 (S.equivFin.symm k), q.2) := by
    funext q
    show A.loss (S.val.map q.1) q.2 = A.loss (univ.val.map fun k => q.1 (S.equivFin.symm k)) q.2
    rw [val_map_enum]
  rw [h]
  refine (A.meas S.card).comp (Measurable.prodMk ?_ measurable_snd)
  exact Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_fst

theorem bdd_fit (S : Finset ι) : ∃ M : ℝ, ∀ (x : ι → Z) (z : Z), |A.fit x S z| ≤ M := by
  obtain ⟨M, hM⟩ := A.bdd S.card
  exact ⟨M, fun x z => hM _ (by rw [Multiset.card_map]; rfl) z⟩

/-- One bound for all training sets of a finite sample. -/
theorem bdd_fit_all [Fintype ι] : ∃ M : ℝ, ∀ (x : ι → Z) (S : Finset ι) (z : Z), |A.fit x S z| ≤ M := by
  choose M hM using fun S : Finset ι => A.bdd_fit S
  exact ⟨∑ S, |M S|, fun x S z => (hM S x z).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun S => |M S|) (fun _ _ => abs_nonneg _) (mem_univ S)))⟩

theorem bm_fit (S : Finset ι) (i : ι) : BM fun x : ι → Z => A.fit x S (x i) := by
  obtain ⟨M, hM⟩ := A.bdd_fit (ι := ι) S
  exact ⟨(A.measurable_fit S).comp (measurable_id.prodMk (measurable_pi_apply i)), M, fun x => hM x _⟩

theorem bm_fit_right (S : Finset ι) (x : ι → Z) : BM fun z => A.fit x S z := by
  obtain ⟨M, hM⟩ := A.bdd_fit (ι := ι) S
  exact ⟨(A.measurable_fit S).comp (measurable_const.prodMk measurable_id), M, fun z => hM x z⟩

theorem bm_risk [IsProbabilityMeasure P] (S : Finset ι) : BM fun x : ι → Z => A.risk P x S := by
  obtain ⟨M, hM⟩ := A.bdd_fit (ι := ι) S
  exact BM.integral_right (F := fun q : (ι → Z) × Z => A.fit q.1 S q.2)
    ⟨A.measurable_fit S, M, fun q => hM q.1 q.2⟩ P

theorem bm_J [IsProbabilityMeasure P] (S : Finset ι) (i : ι) : BM fun x : ι → Z => A.J P x S (x i) :=
  (A.bm_fit S i).sub (A.bm_risk P S)

omit [MeasurableSpace Z] in
theorem map_update_of_notMem [DecidableEq ι] {S : Finset ι} {a : ι} (ha : a ∉ S) (x : ι → Z) (z : Z) :
    S.val.map (Function.update x a z) = S.val.map x :=
  Multiset.map_congr rfl fun v hv => Function.update_of_ne (by rintro rfl; exact ha hv) _ _

/-- A model does not change when an observation outside its training set is replaced. -/
theorem fit_update [DecidableEq ι] {S : Finset ι} {a : ι} (ha : a ∉ S) (x : ι → Z) (z : Z) :
    A.fit (Function.update x a z) S = A.fit x S := by
  funext ζ; unfold fit; rw [map_update_of_notMem ha]

theorem risk_update [DecidableEq ι] {S : Finset ι} {a : ι} (ha : a ∉ S) (x : ι → Z) (z : Z) :
    A.risk P (Function.update x a z) S = A.risk P x S := by
  unfold risk; rw [A.fit_update ha]

theorem J_update [DecidableEq ι] {S : Finset ι} {a : ι} (ha : a ∉ S) (x : ι → Z) (z : Z) :
    A.J P (Function.update x a z) S = A.J P x S := by
  funext ζ; unfold J; rw [A.fit_update ha, A.risk_update P ha]

/-! ## The covariance does not depend on the names of the observations -/

/-- Dropping or renaming coordinates of an i.i.d. sample gives an i.i.d. sample. -/
theorem map_comp_pi [IsProbabilityMeasure P] {α : Type v} {β : Type w} [Fintype α] [Fintype β] (f : α ↪ β) :
    (Measure.pi fun _ : β => P).map (fun x a => x (f a)) = Measure.pi fun _ : α => P := by
  have h1 : iIndepFun (fun (b : β) (x : β → Z) => x b) (Measure.pi fun _ : β => P) :=
    iIndepFun_pi (X := fun (_ : β) (z : Z) => z) fun _ => aemeasurable_id
  have h2 := h1.precomp f.injective
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun a => (measurable_pi_apply (f a)).aemeasurable)).1 h2
  refine h3.trans (congrArg Measure.pi (funext fun a => ?_))
  exact (measurePreserving_eval (fun _ : β => P) (f a)).map_eq

theorem fit_map {α : Type v} {β : Type w} (f : α ↪ β) (S : Finset α) (x : β → Z) :
    A.fit x (S.map f) = A.fit (fun a => x (f a)) S := by
  funext z; unfold fit; rw [Finset.map_val, Multiset.map_map]; rfl

theorem J_map {α : Type v} {β : Type w} (f : α ↪ β) (S : Finset α) (x : β → Z) :
    A.J P x (S.map f) = A.J P (fun a => x (f a)) S := by
  funext z; unfold J risk; rw [A.fit_map]

theorem crossCov_map [IsProbabilityMeasure P] {α : Type v} {β : Type w} [Fintype α] [Fintype β] (f : α ↪ β)
    (S S' : Finset α) (i j : α) :
    A.crossCov P (S.map f) (S'.map f) (f i) (f j) = A.crossCov P S S' i j := by
  have hm : Measurable fun (x : β → Z) (a : α) => x (f a) :=
    Measurable.of_eval fun a => measurable_pi_apply _
  unfold crossCov
  rw [← map_comp_pi P f, integral_map hm.aemeasurable
    ((A.bm_J P S i).mul (A.bm_J P S' j)).1.aestronglyMeasurable]
  simp only [A.J_map]

/-- A bijection between two blocks of equal size with a prescribed value at one point. -/
theorem exists_block {ι : Type v} {κ : Type w} {X : Finset ι} {Y : Finset κ} (h : X.card = Y.card)
    {x₀ : ι} {y₀ : κ} (hx : x₀ ∈ X) (hy : y₀ ∈ Y) :
    ∃ g : ι → κ, Set.InjOn g X ∧ (∀ v ∈ X, g v ∈ Y) ∧ (∀ w ∈ Y, ∃ v ∈ X, g v = w) ∧ g x₀ = y₀ := by
  classical
  let e : X ≃ Y := (Finset.equivOfCardEq h).trans (Equiv.swap (Finset.equivOfCardEq h ⟨x₀, hx⟩) ⟨y₀, hy⟩)
  have he : e ⟨x₀, hx⟩ = ⟨y₀, hy⟩ := by simp [e]
  refine ⟨fun v => if hv : v ∈ X then (e ⟨v, hv⟩ : κ) else y₀, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ X := ha
    have hb' : b ∈ X := hb
    simp only [dite_eq_left ha', dite_eq_left hb'] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  · intro v hv
    simp only [dite_eq_left hv]
    exact (e ⟨v, hv⟩).2
  · intro w hw
    refine ⟨(e.symm ⟨w, hw⟩ : ι), (e.symm ⟨w, hw⟩).2, ?_⟩
    simp
  · simp only [dite_eq_left hx, he]

/-- The same without a prescribed value; `y₀` is any point of the target type. -/
theorem exists_block' {ι : Type v} {κ : Type w} {X : Finset ι} {Y : Finset κ} (h : X.card = Y.card) (y₀ : κ) :
    ∃ g : ι → κ, Set.InjOn g X ∧ (∀ v ∈ X, g v ∈ Y) ∧ ∀ w ∈ Y, ∃ v ∈ X, g v = w := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx⟩
  · have hY : Y = ∅ := Finset.card_eq_zero.1 (by rw [← h, Finset.card_empty])
    subst hY
    exact ⟨fun _ => y₀, by simp, by simp, by simp⟩
  · obtain ⟨y, hy⟩ : Y.Nonempty := Finset.card_pos.1 (h ▸ Finset.card_pos.2 ⟨x₀, hx⟩)
    obtain ⟨g, h1, h2, h3, -⟩ := exists_block h hx hy
    exact ⟨g, h1, h2, h3⟩

/-- Two pairs of training sets with the same sizes and the same number of common points are related
by a renaming of the observations; the two test points are carried along. -/
theorem exists_rename {ι : Type v} {κ : Type w} [DecidableEq ι] [DecidableEq κ] {S S' : Finset ι} {R R' : Finset κ}
    {i j : ι} {i' j' : κ} (hi : i ∈ S' \ S) (hj : j ∈ S \ S') (hi' : i' ∈ R' \ R) (hj' : j' ∈ R \ R')
    (h1 : S.card = R.card) (h2 : S'.card = R'.card) (h3 : (S ∩ S').card = (R ∩ R').card) :
    ∃ f : ι → κ, Set.InjOn f ↑(S ∪ S') ∧ S.image f = R ∧ S'.image f = R' ∧ f i = i' ∧ f j = j' := by
  have c1 : (S \ S').card = (R \ R').card := by
    have a := Finset.card_sdiff_add_card_inter S S'
    have b := Finset.card_sdiff_add_card_inter R R'
    omega
  have c2 : (S' \ S).card = (R' \ R).card := by
    have a := Finset.card_sdiff_add_card_inter S' S
    have b := Finset.card_sdiff_add_card_inter R' R
    rw [Finset.inter_comm] at a b
    omega
  obtain ⟨g₀, a1, a2, a3⟩ := exists_block' h3 i'
  obtain ⟨g₁, b1, b2, b3, b4⟩ := exists_block c1 hj hj'
  obtain ⟨g₂, d1, d2, d3, d4⟩ := exists_block c2 hi hi'
  simp only [Finset.mem_inter, Finset.mem_sdiff] at a2 a3 b2 b3 d2 d3 hi hj hi' hj'
  let f : ι → κ := fun v => if v ∈ S ∧ v ∈ S' then g₀ v else if v ∈ S then g₁ v else g₂ v
  have f0 : ∀ v, v ∈ S → v ∈ S' → f v = g₀ v := fun v h h' => by simp [f, h, h']
  have f1 : ∀ v, v ∈ S → v ∉ S' → f v = g₁ v := fun v h h' => by simp [f, h, h']
  have f2 : ∀ v, v ∉ S → f v = g₂ v := fun v h => by simp [f, h]
  have m0 : ∀ v, v ∈ S → v ∈ S' → f v ∈ R ∧ f v ∈ R' := fun v h h' => by rw [f0 v h h']; exact a2 v ⟨h, h'⟩
  have m1 : ∀ v, v ∈ S → v ∉ S' → f v ∈ R ∧ f v ∉ R' := fun v h h' => by rw [f1 v h h']; exact b2 v ⟨h, h'⟩
  have m2 : ∀ v, v ∈ S' → v ∉ S → f v ∈ R' ∧ f v ∉ R := fun v h h' => by rw [f2 v h']; exact d2 v ⟨h, h'⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw e
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hv hw
    by_cases v1 : v ∈ S <;> by_cases v2 : v ∈ S' <;> by_cases w1 : w ∈ S <;> by_cases w2 : w ∈ S'
    · rw [f0 v v1 v2, f0 w w1 w2] at e
      exact a1 (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨v1, v2⟩)) (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨w1, w2⟩)) e
    · exact absurd (e ▸ (m0 v v1 v2).2) (m1 w w1 w2).2
    · exact absurd (e ▸ (m0 v v1 v2).1) (m2 w w2 w1).2
    · exact absurd (hw.elim w1 w2) not_false
    · exact absurd (e.symm ▸ (m0 w w1 w2).2) (m1 v v1 v2).2
    · rw [f1 v v1 v2, f1 w w1 w2] at e
      exact b1 (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨v1, v2⟩)) (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨w1, w2⟩)) e
    · exact absurd (e ▸ (m1 v v1 v2).1) (m2 w w2 w1).2
    · exact absurd (hw.elim w1 w2) not_false
    · exact absurd (e.symm ▸ (m0 w w1 w2).1) (m2 v v2 v1).2
    · exact absurd (e.symm ▸ (m1 w w1 w2).1) (m2 v v2 v1).2
    · rw [f2 v v1, f2 w w1] at e
      exact d1 (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨v2, v1⟩)) (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨w2, w1⟩)) e
    · exact absurd (hw.elim w1 w2) not_false
    all_goals exact absurd (hv.elim v1 v2) not_false
  · ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases v2 : v ∈ S'
      · exact (m0 v hv v2).1
      · exact (m1 v hv v2).1
    · intro hw
      by_cases w2 : w ∈ R'
      · obtain ⟨v, ⟨v1, v2⟩, e⟩ := a3 w ⟨hw, w2⟩
        exact ⟨v, v1, (f0 v v1 v2).trans e⟩
      · obtain ⟨v, ⟨v1, v2⟩, e⟩ := b3 w ⟨hw, w2⟩
        exact ⟨v, v1, (f1 v v1 v2).trans e⟩
  · ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases v1 : v ∈ S
      · exact (m0 v v1 hv).2
      · exact (m2 v hv v1).1
    · intro hw
      by_cases w1 : w ∈ R
      · obtain ⟨v, ⟨v1, v2⟩, e⟩ := a3 w ⟨w1, hw⟩
        exact ⟨v, v2, (f0 v v1 v2).trans e⟩
      · obtain ⟨v, ⟨v2, v1⟩, e⟩ := d3 w ⟨hw, w1⟩
        exact ⟨v, v2, (f2 v v1).trans e⟩
  · rw [f2 i hi.2]; exact d4
  · rw [f1 j hj.1 hj.2]; exact b4

/-- The covariance is unchanged by a renaming which is injective on the union of the training sets. -/
theorem crossCov_image [IsProbabilityMeasure P] {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S S' : Finset ι} {i j : ι} (hi : i ∈ S') (hj : j ∈ S)
    {f : ι → κ} (hf : Set.InjOn f ↑(S ∪ S')) :
    A.crossCov P (S.image f) (S'.image f) (f i) (f j) = A.crossCov P S S' i j := by
  let U := S ∪ S'
  let e₁ : U ↪ ι := Function.Embedding.subtype _
  let e₂ : U ↪ κ := ⟨fun v => f v, fun a b h => Subtype.ext (hf (Finset.mem_coe.2 a.2) (Finset.mem_coe.2 b.2) h)⟩
  let i₀ : U := ⟨i, Finset.mem_union_right _ hi⟩
  let j₀ : U := ⟨j, Finset.mem_union_left _ hj⟩
  have hS : (S.subtype (· ∈ U)).map e₁ = S := Finset.subtype_map_of_mem fun v hv => Finset.mem_union_left _ hv
  have hS' : (S'.subtype (· ∈ U)).map e₁ = S' := Finset.subtype_map_of_mem fun v hv => Finset.mem_union_right _ hv
  have hI : ∀ V : Finset U, V.map e₂ = (V.map e₁).image f := fun V => by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]; rfl
  have k1 := A.crossCov_map P e₁ (S.subtype (· ∈ U)) (S'.subtype (· ∈ U)) i₀ j₀
  have k2 := A.crossCov_map P e₂ (S.subtype (· ∈ U)) (S'.subtype (· ∈ U)) i₀ j₀
  rw [hI, hI, hS, hS'] at k2
  rw [hS, hS'] at k1
  exact k2.trans k1.symm

/-- `c(S,S')` depends only on the sizes of `S`, `S'` and `S ∩ S'`. -/
theorem crossCov_eq_of_card [IsProbabilityMeasure P] {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S S' : Finset ι} {R R' : Finset κ}
    {i j : ι} {i' j' : κ} (hi : i ∈ S' \ S) (hj : j ∈ S \ S') (hi' : i' ∈ R' \ R) (hj' : j' ∈ R \ R')
    (h1 : S.card = R.card) (h2 : S'.card = R'.card) (h3 : (S ∩ S').card = (R ∩ R').card) :
    A.crossCov P S S' i j = A.crossCov P R R' i' j' := by
  obtain ⟨f, hf, rfl, rfl, rfl, rfl⟩ := exists_rename hi hj hi' hj' h1 h2 h3
  exact (A.crossCov_image P (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hj).1 hf).symm

/-! ## Every family of symmetric rules is a learner -/

/-- Two samples of the same size with the same multiset of values differ by a permutation. -/
theorem exists_perm_of_map_eq {Z : Type u} {s : ℕ} (x y : Fin s → Z)
    (h : (univ : Finset (Fin s)).val.map x = univ.val.map y) : ∃ σ : Equiv.Perm (Fin s), x = y ∘ σ := by
  classical
  have hc : ∀ c : Z, Fintype.card {i // x i = c} = Fintype.card {i // y i = c} := fun c => by
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val, eq_comm (b := c)]
    exact h1
  refine ⟨Equiv.ofFiberEquiv (f := x) (g := y) fun c => Fintype.equivOfCardEq (hc c), funext fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- Nothing is lost by the use of multisets: every family of loss functions `ℓ_s(z; z_1, …, z_s)`, one for each
training size `s`, that is symmetric in the training points, measurable, and bounded for each size, is a
`Learner`. -/
theorem exists_of_symmetric {Z : Type u} [MeasurableSpace Z] (ℓ : ∀ s : ℕ, (Fin s → Z) → Z → ℝ)
    (sym : ∀ (s : ℕ) (σ : Equiv.Perm (Fin s)) (x : Fin s → Z), ℓ s (x ∘ σ) = ℓ s x)
    (mea : ∀ s : ℕ, Measurable fun q : (Fin s → Z) × Z => ℓ s q.1 q.2)
    (bou : ∀ s : ℕ, ∃ M : ℝ, ∀ x z, |ℓ s x z| ≤ M) :
    ∃ A : Learner Z, ∀ (s : ℕ) (x : Fin s → Z), A.loss (univ.val.map x) = ℓ s x := by
  have hen : ∀ S : Multiset Z, ∃ y : Fin S.card → Z, univ.val.map y = S := fun S => by
    induction S using Quotient.inductionOn with
    | h l => exact ⟨fun i => l.get i, by
        show (univ : Finset (Fin l.length)).val.map l.get = (l : Multiset Z)
        rw [Fin.univ_val_map, List.ofFn_get]⟩
  choose en hen using hen
  have key : ∀ (s : ℕ) (x : Fin s → Z), ℓ (univ.val.map x).card (en (univ.val.map x)) = ℓ s x := fun s x => by
    have : ∀ (t : ℕ) (y : Fin t → Z), t = s → univ.val.map y = univ.val.map x → ℓ t y = ℓ s x := by
      rintro t y rfl h
      obtain ⟨σ, rfl⟩ := exists_perm_of_map_eq y x h
      exact sym _ σ x
    exact this _ _ (by simp) (hen _)
  refine ⟨⟨fun S z => ℓ S.card (en S) z, fun s => ?_, fun s => ?_⟩, fun s x => key s x⟩
  · have : (fun q : (Fin s → Z) × Z => ℓ (univ.val.map q.1).card (en (univ.val.map q.1)) q.2)
        = fun q => ℓ s q.1 q.2 := funext fun q => by rw [key]
    rw [this]; exact mea s
  · obtain ⟨M, hM⟩ := bou s
    exact ⟨M, by rintro S rfl z; exact hM _ z⟩

end Learner
end CVNet
