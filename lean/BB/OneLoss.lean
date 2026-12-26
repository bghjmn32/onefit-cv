import BB.Exact
/-! # One fixed evaluation loss for all numbers of folds, fold sizes and levels -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Congr
variable {N K b : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] {ev ev' : O → Y → ℝ}

lemma Regular.congr_loss {A : BBRule (Fin N) Y O} {P : Measure (Fin N × Y)} (e : lossOf A ev = lossOf A ev')
    (h : Regular K b ev A P) : Regular K b ev' A P :=
  ⟨h.prob, h.unif, h.meas_obs, e ▸ h.meas_tgt, e ▸ h.int_loss, e ▸ h.int_mom⟩

lemma Lvl.congr_loss {M : BBRule (Fin N) Y O × Measure (Fin N × Y)} (e : lossOf M.1 ev = lossOf M.1 ev')
    {σ c ρ : ℝ} {J : ℕ} (h : Lvl K b ev σ c ρ J M) : Lvl K b ev' σ c ρ J M :=
  ⟨h.reg.congr_loss e, e ▸ h.sq, e ▸ h.D, e ▸ h.C, e ▸ h.cdf, e ▸ h.dh⟩

omit [MeasurableSpace O] in
lemma cover_congr_loss {A : BBRule (Fin N) Y O} {P : Measure (Fin N × Y)} (e : lossOf A ev = lossOf A ev')
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)) :
    bbCover A ev P ν C = bbCover A ev' P ν C := by
  unfold bbCover; rw [e]

end Congr

/-- Layer number: (number of folds, points per fold, index of the accuracy). -/
abbrev Tag := ℕ × ℕ × ℕ

/-- The label is left as it is. -/
def Code.refl (Y : Type*) [MeasurableSpace Y] : Code Y Y :=
  ⟨id, id, MeasurableEmbedding.id, measurable_id, fun _ => rfl⟩

/-- Writes a pair (layer number, real number) as one real number. -/
noncomputable def tagEnc (q : Tag × ℝ) : ℝ := embeddingReal (Tag × ℝ) q
/-- Reads the pair (layer number, real number) back. -/
noncomputable def tagDec (x : ℝ) : Tag × ℝ := (measurableEmbedding_embeddingReal (Tag × ℝ)).invFun x

lemma measurable_tagDec : Measurable tagDec := (measurableEmbedding_embeddingReal (Tag × ℝ)).measurable_invFun
lemma tagDec_enc (q : Tag × ℝ) : tagDec (tagEnc q) = q :=
  (measurableEmbedding_embeddingReal (Tag × ℝ)).leftInverse_invFun q

/-- The model output carries the layer number `t`. -/
noncomputable def Code.tag (t : Tag) : Code ℝ ℝ where
  i r := tagEnc (t, r)
  j x := (tagDec x).2
  emb := (measurableEmbedding_embeddingReal (Tag × ℝ)).comp (measurableEmbedding_prodMk_left t)
  mj := measurable_snd.comp measurable_tagDec
  inv r := by
    show (tagDec (tagEnc (t, r))).2 = r
    rw [tagDec_enc]

/-- The fixed evaluation loss: reads the layer number off the model output and scores with the
loss of that layer. -/
noncomputable def oneLoss (evs : Tag → ℝ → ℝ → ℝ) (o y : ℝ) : ℝ := evs (tagDec o).1 (tagDec o).2 y

lemma measurable_oneLoss {evs : Tag → ℝ → ℝ → ℝ} (h : ∀ t, Measurable (Function.uncurry (evs t))) :
    Measurable (Function.uncurry (oneLoss evs)) := by
  have h1 : Measurable fun q : Tag × (ℝ × ℝ) => evs q.1 q.2.1 q.2.2 := measurable_from_prod_countable_right h
  have h2 : Measurable fun p : ℝ × ℝ => ((tagDec p.1).1, ((tagDec p.1).2, p.2)) := by
    have h3 : Measurable fun p : ℝ × ℝ => tagDec p.1 := measurable_tagDec.comp measurable_fst
    exact (measurable_fst.comp h3).prodMk ((measurable_snd.comp h3).prodMk measurable_snd)
  exact h1.comp h2

lemma lossOf_tag (evs : Tag → ℝ → ℝ → ℝ) (t : Tag) {N : ℕ} (M : BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ)) :
    lossOf (trM (Code.refl ℝ) (Code.tag t) M).1 (trEv (Code.refl ℝ) (Code.tag t) (evs t))
      = lossOf (trM (Code.refl ℝ) (Code.tag t) M).1 (oneLoss evs) := by
  funext S z
  show evs t (tagDec (tagEnc (t, M.1 (S.map (trPt id)) z.1))).2 z.2
    = evs (tagDec (tagEnc (t, M.1 (S.map (trPt id)) z.1))).1 (tagDec (tagEnc (t, M.1 (S.map (trPt id)) z.1))).2 z.2
  rw [tagDec_enc]

/-- One layer, written as a statement about the loss `ev`: the easy and the hard family meet the
requirements, and the finite-sample lower bound holds for every black-box confidence set. Layer
`j` uses `c* = μ_{K,b}(1-1/(j+2))`, `ρ = 1/(j+3)` and `J = j` points. -/
def LayerPack (K b j : ℕ) (ev : ℝ → ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (σ : ℝ) (Easy Hard : Set (BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ))),
    0 < σ ∧ Easy.Nonempty ∧ Hard.Nonempty ∧ (∀ Q ∈ Easy, Lvl K b ev σ 0 (rhq j) j Q) ∧
    (∀ Q ∈ Hard, Lvl K b ev σ (csq K b j) (rhq j) j Q) ∧
    ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (C : Set ((ObsSpace K b (Fin N) ℝ ℝ × 𝒰) × ℝ)) (β : ℝ), MeasurableSet C → 0 < β → β + 3 * rhq j < 1 →
      (∀ Q ∈ Hard, ENNReal.ofReal (1 - β) ≤ bbCover Q.1 ev Q.2 ν C) →
      ∃ Q ∈ Easy, ENNReal.ofReal (σ * (2 * ((√(1 + csq K b j) - rhq j) * √(1 / ((K : ℝ) * b)))
        * zq ((β + 3 * rhq j) / 2))) ≤ bbWidth Q.1 Q.2 ν C

lemma layer_exists {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (j : ℕ) :
    ∃ ev : ℝ → ℝ → ℝ, Measurable (Function.uncurry ev) ∧ (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧ LayerPack K b j ev := by
  obtain ⟨N, ev, σ, Easy, Hard, mev, ev01, hσ, ne₀, ne₁, L₀, L₁, low⟩ :=
    level_pack_real.{0} K b hK hb (csq_mem hK hb j).1 (csq_mem hK hb j).2 (rhq_pos j) (by linarith [rhq_le j]) j
  exact ⟨ev, mev, ev01, N, σ, Easy, Hard, hσ, ne₀, ne₁, L₀, L₁, low⟩

lemma LayerPack.tag {evs : Tag → ℝ → ℝ → ℝ} {K b j : ℕ} (h : LayerPack K b j (evs (K, b, j))) :
    LayerPack K b j (oneLoss evs) := by
  obtain ⟨N, σ, Easy, Hard, hσ, ne₀, ne₁, L₀, L₁, low⟩ := h
  let t : Tag := (K, b, j)
  let f := trM (N := N) (Code.refl ℝ) (Code.tag t)
  refine ⟨N, σ, f '' Easy, f '' Hard, hσ, ne₀.image _, ne₁.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact ((L₀ M hM).tr (Code.refl ℝ) (Code.tag t)).congr_loss (lossOf_tag evs t M)
  · rintro _ ⟨M, hM, rfl⟩
    exact ((L₁ M hM).tr (Code.refl ℝ) (Code.tag t)).congr_loss (lossOf_tag evs t M)
  · intro 𝒰 _ ν _ C β hC hβ hβ1 hcov
    obtain ⟨M, hM, hw⟩ := low 𝒰 ν (trC (Code.refl ℝ) (Code.tag t) C) β
      (measurableSet_trC (Code.refl ℝ) (Code.tag t) hC) hβ hβ1 fun M hM => by
        have := (L₁ M hM).reg.prob
        have h2 := hcov _ (mem_image_of_mem f hM)
        rw [← cover_congr_loss (lossOf_tag evs t M)] at h2
        rwa [show bbCover (f M).1 (trEv (Code.refl ℝ) (Code.tag t) (evs t)) (f M).2 ν C
          = bbCover M.1 (evs t) M.2 ν (trC (Code.refl ℝ) (Code.tag t) C) from
            cover_tr (Code.refl ℝ) (Code.tag t) ν C] at h2
    have := (L₀ M hM).reg.prob
    refine ⟨_, mem_image_of_mem f hM, ?_⟩
    rw [show bbWidth (f M).1 (f M).2 ν C = bbWidth M.1 M.2 ν (trC (Code.refl ℝ) (Code.tag t) C) from
      width_tr (Code.refl ℝ) (Code.tag t) ν C]
    exact hw

theorem one_loss_packs : ∃ ev : ℝ → ℝ → ℝ, Measurable (Function.uncurry ev) ∧ (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧
    ∀ K b j : ℕ, 2 ≤ K → 1 ≤ b → LayerPack K b j ev := by
  have layer : ∀ t : Tag, ∃ ev : ℝ → ℝ → ℝ, Measurable (Function.uncurry ev) ∧
      (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧ (2 ≤ t.1 → 1 ≤ t.2.1 → LayerPack t.1 t.2.1 t.2.2 ev) := fun t => by
    by_cases h : 2 ≤ t.1 ∧ 1 ≤ t.2.1
    · obtain ⟨ev, h1, h2, h3⟩ := layer_exists h.1 h.2 t.2.2
      exact ⟨ev, h1, h2, fun _ _ => h3⟩
    · exact ⟨fun _ _ => 0, measurable_const, fun _ _ => by simp, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose evs mevs evs01 pk using layer
  exact ⟨oneLoss evs, measurable_oneLoss mevs, fun o y => evs01 _ _ _,
    fun K b j hK hb => (pk (K, b, j) hK hb).tag⟩

lemma cover_rhatI_ge {N K b : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] {ev : O → Y → ℝ}
    {A : BBRule (Fin N) Y O} {P : Measure (Fin N × Y)} [IsProbabilityMeasure P] (w : ℝ) :
    (sampleLaw K b P) {x | |Rhat (lossTable (lossOf A ev) x) - Rbar (lossOf A ev) P x| ≤ w}
      ≤ bbCover A ev P (Measure.dirac ()) (rhatI K b ev w) := by
  have m1 : Measurable fun x : Pt K b → Fin N × Y => (x, ()) := measurable_id.prodMk measurable_const
  unfold bbCover
  rw [Measure.prod_dirac]
  refine le_trans (le_of_eq ?_) (Measure.le_map_apply m1.aemeasurable _)
  congr 1
  ext x
  show |Rhat (lossTable (lossOf A ev) x) - Rbar (lossOf A ev) P x| ≤ w
    ↔ |Rbar (lossOf A ev) P x - Rhat (tblOf ev (obs A x))| ≤ w
  rw [tblOf_obs, abs_sub_comm]

lemma cover_of_lvl {α τ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hτ : zq (α / 2) < τ) :
    ∃ (J₀ : ℕ) (ρ₀ : ℝ), 0 < ρ₀ ∧ ∀ {N K b : ℕ} {ev : ℝ → ℝ → ℝ} {σ c ρ w : ℝ} {J : ℕ}
      {M : BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ)}, Lvl K b ev σ c ρ J M → 0 < σ → J₀ ≤ J → ρ ≤ ρ₀ →
        τ * (σ * √((1 + c) / ((K : ℝ) * b))) ≤ w →
        ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ()) (rhatI K b ev w) := by
  have hz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  have h1 : 1 - α / 2 < Phi τ := by rw [← hz]; exact Phi_strictMono hτ
  have h2 : Phi (-τ) < α / 2 := by rw [Phi_neg]; linarith
  obtain ⟨j₁, a1, a2⟩ := exists_dense_lt h1
  obtain ⟨j₂, b1, b2⟩ := exists_dense_gt h2
  refine ⟨max j₁ j₂ + 1, (Phi (denseSeq ℝ j₁) - Phi (denseSeq ℝ j₂) - (1 - α)) / 2, by linarith, ?_⟩
  intro N K b ev σ c ρ w J M h hσ hJ hρ hw
  have := h.reg.prob
  set w₀ := σ * √((1 + c) / ((K : ℝ) * b)) with hw₀
  have hw00 : 0 ≤ w₀ := by positivity
  let err : (Pt K b → Fin N × ℝ) → ℝ := fun x =>
    Rhat (lossTable (lossOf M.1 ev) x) - Rbar (lossOf M.1 ev) M.2 x
  have k1 : -ρ ≤ (sampleLaw K b M.2).real {x | err x ≤ denseSeq ℝ j₁ * w₀} - Phi (denseSeq ℝ j₁) :=
    (abs_le.1 (h.cdf j₁ (by omega))).1
  have k2 : (sampleLaw K b M.2).real {x | err x ≤ denseSeq ℝ j₂ * w₀} - Phi (denseSeq ℝ j₂) ≤ ρ :=
    (abs_le.1 (h.cdf j₂ (by omega))).2
  have sub : {x | err x ≤ denseSeq ℝ j₁ * w₀} ⊆ {x | |err x| ≤ w} ∪ {x | err x ≤ denseSeq ℝ j₂ * w₀} :=
    fun x hx => by
      by_cases h3 : err x ≤ denseSeq ℝ j₂ * w₀
      · exact Or.inr h3
      · left
        have hx' : err x ≤ denseSeq ℝ j₁ * w₀ := hx
        have m1 : denseSeq ℝ j₁ * w₀ ≤ τ * w₀ := mul_le_mul_of_nonneg_right a1.le hw00
        have m2 : -τ * w₀ ≤ denseSeq ℝ j₂ * w₀ := mul_le_mul_of_nonneg_right b1.le hw00
        rw [neg_mul] at m2
        show |err x| ≤ w
        rw [abs_le]
        constructor <;> linarith [not_le.1 h3]
  have k3 : (sampleLaw K b M.2).real {x | err x ≤ denseSeq ℝ j₁ * w₀}
      ≤ (sampleLaw K b M.2).real {x | |err x| ≤ w} + (sampleLaw K b M.2).real {x | err x ≤ denseSeq ℝ j₂ * w₀} :=
    (measureReal_mono sub).trans (measureReal_union_le _ _)
  refine le_trans ?_ (cover_rhatI_ge w)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  show 1 - α ≤ (sampleLaw K b M.2).real {x | |err x| ≤ w}
  linarith

theorem finite_of_packs {ev : ℝ → ℝ → ℝ} {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (pk : ∀ j, LayerPack K b j ev)
    {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (N : ℕ) (σ : ℝ) (Easy Hard : Set (BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ))),
      0 < σ ∧ Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
        ∧ |Cn K b (lossOf M.1 ev) M.2| ≤ η * σ ^ 2) ∧
      (∀ M ∈ Hard, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
        ∧ |Cn K b (lossOf M.1 ev) M.2 - mu K b * σ ^ 2| ≤ η * σ ^ 2) ∧
      (∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) ℝ ℝ × 𝒰) × ℝ)), MeasurableSet C →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K b) - η)
          * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) ≤ bbWidth M.1 M.2 ν C) ∧
      (∀ M ∈ Easy ∪ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev (σ * ((√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) ∧
      (∀ M ∈ Easy, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev (σ * ((1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) := by
  have hμ := mu_pos hK hb
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : 0 < (K : ℝ) * b := mul_pos hK' hb'
  set z := zq (α / 2) with hzd
  set r := √(1 / ((K : ℝ) * b)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  set s := √(1 + mu K b) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hηz := mul_pos hη hz
  have t1 : z < (s + η) * z / s := by rw [lt_div_iff₀ hs0]; linarith
  have t2 : z < (1 + η) * z := by linarith
  obtain ⟨J₁, ρ₁, hρ₁, c₁⟩ := cover_of_lvl hα hα1 t1
  obtain ⟨J₂, ρ₂, hρ₂, c₂⟩ := cover_of_lvl hα hα1 t2
  set l := max (s - η) 0 with hl
  have hl0 : 0 ≤ l := le_max_right _ _
  have hls : l < s := max_lt (by linarith) hs0
  have cslim : Tendsto (fun j => csq K b j) atTop (𝓝 (mu K b)) := by
    have h1 := ((one_div_add_tendsto 2).const_sub 1).const_mul (mu K b)
    rw [sub_zero, mul_one] at h1
    exact h1
  have g1 : Tendsto (fun j => rhq j + (mu K b - csq K b j)) atTop (𝓝 0) := by
    simpa using rhq_tendsto.add (cslim.const_sub (mu K b))
  have g2 : Tendsto (fun j => α + 3 * rhq j) atTop (𝓝 α) := by
    simpa using (rhq_tendsto.const_mul 3).const_add α
  have Flim : Tendsto (fun j => (√(1 + csq K b j) - rhq j) * zq ((α + 3 * rhq j) / 2)) atTop (𝓝 (s * z)) := by
    have h1 : Tendsto (fun j => √(1 + csq K b j)) atTop (𝓝 s) :=
      (Real.continuous_sqrt.tendsto _).comp (cslim.const_add 1)
    have h2 : Tendsto (fun j => zq ((α + 3 * rhq j) / 2)) atTop (𝓝 z) :=
      (zq_continuousAt (by linarith) (by linarith)).tendsto.comp (g2.div_const 2)
    simpa using (h1.sub rhq_tendsto).mul h2
  have Glim : Tendsto (fun j => l * z * √(1 + rhq j)) atTop (𝓝 (l * z)) := by
    have h1 : Tendsto (fun j => √(1 + rhq j)) atTop (𝓝 √(1 + 0)) :=
      (Real.continuous_sqrt.tendsto _).comp (rhq_tendsto.const_add 1)
    simpa using h1.const_mul (l * z)
  obtain ⟨j, e1, e2, e3, e4, e5, e6, e7⟩ := ((eventually_ge_atTop J₁).and ((eventually_ge_atTop J₂).and
    ((rhq_tendsto.eventually (gt_mem_nhds hρ₁)).and ((rhq_tendsto.eventually (gt_mem_nhds hρ₂)).and
      ((g1.eventually (gt_mem_nhds hη)).and ((g2.eventually (gt_mem_nhds hα1)).and
        (Glim.eventually_lt Flim (mul_lt_mul_of_pos_right hls hz)))))))).exists
  obtain ⟨N, σ, Easy, Hard, hσ, ne₀, ne₁, L₀, L₁, low⟩ := pk j
  have hcs := csq_mem hK hb j
  have hρ := rhq_pos j
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hρη : rhq j ≤ η := by linarith [hcs.2]
  refine ⟨N, σ, Easy, Hard, hσ, ne₀, ne₁, fun M hM => ⟨(L₀ M hM).reg, ?_, ?_⟩,
    fun M hM => ⟨(L₁ M hM).reg, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (L₀ M hM).D.trans (mul_le_mul_of_nonneg_right hρη hσ2.le)
  · have h1 := (L₀ M hM).C
    rw [zero_mul, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hρη hσ2.le)
  · exact (L₁ M hM).D.trans (mul_le_mul_of_nonneg_right hρη hσ2.le)
  · have h1 := (L₁ M hM).C
    have h2 : |csq K b j * σ ^ 2 - mu K b * σ ^ 2| = (mu K b - csq K b j) * σ ^ 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hσ2, abs_sub_comm, abs_of_pos (by linarith [hcs.2])]
    calc _ ≤ |Cn K b (lossOf M.1 ev) M.2 - csq K b j * σ ^ 2| + |csq K b j * σ ^ 2 - mu K b * σ ^ 2| :=
          abs_sub_le _ _ _
      _ ≤ rhq j * σ ^ 2 + (mu K b - csq K b j) * σ ^ 2 := add_le_add h1 h2.le
      _ = (rhq j + (mu K b - csq K b j)) * σ ^ 2 := by ring
      _ ≤ η * σ ^ 2 := mul_le_mul_of_nonneg_right e5.le hσ2.le
  · intro 𝒰 _ ν _ C hC hcov
    obtain ⟨M, hM, hw⟩ := low 𝒰 ν C α hC hα e6 hcov
    refine ⟨M, hM, (ENNReal.ofReal_le_ofReal ?_).trans hw⟩
    have hD := (abs_le.1 (L₀ M hM).D).2
    have hD' : Dn K b (lossOf M.1 ev) M.2 ≤ (1 + rhq j) * σ ^ 2 := by linarith
    have sq1 : √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)) ≤ √(1 + rhq j) * σ * r := by
      calc _ ≤ √((1 + rhq j) * σ ^ 2 / ((K : ℝ) * b)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hD' hn.le)
        _ = _ := by
            rw [show (1 + rhq j) * σ ^ 2 / ((K : ℝ) * b) = (1 + rhq j) * (σ ^ 2 * (1 / ((K : ℝ) * b))) by ring,
              Real.sqrt_mul (by linarith), Real.sqrt_mul hσ2.le, Real.sqrt_sq hσ.le, mul_assoc]
    calc (s - η) * (2 * z * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))
        ≤ l * (2 * z * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ l * (2 * z * (√(1 + rhq j) * σ * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq1 (by positivity)) hl0
      _ = 2 * σ * r * (l * z * √(1 + rhq j)) := by ring
      _ ≤ 2 * σ * r * ((√(1 + csq K b j) - rhq j) * zq ((α + 3 * rhq j) / 2)) :=
          mul_le_mul_of_nonneg_left e7.le (by positivity)
      _ = _ := by ring
  · have key : ∀ c : ℝ, 0 ≤ c → c ≤ mu K b →
        (s + η) * z / s * (σ * √((1 + c) / ((K : ℝ) * b))) ≤ σ * ((s + η) * (z * r)) := fun c hc0 hc => by
      have h1 : √((1 + c) / ((K : ℝ) * b)) ≤ s * r := by
        rw [hs, hr, ← Real.sqrt_mul (by linarith)]
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ (s + η) * z / s * (σ * (s * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hσ.le) (by positivity)
        _ = _ := by field_simp
    rintro M (hM | hM)
    · exact c₁ (L₀ M hM) hσ e1 e3.le (key 0 le_rfl hμ.le)
    · exact c₁ (L₁ M hM) hσ e1 e3.le (key _ hcs.1.le hcs.2.le)
  · intro M hM
    refine c₂ (L₀ M hM) hσ e2 e4.le (le_of_eq ?_)
    rw [add_zero]; ring

/-- The black-box price theorem with one fixed evaluation loss. There is a measurable evaluation
loss `ev : ℝ → ℝ → ℝ` (prediction, label ↦ loss, with values in `[0,1]`) for which the following
holds. Finite samples: for all `K ≥ 2`, `b ≥ 1`, `0 < α < 1`, `η > 0` there are a number `N` of
inputs, a public scale `σ > 0` and two families `Easy`, `Hard` of (rule, population) with real
labels and models `Fin N → ℝ` such that (1) both families are nonempty, every member is regular
(uniform input marginal) with `|D-σ²| ≤ ησ²`, and `|C| ≤ ησ²` on the easy, `|C-μ_{K,b}σ²| ≤ ησ²`
on the hard family; (2) every confidence set that sees all labelled data, the split, the values
of the `K` fold models and of the final model at all inputs, may be randomised and knows the two
families and all parameters, and that has coverage at least `1-α` on every member of the hard
family, has expected width at least `(√(1+μ_{K,b}) - η)·2z_{α/2}√(D/n)` on some member of the
easy family; (3) `R̂ ± (√(1+μ_{K,b}) + η)z_{α/2}σ/√n` has coverage at least `1-α` on every member
of both families; (4) on the easy family alone `R̂ ± (1+η)z_{α/2}σ/√n` suffices. Asymptotics: for
all `K ≥ 2` and all fold sizes `b m ≥ 2` tending to infinity there are numbers of inputs `N m`
such that for all `0 < α < 1` the least asymptotic ratio of expected to textbook width among
black-box methods that are asymptotically valid on the class "blind to the split, `D̂` relatively
consistent, normal limit" is exactly `√(1+μ_K)`, and it is attained; the number is the same if
widths are counted only on sequences with `C_n/D_n → 0`. -/
theorem blackbox_one_loss :
    ∃ (ev : ℝ → ℝ → ℝ) (mev : Measurable (Function.uncurry ev)), (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧
      (∀ K b : ℕ, 2 ≤ K → 1 ≤ b → ∀ α η : ℝ, 0 < α → α < 1 → 0 < η →
        ∃ (N : ℕ) (σ : ℝ) (Easy Hard : Set (BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ))),
          0 < σ ∧ Easy.Nonempty ∧ Hard.Nonempty ∧
          (∀ M ∈ Easy, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
            ∧ |Cn K b (lossOf M.1 ev) M.2| ≤ η * σ ^ 2) ∧
          (∀ M ∈ Hard, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
            ∧ |Cn K b (lossOf M.1 ev) M.2 - mu K b * σ ^ 2| ≤ η * σ ^ 2) ∧
          (∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
            (C : Set ((ObsSpace K b (Fin N) ℝ ℝ × 𝒰) × ℝ)), MeasurableSet C →
            (∀ M ∈ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 ν C) →
            ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K b) - η)
              * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) ≤ bbWidth M.1 M.2 ν C) ∧
          (∀ M ∈ Easy ∪ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
            (rhatI K b ev (σ * ((√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) ∧
          (∀ M ∈ Easy, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
            (rhatI K b ev (σ * ((1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b)))))))) ∧
      (∀ K : ℕ, 2 ≤ K → ∀ b : ℕ → ℕ, Tendsto b atTop atTop → (∀ m, 2 ≤ b m) →
        ∃ N : ℕ → ℕ, ∀ α : ℝ, 0 < α → α < 1 →
          IsLeast {lam : ℝ | ∃ M : BBMethod K (realEnv b N (fun _ => ev) (fun _ => mev)),
            M.Valid α ∧ M.CostLe α lam} √(1 + muLim K) ∧
          IsLeast {lam : ℝ | ∃ M : BBMethod K (realEnv b N (fun _ => ev) (fun _ => mev)),
            M.Valid α ∧ M.CostLeEasy α lam} √(1 + muLim K)) := by
  obtain ⟨ev, mev, ev01, pk⟩ := one_loss_packs
  refine ⟨ev, mev, ev01, fun K b hK hb α η hα hα1 hη =>
    finite_of_packs hK hb (fun j => pk K b j hK hb) hα hα1 hη, fun K hK b hb hb2 => ?_⟩
  have hb1 : ∀ m, 1 ≤ b m := fun m => by have := hb2 m; omega
  have pk' : ∀ m, LayerPack K (b m) m ev := fun m => pk K (b m) m hK (hb1 m)
  unfold LayerPack at pk'
  choose N σ Easy Hard hσ ne₀ ne₁ L₀ L₁ low using pk'
  exact ⟨N, fun α hα hα1 => exact_of_lower hK hα hα1 fun M hV =>
    lower_of_packs hK hb hb2 (fun _ => mev) (fun m => (csq_mem hK (hb1 m) m).1.le) (csq_tendsto hK hb)
      rhq_pos rhq_le rhq_tendsto tendsto_id hσ ne₀ ne₁ L₀ L₁ low hα hα1 M hV⟩

end PriceOfTable.BB
