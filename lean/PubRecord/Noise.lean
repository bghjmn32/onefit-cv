import PubRecord.Publish
import PubRecord.Tv
/-! # Published standard errors with secret noise -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {Q N P : Type*} [MeasurableSpace Q] [MeasurableSpace N] [MeasurableSpace P]

lemma tv_channel (μ : Measure Q) [IsProbabilityMeasure μ] (γ : Measure N) [IsProbabilityMeasure γ] {F : Q × N → P} {G : N → P}
    (mF : Measurable F) (mG : Measurable G) {Bad : Set Q} (mB : MeasurableSet Bad) {β τ : ℝ} (hβ : μ.real Bad ≤ β) (hτ : 0 ≤ τ)
    (h : ∀ q, q ∉ Bad → TVLe (γ.map fun ξ => F (q, ξ)) (γ.map G) τ) :
    TVLe ((μ.prod γ).map fun p => (p.1, F p)) ((μ.prod γ).map fun p => (p.1, G p.2)) (τ + β) := by
  intro S hS
  have m1 : Measurable fun p : Q × N => (p.1, F p) := measurable_fst.prodMk mF
  have m2 : Measurable fun p : Q × N => (p.1, G p.2) := measurable_fst.prodMk (mG.comp measurable_snd)
  rw [map_measureReal_apply m1 hS, map_measureReal_apply m2 hS]
  have e : ∀ T : Set (Q × N), MeasurableSet T → (μ.prod γ).real T = ∫ q, γ.real (Prod.mk q ⁻¹' T) ∂μ := fun T hT => by
    rw [measureReal_def, Measure.prod_apply hT, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => measureReal_nonneg)
      ((measurable_measure_prodMk_left hT).ennreal_toReal).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => (ofReal_measureReal (measure_ne_top _ _)).symm
  have i : ∀ T : Set (Q × N), MeasurableSet T → Integrable (fun q => γ.real (Prod.mk q ⁻¹' T)) μ := fun T hT =>
    Integrable.of_bound ((measurable_measure_prodMk_left hT).ennreal_toReal).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [e _ (m1 hS), e _ (m2 hS), ← integral_sub (i _ (m1 hS)) (i _ (m2 hS))]
  refine abs_integral_le_integral_abs.trans ?_
  have pt : ∀ q, |γ.real (Prod.mk q ⁻¹' ((fun p : Q × N => (p.1, F p)) ⁻¹' S))
      - γ.real (Prod.mk q ⁻¹' ((fun p : Q × N => (p.1, G p.2)) ⁻¹' S))| ≤ τ + Bad.indicator (fun _ => (1 : ℝ)) q := by
    intro q
    by_cases hq : q ∈ Bad
    · rw [Set.indicator_of_mem hq]
      have a1 : γ.real (Prod.mk q ⁻¹' ((fun p : Q × N => (p.1, F p)) ⁻¹' S)) ≤ 1 := measureReal_le_one
      have a2 : γ.real (Prod.mk q ⁻¹' ((fun p : Q × N => (p.1, G p.2)) ⁻¹' S)) ≤ 1 := measureReal_le_one
      have a3 : 0 ≤ γ.real (Prod.mk q ⁻¹' ((fun p : Q × N => (p.1, F p)) ⁻¹' S)) := measureReal_nonneg
      have a4 : 0 ≤ γ.real (Prod.mk q ⁻¹' ((fun p : Q × N => (p.1, G p.2)) ⁻¹' S)) := measureReal_nonneg
      rw [abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hq, add_zero]
      have h1 := h q hq (Prod.mk q ⁻¹' S) (measurable_prodMk_left hS)
      have mq : Measurable fun ξ => F (q, ξ) := mF.comp measurable_prodMk_left
      rw [map_measureReal_apply mq (measurable_prodMk_left hS), map_measureReal_apply mG (measurable_prodMk_left hS)] at h1
      exact h1
  refine (integral_mono ((i _ (m1 hS)).sub (i _ (m2 hS))).abs
    ((integrable_const τ).add ((integrable_const (1 : ℝ)).indicator mB)) pt).trans ?_
  have e2 : ∫ q, (τ + Bad.indicator (fun _ => (1 : ℝ)) q) ∂μ = τ + μ.real Bad := by
    rw [integral_add (integrable_const τ) ((integrable_const (1 : ℝ)).indicator mB), integral_indicator_const _ mB]
    simp
  exact e2.le.trans (by linarith)

lemma tv_lintegral_le {P₁ P₂ : Measure Q} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {ε m : ℝ} (h : TVLe P₁ P₂ ε) (hm : 0 < m)
    {f : Q → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x, f x ≤ ENNReal.ofReal m) :
    ∫⁻ x, f x ∂P₁ ≤ ∫⁻ x, f x ∂P₂ + ENNReal.ofReal (m * ε) := by
  have m0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have mt : ENNReal.ofReal m ≠ ∞ := ENNReal.ofReal_ne_top
  have h2 := h.lintegral_le (f := fun x => (ENNReal.ofReal m)⁻¹ * f x) (hf.const_mul _) fun x => by
    calc (ENNReal.ofReal m)⁻¹ * f x ≤ (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal m := by gcongr; exact h1 x
      _ = 1 := ENNReal.inv_mul_cancel m0 mt
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hf] at h2
  have h3 := mul_le_mul_right h2 (ENNReal.ofReal m)
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel m0 mt, one_mul, one_mul, ← ENNReal.ofReal_mul hm.le] at h3
  exact h3
end

/-- Noise whose total variation distance to its translate by `d` is at most `L·|d|`. The uniform
law on `[0,1]` is an example (`blur_unif`, with `L = 1`). -/
def Blur (η : Measure ℝ) (L : ℝ) : Prop := ∀ d : ℝ, TVLe (η.map (· + d)) η (L * |d|)

lemma icc_shift (a b : ℝ) (S : Set ℝ) :
    volume.real (S ∩ Set.Icc a (1 + a)) ≤ volume.real (S ∩ Set.Icc b (1 + b)) + |a - b| := by
  have fin : ∀ u v u' v' : ℝ, volume ((S ∩ Set.Icc u v) ∪ Set.Icc u' v') ≠ ∞ := fun u v u' v' =>
    ((measure_mono (Set.union_subset_union_left _ Set.inter_subset_right)).trans (measure_union_le _ _)).trans_lt
      (ENNReal.add_lt_top.2 ⟨by simp, by simp⟩) |>.ne
  rcases le_total b a with h | h
  · have sub : S ∩ Set.Icc a (1 + a) ⊆ (S ∩ Set.Icc b (1 + b)) ∪ Set.Icc (1 + b) (1 + a) := by
      rintro x ⟨hx, h1, h2⟩
      by_cases h3 : x ≤ 1 + b
      · exact Or.inl ⟨hx, h.trans h1, h3⟩
      · exact Or.inr ⟨(not_le.1 h3).le, h2⟩
    refine (measureReal_mono sub (fin _ _ _ _)).trans ((measureReal_union_le _ _).trans ?_)
    rw [Real.volume_real_Icc_of_le (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have sub : S ∩ Set.Icc a (1 + a) ⊆ (S ∩ Set.Icc b (1 + b)) ∪ Set.Icc a b := by
      rintro x ⟨hx, h1, h2⟩
      by_cases h3 : b ≤ x
      · exact Or.inl ⟨hx, h3, by linarith⟩
      · exact Or.inr ⟨h1, (not_le.1 h3).le⟩
    refine (measureReal_mono sub (fin _ _ _ _)).trans ((measureReal_union_le _ _).trans ?_)
    rw [Real.volume_real_Icc_of_le h, abs_of_nonpos (by linarith)]; linarith

lemma blur_unif : Blur (volume.restrict (Set.Icc 0 1)) 1 := by
  intro d S hS
  have h1 : ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (· + d)).real S = volume.real (S ∩ Set.Icc d (1 + d)) := by
    rw [map_measureReal_apply (measurable_add_const d) hS, measureReal_restrict_apply (measurable_add_const d hS)]
    have : (fun x => x + d) ⁻¹' S ∩ Set.Icc 0 1 = (fun x => x + d) ⁻¹' (S ∩ Set.Icc d (1 + d)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩
    rw [this, measureReal_def, measure_preimage_add_right, ← measureReal_def]
  have a := icc_shift d 0 S
  have b := icc_shift 0 d S
  rw [add_zero, sub_zero] at a
  rw [add_zero, zero_sub, abs_neg] at b
  rw [h1, measureReal_restrict_apply hS, one_mul, abs_le]
  constructor <;> linarith

lemma blur_shift {η : Measure ℝ} {L : ℝ} (h : Blur η L) {lam : ℝ} (hl : 0 < lam) (s s₀ : ℝ) :
    TVLe (η.map fun x => s + lam * x) (η.map fun x => s₀ + lam * x) (L * (|s - s₀| / lam)) := by
  have m : Measurable fun x : ℝ => s₀ + lam * x := by fun_prop
  have h1 := (h ((s - s₀) / lam)).map m
  rw [Measure.map_map m (measurable_add_const _), abs_div, abs_of_pos hl] at h1
  have e : ((fun x => s₀ + lam * x) ∘ fun x => x + (s - s₀) / lam) = fun x => s + lam * x := by
    funext x
    show s₀ + lam * (x + (s - s₀) / lam) = s + lam * x
    field_simp; ring
  rwa [e] at h1

lemma blur_pair {η : Measure ℝ} [IsProbabilityMeasure η] {L : ℝ} (h : Blur η L) {lam : ℝ} (hl : 0 < lam) (s₁ s₂ t₁ t₂ : ℝ) :
    TVLe ((η.prod η).map fun ξ => (s₁ + lam * ξ.1, s₂ + lam * ξ.2)) ((η.prod η).map fun ξ => (t₁ + lam * ξ.1, t₂ + lam * ξ.2))
      (L * (|s₁ - t₁| / lam) + L * (|s₂ - t₂| / lam)) := by
  have m : ∀ s, Measurable fun x : ℝ => s + lam * x := fun s => by fun_prop
  have e : ∀ s t, ((η.prod η).map fun ξ : ℝ × ℝ => (s + lam * ξ.1, t + lam * ξ.2))
      = (η.map fun x => s + lam * x).prod (η.map fun x => t + lam * x) := fun s t => (Measure.map_prod_map η η (m s) (m t)).symm
  rw [e, e]
  have p : ∀ s, IsProbabilityMeasure (η.map fun x => s + lam * x) := fun s => (Measure.isProbabilityMeasure_map_iff (m s).aemeasurable).2 inferInstance
  exact (tv_prod_left _ (blur_shift h hl s₁ t₁)).trans (tv_prod_right _ (blur_shift h hl s₂ t₂))

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰] {N : Type} [MeasurableSpace N]

/-- What the analyst sees: the loss columns of both learners at every step, the two published
numbers `w.2` and the public random numbers. `w.1` is (data, public random numbers). -/
noncomputable def seen (w : ((Pt κ₁.K J.b → J.Z) × 𝒰) × (ℝ × ℝ)) : PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰 :=
  (((lossA J w.1.1, lossB J w.1.1), w.2), w.1.2)

/-- Probability that a confidence set `C` computed from `seen` covers `R̄¹ - R̄²` when the
published numbers are `F ((data, public random numbers), hidden random numbers)`. -/
noncomputable def hidCover (ν : Measure 𝒰) (γ : Measure N) (F : ((Pt κ₁.K J.b → J.Z) × 𝒰) × N → ℝ × ℝ)
    (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) : ℝ :=
  ((J.law.prod ν).prod γ).real {p | (seen J (p.1, F p), gap J p.1.1) ∈ C}

/-- Expected length of the same set. -/
noncomputable def hidSize (ν : Measure 𝒰) (γ : Measure N) (F : ((Pt κ₁.K J.b → J.Z) × 𝒰) × N → ℝ × ℝ)
    (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p, volume {t : ℝ | (seen J (p.1, F p), t) ∈ C} ∂((J.law.prod ν).prod γ)

omit [MeasurableSpace 𝒰] in
lemma measurable_losses : Measurable fun x : Pt κ₁.K J.b → J.Z => (lossA J x, lossB J x) :=
  measurable_fst.comp (measurable_pub' J)

lemma measurable_seen : Measurable (seen J (𝒰 := 𝒰)) :=
  (((measurable_losses J).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
end

theorem PubPays.channel {κ : Const} {b : ℕ} {D : Pair κ b} {α δ q V ζ : ℝ} (h : PubPays.{v} D α δ q) (hδ : 0 < δ)
    (hs : 0 < D.hard.diff.s2 D.PH) (hV : D.hard.diff.s2 D.PH ≤ V) (hζ : ζ ≤ δ / 3)
    (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {N : Type} [MeasurableSpace N] (γ : Measure N)
    [IsProbabilityMeasure γ] {F : ((Pt κ.K b → D.Z) × 𝒰) × N → ℝ × ℝ} (mF : Measurable F) {G : N → ℝ × ℝ} (mG : Measurable G)
    (hH : TVLe (((D.hard.law.prod ν).prod γ).map fun p => (p.1, F p)) (((D.hard.law.prod ν).prod γ).map fun p => (p.1, G p.2)) ζ)
    (hE : TVLe (((D.easy.law.prod ν).prod γ).map fun p => (p.1, F p)) (((D.easy.law.prod ν).prod γ).map fun p => (p.1, G p.2)) ζ)
    {C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ)} (hC : MeasurableSet C) (hc : 1 - α - δ / 3 ≤ hidCover D.hard ν γ F C) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)))
      ≤ hidSize D.easy ν γ F C + ENNReal.ofReal (2 * √(V / (δ / 3 * D.easy.n)) * ζ) := by
  have hn : 0 < D.easy.n := D.easy.n_pos
  obtain ⟨M, hM⟩ : ∃ M, M = √(V / (δ / 3 * D.easy.n)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; have := hs.trans_le hV; positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Set ((PubIn κ.K b κ.T κ.T × (𝒰 × N)) × ℝ),
    C₀ = {p | (((p.1.1.1, G p.1.2.2), p.1.2.1), p.2) ∈ C} ∩ Between (pubLo (𝒰 × N) M) (pubHi (𝒰 × N) M) := ⟨_, rfl⟩
  have mC₀ : MeasurableSet C₀ := by
    rw [hC₀]
    refine MeasurableSet.inter ?_ (measurableSet_between (measurable_pubLo M) (measurable_pubHi M))
    have : Measurable fun p : (PubIn κ.K b κ.T κ.T × (𝒰 × N)) × ℝ => (((p.1.1.1, G p.1.2.2), p.1.2.1), p.2) := by fun_prop
    exact this hC
  have m1 : Measurable fun p : ((Pt κ.K b → D.Z) × 𝒰) × N => (p.1, F p) := measurable_fst.prodMk mF
  have m2 : Measurable fun p : ((Pt κ.K b → D.Z) × 𝒰) × N => (p.1, G p.2) := measurable_fst.prodMk (mG.comp measurable_snd)
  have cheb : 1 - δ / 3 ≤ pubCover D.hard (ν.prod γ) (pubLo (𝒰 × N) M) (pubHi (𝒰 × N) M) := by
    rw [hM]; exact pub_cheb D.hard (ν.prod γ) (α := δ / 3) (by linarith) hs hV
  have c1 : 1 - α - δ ≤ pubSetCover D.hard (ν.prod γ) C₀ := by
    obtain ⟨W, hW⟩ : ∃ W : Set ((Pt κ.K b → D.Z) × (𝒰 × N)), W = {q | pubLo (𝒰 × N) M (pub D.hard q.1, q.2) ≤ gap D.hard q.1 ∧
      gap D.hard q.1 ≤ pubHi (𝒰 × N) M (pub D.hard q.1, q.2)} := ⟨_, rfl⟩
    have mP : Measurable fun q : (Pt κ.K b → D.Z) × (𝒰 × N) => ((pub D.hard q.1, q.2), gap D.hard q.1) :=
      (((measurable_pub' D.hard).comp measurable_fst).prodMk measurable_snd).prodMk ((measurable_gap D.hard).comp measurable_fst)
    have mW : MeasurableSet W := by
      rw [hW]; exact mP (measurableSet_between (measurable_pubLo M) (measurable_pubHi M))
    have hWc : (D.hard.law.prod (ν.prod γ)).real Wᶜ ≤ δ / 3 := by
      rw [probReal_compl_eq_one_sub mW]
      have : (D.hard.law.prod (ν.prod γ)).real W = pubCover D.hard (ν.prod γ) (pubLo (𝒰 × N) M) (pubHi (𝒰 × N) M) := by rw [hW]; rfl
      linarith
    obtain ⟨S, hS⟩ : ∃ S : Set (((Pt κ.K b → D.Z) × 𝒰) × (ℝ × ℝ)), S = {w | (seen D.hard w, gap D.hard w.1.1) ∈ C} := ⟨_, rfl⟩
    have mS : MeasurableSet S := by
      rw [hS]
      exact ((measurable_seen D.hard).prodMk ((measurable_gap D.hard).comp (measurable_fst.comp measurable_fst))) hC
    have b1 := (abs_le.1 (hH S mS)).2
    rw [map_measureReal_apply m1 mS, map_measureReal_apply m2 mS] at b1
    have b2 : 1 - α - δ / 3 ≤ ((D.hard.law.prod ν).prod γ).real ((fun p => (p.1, F p)) ⁻¹' S) := by rw [hS]; exact hc
    obtain ⟨A, hA⟩ : ∃ A : Set ((Pt κ.K b → D.Z) × (𝒰 × N)), A = {q | (seen D.hard ((q.1, q.2.1), G q.2.2), gap D.hard q.1) ∈ C} := ⟨_, rfl⟩
    have mA : MeasurableSet A := by
      rw [hA]
      have m3 : Measurable fun q : (Pt κ.K b → D.Z) × (𝒰 × N) => ((q.1, q.2.1), G q.2.2) := by fun_prop
      exact (((measurable_seen D.hard).comp m3).prodMk ((measurable_gap D.hard).comp measurable_fst)) hC
    have b3 : ((D.hard.law.prod ν).prod γ).real ((fun p => (p.1, G p.2)) ⁻¹' S) = (D.hard.law.prod (ν.prod γ)).real A := by
      rw [measureReal_def, measureReal_def, ← (measurePreserving_prodAssoc D.hard.law ν γ).measure_preimage mA.nullMeasurableSet, hS, hA]
      rfl
    have sub : A ⊆ {q | ((pub D.hard q.1, q.2), gap D.hard q.1) ∈ C₀} ∪ Wᶜ := by
      intro q hq
      by_cases h2 : q ∈ W
      · left
        rw [hW] at h2
        rw [hA] at hq
        rw [hC₀]
        exact ⟨hq, h2⟩
      · exact Or.inr h2
    have a1 := measureReal_mono (μ := D.hard.law.prod (ν.prod γ)) sub (measure_ne_top _ _)
    have a2 := measureReal_union_le (μ := D.hard.law.prod (ν.prod γ)) {q | ((pub D.hard q.1, q.2), gap D.hard q.1) ∈ C₀} Wᶜ
    show 1 - α - δ ≤ (D.hard.law.prod (ν.prod γ)).real {q | ((pub D.hard q.1, q.2), gap D.hard q.1) ∈ C₀}
    linarith
  refine (h (𝒰 × N) (ν.prod γ) C₀ mC₀ c1).trans ?_
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ), C₁ = C ∩ Between (pubLo 𝒰 M) (pubHi 𝒰 M) := ⟨_, rfl⟩
  have mC₁ : MeasurableSet C₁ := by
    rw [hC₁]; exact hC.inter (measurableSet_between (measurable_pubLo M) (measurable_pubHi M))
  obtain ⟨f, hf⟩ : ∃ f : ((Pt κ.K b → D.Z) × 𝒰) × (ℝ × ℝ) → ℝ≥0∞, f = fun w => volume {t : ℝ | (seen D.easy w, t) ∈ C₁} := ⟨_, rfl⟩
  have mf : Measurable f := by
    rw [hf]; exact (measurable_measure_prodMk_left mC₁).comp (measurable_seen D.easy)
  have f1 : ∀ w, f w ≤ ENNReal.ofReal (2 * M) := fun w => by
    rw [hf]
    refine (measure_mono (t := {t : ℝ | (seen D.easy w, t) ∈ Between (pubLo 𝒰 M) (pubHi 𝒰 M)}) fun t ht => ?_).trans (le_of_eq ?_)
    · have ht' : (seen D.easy w, t) ∈ C₁ := ht
      rw [hC₁] at ht'; exact ht'.2
    · rw [volume_between]
      congr 1; unfold pubLo pubHi; ring
  have i1 : IsProbabilityMeasure (((D.easy.law.prod ν).prod γ).map fun p => (p.1, F p)) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (((D.easy.law.prod ν).prod γ).map fun p => (p.1, G p.2)) :=
    (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
  have key := tv_lintegral_le hE.symm (by linarith : 0 < 2 * M) mf f1
  rw [lintegral_map mf m1, lintegral_map mf m2] at key
  have e1 : pubSetSize D.easy (ν.prod γ) C₀ = ∫⁻ p, f (p.1, G p.2) ∂((D.easy.law.prod ν).prod γ) := by
    rw [hf, hC₀, hC₁]
    exact ((measurePreserving_prodAssoc D.easy.law ν γ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) _).symm
  rw [e1, ← hM]
  refine key.trans (add_le_add (lintegral_mono fun p => ?_) le_rfl)
  rw [hf]
  refine measure_mono fun t ht => ?_
  have ht' : (seen D.easy (p.1, F p), t) ∈ C₁ := ht
  rw [hC₁] at ht'; exact ht'.1

/-- The two published numbers: the estimates `g₁`, `g₂`, each with an independent noise `λ·ξ`
added. -/
noncomputable def blur {Q : Type*} (g₁ g₂ : Q → ℝ) (lam : ℝ) (p : Q × (ℝ × ℝ)) : ℝ × ℝ := (g₁ p.1 + lam * p.2.1, g₂ p.1 + lam * p.2.2)

/-- Both estimates are accurate to `ζ`: except with probability `ζ` they are within `ζ` of `t` of
the learner's own `s²`. `t = id` means estimating `s²`, `t = √` means estimating `√n` times the
standard error. -/
def AccurateAs {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) (t : ℝ → ℝ)
    (g₁ g₂ : (Pt κ₁.K J.b → J.Z) × 𝒰 → ℝ) (ζ : ℝ) : Prop :=
  (J.law.prod ν).real {q | ζ < |g₁ q - t (J.cvA.s2 J.P)|} ≤ ζ ∧ (J.law.prod ν).real {q | ζ < |g₂ q - t (J.cvB.s2 J.P)|} ≤ ζ

/-- The price when both learners publish noisy estimates. However the two estimates of `t(s²)`
are computed (from the whole training run and arbitrary public random numbers), if they are
accurate to `ζ·min(1, λ)` on both populations and published after adding independent undisclosed
noises `λ·ξ`, `ξ ~ η`, then every measurable confidence set that reads the loss columns of both
learners at every step, the two published numbers and all public random numbers (law and size of
the noise being known), and covers `R̄¹ - R̄²` with probability at least `1-α-δ` on the hard
population, has expected length at least `q` times the textbook width `D.ref α` on the easy one. -/
def NoisyPays {κ : Const} {b : ℕ} (D : Pair κ b) (η : Measure ℝ) (α δ ζ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (t : ℝ → ℝ) (g₁ g₂ : (Pt κ.K b → D.Z) × 𝒰 → ℝ) (lam : ℝ),
    Measurable g₁ → Measurable g₂ → 0 < lam → AccurateAs D.hard ν t g₁ g₂ (ζ * min 1 lam) → AccurateAs D.easy ν t g₁ g₂ (ζ * min 1 lam) →
    ∀ C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ), MeasurableSet C →
      1 - α - δ ≤ hidCover D.hard ν (η.prod η) (blur g₁ g₂ lam) C →
      ENNReal.ofReal (q * D.ref α) ≤ hidSize D.easy ν (η.prod η) (blur g₁ g₂ lam) C

theorem public_record_noisy (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ ζ : ℝ, 0 < δ ∧ 0 < ζ ∧ ∀ b, 2 ≤ b → ∃ D : Pair κ b,
      (∀ t, D.S₁.lr t = 1) ∧ D.Own c ϖ ε ∧
      ∀ (η : Measure ℝ) [IsProbabilityMeasure η], Blur η L → NoisyPays.{v} D η α δ ζ (√(1 + c) - ε) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hϖ : (c - 1) / (c + 1) ≤ ϖ := by
    rw [le_div_iff₀ (by linarith)] at hcϖ
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - ϖ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hg4 : g ≤ 4 := by
    have h1 : -1 ≤ (c - 1) / (c + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hgd]; linarith
  have h1c : 0 < 1 + c := by linarith
  have h6c : 0 < 6 + c := by linarith
  obtain ⟨y, hyd⟩ : ∃ y, y = min (ε / 2) (g / (4 * (6 + c))) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hyd]; positivity
  have hyε : y ≤ ε / 2 := hyd ▸ min_le_left _ _
  have hyg : (6 + c) * y ≤ g / 4 := by
    have h : y ≤ g / (4 * (6 + c)) := hyd ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hyc := mul_nonneg hc0.le hy0.le
  have hyg4 : y ≤ g / 4 := by nlinarith
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_all.{v} K T hK hT hα hα1 hy0 hc0 hcc hϖ hϖ1
  obtain ⟨V, hVd⟩ : ∃ V, V = (1 + c) * g + g := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hVd]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = √(V / (δ / 3)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = ε / 2 * zq (α / 2) * √(g / 2) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hL1 : 0 < 2 * (1 + L) := by linarith
  obtain ⟨ζ, hζd⟩ : ∃ ζ, ζ = min (δ / 3) (B / A) / (2 * (1 + L)) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζd]; positivity
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = 2 * L * ζ + 2 * ζ := ⟨_, rfl⟩
  have hZ : Z = min (δ / 3) (B / A) := by
    rw [hZd, hζd]; field_simp; ring
  have hζ1 : Z ≤ δ / 3 := hZ ▸ min_le_left _ _
  have hζ2 : A * Z ≤ B := by
    have h : Z ≤ B / A := hZ ▸ min_le_right _ _
    rw [le_div_iff₀ hA0] at h
    linarith
  refine ⟨κ, hκK, hκT, δ / 3, ζ, by linarith, hζ0, fun b hb => ?_⟩
  obtain ⟨D, lr, own, pays⟩ := h b hb
  refine ⟨D, lr, own.mono (by linarith), fun η _ hη 𝒰 _ ν _ t g₁ g₂ lam m₁ m₂ hl aH aE C hC hc => ?_⟩
  have hgp : 0 < 2 * (1 - ϖ) := by rw [← hgd]; exact hg0
  have hgp4 : 2 * (1 - ϖ) ≤ 4 := by rw [← hgd]; exact hg4
  have hygp : y ≤ 2 * (1 - ϖ) / 4 := by rw [← hgd]; exact hyg4
  have sH := abs_le.1 (own.hardNums hc0.le hgp hgp4 hygp).2.2
  have dE := abs_le.1 own.dE
  rw [← hgd] at sH dE
  have hcg := mul_pos hc0 hg0
  have sH0 : 0 < D.hard.diff.s2 D.PH := by linarith [sH.1]
  have sHV : D.hard.diff.s2 D.PH ≤ V := by rw [hVd]; linarith [sH.2]
  have dE2 : g / 2 ≤ D.easy.diff.Dn D.PE := by linarith [dE.1]
  obtain ⟨e, he⟩ : ∃ e, e = ζ * min 1 lam := ⟨_, rfl⟩
  have he1 : e ≤ ζ := by rw [he]; exact mul_le_of_le_one_right hζ0.le (min_le_left _ _)
  have he2 : e ≤ ζ * lam := by rw [he]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hζ0.le
  rw [← he] at aH aE
  have mF : Measurable (blur g₁ g₂ lam) := by unfold blur; fun_prop
  have near : ∀ (μ : Measure ((Pt κ.K b → D.Z) × 𝒰)) [IsProbabilityMeasure μ] (r : ℝ),
      μ.real {q | e < |g₁ q - r|} ≤ e → μ.real {q | e < |g₂ q - r|} ≤ e →
      TVLe ((μ.prod (η.prod η)).map fun p => (p.1, blur g₁ g₂ lam p))
        ((μ.prod (η.prod η)).map fun p => (p.1, (r + lam * p.2.1, r + lam * p.2.2))) Z := fun μ _ r h1 h2 => by
    have mB : MeasurableSet ({q | e < |g₁ q - r|} ∪ {q | e < |g₂ q - r|}) :=
      (measurableSet_lt measurable_const (m₁.sub_const r).abs).union (measurableSet_lt measurable_const (m₂.sub_const r).abs)
    have hβ : μ.real ({q | e < |g₁ q - r|} ∪ {q | e < |g₂ q - r|}) ≤ 2 * ζ :=
      (measureReal_union_le _ _).trans (by linarith)
    rw [hZd]
    refine tv_channel μ (η.prod η) (G := fun ξ : ℝ × ℝ => (r + lam * ξ.1, r + lam * ξ.2)) mF (by fun_prop) mB hβ (by positivity) fun q hq => ?_
    rw [Set.mem_union, not_or] at hq
    refine (blur_pair hη hl (g₁ q) (g₂ q) r r).mono ?_
    have q1 : |g₁ q - r| / lam ≤ ζ := by rw [div_le_iff₀ hl]; exact (not_lt.1 hq.1).trans he2
    have q2 : |g₂ q - r| / lam ≤ ζ := by rw [div_le_iff₀ hl]; exact (not_lt.1 hq.2).trans he2
    have q3 := mul_le_mul_of_nonneg_left q1 hL
    have q4 := mul_le_mul_of_nonneg_left q2 hL
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = t (D.hard.cvA.s2 D.PH) := ⟨_, rfl⟩
  have key := pays.channel hδ sH0 sHV hζ1 𝒰 ν (η.prod η) (F := blur g₁ g₂ lam) mF
    (G := fun ξ : ℝ × ℝ => (r + lam * ξ.1, r + lam * ξ.2)) (by fun_prop)
    (near _ r (by rw [hr]; exact aH.1) (by rw [hr, own.s2_AB]; exact aH.2))
    (near _ r (by rw [hr, own.s2_HE]; exact aE.1) (by rw [hr, own.s2_HE']; exact aE.2)) hC hc
  have hn : 0 < D.easy.n := D.easy.n_pos
  have small : 2 * √(V / (δ / 3 * D.easy.n)) * Z ≤ ε / 2 * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)) := by
    have q1 : √(V / (δ / 3 * D.easy.n)) = A / √(D.easy.n) := by
      rw [hA, ← Real.sqrt_div' _ hn.le, div_div]
    have q2 : √(g / 2) ≤ √(D.easy.diff.Dn D.PE) := Real.sqrt_le_sqrt dE2
    rw [q1, Real.sqrt_div' _ hn.le]
    have q3 : A * Z ≤ ε / 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE) :=
      hζ2.trans (by rw [hB]; exact mul_le_mul_of_nonneg_left q2 (by positivity))
    have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 2 / √(D.easy.n))
    calc 2 * (A / √(D.easy.n)) * Z = 2 / √(D.easy.n) * (A * Z) := by ring
      _ ≤ _ := q4
      _ = _ := by ring
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have eR : D.ref α = R := by rw [hR]; rfl
  rw [← hR] at key small
  rw [eR]
  have key2 := key.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal small))
  have e3 : (√(1 + c) - y) * R = (√(1 + c) - y - ε / 2) * R + ε / 2 * R := by ring
  have e4 : (√(1 + c) - ε) * R ≤ (√(1 + c) - y - ε / 2) * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  refine (ENNReal.ofReal_le_ofReal e4).trans ?_
  rw [e3] at key2
  have hp0 : 0 ≤ ε / 2 * R := by positivity
  by_cases hneg : 0 ≤ (√(1 + c) - y - ε / 2) * R
  · rw [ENNReal.ofReal_add hneg hp0] at key2
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 key2
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hneg).le]; exact zero_le

end PubRecord
