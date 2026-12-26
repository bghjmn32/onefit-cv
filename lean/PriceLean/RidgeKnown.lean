import PriceLean.RidgeExact
import PriceLean.RidgeClass
/-! # When the learner is known: the price is given by its own constant -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

theorem cover_ratio {K : ℕ} (hK : 1 ≤ K) {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)} (h : InClass K b ℓ P) {q : ℝ} (hq : 0 ≤ q)
    (cap : ∀ m, Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m) ≤ (1 + q) * Dn K (b m) (ℓ m) (P m))
    {z : ℝ} (hz : 0 < z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, 2 * Phi z - 1 - η ≤ usualCover K (b m) (ℓ m) (P m) (√(1 + q) * z) := by
  have hL : 0 < √(1 + q) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨u, h1, hu0, hu1⟩ := (((Phi_continuous.tendsto z).mono_left (nhdsWithin_le_nhds (s := Iio z))).eventually
    (lt_mem_nhds (by linarith : Phi z - η / 8 < Phi z)) |>.and (Ioo_mem_nhdsLT hz)).exists
  have hc : Tendsto (fun s : ℝ => z * √(1 - s)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z * √(1 - s) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨s, h3, hs0, hs1⟩ := ((hc.eventually (lt_mem_nhds hu1)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hneg : Phi (-u) = 1 - Phi u := Phi_neg u
  have e1 := (h.normal u).eventually (lt_mem_nhds (by linarith : Phi u - η / 8 < Phi u))
  have e2 := (h.normal (-u)).eventually (gt_mem_nhds (by linarith : Phi (-u) < Phi (-u) + η / 8))
  have e3 := (h.consistent s hs0).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))
  filter_upwards [e1, e2, e3] with m a1 a2 a3
  have := h.prob m
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := h.two m; omega : 0 < b m)
  have hn : (0 : ℝ) < (K : ℝ) * b m := mul_pos hK' hb'
  set D := Dn K (b m) (ℓ m) (P m) with hD
  set S := D + Cn K (b m) (ℓ m) (P m) with hS
  have hD0 : 0 < D := h.posD m
  set σ := √(S / ((K : ℝ) * b m)) with hσ
  let err : (Pt K (b m) → Z m) → ℝ := fun x => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x
  let G : Set (Pt K (b m) → Z m) :=
    {x | |err x| ≤ √(1 + q) * z * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m))}
  let B : Set (Pt K (b m) → Z m) := {x | s * D < |Dhat (lossTable (ℓ m) x) - D|}
  have step : ∀ x, |err x| ≤ u * σ → x ∉ B → x ∈ G := fun x hx hB => by
    have b1 : (1 - s) * D ≤ Dhat (lossTable (ℓ m) x) := by
      have hB' : ¬ s * D < |Dhat (lossTable (ℓ m) x) - D| := hB
      have := (abs_le.1 (not_lt.1 hB')).1; linarith
    have b2 : σ ≤ √(1 + q) * √(D / ((K : ℝ) * b m)) := by
      rw [hσ, ← Real.sqrt_mul (by linarith), ← mul_div_assoc]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (cap m) hn.le)
    have b3 : √(1 - s) * √(D / ((K : ℝ) * b m)) ≤ √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m)) := by
      rw [← Real.sqrt_mul (by linarith), ← mul_div_assoc]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right b1 hn.le)
    show |err x| ≤ √(1 + q) * z * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m))
    calc |err x| ≤ u * σ := hx
      _ ≤ z * √(1 - s) * (√(1 + q) * √(D / ((K : ℝ) * b m))) := mul_le_mul h3.le b2 (Real.sqrt_nonneg _) (by positivity)
      _ = √(1 + q) * z * (√(1 - s) * √(D / ((K : ℝ) * b m))) := by ring
      _ ≤ √(1 + q) * z * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m)) :=
        mul_le_mul_of_nonneg_left b3 (mul_nonneg hL.le hz.le)
  have sub : {x | err x ≤ u * σ} ⊆ (G ∪ B) ∪ {x | err x ≤ -u * σ} := fun x hx => by
    by_contra hno
    have hx' : err x ≤ u * σ := hx
    have n1 : x ∉ G := fun hh => hno (Or.inl (Or.inl hh))
    have n2 : x ∉ B := fun hh => hno (Or.inl (Or.inr hh))
    have n3 : ¬ err x ≤ -u * σ := fun hh => hno (Or.inr hh)
    refine n1 (step x (abs_le.2 ⟨?_, hx'⟩) n2)
    have := not_le.1 n3
    rw [neg_mul] at this
    exact this.le
  have u1 := (measureReal_mono (μ := sampleLaw K (b m) (P m)) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))
  have c1 : Phi u - η / 8 < (sampleLaw K (b m) (P m)).real {x | err x ≤ u * σ} := a1
  have c2 : (sampleLaw K (b m) (P m)).real {x | err x ≤ -u * σ} < Phi (-u) + η / 8 := a2
  have c3 : (sampleLaw K (b m) (P m)).real B < η / 8 := a3
  show 2 * Phi z - 1 - η ≤ (sampleLaw K (b m) (P m)).real G
  linarith

/-- The textbook interval widened by the factor `√(1+q)`; it reads only the loss table. -/
noncomputable def widenBy (q : ℝ) (K : ℕ) (α : ℝ) : TableOnly K where
  seed _ := Unit
  mSeed _ := inferInstance
  law _ := Measure.dirac ()
  probLaw _ := inferInstance
  region b := {y | |Rhat y.1.1 - y.2| ≤ √(1 + q) * (plainWidth ((K : ℝ) * b) α (Dhat y.1.1) / 2)}
  meas b := by
    refine measurableSet_le ((measurable_Rhat.comp (measurable_fst.comp measurable_fst)).sub measurable_snd).abs ?_
    unfold plainWidth
    exact ((((measurable_Dhat.comp (measurable_fst.comp measurable_fst)).div_const _).sqrt.const_mul _).div_const _).const_mul _

lemma widenBy_cover {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (ℓ : Rule Z) (P : Measure Z) [IsProbabilityMeasure P]
    (q α : ℝ) : coverage K b ℓ P ((widenBy q K α).law b) ((widenBy q K α).region b)
      = usualCover K b ℓ P (√(1 + q) * zq (α / 2)) := by
  unfold coverage usualCover
  have e : {u : (Pt K b → Z) × (widenBy q K α).seed b | ((lossTable ℓ u.1, u.2), Rbar ℓ P u.1) ∈ (widenBy q K α).region b}
      = {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ √(1 + q) * zq (α / 2) * √(Dhat (lossTable ℓ x) / ((K : ℝ) * b))}
        ×ˢ (univ : Set Unit) := by
    ext u
    show |Rhat (lossTable ℓ u.1) - Rbar ℓ P u.1| ≤ √(1 + q) * (plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ u.1)) / 2) ↔ _
    have : √(1 + q) * (plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ u.1)) / 2)
        = √(1 + q) * zq (α / 2) * √(Dhat (lossTable ℓ u.1) / ((K : ℝ) * b)) := by unfold plainWidth; ring
    rw [this]
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  rw [e]
  show ((sampleLaw K b P).prod (Measure.dirac ())).real _ = _
  rw [measureReal_prod_prod]
  simp

lemma volume_abs_le (R w : ℝ) : volume {r : ℝ | |R - r| ≤ w} = ENNReal.ofReal (2 * w) := by
  have : {r : ℝ | |R - r| ≤ w} = Icc (R - w) (R + w) := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, Real.volume_Icc]; congr 1; ring

lemma widenBy_width {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z}
    [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) {q α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    meanWidth K b ℓ P ((widenBy q K α).law b) ((widenBy q K α).region b)
      ≤ ENNReal.ofReal (√(1 + q) * plainWidth ((K : ℝ) * b) α (Dn K b ℓ P)) := by
  have hμ := mu_pos hK (show 1 ≤ b by omega)
  have hm : 0 < √(1 + mu K b) := Real.sqrt_pos.2 (by linarith)
  set c := √(1 + q) / √(1 + mu K b) with hc
  have c0 : 0 ≤ c := by positivity
  have hcm : c * √(1 + mu K b) = √(1 + q) := div_mul_cancel₀ _ hm.ne'
  have W := widened_meanWidth (P := P) hK hb hℓ h2 hα hα1
  have e : meanWidth K b ℓ P ((widenBy q K α).law b) ((widenBy q K α).region b)
      = ENNReal.ofReal c * meanWidth K b ℓ P ((widened K α).law b) ((widened K α).region b) := by
    unfold meanWidth
    show ∫⁻ u : (Pt K b → Z) × Unit, volume {r : ℝ | |Rhat (lossTable ℓ u.1) - r|
          ≤ √(1 + q) * (plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ u.1)) / 2)}
        ∂((sampleLaw K b P).prod (Measure.dirac ()))
      = ENNReal.ofReal c * ∫⁻ u : (Pt K b → Z) × Unit, volume {r : ℝ | |Rhat (lossTable ℓ u.1) - r|
          ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ u.1)) / 2)}
        ∂((sampleLaw K b P).prod (Measure.dirac ()))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    rw [volume_abs_le, volume_abs_le, ← ENNReal.ofReal_mul c0, ← hcm]
    congr 1; ring
  rw [e]
  refine (mul_le_mul_right W (ENNReal.ofReal c)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul c0, ← mul_assoc, hcm]

theorem cost_lower_of_pair {K : ℕ} (hK : 2 ≤ K) {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)] {ℓ : ∀ m, Rule (Z m)}
    {P₀ P₁ : ∀ m, Measure (Z m)} (c0 : InClass K (fun m => m + 2) ℓ P₀) (c1 : InClass K (fun m => m + 2) ℓ P₁)
    {q : ℝ} (hq : 0 < q) {ε : ℕ → ℝ} (ε0 : ∀ m, 0 ≤ ε m) (hε : Tendsto ε atTop (𝓝 0))
    (tv : ∀ m, TVLe (tableLaw K (m + 2) (ℓ m) (P₁ m)) (tableLaw K (m + 2) (ℓ m) (P₀ m)) (ε m))
    (hard : ∀ m, TVLe (jointLaw K (m + 2) (ℓ m) (P₁ m)) (gaussTarget (tableLaw K (m + 2) (ℓ m) (P₁ m)) Rhat
      (Real.toNNReal ((1 + q) / ((K : ℝ) * (m + 2 : ℕ))))) (ε m))
    (tD : Tendsto (fun m => Dn K (m + 2) (ℓ m) (P₀ m)) atTop (𝓝 1))
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : TableOnly K) {Λ : ℝ}
    (hV : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverage K (m + 2) (ℓ m) (P₁ m) (M.law (m + 2)) (M.region (m + 2)))
    (hC : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, meanWidth K (m + 2) (ℓ m) (P₀ m) (M.law (m + 2)) (M.region (m + 2))
      ≤ ENNReal.ofReal ((Λ + η) * plainWidth ((K : ℝ) * (m + 2 : ℕ)) α (Dn K (m + 2) (ℓ m) (P₀ m)))) :
    √(1 + q) ≤ Λ := by
  by_contra hlt
  have hlt' : Λ < √(1 + q) := not_le.1 hlt
  have h2 : 0 < √(1 + q) := Real.sqrt_pos.2 (by linarith)
  set g := min ((√(1 + q) - Λ) / 4) (√(1 + q) / 2) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  have hg1 : g ≤ (√(1 + q) - Λ) / 4 := min_le_left _ _
  have hg2 : g ≤ √(1 + q) / 2 := min_le_right _ _
  obtain ⟨e, cs, he, he1, hcs₀, hcs, hratio⟩ := ratio_approach hq hα hα1 hg0
  have ev3 := hε.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < e / 2))
  have ev4 : ∀ᶠ m : ℕ in atTop, (Λ + g) * √(Dn K (m + 2) (ℓ m) (P₀ m)) < √(1 + q) - g := by
    have h := ((Real.continuous_sqrt.tendsto _).comp tD).const_mul (Λ + g)
    rw [Real.sqrt_one, mul_one] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, a1, a2, a3, a4⟩ := ((hV e he).and ((hC g hg0).and (ev3.and ev4))).exists
  have := c0.prob m
  have := c1.prob m
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn : (0 : ℝ) < (K : ℝ) * (m + 2 : ℕ) := by positivity
  have low := corollary2_width (ℓ m) (P₀ m) (P₁ m) (c0.meas m) (measurable_Rbar_gen (by omega) (c0.meas m))
    (cs := q) (D := 1) (α := α + e) (by linarith) one_pos hn (tv m) (by rw [mul_one]; exact hard m)
    (M.law (m + 2)) (M.meas _) (by linarith)
  have up := low.trans a2
  have hW := plainWidth_pos (α := α) hn one_pos hα hα1
  have b1 := hratio _ 1 hn one_pos
  have b2 : priceWidth ((K : ℝ) * (m + 2 : ℕ)) α e cs 1 ≤ priceWidth ((K : ℝ) * (m + 2 : ℕ)) (α + e) (ε m) q 1 := by
    unfold priceWidth
    have hz : zq (α / 2 + e) ≤ zq ((α + e) / 2 + ε m) :=
      (zq_strictAnti (by linarith [ε0 m]) (by linarith : (α + e) / 2 + ε m < α / 2 + e) (by linarith)).le
    have hq0 : 0 < zq (α / 2 + e) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    refine mul_le_mul (mul_le_mul_of_nonneg_left hz two_pos.le) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  have b3 : 0 < (√(1 + q) - g) * plainWidth ((K : ℝ) * (m + 2 : ℕ)) α 1 := mul_pos (by linarith) hW
  have b4 := mul_lt_mul_of_pos_right a4 hW
  rw [plainWidth_sqrt (c0.posD m).le, ← mul_assoc] at up
  rcases ENNReal.ofReal_le_ofReal_iff'.1 up with h6 | h6 <;> linarith

section Aff
variable {K b : ℕ}

lemma aff_loss_memLp (π : RPar) (m : ℕ) (p : Pt K b) :
    MemLp (fun x => lossTable (ridge _) x p) 2 (sampleLaw K b (rpop π m)) := by
  have mT : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) => lossTable (ridge _) x p :=
    (measurable_pi_apply p).comp measurable_ridge_table
  have mR : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint π m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  rw [sampleLaw_rpop, memLp_map_measure_iff mT.aestronglyMeasurable mR.aemeasurable]
  have h := (tame_tab (K := K) (b := b) π m p).memLp_two (ε := 0) (by simp)
  refine h.congr_norm (mT.comp mR).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [sqTab_zero]; rfl

/-- All conclusions for a pair of Gaussian populations at every finite `n`, with errors at most
`η`. -/
structure AffPair (K b : ℕ) (η : ℝ) {ι : Type} [Fintype ι] (P₀ P₁ : Measure (ℝ × (ι → ℝ))) : Prop where
  gauss₀ : IsGaussian P₀
  gauss₁ : IsGaussian P₁
  sq₀ : ∀ p : Pt K b, MemLp (fun x => lossTable (ridge ι) x p) 2 (sampleLaw K b P₀)
  sq₁ : ∀ p : Pt K b, MemLp (fun x => lossTable (ridge ι) x p) 2 (sampleLaw K b P₁)
  D₀ : Dn K b (ridge ι) P₀ = 1
  D₁ : Dn K b (ridge ι) P₁ = 1
  C₀ : |Cn K b (ridge ι) P₀| ≤ η
  C₁ : |Cn K b (ridge ι) P₁ - 1| ≤ η
  table : TVLe (tableLaw K b (ridge ι) P₁) (tableLaw K b (ridge ι) P₀) η
  err₀ : TVLe ((sampleLaw K b P₀).map fun x => Rhat (lossTable (ridge ι) x) - Rbar (ridge ι) P₀ x)
    (gaussianReal 0 (Real.toNNReal (1 / ((K : ℝ) * b)))) η
  err₁ : TVLe ((sampleLaw K b P₁).map fun x => Rhat (lossTable (ridge ι) x) - Rbar (ridge ι) P₁ x)
    (gaussianReal 0 (Real.toNNReal (2 / ((K : ℝ) * b)))) η
  hard : TVLe (jointLaw K b (ridge ι) P₁)
    (gaussTarget (tableLaw K b (ridge ι) P₁) Rhat (Real.toNNReal (2 / ((K : ℝ) * b)))) η
  dhat₀ : ∀ s : ℝ, (sampleLaw K b P₀).real {x | s < |Dhat (lossTable (ridge ι) x) - 1|} ≤ K * chiTail b (s - η) + η
  dhat₁ : ∀ s : ℝ, (sampleLaw K b P₁).real {x | s < |Dhat (lossTable (ridge ι) x) - 1|} ≤ K * chiTail b (s - η) + η

theorem aff_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), AffPair K b η P₀ P₁ := by
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  obtain ⟨r, hr, Hr⟩ := Metric.eventually_nhds_iff.1 (gauss_var_near one_pos (show 0 < η / 4 by linarith))
  obtain ⟨cs, hcs0, hcs1, hcsη, Hcs⟩ : ∃ cs : ℝ, 0 ≤ cs ∧ cs < 1 ∧ 1 - η / 4 ≤ cs ∧ ∀ n : ℝ, 0 < n →
      TVLe (gaussianReal 0 (Real.toNNReal ((1 + cs) / n))) (gaussianReal 0 (Real.toNNReal (2 / n))) (η / 4) := by
    have c : Tendsto (fun cs : ℝ => 1 + cs) (𝓝[<] 1) (𝓝 2) := by
      have : Continuous fun cs : ℝ => 1 + cs := by fun_prop
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
    have h1 := c.eventually (gauss_var_near two_pos (show 0 < η / 4 by linarith))
    have h2 : ∀ᶠ cs in 𝓝[<] (1 : ℝ), cs ∈ Ioo (max 0 (1 - η / 4)) 1 :=
      Ioo_mem_nhdsLT (max_lt one_pos (by linarith))
    obtain ⟨cs, h1, h2⟩ := (h1.and h2).exists
    exact ⟨cs, ((le_max_left _ _).trans_lt h2.1).le, h2.2, ((le_max_right _ _).trans_lt h2.1).le, h1⟩
  obtain ⟨m, π₀, π₁, δ, δ0, δt, δ1, -, -, D0, D1, C0, C1, T10, J1, E0, E1, Q, pQ, Q0, Q1, QD⟩ :=
    ridge_core hK hb hcs0 hcs1 (show 0 < η / 16 by linarith) (t' := min (η / 16) (r / 2))
      (lt_min (by linarith) (by linarith))
  have δη : δ ≤ η / 16 := δt.trans (min_le_left _ _)
  have δr : δ < r := lt_of_le_of_lt (δt.trans (min_le_right _ _)) (by linarith)
  have V0 := Hr (y := 1 - δ) (by rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos δ0]; exact δr)
  have mT : Measurable (lossTable (K := K) (b := b) (ridge (Option (Fin m)))) := measurable_ridge_table
  have mR : ∀ π : RPar, Measurable (Rbar (K := K) (b := b) (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    measurable_Rbar_gen hb mT
  have pT : IsProbabilityMeasure (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)) := isProb_tableLaw mT _
  rw [jointLaw_err mT (mR _)] at E0 E1
  rw [mul_one] at J1
  have J3 : TVLe (gaussTarget (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)) Rhat
      (Real.toNNReal ((1 + cs) / ((K : ℝ) * b))))
      (gaussTarget (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)) Rhat (Real.toNNReal (2 / ((K : ℝ) * b)))) (η / 4) :=
    ((Hcs _ hn).prod_left (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m))).map (measurable_gaussShift measurable_Rhat)
  have mDs : ∀ s : ℝ, MeasurableSet {T : Pt K b → ℝ | s < |Dhat T - 1|} := fun s =>
    measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  have dh : ∀ π : RPar, TVLe (tableLaw K b (ridge (Option (Fin m))) (rpop π m)) Q (η / 16) → ∀ s : ℝ,
      (sampleLaw K b (rpop π m)).real {x | s < |Dhat (lossTable (ridge (Option (Fin m))) x) - 1|}
        ≤ K * chiTail b (s - η) + η := by
    intro π h1 s
    have a1 := (abs_le.1 (h1 _ (mDs s))).2
    unfold tableLaw at a1
    rw [map_measureReal_apply mT (mDs s)] at a1
    have a4 := ref_Dhat_tail hK δ0.le δ1 QD s
    have a5 : (K : ℝ) * chiTail b (s - δ) ≤ K * chiTail b (s - η) :=
      mul_le_mul_of_nonneg_left (chiTail_anti (by linarith)) (Nat.cast_nonneg _)
    have a6 : (sampleLaw K b (rpop π m)).real {x | s < |Dhat (lossTable (ridge (Option (Fin m))) x) - 1|}
        = (sampleLaw K b (rpop π m)).real (lossTable (ridge (Option (Fin m))) ⁻¹' {T | s < |Dhat T - 1|}) := rfl
    rw [a6]
    linarith
  exact ⟨m, rpop π₀ m, rpop π₁ m,
    { gauss₀ := isGaussian_rpop _ _
      gauss₁ := isGaussian_rpop _ _
      sq₀ := aff_loss_memLp π₀ m
      sq₁ := aff_loss_memLp π₁ m
      D₀ := D0
      D₁ := D1
      C₀ := by rw [C0, abs_of_pos δ0]; linarith
      C₁ := by rw [C1, abs_le]; constructor <;> linarith
      table := T10.mono (by linarith)
      err₀ := (E0.trans (V0 _ hn)).mono (by linarith)
      err₁ := (E1.trans (Hcs _ hn)).mono (by linarith)
      hard := (J1.trans J3).mono (by linarith)
      dhat₀ := dh π₀ Q0
      dhat₁ := dh π₁ Q1 }⟩

end Aff

/-- Asymptotic validity on the subclass "affine loss with ridge penalty, Gaussian data". -/
def TableOnly.ValidAff {K : ℕ} (M : TableOnly K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), (∀ m, IsGaussian (P m)) →
    InClass K b (fun m => ridge (ι m)) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverage K (b m) (ridge (ι m)) (P m) (M.law (b m)) (M.region (b m))

/-- For every sequence of problems in this subclass, the upper limit of expected width divided by
the textbook width `2z_{α/2}√(D_n/n)` is at most `Λ`. -/
def TableOnly.CostLeAff {K : ℕ} (M : TableOnly K) (α Λ : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), (∀ m, IsGaussian (P m)) →
    InClass K b (fun m => ridge (ι m)) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (ridge (ι m)) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((Λ + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (ridge (ι m)) (P m)))

theorem aff_class_exact {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {Λ : ℝ | ∃ M : TableOnly K, M.ValidAff α ∧ M.CostLeAff α Λ} √2 := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  constructor
  · refine ⟨widenBy 1 K α, fun b ι _ P hG hc η hη => ?_, fun b ι _ P hG hc η hη => ?_⟩
    · have cap : ∀ m, Dn K (b m) (ridge (ι m)) (P m) + Cn K (b m) (ridge (ι m)) (P m)
          ≤ (1 + 1) * Dn K (b m) (ridge (ι m)) (P m) := fun m => by
        have := hc.prob m
        have := (ridge_Cn_mem (ridgeSq_of_gaussian (hG m)) hK (by have := hc.two m; omega : 1 ≤ b m)).2
        linarith
      filter_upwards [cover_ratio (by omega) hc zero_le_one cap hz hη] with m hm
      have := hc.prob m
      rw [widenBy_cover]
      rw [hPz] at hm
      linarith
    · refine Eventually.of_forall fun m => ?_
      have := hc.prob m
      refine (widenBy_width hK (hc.two m) (hc.meas m) (hc.sq m) hα hα1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := hc.two m; omega : 0 < b m)
      have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      rw [one_add_one_eq_two]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (plainWidth_pos (n := (K : ℝ) * b m) (by positivity) (hc.posD m) hα hα1).le
  · rintro Λ ⟨M, hV, hC⟩
    set η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4) with hη
    have η0 : ∀ m, 0 < η m := fun m => by simp only [hη]; positivity
    have η1 : ∀ m, η m ≤ 1 / 4 := fun m =>
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have lim : Tendsto η atTop (𝓝 0) :=
      squeeze_zero (fun m => (η0 m).le)
        (fun m => one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have size : Tendsto (fun m : ℕ => m + 2) atTop atTop := tendsto_add_atTop_nat 2
    choose d P₀ P₁ H using fun m : ℕ => aff_pair (K := K) (b := m + 2) hK (by omega) (η0 m)
    have p0 : ∀ m, IsProbabilityMeasure (P₀ m) := fun m => by have := (H m).gauss₀; infer_instance
    have p1 : ∀ m, IsProbabilityMeasure (P₁ m) := fun m => by have := (H m).gauss₁; infer_instance
    have mT : ∀ m, Measurable (lossTable (K := K) (b := m + 2) (ridge (Option (Fin (d m))))) := fun m =>
      measurable_ridge_table
    have dz : ∀ m, |Dn K (m + 2) (ridge (Option (Fin (d m)))) (P₀ m) - 1| ≤ η m := fun m => by
      rw [(H m).D₀, sub_self, abs_zero]; exact (η0 m).le
    have c0 : InClass K (fun m => m + 2) (fun m => ridge (Option (Fin (d m)))) P₀ :=
      inClass_of_close (by omega) p0 size (fun m => by omega) mT (fun m => (H m).sq₀) (c := 0) le_rfl lim η1
        dz (fun m => by rw [sub_zero]; exact (H m).C₀)
        (fun m => by rw [add_zero]; exact (H m).err₀) (fun m => (H m).dhat₀)
    have c1 : InClass K (fun m => m + 2) (fun m => ridge (Option (Fin (d m)))) P₁ :=
      inClass_of_close (by omega) p1 size (fun m => by omega) mT (fun m => (H m).sq₁) (c := 1) zero_le_one lim η1
        (fun m => by rw [(H m).D₁, sub_self, abs_zero]; exact (η0 m).le) (fun m => (H m).C₁)
        (fun m => by rw [one_add_one_eq_two]; exact (H m).err₁) (fun m => (H m).dhat₁)
    have k := cost_lower_of_pair hK c0 c1 one_pos (fun m => (η0 m).le) lim (fun m => (H m).table)
      (fun m => by rw [one_add_one_eq_two]; exact (H m).hard) (tendsto_of_near dz lim) hα hα1 M
      (fun e he => hV _ _ (fun _ => inferInstance) P₁ (fun m => (H m).gauss₁) c1 e he)
      (fun e he => hC _ _ (fun _ => inferInstance) P₀ (fun m => (H m).gauss₀) c0 e he)
    rwa [one_add_one_eq_two] at k

end PriceOfTable
