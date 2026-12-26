import PubRecord.CapRead
/-! # This interval cannot be shortened -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section rule
variable {K b T₁ T₂ : ℕ} {𝒰 : Type v}

/-- The version `Û` that can be computed from the public record: the true variances of the two
learners are the published numbers, and the three within-fold variances are sample variances of
the last loss columns and of their difference. -/
noncomputable def capTab (m : ℝ) (r : PubIn K b T₁ T₂) : ℝ :=
  cap m r.2.1 r.2.2 (NetPrice.tVar (r.1.1 (Fin.last T₁))) (NetPrice.tVar (r.1.2 (Fin.last T₂))) (NetPrice.tVar (lastDiff r))

/-- Left endpoint `(R̂¹ - R̂²) - z√(Û/n)`, without a seed. -/
noncomputable def capLo (z m : ℝ) (q : PubIn K b T₁ T₂ × 𝒰) : ℝ := NetPrice.tMean (lastDiff q.1) - z * √(capTab m q.1 / ((K : ℝ) * b))
/-- Right endpoint `(R̂¹ - R̂²) + z√(Û/n)`. -/
noncomputable def capHi (z m : ℝ) (q : PubIn K b T₁ T₂ × 𝒰) : ℝ := NetPrice.tMean (lastDiff q.1) + z * √(capTab m q.1 / ((K : ℝ) * b))

lemma measurable_capTab (m : ℝ) : Measurable (capTab m : PubIn K b T₁ T₂ → ℝ) := by
  have s1 : Measurable fun r : PubIn K b T₁ T₂ => r.2.1 := by fun_prop
  have s2 : Measurable fun r : PubIn K b T₁ T₂ => r.2.2 := by fun_prop
  have d1 : Measurable fun r : PubIn K b T₁ T₂ => NetPrice.tVar (r.1.1 (Fin.last T₁)) :=
    NetPrice.measurable_tVar.comp (by fun_prop : Measurable fun r : PubIn K b T₁ T₂ => r.1.1 (Fin.last T₁))
  have d2 : Measurable fun r : PubIn K b T₁ T₂ => NetPrice.tVar (r.1.2 (Fin.last T₂)) :=
    NetPrice.measurable_tVar.comp (by fun_prop : Measurable fun r : PubIn K b T₁ T₂ => r.1.2 (Fin.last T₂))
  have d : Measurable fun r : PubIn K b T₁ T₂ => NetPrice.tVar (lastDiff r) := NetPrice.measurable_tVar.comp measurable_lastDiff
  unfold capTab cap
  exact ((s1.sqrt.add s2.sqrt).pow_const 2).min ((d.const_mul m).min (((s1.add s2).sub (((d1.add d2).sub d).const_mul m)).add
    ((((d1.const_mul m).sub s1).sqrt.mul ((d2.const_mul m).sub s2).sqrt).const_mul 2)))

variable [MeasurableSpace 𝒰]

lemma measurable_capLo (z m : ℝ) : Measurable (capLo z m : PubIn K b T₁ T₂ × 𝒰 → ℝ) :=
  ((NetPrice.measurable_tMean.comp measurable_lastDiff).comp measurable_fst).sub
    (((((measurable_capTab m).comp measurable_fst).div_const _).sqrt).const_mul z)
lemma measurable_capHi (z m : ℝ) : Measurable (capHi z m : PubIn K b T₁ T₂ × 𝒰 → ℝ) :=
  ((NetPrice.measurable_tMean.comp measurable_lastDiff).comp measurable_fst).add
    (((((measurable_capTab m).comp measurable_fst).div_const _).sqrt).const_mul z)

omit [MeasurableSpace 𝒰] in
theorem cap_inside {z : ℝ} (hz : 0 ≤ z) (m : ℝ) (q : PubIn K b T₁ T₂ × 𝒰) : wideLo z m q ≤ capLo z m q ∧ capHi z m q ≤ wideHi z m q := by
  have h : capTab m q.1 / ((K : ℝ) * b) ≤ m * NetPrice.tVar (lastDiff q.1) / ((K : ℝ) * b) :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hz
  unfold wideLo wideHi capLo capHi NetPrice.loT NetPrice.hiT
  exact ⟨by linarith, by linarith⟩
end rule

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] [MeasurableSpace 𝒰] in
lemma measurable_pub : Measurable (pub J) := by
  have a : Measurable (lossA J) := Measurable.of_eval fun t => Measurable.of_eval fun p => (J.S.toCV t).measurable_loss p ∅
  have b : Measurable (lossB J) := Measurable.of_eval fun t => Measurable.of_eval fun p => (J.S'.toCV t).measurable_loss p ∅
  exact (a.prodMk b).prodMk measurable_const

lemma capTab_pub (x : J.Ω) : capTab (1 + mu κ₁.K J.b) (pub J x) = capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x := rfl

lemma tMean_pub (x : J.Ω) : NetPrice.tMean (lastDiff (pub J x)) = J.diff.Rhat x := rfl

lemma pubCover_cap (z : ℝ) : pubCover J ν (capLo z (1 + mu κ₁.K J.b)) (capHi z (1 + mu κ₁.K J.b))
    = J.law.real {x | |√J.n * (J.diff.Rhat x - gap J x)| ≤ z * √(capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x)} := by
  have hn := J.n_pos
  have hs : 0 < √J.n := Real.sqrt_pos.2 hn
  have e : {q : J.Ω × 𝒰 | capLo z (1 + mu κ₁.K J.b) (pub J q.1, q.2) ≤ gap J q.1 ∧ gap J q.1 ≤ capHi z (1 + mu κ₁.K J.b) (pub J q.1, q.2)}
      = {x | |√J.n * (J.diff.Rhat x - gap J x)| ≤ z * √(capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x)} ×ˢ Set.univ := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    show (J.diff.Rhat x - z * √(capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x / J.n) ≤ gap J x ∧
      gap J x ≤ J.diff.Rhat x + z * √(capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x / J.n)) ↔ _
    generalize capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x = V
    have e1 : √(V / J.n) = √V / √J.n := Real.sqrt_div' _ hn.le
    have e2 : z * (√V / √J.n) = z * √V / √J.n := by ring
    rw [e1, e2, abs_mul, abs_of_pos hs]
    have e3 : √J.n * |J.diff.Rhat x - gap J x| ≤ z * √V ↔ |J.diff.Rhat x - gap J x| ≤ z * √V / √J.n := by
      rw [le_div_iff₀ hs, mul_comm]
    rw [e3, abs_le]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
  unfold pubCover
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

lemma pubWidth_cap (z : ℝ) : pubWidth J ν (capLo z (1 + mu κ₁.K J.b)) (capHi z (1 + mu κ₁.K J.b))
    = ∫⁻ x, ENNReal.ofReal (2 * z * √(capHat J (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) x / J.n)) ∂J.law := by
  have mp : Measurable (pub J) := measurable_pub J
  have mf : Measurable fun x : J.Ω => ENNReal.ofReal (2 * z * √(capTab (1 + mu κ₁.K J.b) (pub J x) / J.n)) :=
    ((((((measurable_capTab _).comp mp).div_const _).sqrt).const_mul _)).ennreal_ofReal
  have h := (measurePreserving_fst (μ := J.law) (ν := ν)).lintegral_comp mf
  refine Eq.trans (lintegral_congr fun q => ?_) h
  show ENNReal.ofReal ((J.diff.Rhat q.1 + z * √(capTab (1 + mu κ₁.K J.b) (pub J q.1) / J.n))
    - (J.diff.Rhat q.1 - z * √(capTab (1 + mu κ₁.K J.b) (pub J q.1) / J.n))) = _
  congr 1; ring
end

theorem cap_reading (κ₁ κ₂ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α ≤ pubCover J ν (capLo ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b)) (capHi ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b)) ∧
        pubWidth J ν (capLo ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b)) (capHi ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b))
          ≤ ENNReal.ofReal ((1 + η) ^ 2 * (2 * zq (α / 2) * √(capOf J / J.n))) := by
  obtain ⟨α', ha0, ha1, hz⟩ := NetPrice.exists_level h0 h1 hη
  have hz0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r₁, hr₁, N₁, H₁⟩ := cap_cover.{u} κ₁ κ₂ hσ (NetPrice.twoSided_zq ha0 (by linarith)) (η := α - α') (by linarith)
  obtain ⟨r₂, hr₂, N₂, H₂⟩ := cap_width.{u} κ₁ κ₂ hσ hη
  refine ⟨max N₁ N₂, fun J hNb hsym hs 𝒰 _ ν _ => ?_⟩
  have z1 : ∫ x : J.Ω, |J.cvA.s2 J.P - J.cvA.s2 J.P| ∂J.law = 0 := by simp
  have z2 : ∫ x : J.Ω, |J.cvB.s2 J.P - J.cvB.s2 J.P| ∂J.law = 0 := by simp
  constructor
  · rw [pubCover_cap]
    have h := H₁ J ((le_max_left _ _).trans hNb) hsym hs (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) (integrable_const _) (integrable_const _)
      (z1.le.trans hr₁.le) (z2.le.trans hr₁.le)
    refine (by linarith : 1 - α ≤ 1 - α' - (α - α')).trans (h.trans ?_)
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    exact le_trans (show |√J.n * (J.diff.Rhat x - gap J x)| ≤ _ from hx) (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _))
  · rw [pubWidth_cap]
    refine (H₂ J ((le_max_right _ _).trans hNb) hsym hs (fun _ => J.cvA.s2 J.P) (fun _ => J.cvB.s2 J.P) (integrable_const _) (integrable_const _)
      (z1.le.trans hr₂.le) (z2.le.trans hr₂.le) ((1 + η) * zq (α / 2)) (by positivity)).trans (le_of_eq ?_)
    congr 1; ring

theorem cap_optimal (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) (hKT : 2 ≤ T ∨ K ≤ 3) {α ε ϖ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hϖ : (muLim K - 1) / (muLim K + 1) ≤ ϖ) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ b, 2 ≤ b → N ≤ b → ∃ D : Pair κ b,
      Symm D.hard ∧ Symm D.easy ∧ D.Own (muLim K) ϖ ε ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ)),
        MeasurableSet C → 1 - α - δ ≤ pubSetCover D.hard ν C →
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √(capOf D.easy / D.easy.n))) ≤ pubSetSize D.easy ν C := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have ec := cKT_eq_muLim hK hKT
  have hc : 0 < muLim K := ec ▸ cKT_gt hK T
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_own.{v} K T hK hT hα hα1 (half_pos hε) (by rw [ec]; exact hϖ) hϖ1
  rw [ec] at h
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + muLim K) := ⟨_, rfl⟩
  have hq1 : 1 < q := by rw [hq, Real.lt_sqrt zero_le_one]; linarith
  have hlim : Tendsto (fun b => (1 - ε) * √(1 + mu K b)) atTop (𝓝 ((1 - ε) * √(1 + muLim K))) :=
    (((mu_tendsto hK).const_add 1).sqrt).const_mul _
  have hlt : (1 - ε) * √(1 + muLim K) < q - ε / 2 := by rw [← hq]; nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hlt))
  refine ⟨κ, hκK, hκT, δ, hδ, N, fun b hb hNb => ?_⟩
  obtain ⟨D, -, hO, hP⟩ := h b hb
  refine ⟨D, D.symm_hard, D.symm_easy, hO.mono (by linarith), fun 𝒰 _ ν _ C mC hcov => ?_⟩
  rcases le_or_gt (1 - ε) 0 with h3 | h3
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h3 (by positivity))]
    exact zero_le
  refine le_trans ?_ (hP 𝒰 ν C mC hcov)
  rw [← hq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : 0 < D.easy.n := D.easy.n_pos
  have hD0 : 0 ≤ D.easy.diff.Dn D.PE := Dn_nonneg' _ _
  have hm : 0 ≤ 1 + mu K b := by have := mu_pos hK (Nat.le_of_succ_le hb); linarith
  have hcap : capOf D.easy ≤ (1 + mu K b) * D.easy.diff.Dn D.PE := by
    have h1 := capOf_le_table D.easy
    have e1 : mu κ.K D.easy.b = mu K b := congrArg (fun k => mu k b) hκK
    rw [e1] at h1
    exact h1
  have h2 : √(capOf D.easy / D.easy.n) ≤ √(1 + mu K b) * √(D.easy.diff.Dn D.PE / D.easy.n) := by
    rw [← Real.sqrt_mul hm, ← mul_div_assoc]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcap hn.le)
  have hw : 0 ≤ 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n) := by positivity
  have h7 := (hN b hNb).le
  calc (1 - ε) * (2 * zq (α / 2) * √(capOf D.easy / D.easy.n))
      ≤ (1 - ε) * (2 * zq (α / 2) * (√(1 + mu K b) * √(D.easy.diff.Dn D.PE / D.easy.n))) := by gcongr
    _ = ((1 - ε) * √(1 + mu K b)) * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 hw

end PubRecord
