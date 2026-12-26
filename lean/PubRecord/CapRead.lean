import PubRecord.Cap
/-! # An interval computable from two loss columns and two standard errors -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- Replaces the number of folds by `K` and keeps the other constants (in a `Duel` the second
rule uses the folds of the first). -/
def _root_.CVNet.Const.folds (κ : Const) (K : ℕ) (hK : 2 ≤ K) : Const := { κ with K := K, two_le_K := hK }

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)

omit [IsProbabilityMeasure P] in
lemma Dn_nonneg' : 0 ≤ A.Dn P := by
  unfold CVArray.Dn
  exact div_nonneg (sum_nonneg fun k _ => integral_nonneg fun x => integral_nonneg fun ζ => sq_nonneg _) (Nat.cast_nonneg _)

include hM in
lemma Dn_le_sq (hK : 0 < K) : A.Dn P ≤ M ^ 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold CVArray.Dn
  rw [div_le_iff₀ hKr]
  have h : ∀ k : Fin K, ∫ x, A.condVar P x k ∅ ∂CVNet.sampleLaw K b P ≤ M ^ 2 := fun k => by
    refine (integral_mono (A.bm_condVar P hM k ∅).integrable (integrable_const (M ^ 2))
      fun x => (A.condVar_le P hM x k ∅).2).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  refine (sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
end

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

/-- The second rule as an instance of its own. -/
def instB : Inst.{u} (κ₂.folds κ₁.K κ₁.two_le_K) :=
  { b := J.b, two_le_b := J.two_le_b, Z := J.Z, Θ := J.Θ', E := J.E', P := J.P, S := J.S', hyp := J.hyp' }

/-- Plug-in version of `cap`: `V₁ V₂` are the true or estimated variances of the two learners,
and the within-fold variances are replaced by sample variances. -/
noncomputable def capHat (V₁ V₂ : J.Ω → ℝ) (x : J.Ω) : ℝ :=
  cap (1 + mu κ₁.K J.b) (V₁ x) (V₂ x) (J.cvA.Dhat x) (J.cvB.Dhat x) (J.diff.Dhat x)

/-- Common upper bound for the square roots in `cap`, a function of the two tables of constants
only. -/
noncomputable def capG (κ₁ κ₂ : Const) : ℝ := √((κ₁.K : ℝ) * (κ₁.M ^ 2 + κ₂.M ^ 2))

lemma mult_range : 0 ≤ 1 + mu κ₁.K J.b ∧ 1 + mu κ₁.K J.b ≤ κ₁.K := by
  have hb : 1 ≤ J.b := Nat.le_of_succ_le J.two_le_b
  have h1 := mu_pos κ₁.two_le_K hb
  have h2 := NetPrice.mu_le κ₁.two_le_K hb
  exact ⟨by linarith, by linarith⟩

lemma cap_roots : √(J.cvA.s2 J.P) ≤ capG κ₁ κ₂ ∧ √(J.cvB.s2 J.P) ≤ capG κ₁ κ₂ ∧
    √((1 + mu κ₁.K J.b) * J.cvA.Dn J.P - J.cvA.s2 J.P) ≤ capG κ₁ κ₂ ∧
    √((1 + mu κ₁.K J.b) * J.cvB.Dn J.P - J.cvB.s2 J.P) ≤ capG κ₁ κ₂ := by
  have hb : 1 ≤ J.b := Nat.le_of_succ_le J.two_le_b
  have hK : 0 < κ₁.K := lt_of_lt_of_le two_pos κ₁.two_le_K
  have hKr : (0 : ℝ) < κ₁.K := by exact_mod_cast hK
  obtain ⟨m0, m1⟩ := mult_range J
  have a1 := (s2_decomp κ₁.two_le_K hb J.P J.cvA J.bdd_A).2
  have a2 := (s2_decomp κ₁.two_le_K hb J.P J.cvB J.bdd_B).2
  have d1 := Dn_le_sq J.cvA J.P J.bdd_A hK
  have d2 := Dn_le_sq J.cvB J.P J.bdd_B hK
  have n1 := Dn_nonneg' J.cvA J.P
  have n2 := Dn_nonneg' J.cvB J.P
  have p1 : 0 ≤ J.cvA.s2 J.P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have p2 : 0 ≤ J.cvB.s2 J.P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have q1 : (κ₁.K : ℝ) * J.cvA.Dn J.P ≤ κ₁.K * (κ₁.M ^ 2 + κ₂.M ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg κ₂.M]) hKr.le
  have q2 : (κ₁.K : ℝ) * J.cvB.Dn J.P ≤ κ₁.K * (κ₁.M ^ 2 + κ₂.M ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg κ₁.M]) hKr.le
  have r1 := mul_le_mul_of_nonneg_right m1 n1
  have r2 := mul_le_mul_of_nonneg_right m1 n2
  unfold capG
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith),
    Real.sqrt_le_sqrt (by linarith)⟩
end

lemma aesm_cap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (m : ℝ) {a b c d e : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ) (hd : AEStronglyMeasurable d μ) (he : AEStronglyMeasurable e μ) :
    AEStronglyMeasurable (fun x => cap m (a x) (b x) (c x) (d x) (e x)) μ := by
  have ha' := ha.aemeasurable
  have hb' := hb.aemeasurable
  have hc' := hc.aemeasurable
  have hd' := hd.aemeasurable
  have he' := he.aemeasurable
  refine AEMeasurable.aestronglyMeasurable ?_
  unfold cap
  exact ((ha'.sqrt.add hb'.sqrt).pow_const 2).min ((he'.const_mul m).min (((ha'.add hb').sub (((hc'.add hd').sub he').const_mul m)).add
    ((((hc'.const_mul m).sub ha').sqrt.mul ((hd'.const_mul m).sub hb').sqrt).const_mul 2)))

lemma int_lin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {H f₁ f₂ f₃ g₁ g₂ : Ω → ℝ} {h c₀ B m F₁ F₂ F₃ r' : ℝ}
    (hB : 0 ≤ B) (hm : 0 ≤ m) (mH : AEStronglyMeasurable H μ) (i₁ : Integrable f₁ μ) (i₂ : Integrable f₂ μ) (i₃ : Integrable f₃ μ)
    (j₁ : Integrable g₁ μ) (j₂ : Integrable g₂ μ) (pt : ∀ x, |H x - h| ≤ c₀ + B * ((m * f₁ x + g₁ x) + (m * f₂ x + g₂ x)) + m * f₃ x)
    (l₁ : ∫ x, f₁ x ∂μ ≤ F₁) (l₂ : ∫ x, f₂ x ∂μ ≤ F₂) (l₃ : ∫ x, f₃ x ∂μ ≤ F₃) (k₁ : ∫ x, g₁ x ∂μ ≤ r') (k₂ : ∫ x, g₂ x ∂μ ≤ r') :
    Integrable H μ ∧ ∫ x, |H x - h| ∂μ ≤ c₀ + B * ((m * F₁ + r') + (m * F₂ + r')) + m * F₃ := by
  have b₁ : Integrable (fun x => m * f₁ x + g₁ x) μ := (i₁.const_mul m).add j₁
  have b₂ : Integrable (fun x => m * f₂ x + g₂ x) μ := (i₂.const_mul m).add j₂
  have b₁₂ : Integrable (fun x => (m * f₁ x + g₁ x) + (m * f₂ x + g₂ x)) μ := b₁.add b₂
  have bB : Integrable (fun x => c₀ + B * ((m * f₁ x + g₁ x) + (m * f₂ x + g₂ x))) μ := (integrable_const _).add (b₁₂.const_mul B)
  have iW : Integrable (fun x => c₀ + B * ((m * f₁ x + g₁ x) + (m * f₂ x + g₂ x)) + m * f₃ x) μ := bB.add (i₃.const_mul m)
  have iD : Integrable (fun x => H x - h) μ :=
    iW.mono' (mH.sub aestronglyMeasurable_const) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact pt x)
  have iH : Integrable H μ := by
    refine (iD.add (integrable_const h)).congr (Eventually.of_forall fun x => ?_)
    show H x - h + h = H x
    ring
  refine ⟨iH, (integral_mono iD.abs iW pt).trans ?_⟩
  rw [integral_add bB (i₃.const_mul m), integral_add (integrable_const _) (b₁₂.const_mul B), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_add b₁ b₂, integral_add (i₁.const_mul m) j₁, integral_add (i₂.const_mul m) j₂, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have z₁ := mul_le_mul_of_nonneg_left l₁ hm
  have z₂ := mul_le_mul_of_nonneg_left l₂ hm
  have z₃ := mul_le_mul_of_nonneg_left l₃ hm
  have z₄ := mul_le_mul_of_nonneg_left (show (m * ∫ x, f₁ x ∂μ + ∫ x, g₁ x ∂μ) + (m * ∫ x, f₂ x ∂μ + ∫ x, g₂ x ∂μ)
    ≤ (m * F₁ + r') + (m * F₂ + r') by linarith) hB
  linarith

section
variable {κ₁ κ₂ : Const}

lemma dhat_three (κ₁ κ₂ : Const) : ∃ C₁ C₂ C : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C ∧ ∀ J : Duel.{u} κ₁ κ₂,
    (Integrable (fun x : J.Ω => J.cvA.Dhat x) J.law ∧ Integrable (fun x : J.Ω => J.cvB.Dhat x) J.law ∧
      Integrable (fun x : J.Ω => J.diff.Dhat x) J.law) ∧
    ∫ x, |J.cvA.Dhat x - J.cvA.Dn J.P| ∂J.law ≤ C₁ * J.n ^ (-(1 / 4) : ℝ) ∧
    ∫ x, |J.cvB.Dhat x - J.cvB.Dn J.P| ∂J.law ≤ C₂ * J.n ^ (-(1 / 4) : ℝ) ∧
    ∫ x, |J.diff.Dhat x - J.diff.Dn J.P| ∂J.law ≤ C * J.n ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C₁, hC₁, H₁⟩ := Dhat_L1.{u} κ₁ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := Dhat_L1.{u} (κ₂.folds κ₁.K κ₁.two_le_K) (ε := 1 / 4) (by norm_num)
  obtain ⟨C, hC, H⟩ := Dhat_L1.{u} (κ₁.duel κ₂) (ε := 1 / 4) (by norm_num)
  have ex : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) := by norm_num
  rw [ex] at H₁ H₂ H
  refine ⟨C₁, C₂, C, hC₁, hC₂, hC, fun J => ?_⟩
  obtain ⟨j₁, l₁⟩ := H₁ J.toInst
  obtain ⟨j₂, l₂⟩ := H₂ (instB J)
  obtain ⟨j, l⟩ := H J.toInstDiff
  rw [J.toInstDiff_cv] at j l
  exact ⟨⟨j₁, j₂, j⟩, l₁, l₂, l⟩
end

lemma small_sum {G θ r B K C₁ C₂ C ρ m : ℝ} (hr : 0 < r) (hG : 0 ≤ G) (hθ : θ = r / (8 * (G + 1))) (hB : 0 < B) (hmK : m ≤ K)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C) (hρ : 0 ≤ ρ) (hs : (B * K * (C₁ + C₂) + K * C) * ρ ≤ r / 4) :
    4 * G * θ + B * ((m * (C₁ * ρ) + r / (16 * B)) + (m * (C₂ * ρ) + r / (16 * B))) + m * (C * ρ) ≤ r := by
  have hGθ : 4 * G * θ ≤ r / 2 := by
    have e : 4 * G * θ = r / 2 * (G / (G + 1)) := by rw [hθ]; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hBr : B * (r / (16 * B) + r / (16 * B)) = r / 8 := by field_simp; ring
  have z₁ : m * (C₁ * ρ) ≤ K * (C₁ * ρ) := mul_le_mul_of_nonneg_right hmK (by positivity)
  have z₂ : m * (C₂ * ρ) ≤ K * (C₂ * ρ) := mul_le_mul_of_nonneg_right hmK (by positivity)
  have z₃ : m * (C * ρ) ≤ K * (C * ρ) := mul_le_mul_of_nonneg_right hmK (by positivity)
  have z₄ : B * (m * (C₁ * ρ) + m * (C₂ * ρ)) ≤ B * (K * (C₁ * ρ) + K * (C₂ * ρ)) := mul_le_mul_of_nonneg_left (by linarith) hB.le
  have e1 : B * ((m * (C₁ * ρ) + r / (16 * B)) + (m * (C₂ * ρ) + r / (16 * B)))
      = B * (m * (C₁ * ρ) + m * (C₂ * ρ)) + B * (r / (16 * B) + r / (16 * B)) := by ring
  have e2 : (B * K * (C₁ + C₂) + K * C) * ρ = B * (K * (C₁ * ρ) + K * (C₂ * ρ)) + K * (C * ρ) := by ring
  rw [e1, hBr]; rw [e2] at hs
  linarith

theorem cap_L1 (κ₁ κ₂ : Const) {r : ℝ} (hr : 0 < r) : ∃ r' : ℝ, 0 < r' ∧ ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b →
    ∀ V₁ V₂ : J.Ω → ℝ, Integrable V₁ J.law → Integrable V₂ J.law →
      ∫ x, |V₁ x - J.cvA.s2 J.P| ∂J.law ≤ r' → ∫ x, |V₂ x - J.cvB.s2 J.P| ∂J.law ≤ r' →
        Integrable (capHat J V₁ V₂) J.law ∧ ∫ x, |capHat J V₁ V₂ x - capOf J| ∂J.law ≤ r := by
  obtain ⟨C₁, C₂, C, hC₁, hC₂, hC, H⟩ := dhat_three.{u} κ₁ κ₂
  obtain ⟨G, hGd⟩ : ∃ G, G = capG κ₁ κ₂ := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGd]; exact Real.sqrt_nonneg _
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = r / (8 * (G + 1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθd]; positivity
  obtain ⟨B, hBd⟩ : ∃ B, B = 2 + 2 * G / θ := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBd]; positivity
  obtain ⟨N, hN⟩ := NetPrice.small_n.{u} κ₁ (c := B * κ₁.K * (C₁ + C₂) + κ₁.K * C) (y := 1 / 4) (by positivity) (by norm_num)
    (show 0 < r / 4 by positivity)
  refine ⟨r / (16 * B), by positivity, N, fun J hNb V₁ V₂ i₁ i₂ e₁ e₂ => ?_⟩
  obtain ⟨m0, m1⟩ := mult_range J
  obtain ⟨g1, g2, g3, g4⟩ := cap_roots J
  rw [← hGd] at g1 g2 g3 g4
  obtain ⟨⟨j₁, j₂, j⟩, l₁, l₂, l⟩ := H J
  have pt : ∀ x : J.Ω, |capHat J V₁ V₂ x - capOf J| ≤ 4 * G * θ
      + B * (((1 + mu κ₁.K J.b) * |J.cvA.Dhat x - J.cvA.Dn J.P| + |V₁ x - J.cvA.s2 J.P|)
        + ((1 + mu κ₁.K J.b) * |J.cvB.Dhat x - J.cvB.Dn J.P| + |V₂ x - J.cvB.s2 J.P|))
      + (1 + mu κ₁.K J.b) * |J.diff.Dhat x - J.diff.Dn J.P| := fun x => by
    rw [hBd]
    exact cap_close m0 g1 g2 g3 g4 hθ le_rfl le_rfl le_rfl
  have mH : AEStronglyMeasurable (capHat J V₁ V₂) J.law := aesm_cap _ i₁.1 i₂.1 j₁.1 j₂.1 j.1
  obtain ⟨iH, hH⟩ := int_lin hB.le m0 mH ((j₁.sub (integrable_const _)).abs) ((j₂.sub (integrable_const _)).abs)
    ((j.sub (integrable_const _)).abs) ((i₁.sub (integrable_const _)).abs) ((i₂.sub (integrable_const _)).abs) pt l₁ l₂ l e₁ e₂
  exact ⟨iH, hH.trans (small_sum hr hG hθd hB m1 hC₁ hC₂ hC (Real.rpow_nonneg J.n_pos.le _) (hN J.toInst hNb))⟩

theorem cap_cover (κ₁ κ₂ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) :
    ∃ r' : ℝ, 0 < r' ∧ ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P →
      ∀ V₁ V₂ : J.Ω → ℝ, Integrable V₁ J.law → Integrable V₂ J.law →
        ∫ x, |V₁ x - J.cvA.s2 J.P| ∂J.law ≤ r' → ∫ x, |V₂ x - J.cvB.s2 J.P| ∂J.law ≤ r' →
          1 - α - η ≤ J.law.real {x | |√J.n * (J.diff.Rhat x - gap J x)| ≤ z * √(capHat J V₁ V₂ x)} := by
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ₁.K κ₁.two_le_K (κ₁.duel κ₂).M σ hσ hz (η / 2) (half_pos hη)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} (κ₁.duel κ₂) (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := NetPrice.small_n.{u} κ₁ (c := C₁) (y := 1 / 4) (by linarith) (by norm_num) hδ
  obtain ⟨r', hr', N₂, h2⟩ := cap_L1.{u} κ₁ κ₂ (r := δ * (η / 2)) (by positivity)
  refine ⟨r', hr', max N₁ N₂, fun J hNb hsym hs V₁ V₂ i₁ i₂ e₁ e₂ => ?_⟩
  obtain ⟨iH, hH⟩ := h2 J ((le_max_right _ _).trans hNb) V₁ V₂ i₁ i₂ e₁ e₂
  have hn := J.n_pos
  have hΛ : C₁ * J.n ^ (1 / 4 : ℝ) / √((κ₁.K : ℝ) * J.b) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hN₁ J.toInst ((le_max_left _ _).trans hNb))
    change C₁ * J.n ^ (1 / 4 : ℝ) / √(J.n) = C₁ * J.n ^ (-(1 / 4) : ℝ)
    rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
  have st : J.diff.Stab J.P (κ₁.duel κ₂).M (C₁ * J.n ^ (1 / 4 : ℝ)) := by
    have h := hS J.toInstDiff
    rw [J.toInstDiff_cv] at h
    exact h
  have iV : Integrable (fun x : J.Ω => J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J)) J.law :=
    (integrable_const _).add (iH.sub (integrable_const _))
  have h := H J.b J.Z J.P J.diff (C₁ * J.n ^ (1 / 4 : ℝ)) J.two_le_b st hs hΛ _ iV
  have hE : (∫ x, |J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J) - J.diff.s2 J.P| ∂J.law) / δ ≤ η / 2 := by
    rw [div_le_iff₀ hδ]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) (hH.trans (le_of_eq (by ring)))
    show |J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J) - J.diff.s2 J.P| = |capHat J V₁ V₂ x - capOf J|
    congr 1; ring
  have h7 := (abs_le.1 h).1
  have hcap := s2_le_cap J hsym
  have h8 : J.law.real {x | |√((κ₁.K : ℝ) * J.b) * (J.diff.Rhat x - J.diff.Rbar J.P x)|
        ≤ z * √(J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J))}
      ≤ J.law.real {x | |√J.n * (J.diff.Rhat x - gap J x)| ≤ z * √(capHat J V₁ V₂ x)} := by
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    have hx' : |√((κ₁.K : ℝ) * J.b) * (J.diff.Rhat x - J.diff.Rbar J.P x)| ≤ z * √(J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J)) := hx
    have e : gap J x = J.diff.Rbar J.P x := (J.diff_Rbar x).symm
    show |√J.n * (J.diff.Rhat x - gap J x)| ≤ z * √(capHat J V₁ V₂ x)
    rw [e]
    exact hx'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hz.1.le)
  have h9 : -(η / 2 + (∫ x, |J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J) - J.diff.s2 J.P| ∂J.law) / δ)
      ≤ J.law.real {x | |√((κ₁.K : ℝ) * J.b) * (J.diff.Rhat x - J.diff.Rbar J.P x)|
        ≤ z * √(J.diff.s2 J.P + (capHat J V₁ V₂ x - capOf J))} - (1 - α) := h7
  linarith

theorem cap_width (κ₁ κ₂ : Const) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ r' : ℝ, 0 < r' ∧ ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P →
      ∀ V₁ V₂ : J.Ω → ℝ, Integrable V₁ J.law → Integrable V₂ J.law →
        ∫ x, |V₁ x - J.cvA.s2 J.P| ∂J.law ≤ r' → ∫ x, |V₂ x - J.cvB.s2 J.P| ∂J.law ≤ r' →
          ∀ z : ℝ, 0 ≤ z → ∫⁻ x, ENNReal.ofReal (2 * z * √(capHat J V₁ V₂ x / J.n)) ∂J.law
            ≤ ENNReal.ofReal ((1 + η) * (2 * z * √(capOf J / J.n))) := by
  obtain ⟨r', hr', N, h⟩ := cap_L1.{u} κ₁ κ₂ (r := η * σ ^ 2) (by positivity)
  refine ⟨r', hr', N, fun J hNb hsym hs V₁ V₂ i₁ i₂ e₁ e₂ z hz => ?_⟩
  obtain ⟨iH, hH⟩ := h J hNb V₁ V₂ i₁ i₂ e₁ e₂
  have hn := J.n_pos
  have hU : σ ^ 2 ≤ capOf J := hs.trans (s2_le_cap J hsym)
  obtain ⟨U, hUd⟩ : ∃ U, U = capOf J := ⟨_, rfl⟩
  rw [← hUd] at hU hH ⊢
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hsU2 : √U * √U = U := Real.mul_self_sqrt hU0.le
  obtain ⟨c, hcd⟩ : ∃ c, c = 2 * z / √J.n := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcd]; positivity
  have iA : Integrable (fun x : J.Ω => |capHat J V₁ V₂ x - U|) J.law := (iH.sub (integrable_const _)).abs
  have pt : ∀ x : J.Ω, 2 * z * √(capHat J V₁ V₂ x / J.n) ≤ c * (√U + |capHat J V₁ V₂ x - U| / √U) := fun x => by
    have h1 : √(capHat J V₁ V₂ x) ≤ √U + |capHat J V₁ V₂ x - U| / √U := by
      have h0 : 0 ≤ |capHat J V₁ V₂ x - U| / √U := by positivity
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 : √U * (|capHat J V₁ V₂ x - U| / √U) = |capHat J V₁ V₂ x - U| := by field_simp
      have h3 := le_abs_self (capHat J V₁ V₂ x - U)
      nlinarith [sq_nonneg (|capHat J V₁ V₂ x - U| / √U)]
    rw [Real.sqrt_div' _ hn.le, hcd]
    calc 2 * z * (√(capHat J V₁ V₂ x) / √J.n) = 2 * z / √J.n * √(capHat J V₁ V₂ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have iG : Integrable (fun x : J.Ω => c * (√U + |capHat J V₁ V₂ x - U| / √U)) J.law :=
    ((integrable_const _).add (iA.div_const _)).const_mul c
  have hG0 : ∀ x : J.Ω, 0 ≤ c * (√U + |capHat J V₁ V₂ x - U| / √U) := fun x => by positivity
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pt x)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal iG (Eventually.of_forall hG0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_add (integrable_const _) (iA.div_const _), integral_const, probReal_univ, one_smul, integral_div]
  have h1 : (∫ x, |capHat J V₁ V₂ x - U| ∂J.law) / √U ≤ η * √U := by
    rw [div_le_iff₀ hsU, mul_assoc, hsU2]
    exact hH.trans (mul_le_mul_of_nonneg_left hU hη.le)
  have e2 : √(U / J.n) = √U / √J.n := Real.sqrt_div' _ hn.le
  calc c * (√U + (∫ x, |capHat J V₁ V₂ x - U| ∂J.law) / √U) ≤ c * (√U + η * √U) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ = _ := by rw [e2, hcd]; ring

end PubRecord
