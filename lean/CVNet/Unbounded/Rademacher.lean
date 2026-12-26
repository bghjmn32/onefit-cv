import CVNet.Unbounded.Reading
/-! # The estimator with random signs for unbounded scores -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

theorem measurableSet_cover (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {V : (Pt K b → Z) → ℝ} (hV : Measurable V) (z : ℝ) :
    MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(V x)} :=
  measurableSet_le (Env.measurable_W A P).abs (hV.sqrt.const_mul z)

end

namespace MInstP
variable {κ : ConstP} (I : MInstP.{u} κ)

theorem measurable_Vtr (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) :
    Measurable fun x : I.Ω => I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a) := by
  have h1 := measurable_Fdet (D := fun x : I.Ω => I.S.dfold κ.T x a) h a fun i j => I.measurable_dfold a i j
  simp only [Fdet_msk] at h1
  exact (Env.measurable_Dhat I.cv).add h1

theorem measurable_VtrSign (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) :
    Measurable fun x : I.Ω => I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) := by
  have h1 := measurable_Fsign (D := fun x : I.Ω => I.S.dfold κ.T x a) h a (fun _ => ξ) fun i j => I.measurable_dfold a i j
  simp only [Fsign_msk] at h1
  exact (Env.measurable_Dhat I.cv).add h1

end MInstP

namespace LInstP
variable {κ : ConstP} (I : LInstP.{u} κ)

theorem Chat_eq (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) : I.Chat h a x = chatOf h a (I.S.dfold κ.T x a) := rfl

theorem ChatRad_eq (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) :
    I.ChatRad h a ξ x = chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) := rfl

theorem readRad (κ : ConstP) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInstP.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadRad I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := MInstP.readRad.{u} κ.hist hε
  refine ⟨C, hC0, fun I h hh hb => ?_⟩
  have h1 := hC I.toMInstP h hh hb
  rw [I.toMInstP_cv, I.toMInstP_dfold] at h1
  exact h1

theorem covRad (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : LInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → CovRad I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N, hN⟩ := MInstP.covRad.{u} κ.hist hσ hz hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInstP h hb h1 h2 (by rw [I.toMInstP_cv]; exact hs)
  rw [I.toMInstP_cv, I.toMInstP_dfold] at h3
  exact h3

theorem widRad (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : LInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → WidRad I.cv I.P (I.S.dfold κ.T) h η := by
  obtain ⟨N, hN⟩ := MInstP.widRad.{u} κ.hist hσ hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInstP h hb h1 h2 (by rw [I.toMInstP_cv]; exact hs)
  rw [I.toMInstP_cv, I.toMInstP_dfold] at h3
  exact h3

end LInstP

theorem trace_reading_history_rad_unbounded (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInstP.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => signMean fun ξ => ∫ x, |I.ChatRad h a ξ x - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.Chat h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.ChatRad h a ξ x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : LInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.Chat h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.ChatRad h a ξ x)}) - (1 - α)|
            ≤ η) ∧
    (∀ σ : ℝ, 0 < σ → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : LInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          srcMean h (fun a => ∫ x, |√(max (I.cv.Dhat x + I.Chat h a x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η ∧
          srcMean h (fun a => signMean fun ξ =>
            ∫ x, |√(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_, fun σ hσ τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := LInstP.readRad.{u} κ hε
    exact ⟨C, hC0, fun I h hh hb => ⟨(hC I h hh hb).chat, (hC I h hh hb).var, (hC I h hh hb).varSign⟩⟩
  · obtain ⟨N, hN⟩ := LInstP.covRad.{u} κ hσ hz hτ hη
    exact ⟨N, fun I h hb h1 h2 hs => ⟨(hN I h hb h1 h2 hs).det, (hN I h hb h1 h2 hs).sign⟩⟩
  · obtain ⟨N, hN⟩ := LInstP.widRad.{u} κ hσ hτ hη
    exact ⟨N, fun I h hb h1 h2 hs => ⟨(hN I h hb h1 h2 hs).det, (hN I h hb h1 h2 hs).sign⟩⟩

theorem trace_reading_history_rad_unbounded_Icc (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (I : LInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h →
      (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
            (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0 / I.n))
            (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0 / I.n))}) - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := (trace_reading_history_rad_unbounded.{u} κ).2.1 σ hσ z α hz τ hτ η hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h5 := (hN I h hb h1 h2 hs).2
  simp only [abs_le_iff_mem_Icc I.n_pos] at h5
  exact h5

theorem trace_reading_history_rad_unbounded_wellposed {κ : ConstP} (I : LInstP.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (ξ : Pt κ.K I.b → Bool) (z : ℝ) :
    Integrable (fun x => I.Chat h a x) I.law ∧ Integrable (fun x => I.ChatRad h a ξ x) I.law ∧
    Integrable (fun x => I.cv.Dhat x + I.Chat h a x) I.law ∧ Integrable (fun x => I.cv.Dhat x + I.ChatRad h a ξ x) I.law ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.Chat h a x)} ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.ChatRad h a ξ x)} := by
  obtain ⟨C, -, hC⟩ := LInstP.readRad.{u} κ one_pos
  have c := hC I h hh hb
  have ha' := dsg_mem_srcs.2 ha
  have m1 := I.toMInstP.measurable_Vtr h a
  have m2 := I.toMInstP.measurable_VtrSign h a ξ
  rw [I.toMInstP_cv, I.toMInstP_dfold] at m1 m2
  exact ⟨c.intChat a ha', c.intChatSign a ha' ξ, c.int a ha', c.intSign a ha' ξ, measurableSet_cover I.cv I.P m1 z,
    measurableSet_cover I.cv I.P m2 z⟩

theorem trace_reading_history_rad_unbounded_two_thirds (κ : ConstP) {ε c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInstP.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      c₁ * I.n ^ (2 / 3 : ℝ) ≤ h → (h : ℝ) ≤ c₂ * I.n ^ (2 / 3 : ℝ) →
        srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
            + srcMean h (fun a => signMean fun ξ => ∫ x, |I.ChatRad h a ξ x - I.cv.Cn I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) ∧
        srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.ChatRad h a ξ x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C, hC0, hC⟩ := LInstP.readRad.{u} κ hε
  refine ⟨C * (c₂ + 1 / √c₁ + 1), by positivity, fun I h hh hb h1 h2 => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hr := Reading.rate_two_thirds I.one_le_n hc₁ h1 h2
  have key : C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ C * (c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3 : ℝ) + ε) := by
    rw [Real.rpow_add hn]
    calc C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ C * I.n ^ ε * ((c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have h5 := hC I h hh hb
  exact ⟨h5.chat.trans key, h5.varSign.trans key⟩

theorem multistep_history_unbounded_width (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ I : LInstP.{u} κ,
    N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∫ x, |√(max (I.cv.Vhat x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law ≤ η := by
  obtain ⟨C, hC0, hC⟩ := (multistep_history_unbounded.{u} κ).1 (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := Pooled.exists_nat_rpow_le C (y := 1 / 4) (t := η * σ ^ 2) (by norm_num) (by positivity)
  refine ⟨N, fun I hb hs => ?_⟩
  obtain ⟨i1, e1⟩ := hC I
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hb0 : (0 : ℝ) < I.b := by exact_mod_cast (lt_of_lt_of_le two_pos I.two_le_b)
  have hbn : (I.b : ℝ) ≤ I.n := by
    have h1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (le_trans (by norm_num) κ.two_le_K : 1 ≤ κ.K)
    unfold LInstP.n; nlinarith
  refine (wid_width_of_L1_max i1 (hσ2.trans_le hs)).trans ?_
  rw [div_le_iff₀ (hσ2.trans_le hs)]
  refine e1.trans (le_trans ?_ ((hN I.b hb).trans (mul_le_mul_of_nonneg_left hs hη.le)))
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h3 : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) := by norm_num
  rw [h3]
  exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)

end CVNet
