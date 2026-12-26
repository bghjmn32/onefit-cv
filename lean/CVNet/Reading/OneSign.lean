import CVNet.Reading.HistorySeed
/-! # One sign per source, shared by all fold pairs -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- For a procedure `A`, a sample law `P`, a table of readings `D` and `h` sources per fold, with
one sign per source shared by all fold pairs: four mean absolute errors are at most `r`. The
first two concern ordered fold pairs (the estimator `Ĉ_h^ξ`), the last two the form
that computes every unordered pair once and doubles it. -/
structure ReadOne (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (r : ℝ) : Prop where
  chat : srcMean h (fun a => ∫ x, |chatOf h a (D x a) - A.Cn P| ∂sampleLaw K b P)
      + srcMean h (fun a => signMean fun ξ => ∫ x, |chatSignOf h a (fun _ => ξ) (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  var : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r
  chatOnce : srcMean h (fun a => ∫ x, |chatOf h a (D x a) - A.Cn P| ∂sampleLaw K b P)
      + srcMean h (fun a => signMean fun ξ => ∫ x, |chatOnceOf h a (fun _ => ξ) (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  varOnce : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |A.Dhat x + chatOnceOf h a (fun _ => ξ) (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r

/-- One sign per source shared by all fold pairs: the coverage of `|√n (R̂ - R̄)| ≤ z √(D̂ +
Ĉ_h^ξ)` differs from `1 - α` by at most `η`, for the ordered and for the unordered form. -/
structure CovOne (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (z α η : ℝ) : Prop where
  sign : |srcMean h (fun a => signMean fun ξ => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a))}) - (1 - α)| ≤ η
  once : |srcMean h (fun a => signMean fun ξ => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOnceOf h a (fun _ => ξ) (D x a))}) - (1 - α)| ≤ η

end

namespace Reading
open ScoreAux Pooled
variable {κ : Const}

/-- Error of the fold pair `(k, l)`: the two-way product sum with signs minus its mean over the
signs (including the common factor `b²/(h² n)`). -/
noncomputable def pairErr (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K) (ξ : Pt κ.K I.b → Bool) (x : I.Ω) : ℝ :=
  (I.b : ℝ) ^ 2 / ((q.h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) *
    ((∑ i ∈ q.a k, (∑ j ∈ q.a l, sg (ξ (l, j)) * I.S.dcen κ.T x q.a (k, i) (l, j))
        * (∑ j ∈ q.a l, sg (ξ (l, j)) * I.S.dcen κ.T x q.a (l, j) (k, i)))
      - ∑ i ∈ q.a k, ∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (l, j) (k, i))

theorem chatFoldW_sub (I : Inst.{u} κ) (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ) (e : PairSigns κ.K I.b) (x : I.Ω) :
    I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x = ∑ k, ∑ l, c k l * pairErr I q k l (e k) x := by
  unfold GDSpec.ChatFoldW chatW pairErr
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- Weights that select a single fold pair. -/
def unitW {K : ℕ} (k₀ l₀ k l : Fin K) : ℝ := if k = k₀ then (if l = l₀ then 1 else 0) else 0

theorem unitW_sub (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K) (e : PairSigns κ.K I.b) (x : I.Ω) :
    I.S.ChatFoldW (unitW k l) κ.T q.h x q.a e - chatW I q (unitW k l) x = pairErr I q k l (e k) x := by
  rw [chatFoldW_sub, sum_eq_single k, sum_eq_single l]
  · simp [unitW]
  · intro l' _ hl; simp [unitW, hl]
  · intro hl; exact absurd (mem_univ l) hl
  · intro k' _ hk; simp [unitW, hk]
  · intro hk; exact absurd (mem_univ k) hk

theorem am_pairErr (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K) (ξ : Pt κ.K I.b → Bool) :
    AM I.law fun x : I.Ω => pairErr I q k l ξ x := by
  have h := am_sub (am_ChatFoldW q (unitW k l) fun _ => ξ) (am_chatW q (unitW k l))
  simpa only [unitW_sub] using h

theorem pairErr_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K),
    signMean (fun ξ => ∫ x, |pairErr I q k l ξ x| ∂I.law) ≤ C * I.n ^ ε * (1 / √(q.h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := sign_fold_L1.{u} κ hε
  refine ⟨C, hC0, fun I q k l => ?_⟩
  have h := hC I q (unitW k l) fun k' l' => by unfold unitW; split_ifs <;> norm_num
  simp only [unitW_sub] at h
  rw [pairSignMean_one k fun ξ => ∫ x, |pairErr I q k l ξ x| ∂I.law] at h
  exact h

theorem one_sign_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ), (∀ k l, |c k l| ≤ 2) →
      signMean (fun ξ => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a (fun _ => ξ) - chatW I q c x| ∂I.law)
        ≤ C * I.n ^ ε * (1 / √(q.h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := pairErr_L1.{u} κ hε
  refine ⟨2 * (κ.K : ℝ) ^ 2 * C, by positivity, fun I q c hc => ?_⟩
  have h1 : ∀ ξ : Pt κ.K I.b → Bool, ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a (fun _ => ξ) - chatW I q c x| ∂I.law
      ≤ ∑ k, ∑ l, 2 * ∫ x, |pairErr I q k l ξ x| ∂I.law := by
    intro ξ
    simp only [chatFoldW_sub]
    refine (abs_sum_le univ fun k _ => AM.sum _ fun l _ => (am_pairErr I q k l ξ).const_mul _).trans
      (sum_le_sum fun k _ => ?_)
    refine (abs_sum_le univ fun l _ => (am_pairErr I q k l ξ).const_mul _).trans (sum_le_sum fun l _ => ?_)
    simp only [abs_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (hc k l) (integral_nonneg fun _ => abs_nonneg _)
  calc signMean (fun ξ => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a (fun _ => ξ) - chatW I q c x| ∂I.law)
      ≤ signMean (fun ξ => ∑ k, ∑ l, 2 * ∫ x, |pairErr I q k l ξ x| ∂I.law) := dsg_signMean_mono h1
    _ = ∑ k, ∑ l, 2 * signMean (fun ξ => ∫ x, |pairErr I q k l ξ x| ∂I.law) := by
        rw [dsg_signMean_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [dsg_signMean_sum]
        exact sum_congr rfl fun l _ => dsg_signMean_const_mul _ _
    _ ≤ ∑ _k : Fin κ.K, ∑ _l : Fin κ.K, 2 * (C * I.n ^ ε * (1 / √(q.h : ℝ))) :=
        sum_le_sum fun k _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hC I q k l) (by norm_num)
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem one_add (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Inst.{u} κ) (h : ℕ) (G : I.Ω → ℝ) (t r : ℝ), 1 ≤ h → h ≤ I.b → AM I.law G →
      srcMean h (fun a => ∫ x, |(G x + I.S.ChatFold κ.T h x a) - t| ∂I.law) ≤ r →
      ∀ c : Fin κ.K → Fin κ.K → ℝ, (∀ k l, |c k l| ≤ 2) →
        (∀ (q : FIx I) (x : I.Ω), chatW I q c x = I.S.ChatFold κ.T q.h x q.a) →
          srcMean h (fun a => signMean fun ξ =>
              ∫ x, |(G x + I.S.ChatFoldW c κ.T h x a (fun _ => ξ)) - t| ∂I.law)
            ≤ r + C * I.n ^ ε * (1 / √(h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := one_sign_L1.{u} κ hε
  refine ⟨C, hC0, fun I h G t r hh hb hG hr c hc hcW => ?_⟩
  calc srcMean h (fun a => signMean fun ξ => ∫ x, |(G x + I.S.ChatFoldW c κ.T h x a (fun _ => ξ)) - t| ∂I.law)
      ≤ srcMean h (fun a => ∫ x, |(G x + I.S.ChatFold κ.T h x a) - t| ∂I.law + C * I.n ^ ε * (1 / √(h : ℝ))) := by
        refine dsg_srcMean_mono fun a ha => ?_
        set q : FIx I := ⟨h, a, hh, hb, dsg_mem_srcs.1 ha⟩ with hq
        have b1 := am_sub (hG.add (am_ChatFold q)) (AM.const (P := I.law) t)
        calc signMean (fun ξ => ∫ x, |(G x + I.S.ChatFoldW c κ.T h x a (fun _ => ξ)) - t| ∂I.law)
            ≤ signMean (fun ξ => ∫ x, |(G x + I.S.ChatFold κ.T h x a) - t| ∂I.law
                + ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a (fun _ => ξ) - chatW I q c x| ∂I.law) := by
              refine dsg_signMean_mono fun ξ => ?_
              have b2 := am_sub (am_ChatFoldW q c fun _ => ξ) (am_chatW q c)
              have h3 := int_abs_add_le b1 b2
              refine (le_of_eq ?_).trans h3
              congr 1
              funext x
              rw [hcW q x]
              congr 1
              ring
          _ = ∫ x, |(G x + I.S.ChatFold κ.T h x a) - t| ∂I.law
                + signMean (fun ξ => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a (fun _ => ξ) - chatW I q c x| ∂I.law) := by
              rw [dsg_signMean_add, dsg_signMean_const]
          _ ≤ _ := add_le_add le_rfl (hC I q c hc)
    _ = srcMean h (fun a => ∫ x, |(G x + I.S.ChatFold κ.T h x a) - t| ∂I.law) + C * I.n ^ ε * (1 / √(h : ℝ)) := by
        rw [dsg_srcMean_add, dsg_srcMean_const hb]
    _ ≤ _ := add_le_add hr le_rfl

theorem readOne_inst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadOne I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := fold_L1_all.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := one_add.{u} κ hε
  refine ⟨2 * C₁ + C₂, by positivity, fun I h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  obtain ⟨a1, a2, -, -⟩ := hC₁ I h hh hb
  have a0 : srcMean h (fun a => ∫ x, |((0 : ℝ) + I.S.ChatFold κ.T h x a) - I.cv.Cn I.P| ∂I.law)
      ≤ C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
    simpa only [zero_add] using a1
  have b1 := hC₂ I h (fun _ => 0) _ _ hh hb (AM.const (P := I.law) 0) a0 _ coef_ordered (chatW_ordered I)
  have b2 := hC₂ I h (fun _ => 0) _ _ hh hb (AM.const (P := I.law) 0) a0 _ coef_unordered (chatW_unordered I)
  have b3 := hC₂ I h I.cv.Dhat _ _ hh hb (am_Dhat I) a2 _ coef_ordered (chatW_ordered I)
  have b4 := hC₂ I h I.cv.Dhat _ _ hh hb (am_Dhat I) a2 _ coef_unordered (chatW_unordered I)
  simp only [zero_add, ← GDSpec.ChatFoldSign_eq] at b1 b3
  simp only [zero_add, ← GDSpec.ChatFoldOnce_eq] at b2 b4
  have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
  have p2 : 0 ≤ 1 / √(h : ℝ) := by positivity
  have p3 : 0 ≤ 1 / √(I.n) := by positivity
  have p4 : C₂ * I.n ^ ε * (1 / √(h : ℝ)) ≤ C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have p5 : 0 ≤ C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by positivity
  have e : (2 * C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      = 2 * (C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)))
        + C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by ring
  rw [e]
  exact ⟨(add_le_add a1 b1).trans (by linarith), b3.trans (by linarith),
    (add_le_add a1 b2).trans (by linarith), b4.trans (by linarith)⟩

theorem rate_le_base (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) :
    (h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n) ≤ 2 * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) := by
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hbn : (I.b : ℝ) ≤ I.n := b_le_n I
  have hhb : (h : ℝ) ≤ I.b := by exact_mod_cast hb
  have h1 : (h : ℝ) / I.n ≤ √((h : ℝ) / I.b) := by
    refine (div_le_div_of_nonneg_left hh0.le hb0 hbn).trans (Real.le_sqrt_of_sq_le ?_)
    have h2 : (h : ℝ) / I.b ≤ 1 := (div_le_one hb0).2 hhb
    have h3 : 0 ≤ (h : ℝ) / I.b := by positivity
    nlinarith
  have h4 : 1 / √(I.n) ≤ 1 / √(h : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hh0) (Real.sqrt_le_sqrt (hhb.trans hbn))
  have h5 : 0 ≤ √((h : ℝ) / I.b) := Real.sqrt_nonneg _
  linarith

theorem covOne_inst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → CovOne I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨δ, hδ, N₁, H⟩ := cover_family.{u} κ hσ hz hη
  obtain ⟨C, hC0, hC⟩ := readOne_inst.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := rate_small.{u} κ (C := 2 * C) (by positivity) hτ hδ
  refine ⟨max N₁ N₂, fun I h hNb h1 h2 hs2 => ?_⟩
  obtain ⟨hh, hb, hr⟩ := hN₂ I h ((le_max_right _ _).trans hNb) h1 h2
  have hN1 := (le_max_left _ _).trans hNb
  have hn : 0 < I.n := I.n_pos
  have c := hC I h hh hb
  have hrate : C * I.n ^ (τ / 4) * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ≤ δ := by
    refine le_trans ?_ hr
    calc _ ≤ C * I.n ^ (τ / 4) * (2 * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))) :=
          mul_le_mul_of_nonneg_left (rate_le_base I hh hb) (by positivity)
      _ = _ := by ring
  have hne2 : (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool))).Nonempty :=
    (srcs_nonempty hb).product ⟨fun _ => true, mem_univ _⟩
  constructor
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool)))
      (fun p => I.VtrFoldSign h p.1 fun _ => p.2) hne2
      (fun p hp => integrable_VtrFoldSign I hh hb (mem_product.1 hp).1 _) (by
        rw [avg_product (srcs κ.K I.b h) univ
          (fun a (ξ : Pt κ.K I.b → Bool) => ∫ x, |I.VtrFoldSign h a (fun _ => ξ) x - I.cv.s2 I.P| ∂I.law)]
        simp only [← signMean_eq]
        exact c.var.trans hrate)
    rw [avg_product (srcs κ.K I.b h) univ (fun a (ξ : Pt κ.K I.b → Bool) => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldSign h a (fun _ => ξ) x)})] at h3
    simp only [← signMean_eq] at h3
    exact h3
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool)))
      (fun p => I.VtrFoldOnce h p.1 fun _ => p.2) hne2
      (fun p hp => integrable_VtrFoldOnce I hh hb (mem_product.1 hp).1 _) (by
        rw [avg_product (srcs κ.K I.b h) univ
          (fun a (ξ : Pt κ.K I.b → Bool) => ∫ x, |I.VtrFoldOnce h a (fun _ => ξ) x - I.cv.s2 I.P| ∂I.law)]
        simp only [← signMean_eq]
        exact c.varOnce.trans hrate)
    rw [avg_product (srcs κ.K I.b h) univ (fun a (ξ : Pt κ.K I.b → Bool) => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldOnce h a (fun _ => ξ) x)})] at h3
    simp only [← signMean_eq] at h3
    exact h3

theorem readOne_minst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : MInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadOne I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := readOne_inst.{u} κ.multi hε
  refine ⟨C, hC0, fun I h hh hb => ?_⟩
  have h1 := hC I.toInst h hh hb
  rw [I.toInst_cv, I.toInst_dfold] at h1
  exact h1

theorem covOne_minst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ N : ℕ, ∀ (I : MInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → CovOne I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N, hN⟩ := covOne_inst.{u} κ.multi hσ hz hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toInst h hb h1 h2 (by rw [I.toInst_cv]; exact hs)
  rw [I.toInst_cv, I.toInst_dfold] at h3
  exact h3

theorem readOne_linst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadOne I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := readOne_minst.{u} κ.hist hε
  refine ⟨C, hC0, fun I h hh hb => ?_⟩
  have h1 := hC I.toMInst h hh hb
  rw [I.toMInst_cv, I.toMInst_dfold] at h1
  exact h1

theorem covOne_linst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ N : ℕ, ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → CovOne I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N, hN⟩ := covOne_minst.{u} κ.hist hσ hz hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInst h hb h1 h2 (by rw [I.toMInst_cv]; exact hs)
  rw [I.toMInst_cv, I.toMInst_dfold] at h3
  exact h3

end Reading
end CVNet
