import CVNet.Reading.WellDefined
/-! # The error of the correction itself -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem sign_sub_Cn (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ) (r : ℝ),
    1 ≤ h → h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law) ≤ r →
    ∀ c : Fin κ.K → Fin κ.K → ℝ, (∀ k l, |c k l| ≤ 2) →
      (∀ (q : FIx I) (x : I.Ω), chatW I q c x = I.S.ChatFold κ.T q.h x q.a) →
        srcMean h (fun a => pairSignMean fun e => ∫ x, |I.S.ChatFoldW c κ.T h x a e - I.cv.Cn I.P| ∂I.law)
          ≤ r + C * I.n ^ ε * (1 / √(h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := sign_fold_L1.{u} κ hε
  refine ⟨C, hC0, fun I h r hh hb hr c hc hcW => ?_⟩
  have hne := srcs_nonempty (K := κ.K) hb
  calc srcMean h (fun a => pairSignMean fun e => ∫ x, |I.S.ChatFoldW c κ.T h x a e - I.cv.Cn I.P| ∂I.law)
      ≤ srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law
          + C * I.n ^ ε * (1 / √(h : ℝ))) := by
        rw [srcMean_eq, srcMean_eq]
        refine avg_mono fun a ha => ?_
        set q : FIx I := ⟨h, a, hh, hb, mem_srcs.1 ha⟩ with hq
        have b1 := am_sub (am_ChatFold q) (AM.const (P := I.law) (I.cv.Cn I.P))
        calc pairSignMean (fun e => ∫ x, |I.S.ChatFoldW c κ.T h x a e - I.cv.Cn I.P| ∂I.law)
            ≤ pairSignMean (fun e => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law
                + ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x| ∂I.law) := by
              refine pairSignMean_mono fun e => ?_
              have b2 := am_sub (am_ChatFoldW q c e) (am_chatW q c)
              have h3 := int_abs_add_le b1 b2
              refine (le_of_eq ?_).trans h3
              congr 1
              funext x
              rw [hcW q x]
              congr 1
              ring
          _ = ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law
                + pairSignMean (fun e => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x| ∂I.law) := by
              rw [pairSignMean_add, pairSignMean_const]
          _ ≤ _ := add_le_add le_rfl (hC I q c hc)
    _ = srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law) + C * I.n ^ ε * (1 / √(h : ℝ)) := by
        simp only [srcMean_eq]; rw [avg_add, avg_const hne]
    _ ≤ _ := add_le_add hr le_rfl

theorem rate_two_thirds {n h c₁ c₂ : ℝ} (hn : 1 ≤ n) (hc₁ : 0 < c₁)
    (h1 : c₁ * n ^ (2 / 3 : ℝ) ≤ h) (h2 : h ≤ c₂ * n ^ (2 / 3 : ℝ)) :
    h / n + 1 / √h + 1 / √n ≤ (c₂ + 1 / √c₁ + 1) * n ^ (-(1 / 3) : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have e1 : h / n ≤ c₂ * n ^ (-(1 / 3) : ℝ) := by
    rw [div_le_iff₀ hn0]
    refine h2.trans (le_of_eq ?_)
    rw [mul_assoc]
    congr 1
    nth_rewrite 3 [← Real.rpow_one n]
    rw [← Real.rpow_add hn0]
    norm_num
  have e2 : 1 / √h ≤ 1 / √c₁ * n ^ (-(1 / 3) : ℝ) := by
    have p1 : √c₁ * n ^ (1 / 3 : ℝ) ≤ √h := by
      have : √(c₁ * n ^ (2 / 3 : ℝ)) = √c₁ * n ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_mul hc₁.le, Real.sqrt_eq_rpow (n ^ (2 / 3 : ℝ)), ← Real.rpow_mul hn0.le]
        norm_num
      rw [← this]
      exact Real.sqrt_le_sqrt h1
    have p2 : 0 < √c₁ * n ^ (1 / 3 : ℝ) := mul_pos (Real.sqrt_pos.2 hc₁) (Real.rpow_pos_of_pos hn0 _)
    refine (one_div_le_one_div_of_le p2 p1).trans (le_of_eq ?_)
    rw [Real.rpow_neg hn0.le]
    simp only [one_div, mul_inv]
  have e3 : 1 / √n ≤ n ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  calc _ ≤ c₂ * n ^ (-(1 / 3) : ℝ) + 1 / √c₁ * n ^ (-(1 / 3) : ℝ) + n ^ (-(1 / 3) : ℝ) := by gcongr
    _ = _ := by ring

end Reading

theorem trace_reading_fold_readout (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.S.ChatFoldSign κ.T h x a e - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.S.ChatFoldOnce κ.T h x a e - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Reading.fold_L1_all.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := Reading.sign_sub_Cn.{u} κ hε
  refine ⟨2 * C₁ + C₂, by positivity, fun I h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  have a1 := (hC₁ I h hh hb).1
  have b1 := hC₂ I h _ hh hb a1 _ Reading.coef_ordered (Reading.chatW_ordered I)
  have b2 := hC₂ I h _ hh hb a1 _ Reading.coef_unordered (Reading.chatW_unordered I)
  simp only [← GDSpec.ChatFoldSign_eq] at b1
  simp only [← GDSpec.ChatFoldOnce_eq] at b2
  have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
  have p3 : 0 ≤ 1 / √(I.n) := by positivity
  have p4 : C₂ * I.n ^ ε * (1 / √(h : ℝ)) ≤ C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  constructor
  · nlinarith
  · nlinarith

theorem trace_reading_fold_two_thirds (κ : Const) {ε c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      c₁ * I.n ^ (2 / 3 : ℝ) ≤ h → (h : ℝ) ≤ c₂ * I.n ^ (2 / 3 : ℝ) →
        srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
            + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.S.ChatFoldSign κ.T h x a e - I.cv.Cn I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) ∧
        srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law) ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) ∧
        srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Reading.fold_L1_all.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := trace_reading_fold_readout.{u} κ hε
  refine ⟨(C₁ + C₂) * (c₂ + 1 / √c₁ + 1), by positivity, fun I h hh hb h1 h2 => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  have hr := Reading.rate_two_thirds I.one_le_n hc₁ h1 h2
  have hr0 : 0 ≤ (h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n) := by positivity
  have key : ∀ C, 0 ≤ C → C ≤ C₁ + C₂ → C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ (C₁ + C₂) * (c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3 : ℝ) + ε) := by
    intro C hC0 hC
    rw [Real.rpow_add hn]
    calc C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ (C₁ + C₂) * I.n ^ ε * ((c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC hN) hr hr0 (by positivity)
      _ = _ := by ring
  obtain ⟨-, a2, a3, -⟩ := hC₁ I h hh hb
  exact ⟨((hC₂ I h hh hb).1).trans (key C₂ hC₂0 (by linarith)), a2.trans (key C₁ hC₁0 (by linarith)),
    a3.trans (key C₁ hC₁0 (by linarith))⟩

theorem exists_h_two_thirds (I : Inst.{u} κ) (hb : 8 * (κ.K : ℝ) ^ 2 ≤ I.b) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ I.b ∧ 1 * I.n ^ (2 / 3 : ℝ) ≤ h ∧ (h : ℝ) ≤ 2 * I.n ^ (2 / 3 : ℝ) := by
  have hn1 := I.one_le_n
  have hn0 := I.n_pos
  have hN1 : 1 ≤ I.n ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h2 : ((⌈I.n ^ (2 / 3 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * I.n ^ (2 / 3 : ℝ) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ I.n ^ (2 / 3 : ℝ) by positivity)).le
    linarith
  refine ⟨⌈I.n ^ (2 / 3 : ℝ)⌉₊, Nat.one_le_ceil_iff.2 (lt_of_lt_of_le one_pos hN1), ?_, by simpa using Nat.le_ceil _, h2⟩
  have hb0 : (0 : ℝ) ≤ I.b := Nat.cast_nonneg _
  have h3 : 2 * I.n ^ (2 / 3 : ℝ) ≤ I.b := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hb0 ?_
    have e : (2 * I.n ^ (2 / 3 : ℝ)) ^ 3 = 8 * I.n ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (I.n ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn0.le]
      norm_num
    rw [e, show I.n = (κ.K : ℝ) * I.b from rfl]
    nlinarith [sq_nonneg (I.b : ℝ), mul_le_mul_of_nonneg_right hb (sq_nonneg (I.b : ℝ))]
  exact_mod_cast h2.trans h3

end CVNet
