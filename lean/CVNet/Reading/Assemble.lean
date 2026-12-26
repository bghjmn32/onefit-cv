import CVNet.Reading.Baseline
/-! # Foldwise reading: from the error of the correction to coverage -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem s2_eq (I : Inst.{u} κ) : I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P :=
  (s2_decomp κ.two_le_K (le_trans one_le_two I.two_le_b) I.P I.cv (cond_bdd κ I)).1

theorem npow_half (I : Inst.{u} κ) (ε : ℝ) : I.n ^ (-(1 / 2 : ℝ) + ε) = I.n ^ ε * (1 / √(I.n)) := by
  have hn : 0 < I.n := I.n_pos
  rw [add_comm, Real.rpow_add hn, Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, one_div]

theorem am_VtrFold {I : Inst.{u} κ} (q : FIx I) : AM I.law (I.VtrFold q.h q.a) := (am_Dhat I).add (am_ChatFold q)

theorem assemble (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ) (r : ℝ),
    1 ≤ h → h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law) ≤ r →
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law) ≤ r + C * I.n ^ ε * (1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law) ≤ r + C * I.n ^ ε * (1 / √(I.n)) ∧
      ∀ c : Fin κ.K → Fin κ.K → ℝ, (∀ k l, |c k l| ≤ 2) →
        (∀ (q : FIx I) (x : I.Ω), chatW I q c x = I.S.ChatFold κ.T q.h x q.a) →
        srcMean h (fun a => pairSignMean fun e =>
            ∫ x, |(I.cv.Dhat x + I.S.ChatFoldW c κ.T h x a e) - I.cv.s2 I.P| ∂I.law)
          ≤ r + C * I.n ^ ε * (1 / √(I.n) + 1 / √(h : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁0, hC₁⟩ := Dhat_L1.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := Qc_L1.{u} κ hε
  obtain ⟨C₃, hC₃0, hC₃⟩ := sign_fold_L1.{u} κ hε
  refine ⟨C₁ + C₂ + C₃, by positivity, fun I h r hh hb hr => ?_⟩
  have hn : 0 < I.n := I.n_pos
  set N : ℝ := I.n ^ ε with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn _
  set t : ℝ := 1 / √(I.n) with ht
  have ht0 : 0 ≤ t := by positivity
  set s : ℝ := 1 / √(h : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hD : ∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law ≤ C₁ * (N * t) :=
    (hC₁ I).2.trans (le_of_eq (by rw [npow_half]))
  have hQ : ∫ x, |Qform (ddot I x) - I.cv.Cn I.P| ∂I.law ≤ C₂ * (N * t) :=
    (hC₂ I).trans (le_of_eq (by rw [npow_half]))
  have hne : (srcs κ.K I.b h).Nonempty := srcs_nonempty hb
  have bQ := am_Qc I
  have b4 := am_sub (am_Dhat I) (AM.const (P := I.law) (I.cv.Dn I.P))
  -- `E|Ĉ - C|`
  have hCn : srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law) ≤ r + C₂ * (N * t) := by
    calc srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
        ≤ srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law + C₂ * (N * t)) := by
          rw [srcMean_eq, srcMean_eq]
          refine avg_mono fun a ha => ?_
          have b1 := am_sub (am_ChatFold (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I)) bQ
          have b2 := am_sub bQ (AM.const (P := I.law) (I.cv.Cn I.P))
          have h3 := int_abs_add_le b1 b2
          simp only [sub_add_sub_cancel] at h3
          exact h3.trans (add_le_add le_rfl hQ)
      _ = srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law) + C₂ * (N * t) := by
          simp only [srcMean_eq]; rw [avg_add, avg_const hne]
      _ ≤ _ := add_le_add hr le_rfl
  -- `E|D̂ + Ĉ - s²|`
  have hV : srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law) ≤ r + (C₁ + C₂) * (N * t) := by
    calc srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law)
        ≤ srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law + C₁ * (N * t)) := by
          rw [srcMean_eq, srcMean_eq]
          refine avg_mono fun a ha => ?_
          have b1 := am_sub (am_ChatFold (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I)) (AM.const (P := I.law) (I.cv.Cn I.P))
          have h3 := int_abs_add_le b1 b4
          have e : ∀ x, I.VtrFold h a x - I.cv.s2 I.P
              = (I.S.ChatFold κ.T h x a - I.cv.Cn I.P) + (I.cv.Dhat x - I.cv.Dn I.P) := fun x => by
            rw [s2_eq]; unfold Inst.VtrFold; ring
          simp only [e]
          exact h3.trans (add_le_add le_rfl hD)
      _ = srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law) + C₁ * (N * t) := by
          simp only [srcMean_eq]; rw [avg_add, avg_const hne]
      _ ≤ (r + C₂ * (N * t)) + C₁ * (N * t) := add_le_add hCn le_rfl
      _ = _ := by ring
  have g1 : 0 ≤ (C₁ + C₃) * (N * t) := by positivity
  have g2 : 0 ≤ C₃ * (N * t) := by positivity
  have g3 : 0 ≤ (C₁ + C₂) * (N * s) := by positivity
  refine ⟨hCn.trans (by linarith), hV.trans (by linarith), fun c hc hcW => ?_⟩
  calc srcMean h (fun a => pairSignMean fun e =>
          ∫ x, |(I.cv.Dhat x + I.S.ChatFoldW c κ.T h x a e) - I.cv.s2 I.P| ∂I.law)
      ≤ srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law + C₃ * N * s) := by
        rw [srcMean_eq, srcMean_eq]
        refine avg_mono fun a ha => ?_
        set q : FIx I := ⟨h, a, hh, hb, mem_srcs.1 ha⟩ with hq
        have b1 := am_sub (am_VtrFold q) (AM.const (P := I.law) (I.cv.s2 I.P))
        calc pairSignMean (fun e => ∫ x, |(I.cv.Dhat x + I.S.ChatFoldW c κ.T h x a e) - I.cv.s2 I.P| ∂I.law)
            ≤ pairSignMean (fun e => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law
                + ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x| ∂I.law) := by
              refine pairSignMean_mono fun e => ?_
              have b2 := am_sub (am_ChatFoldW q c e) (am_chatW q c)
              have h3 := int_abs_add_le b1 b2
              refine (le_of_eq ?_).trans h3
              congr 1
              funext x
              rw [hcW q x]
              congr 1
              unfold Inst.VtrFold
              ring
          _ = ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law
                + pairSignMean (fun e => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x| ∂I.law) := by
              rw [pairSignMean_add, pairSignMean_const]
          _ ≤ _ := add_le_add le_rfl (hC₃ I q c hc)
    _ = srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law) + C₃ * N * s := by
        simp only [srcMean_eq]; rw [avg_add, avg_const hne]
    _ ≤ (r + (C₁ + C₂) * (N * t)) + C₃ * N * s := add_le_add hV le_rfl
    _ ≤ _ := by nlinarith

theorem coef_ordered (k l : Fin κ.K) : |(if k = l then (0 : ℝ) else 1)| ≤ 2 := by split_ifs <;> norm_num

theorem coef_unordered (k l : Fin κ.K) : |(if k < l then (2 : ℝ) else 0)| ≤ 2 := by split_ifs <;> norm_num

theorem VtrFoldSign_eq (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : I.Ω) :
    I.VtrFoldSign h a e x = I.cv.Dhat x + I.S.ChatFoldW (fun k l => if k = l then 0 else 1) κ.T h x a e := by
  unfold Inst.VtrFoldSign; rw [GDSpec.ChatFoldSign_eq]

theorem VtrFoldOnce_eq (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : I.Ω) :
    I.VtrFoldOnce h a e x = I.cv.Dhat x + I.S.ChatFoldW (fun k l => if k < l then 2 else 0) κ.T h x a e := by
  unfold Inst.VtrFoldOnce; rw [GDSpec.ChatFoldOnce_eq]

theorem integrable_VtrFold (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) {a : Fin κ.K → Finset (Fin I.b)}
    (ha : a ∈ srcs κ.K I.b h) : Integrable (I.VtrFold h a) I.law :=
  (am_VtrFold (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I)).integrable

theorem integrable_VtrFoldSign (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) {a : Fin κ.K → Finset (Fin I.b)}
    (ha : a ∈ srcs κ.K I.b h) (e : PairSigns κ.K I.b) : Integrable (I.VtrFoldSign h a e) I.law := by
  have h1 := ((am_Dhat I).add (am_ChatFoldW (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I)
    (fun k l => if k = l then 0 else 1) e)).integrable
  refine h1.congr (ae_of_all _ fun x => ?_)
  exact (VtrFoldSign_eq I h a e x).symm

theorem integrable_VtrFoldOnce (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) {a : Fin κ.K → Finset (Fin I.b)}
    (ha : a ∈ srcs κ.K I.b h) (e : PairSigns κ.K I.b) : Integrable (I.VtrFoldOnce h a e) I.law := by
  have h1 := ((am_Dhat I).add (am_ChatFoldW (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I)
    (fun k l => if k < l then 2 else 0) e)).integrable
  refine h1.congr (ae_of_all _ fun x => ?_)
  exact (VtrFoldOnce_eq I h a e x).symm

theorem avg_product {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    avg (S ×ˢ T) (fun p => f p.1 p.2) = avg S (fun a => avg T (f a)) := by
  unfold avg
  rw [sum_product, card_product, Nat.cast_mul, ← sum_div, div_div, mul_comm (T.card : ℝ)]

theorem cover_family (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ {J : Type} (S : Finset J) (V : J → I.Ω → ℝ), S.Nonempty → (∀ j ∈ S, Integrable (V j) I.law) →
        avg S (fun j => ∫ x, |V j x - I.cv.s2 I.P| ∂I.law) ≤ δ →
          |avg S (fun j => I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V j x)}) - (1 - α)| ≤ η := by
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ hz (η / 2) (half_pos hη)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_le C₁ (y := 1 / 4) (by norm_num) hδ
  refine ⟨δ * (η / 2), by positivity, N₁, fun I hNb hs2 J S V hne hV hL => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hbn : (I.b : ℝ) ≤ I.n := b_le_n I
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans ?_ (hN₁ I.b hNb)
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) ≤ _
    have e : I.n ^ (1 / 4 : ℝ) / √(I.n) = I.n ^ (-(1 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
    rw [mul_div_assoc, e]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)
  have hcov : ∀ j ∈ S, |I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V j x)} - (1 - α)|
        ≤ η / 2 + (∫ x, |V j x - I.cv.s2 I.P| ∂I.law) / δ := fun j hj =>
    H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 hΛ (V j) (hV j hj)
  refine (avg_abs_sub_le hne hcov).trans ?_
  have h6 : avg S (fun j => ∫ x, |V j x - I.cv.s2 I.P| ∂I.law) / δ ≤ η / 2 := by
    rw [div_le_iff₀ hδ]; linarith
  linarith

theorem base_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ∧
    srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ∧
    srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ∧
    srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldOnce h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := base_core.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := assemble.{u} κ hε
  refine ⟨C₁ + 2 * C₂, by positivity, fun I h hh hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC₂ I h _ hh hb (hC₁ I h hh hb)
  have hn : 0 < I.n := I.n_pos
  set N : ℝ := I.n ^ ε with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn _
  set ρ : ℝ := √((h : ℝ) / I.b) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set s : ℝ := 1 / √(h : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hts : 1 / √(I.n) ≤ s := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 hh0) (Real.sqrt_le_sqrt ?_)
    exact (by exact_mod_cast hb : (h : ℝ) ≤ I.b).trans (b_le_n I)
  have e1 : C₁ * N * (ρ + s) + C₂ * N * (1 / √(I.n)) ≤ (C₁ + 2 * C₂) * N * (ρ + s) := by
    have a1 : C₂ * N * (1 / √(I.n)) ≤ C₂ * N * s := mul_le_mul_of_nonneg_left hts (by positivity)
    have a2 : 0 ≤ C₂ * N * ρ := by positivity
    have a3 : 0 ≤ C₂ * N * s := by positivity
    nlinarith
  have e2 : C₁ * N * (ρ + s) + C₂ * N * (1 / √(I.n) + s) ≤ (C₁ + 2 * C₂) * N * (ρ + s) := by
    have a1 : C₂ * N * (1 / √(I.n)) ≤ C₂ * N * s := mul_le_mul_of_nonneg_left hts (by positivity)
    have a2 : 0 ≤ C₂ * N * ρ := by positivity
    nlinarith
  refine ⟨h1.trans e1, h2.trans e1, ?_, ?_⟩
  · simp only [VtrFoldSign_eq]
    exact (h3 _ coef_ordered fun q x => chatW_ordered I q x).trans e2
  · simp only [VtrFoldOnce_eq]
    exact (h3 _ coef_unordered fun q x => chatW_unordered I q x).trans e2

theorem rate_small (κ : Const) {C τ δ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) : ∃ N : ℕ,
    ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      1 ≤ h ∧ h ≤ I.b ∧ C * I.n ^ (τ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ≤ δ := by
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_le (2 * C * (κ.K : ℝ) ^ (τ / 4)) (y := τ / 4) (by positivity) hδ
  refine ⟨N₂, fun I h hNb h1 h2 => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb1 : (1 : ℝ) ≤ I.b := one_le_b_real I
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos hb1
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 hτ.le).trans h1
    exact_mod_cast this
  have hhb : h ≤ I.b := by
    have : (h : ℝ) ≤ I.b := h2.trans (by
      calc (I.b : ℝ) ^ (1 - τ) ≤ (I.b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = I.b := Real.rpow_one _)
    exact_mod_cast this
  refine ⟨hh, hhb, le_trans ?_ (hN₂ I.b hNb)⟩
  have h3 := rate_le (by exact_mod_cast hb1) hh h1 h2
  have e : I.n ^ (τ / 4) = (κ.K : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (τ / 4) := by
    unfold Inst.n; exact Real.mul_rpow hK0.le hb0.le
  have e2 : (I.b : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (-(τ / 2)) = (I.b : ℝ) ^ (-(τ / 4)) := by
    rw [← Real.rpow_add hb0]; congr 1; ring
  calc C * I.n ^ (τ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))
      ≤ C * I.n ^ (τ / 4) * (2 * (I.b : ℝ) ^ (-(τ / 2))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hC (Real.rpow_nonneg hn.le _))
    _ = 2 * C * (κ.K : ℝ) ^ (τ / 4) * ((I.b : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (-(τ / 2))) := by rw [e]; ring
    _ = _ := by rw [e2]

theorem fold_cover (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ,
      ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFold h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldSign h a e x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldOnce h a e x)}) - (1 - α)| ≤ η := by
  obtain ⟨δ, hδ, N₁, H⟩ := cover_family.{u} κ hσ hz hη
  obtain ⟨C, hC0, hC⟩ := base_L1.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := rate_small.{u} κ hC0 hτ hδ
  refine ⟨max N₁ N₂, fun I h hNb h1 h2 hs2 => ?_⟩
  obtain ⟨hh, hb, hr⟩ := hN₂ I h ((le_max_right _ _).trans hNb) h1 h2
  obtain ⟨-, c1, c2, c3⟩ := hC I h hh hb
  have hN1 := (le_max_left _ _).trans hNb
  have hne : (srcs κ.K I.b h).Nonempty := srcs_nonempty hb
  have hne2 : (srcs κ.K I.b h ×ˢ (univ : Finset (PairSigns κ.K I.b))).Nonempty :=
    hne.product ⟨fun _ _ => true, mem_univ _⟩
  refine ⟨?_, ?_, ?_⟩
  · exact H I hN1 hs2 (srcs κ.K I.b h) (fun a => I.VtrFold h a) hne
      (fun a ha => integrable_VtrFold I hh hb ha) (c1.trans hr)
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h ×ˢ (univ : Finset (PairSigns κ.K I.b)))
      (fun p => I.VtrFoldSign h p.1 p.2) hne2
      (fun p hp => integrable_VtrFoldSign I hh hb (mem_product.1 hp).1 p.2) (by
        rw [avg_product (srcs κ.K I.b h) univ (fun a e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)]
        simp only [← pairSignMean_eq]
        exact c2.trans hr)
    rw [avg_product (srcs κ.K I.b h) univ (fun a e => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldSign h a e x)})] at h3
    simp only [← pairSignMean_eq] at h3
    exact h3
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h ×ˢ (univ : Finset (PairSigns κ.K I.b)))
      (fun p => I.VtrFoldOnce h p.1 p.2) hne2
      (fun p hp => integrable_VtrFoldOnce I hh hb (mem_product.1 hp).1 p.2) (by
        rw [avg_product (srcs κ.K I.b h) univ (fun a e => ∫ x, |I.VtrFoldOnce h a e x - I.cv.s2 I.P| ∂I.law)]
        simp only [← pairSignMean_eq]
        exact c3.trans hr)
    rw [avg_product (srcs κ.K I.b h) univ (fun a e => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldOnce h a e x)})] at h3
    simp only [← pairSignMean_eq] at h3
    exact h3

end Reading

theorem trace_reading_fold_base (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
          ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ∧
      srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ∧
      srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ∧
      srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldOnce h a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFold h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldSign h a e x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldOnce h a e x)}) - (1 - α)| ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => Reading.fold_cover κ hσ hz hτ hη⟩
  obtain ⟨C, _, hC⟩ := Reading.base_L1.{u} κ hε
  exact ⟨C, hC⟩

end CVNet
