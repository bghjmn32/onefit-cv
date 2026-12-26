import NetPrice.Least
/-! # Two kinds of information, one yardstick: `√2` and `1` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v

theorem tabOn_sub {κ : Const} {𝒞 𝒞' : Inst.{0} κ → Prop} (h : ∀ I, 𝒞 I → 𝒞' I) {σ α ρ : ℝ} {b : ℕ} :
    TabOn κ 𝒞' σ α ρ b → TabOn κ 𝒞 σ α ρ b := fun H I₀ hb => by
  obtain ⟨𝒰, m, ν, hν, A, B, mA, mB, G⟩ := H I₀ hb
  exact ⟨𝒰, m, ν, hν, A, B, mA, mB, fun P _ hh hc hs => G P hh (h _ hc) hs⟩

theorem tabOn_mono {κ κ' : Const} (h : Below κ κ') {σ σ' α ρ : ℝ} {b : ℕ} (h0 : 0 ≤ σ') (hσ : σ' ≤ σ) :
    TabOn κ' Plain σ' α ρ b → TabOn κ Plain σ α ρ b := by
  obtain ⟨K, T, c, A, C₀, C, M, Cp, k1, k2, k3, k4, k5, k6⟩ := κ
  obtain ⟨K', T', c', A', C₀', C', M', Cp', k1', k2', k3', k4', k5', k6'⟩ := κ'
  obtain ⟨hK, hT, hA, hC₀, hC, hM, hc, hCp⟩ := h
  dsimp only at hK hT hA hC₀ hC hM hc hCp
  subst hK
  subst hT
  intro H I₀ hb
  obtain ⟨𝒰, m𝒰, ν, hν, L, R, mL, mR, G⟩ := H
    { b := I₀.b, two_le_b := I₀.two_le_b, Z := I₀.Z, Θ := I₀.Θ, E := I₀.E, P := I₀.P, S := I₀.S,
      hyp := hyp_mono I₀.hyp (zero_le_one.trans k4) hA hC₀ hC hM hc hCp } hb
  refine ⟨𝒰, m𝒰, ν, hν, L, R, mL, mR, fun P hP hh hc' hs => ?_⟩
  exact G P (hyp_mono hh (zero_le_one.trans k4) hA hC₀ hC hM hc hCp) hc' ((pow_le_pow_left₀ h0 hσ 2).trans hs)

theorem tabOn_of_priceOn {κ : Const} {𝒞 : Inst.{0} κ → Prop} {σ α ρ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hρ : 0 ≤ ρ) {b : ℕ}
    (H : PriceOn κ 𝒞 σ α ρ b) : TabOn κ 𝒞 σ α ρ b := fun I₀ hb => by
  obtain ⟨𝒰, m, ν, hν, A, B, mA, mB, G⟩ := H
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨𝒰, m, ν, hν, A I₀.b, B I₀.b, mA _, mB _, fun P hP hh hc hs => ?_⟩
  obtain ⟨g1, g2⟩ := G (swap I₀ P hh) hb hc hs
  refine ⟨g1, le_trans g2 (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold ruler
  have k3 : √((swap I₀ P hh).cv.Dn (swap I₀ P hh).P / (swap I₀ P hh).n)
      ≤ √(max ((swap I₀ P hh).cv.Dn (swap I₀ P hh).P) ((swap I₀ P hh).cv.s2 (swap I₀ P hh).P) / (swap I₀ P hh).n) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_max_left _ _) (swap I₀ P hh).n_pos.le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 (by positivity)) hρ

theorem not_tabOn (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : ρ < √2) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ N : ℕ, ∀ κ : Const, Below (κU K T hK) κ →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ∀ b, N ≤ b → ¬ TabOn κ Plain σ α ρ b := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h2 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
  have h22 : √2 < 2 := by
    have : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  obtain ⟨ρ', hρd⟩ : ∃ ρ', ρ' = max ρ 0 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ' := by rw [hρd]; exact le_max_right _ _
  have hρ1 : ρ' < √2 := by rw [hρd]; exact max_lt hρ (by linarith)
  have hρρ : ρ ≤ ρ' := by rw [hρd]; exact le_max_left _ _
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ρ' * (1 + e) < √2 - e := by
    refine ⟨min 1 ((√2 - ρ') / 4), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
    have k1 := min_le_right 1 ((√2 - ρ') / 4)
    have k2 : 0 < min 1 ((√2 - ρ') / 4) := lt_min one_pos (by linarith)
    nlinarith
  obtain ⟨σ₀, hσ₀, b₀, H⟩ := fixed_price_lower.{0} K hK T hT h0 h1 he
  refine ⟨σ₀, hσ₀, b₀, fun κ' hκ' σ hσ0 hσ b hb hP => ?_⟩
  obtain ⟨p, hpb, i1, i2, s1, s2, hC, hw⟩ := H b hb
  obtain ⟨𝒰, _, ν, _, A, B, mA, mB, G⟩ := tabOn_mono hκ' hσ0 hσ hP p.easy hpb
  have c1 : 1 - α ≤ tableCover p.hard ν A B := (G p.P₁ p.hyp₁ i2 s2).1
  have c2 : tableWidth p.easy ν A B ≤ ENNReal.ofReal (ρ * ruler p.easy α) := (G p.easy.P p.easy.hyp i1 s1).2
  have c3 := (hw 𝒰 ν A B mA mB c1).trans c2
  have hn := p.easy.n_pos
  have hK0 : (0 : ℝ) < (κU K T hK).K := by exact_mod_cast lt_of_lt_of_le two_pos (κU K T hK).two_le_K
  obtain ⟨hs2, hsd⟩ := s2_decomp (κU K T hK).two_le_K (Nat.le_of_succ_le p.easy.two_le_b) p.easy.P p.easy.cv
    (cond_bdd (κU K T hK) p.easy)
  have hD : 0 < p.easy.cv.Dn p.easy.P := by
    have : 0 < ((κU K T hK).K : ℝ) * p.easy.cv.Dn p.easy.P := lt_of_lt_of_le (by positivity) (s1.trans hsd)
    exact (mul_pos_iff_of_pos_left hK0).1 this
  obtain ⟨W, hWd⟩ : ∃ W, W = 2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n) := ⟨_, rfl⟩
  have hW : 0 < W := by
    have := Real.sqrt_pos.2 (div_pos hD hn); rw [hWd]; positivity
  have hr : ruler p.easy α ≤ (1 + e) * W := by
    have k1 : max (p.easy.cv.Dn p.easy.P) (p.easy.cv.s2 p.easy.P) ≤ (1 + e) ^ 2 * p.easy.cv.Dn p.easy.P := by
      have := (abs_le.1 hC).2
      refine max_le ?_ ?_
      · nlinarith
      · rw [hs2]; nlinarith
    have k2 : √(max (p.easy.cv.Dn p.easy.P) (p.easy.cv.s2 p.easy.P) / p.easy.n)
        ≤ (1 + e) * √(p.easy.cv.Dn p.easy.P / p.easy.n) := by
      refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right k1 hn.le)).trans (le_of_eq ?_)
      rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    unfold ruler
    rw [hWd]
    calc 2 * PriceOfTable.zq (α / 2) * √(max (p.easy.cv.Dn p.easy.P) (p.easy.cv.s2 p.easy.P) / p.easy.n)
        ≤ 2 * PriceOfTable.zq (α / 2) * ((1 + e) * √(p.easy.cv.Dn p.easy.P / p.easy.n)) :=
          mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring
  have hr0 : 0 ≤ ruler p.easy α := by unfold ruler; positivity
  rw [← hWd] at c3
  have c4 : ρ * ruler p.easy α ≤ ρ' * (1 + e) * W := by
    calc ρ * ruler p.easy α ≤ ρ' * ruler p.easy α := mul_le_mul_of_nonneg_right hρρ hr0
      _ ≤ ρ' * ((1 + e) * W) := mul_le_mul_of_nonneg_left hr hρ0
      _ = _ := by ring
  have c5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (c3.trans (ENNReal.ofReal_le_ofReal c4))
  exact absurd (le_of_mul_le_mul_right c5 hW) (not_le.2 he2)

lemma sqrt_two_le_tab {K : ℕ} (hK : 2 ≤ K) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {κ : Const}
    (hκ : Below (κU K T hK) κ) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) {ρ : ℝ}
    (hρ : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → TabOn κ 𝒞 σ α ρ b) : √2 ≤ ρ := by
  by_contra hlt
  obtain ⟨σ₀, hσ₀, N₁, H₁⟩ := not_tabOn K hK T hT h0 h1 (not_le.1 hlt)
  obtain ⟨N₂, H₂⟩ := hρ σ₀ hσ₀
  exact H₁ κ hκ σ₀ hσ₀.le le_rfl (max N₁ N₂) (le_max_left _ _) (tabOn_sub hP (H₂ _ (le_max_right _ _)))

theorem gap_always (K : ℕ) (hK : 2 ≤ K) {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU K T hK) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) :
    priceFull κ 𝒞 α = 1 ∧ √2 ≤ priceTab κ 𝒞 α ∧ priceTab κ 𝒞 α ≤ √K := by
  have eK : κ.K = K := hκ.K.symm
  have hup : ∀ ρ : ℝ, √(K : ℝ) < ρ → ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → TabOn κ 𝒞 σ α ρ b := fun ρ hρ σ hσ => by
    obtain ⟨N, H⟩ := priceOK_any κ hσ h0 h1 (ρ := ρ) (by rw [eK]; exact hρ)
    exact ⟨N, fun b hb => tabOn_of_priceOn h0 h1 ((Real.sqrt_nonneg _).trans hρ.le)
      (priceOn_sub (fun _ _ => trivial) (priceOK_iff.1 (H b hb)))⟩
  refine ⟨price_full κ h0 h1 hP, le_csInf ⟨√K + 1, hup _ (by linarith)⟩ fun ρ hρ => sqrt_two_le_tab hK hT h0 h1 hκ hP hρ,
    le_of_forall_pos_le_add fun e he => ?_⟩
  exact csInf_le ⟨√2, fun ρ hρ => sqrt_two_le_tab hK hT h0 h1 hκ hP hρ⟩ (hup _ (by linarith))

theorem two_prices (K : ℕ) (hK : 2 ≤ K) {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU K T hK) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) (h : price κ 𝒞 α = √2) :
    priceTab κ 𝒞 α = √2 ∧ priceFull κ 𝒞 α = 1 := by
  refine ⟨sInf_eq_of (fun ρ hρ => sqrt_two_le_tab hK hT h0 h1 hκ hP hρ) fun ρ hρ σ hσ => ?_, price_full κ h0 h1 hP⟩
  have h2 : (0 : ℝ) < √2 := by positivity
  have hne : {ρ : ℝ | ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    unfold price at h
    rw [he, Real.sInf_empty] at h
    linarith
  obtain ⟨ρ₁, hρ₁, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf _ < ρ by unfold price at h; rw [h]; exact hρ)
  obtain ⟨N, H⟩ := hρ₁ σ hσ
  have h3 : √2 ≤ ρ₁ := sqrt_two_le_of_mem hK hT h0 h1 hκ hP hρ₁
  refine ⟨N, fun b hb I₀ hI => ?_⟩
  obtain ⟨𝒰, m, ν, hν, A, B, mA, mB, G⟩ := tabOn_of_priceOn h0 h1 (h2.le.trans h3) (H b hb) I₀ hI
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨𝒰, m, ν, hν, A, B, mA, mB, fun P hP' hh hc hs => ?_⟩
  obtain ⟨g1, g2⟩ := G P hh hc hs
  refine ⟨g1, le_trans g2 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlt.le ?_))⟩
  unfold ruler; positivity

/-- One-step training with any `K ≥ 2`: exactly `√2` for methods that read only the loss table,
and exactly `1` for methods that see the whole training process. -/
theorem two_prices_one_step (K : ℕ) (hK : 2 ≤ K) {κ : Const} (hκ : Below (κU K 1 hK) κ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) : priceTab κ 𝒞 α = √2 ∧ priceFull κ 𝒞 α = 1 :=
  two_prices K hK le_rfl hκ h0 h1 hP (price_one_step K hK hκ h0 h1 hP)

theorem two_prices_unit_class (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    priceTab (κU K 1 hK) (fun _ => True) α = √2 ∧ priceFull (κU K 1 hK) (fun _ => True) α = 1 :=
  two_prices_one_step K hK (Below.refl _) h0 h1 fun _ _ => trivial

theorem two_prices_two_fold {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU 2 T le_rfl) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) : priceTab κ 𝒞 α = √2 ∧ priceFull κ 𝒞 α = 1 :=
  two_prices 2 le_rfl hT hκ h0 h1 hP (price_two_fold hT hκ h0 h1 hP)

theorem two_prices_three_fold {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU 3 T (by norm_num)) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) (hS : ∀ I, 𝒞 I → Sym I) :
    priceTab κ 𝒞 α = √2 ∧ priceFull κ 𝒞 α = 1 :=
  two_prices 3 (by norm_num) hT hκ h0 h1 hP (price_three_fold hT hκ h0 h1 hP hS)

end NetPrice
