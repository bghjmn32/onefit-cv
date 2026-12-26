import NetPrice.Sym
/-! # The price does not depend on the choice of the constants -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v

section mono
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem hyp_mono {S : GDSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    {A' C₀' C' M' : ℝ} {c' : ℕ} {Cp' : ℕ → ℝ} (h : GDHyp S P T A C₀ C M c Cp) (hC : 0 ≤ C)
    (a : A ≤ A') (a0 : C₀ ≤ C₀') (a1 : C ≤ C') (a2 : M ≤ M') (a3 : c ≤ c') (a4 : ∀ q, Cp q ≤ Cp' q) :
    GDHyp S P T A' C₀' C' M' c' Cp' := by
  have pw : ∀ e : E, C * (1 + ‖e‖) ^ c ≤ C' * (1 + ‖e‖) ^ c' := fun e =>
    mul_le_mul a1 (pow_le_pow_right₀ (by linarith [norm_nonneg e]) a3) (by positivity) (hC.trans a1)
  exact
    { init_le := fun k => (h.init_le k).trans a0
      keep_le := fun t ht => (h.keep_le t ht).trans a
      mom_le := fun t ht => (h.mom_le t ht).trans a
      lr_le := fun t ht => (h.lr_le t ht).trans a
      ext_le := fun t ht => (h.ext_le t ht).trans a
      wt_le := fun k t ht s => (h.wt_le k t ht s).trans a
      grad_smooth := h.grad_smooth
      grad_le := fun z e i hi => (h.grad_le z e i hi).trans (pw e)
      score_smooth := h.score_smooth
      score_le := fun z e i hi => (h.score_le z e i hi).trans (pw e)
      score_bdd := fun z e => (h.score_bdd z e).trans a2
      dir_int := h.dir_int
      dir_mom := fun q ϑ => (h.dir_mom q ϑ).trans (mul_le_mul_of_nonneg_right (a4 q) (by positivity))
      op_int := h.op_int
      op_mom := fun q => (h.op_mom q).trans (mul_le_mul_of_nonneg_right (a4 q) (by positivity)) }

end mono

/-- The constants `κ` do not exceed `κ'`: same number of folds and steps, no other constant
larger. Then every instance of `κ` is an instance of `κ'`. -/
structure Below (κ κ' : Const) : Prop where
  K : κ.K = κ'.K
  T : κ.T = κ'.T
  A : κ.A ≤ κ'.A
  C₀ : κ.C₀ ≤ κ'.C₀
  C : κ.C ≤ κ'.C
  M : κ.M ≤ κ'.M
  c : κ.c ≤ κ'.c
  Cp : ∀ q, κ.Cp q ≤ κ'.Cp q

theorem Below.refl (κ : Const) : Below κ κ := ⟨rfl, rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ => le_rfl⟩

/-- Plain full-batch gradient descent: one initial value for all folds, all weights one, step
size `1/T` at every step, no decay, no momentum. -/
def Plain {κ : Const} (I : Inst.{u} κ) : Prop :=
  Sym I ∧ ∀ t, I.S.lr t = (κ.T : ℝ)⁻¹ ∧ I.S.keep t = 1 ∧ I.S.mom t = 0 ∧ I.S.ext t = 0

/-- The factor `ρ` is achievable with `b` samples per fold on the subclass `𝒞`. `𝒞` always true
gives `PriceOK`, `𝒞 = Sym` gives `PriceOKs`. -/
def PriceOn (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (A B : (b : ℕ) → (Pt κ.K b → ℝ) × 𝒰 → ℝ), (∀ b, Measurable (A b)) ∧ (∀ b, Measurable (B b)) ∧
      ∀ I : Inst.{0} κ, I.b = b → 𝒞 I → σ ^ 2 ≤ I.cv.s2 I.P →
        1 - α ≤ tableCover I ν (A I.b) (B I.b) ∧
        tableWidth I ν (A I.b) (B I.b)
          ≤ ENNReal.ofReal (ρ * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))

theorem priceOn_sub {κ : Const} {𝒞 𝒞' : Inst.{0} κ → Prop} (h : ∀ I, 𝒞 I → 𝒞' I) {σ α ρ : ℝ} {b : ℕ} :
    PriceOn κ 𝒞' σ α ρ b → PriceOn κ 𝒞 σ α ρ b := by
  rintro ⟨𝒰, m, ν, hν, A, B, mA, mB, H⟩
  exact ⟨𝒰, m, ν, hν, A, B, mA, mB, fun I hI hc hs => H I hI (h I hc) hs⟩

theorem priceOK_iff {κ : Const} {σ α ρ : ℝ} {b : ℕ} : PriceOK κ σ α ρ b ↔ PriceOn κ (fun _ => True) σ α ρ b := by
  constructor
  · rintro ⟨𝒰, m, ν, hν, A, B, mA, mB, H⟩
    exact ⟨𝒰, m, ν, hν, A, B, mA, mB, fun I hI _ hs => H I hI hs⟩
  · rintro ⟨𝒰, m, ν, hν, A, B, mA, mB, H⟩
    exact ⟨𝒰, m, ν, hν, A, B, mA, mB, fun I hI hs => H I hI trivial hs⟩

theorem priceOKs_iff {κ : Const} {σ α ρ : ℝ} {b : ℕ} : PriceOKs κ σ α ρ b ↔ PriceOn κ Sym σ α ρ b := Iff.rfl

theorem priceOn_mono {κ κ' : Const} (h : Below κ κ') {σ σ' α ρ : ℝ} {b : ℕ} (h0 : 0 ≤ σ') (hσ : σ' ≤ σ) :
    PriceOn κ' Plain σ' α ρ b → PriceOn κ Plain σ α ρ b := by
  obtain ⟨K, T, c, A, C₀, C, M, Cp, k1, k2, k3, k4, k5, k6⟩ := κ
  obtain ⟨K', T', c', A', C₀', C', M', Cp', k1', k2', k3', k4', k5', k6'⟩ := κ'
  obtain ⟨hK, hT, hA, hC₀, hC, hM, hc, hCp⟩ := h
  dsimp only at hK hT hA hC₀ hC hM hc hCp
  subst hK
  subst hT
  rintro ⟨𝒰, m𝒰, ν, hν, L, R, mL, mR, H⟩
  refine ⟨𝒰, m𝒰, ν, hν, L, R, mL, mR, fun I hI hP hs => ?_⟩
  exact H { b := I.b, two_le_b := I.two_le_b, Z := I.Z, Θ := I.Θ, E := I.E, P := I.P, S := I.S,
            hyp := hyp_mono I.hyp (zero_le_one.trans k4) hA hC₀ hC hM hc hCp } hI hP
    ((pow_le_pow_left₀ h0 hσ 2).trans hs)

section even
variable {K b d : ℕ}

/-- Full-batch gradient descent with `T` steps of size `1/T`; readout, gradient, evaluation loss,
initial value and weights as in `oneSpec`. -/
noncomputable def evenSpec (T : ℕ) (om tau : ℝ) (d K b : ℕ) : GDSpec (Zs d) (Th d) Eo K b :=
  { oneSpec om tau d K b with lr := fun _ => (T : ℝ)⁻¹ }

theorem even_par (T : ℕ) (om tau : ℝ) (x : Pt K b → Zs d) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (evenSpec T om tau d K b).par x k B t
      = ((t : ℝ) * (T : ℝ)⁻¹) •
        ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, (WithLp.toLp 2 (x s).1.1 : Th d)) := by
  have hg : ∀ (t : ℕ) (θ : Th d), (evenSpec T om tau d K b).gsum x k B t θ
      = -((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, (WithLp.toLp 2 (x s).1.1 : Th d)) := by
    intro t θ
    simp only [GDSpec.gsum, evenSpec, oneSpec, adj_rd, one_smul, Finset.sum_neg_distrib, smul_neg]
  induction t with
  | zero => simp [GDSpec.par, GDSpec.run, evenSpec, oneSpec]
  | succ t ih =>
    have h1 : (evenSpec T om tau d K b).par x k B (t + 1)
        = (1 : ℝ) • (evenSpec T om tau d K b).par x k B t
          - (T : ℝ)⁻¹ • ((0 : ℝ) • ((evenSpec T om tau d K b).run x k B t).2
              + (evenSpec T om tau d K b).gsum x k B t ((evenSpec T om tau d K b).par x k B t))
          - (0 : ℝ) • (evenSpec T om tau d K b).gsum x k B t ((evenSpec T om tau d K b).par x k B t) := rfl
    rw [h1, hg, ih, one_smul, zero_smul, zero_smul, zero_add, sub_zero, smul_neg, sub_neg_eq_add, ← add_smul]
    congr 1
    push_cast; ring

theorem cv_ext {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {A B : CVArray Z K b}
    (h : ∀ x k D ζ, A.φ x k D ζ = B.φ x k D ζ) : A = B := by
  obtain ⟨φ, h1, h2⟩ := A
  obtain ⟨ψ, h3, h4⟩ := B
  have e : φ = ψ := by funext x k D ζ; exact h x k D ζ
  subst e; rfl

theorem even_toCV (T : ℕ) (hT : 1 ≤ T) (om tau : ℝ) :
    (evenSpec T om tau d K b).toCV T = (oneSpec om tau d K b).toCV T := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  refine cv_ext fun x k B ζ => ?_
  have e : (evenSpec (t + 1) om tau d K b).par x k B (t + 1) = (oneSpec om tau d K b).par x k B (t + 1) := by
    have ht : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [even_par, spec_par, mul_inv_cancel₀ ht, one_smul]
  change scr om tau ζ (rd ζ ((evenSpec (t + 1) om tau d K b).par x k B (t + 1)))
    = scr om tau ζ (rd ζ ((oneSpec om tau d K b).par x k B (t + 1)))
  rw [e]

theorem even_hyp {T : ℕ} (hT : 1 ≤ T) {om tau : ℝ} {P : Measure (Zs d)} {C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : GDHyp (oneSpec om tau d K b) P T 1 C₀ C M c Cp) : GDHyp (evenSpec T om tau d K b) P T 1 C₀ C M c Cp :=
  { init_le := h.init_le
    keep_le := h.keep_le
    mom_le := h.mom_le
    lr_le := fun t _ => by
      change |(T : ℝ)⁻¹| ≤ 1
      rw [abs_inv, Nat.abs_cast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hT)
    ext_le := h.ext_le
    wt_le := h.wt_le
    grad_smooth := h.grad_smooth
    grad_le := h.grad_le
    score_smooth := h.score_smooth
    score_le := h.score_le
    score_bdd := h.score_bdd
    dir_int := h.dir_int
    dir_mom := h.dir_mom
    op_int := h.op_int
    op_mom := h.op_mom }

end even

theorem hard_facts (K : ℕ) (hK : 2 ≤ K) (t : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : ℝ) (Λ : ℕ), 0 < x ∧ x < 1 ∧ 1 ≤ Λ ∧ ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → 2 ≤ b ∧
      x ^ 2 ≤ (cvA x x (dm Λ K b) K b t).s2 (popn (pmx x Λ) false (dm Λ K b)) ∧
      x ^ 2 ≤ (cvA x x (dm Λ K b) K b t).s2 (popn (pmx x Λ) true (dm Λ K b)) ∧
      |(cvA x x (dm Λ K b) K b t).Cn (popn (pmx x Λ) false (dm Λ K b))|
        ≤ ε * (cvA x x (dm Λ K b) K b t).Dn (popn (pmx x Λ) false (dm Λ K b)) ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (A B : (Pt K b → ℝ) × 𝒰 → ℝ),
        Measurable A → Measurable B →
          1 - α ≤ ((sampleLaw K b (popn (pmx x Λ) true (dm Λ K b))).prod ν).real
            {q | A ((fun p => (cvA x x (dm Λ K b) K b t).loss q.1 p ∅), q.2)
                  ≤ (cvA x x (dm Λ K b) K b t).Rbar (popn (pmx x Λ) true (dm Λ K b)) q.1 ∧
                (cvA x x (dm Λ K b) K b t).Rbar (popn (pmx x Λ) true (dm Λ K b)) q.1
                  ≤ B ((fun p => (cvA x x (dm Λ K b) K b t).loss q.1 p ∅), q.2)} →
          ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2)
              * √((cvA x x (dm Λ K b) K b t).Dn (popn (pmx x Λ) false (dm Λ K b)) / ((K : ℝ) * b))))
            ≤ ∫⁻ q, ENNReal.ofReal (B ((fun p => (cvA x x (dm Λ K b) K b t).loss q.1 p ∅), q.2)
                - A ((fun p => (cvA x x (dm Λ K b) K b t).loss q.1 p ∅), q.2))
                ∂(sampleLaw K b (popn (pmx x Λ) false (dm Λ K b))).prod ν := by
  obtain ⟨x, hx, hx1, hαx, hF, hG⟩ := choose_x h0 h1 hε
  have hc4 := c4_nonneg
  obtain ⟨Λ₀, hΛ₀⟩ := exists_nat_gt (4 * c4 / (x / 6) ^ 2)
  obtain ⟨Λ, hΛ, hΛe⟩ : ∃ Λ : ℕ, 1 ≤ Λ ∧ √(4 * c4 / Λ) ≤ x / 6 := by
    refine ⟨Λ₀ + 1, by omega, ?_⟩
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (0 : ℝ) < ((Λ₀ + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2]
    rw [div_lt_iff₀ (by positivity)] at hΛ₀
    push_cast
    nlinarith [sq_nonneg (x / 6)]
  have hA := Ae_pos hx
  obtain ⟨y, hy⟩ : ∃ y, y = ε * x ^ 2 / (1 + ε) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have ev := (((ev_sqrt (((x + x ^ 2 / 4) * Ae x + x ^ 2 / 4 * c4) * √K / x) (by positivity : 0 < x / 3)).and
    (ev_sqrt ((K : ℝ) ^ 2 * √(2 * (c4 + 1))) (by positivity : 0 < x / 3))).and ((ev_nat (Ae x) hx).and
      (ev_nat (x ^ 2 * (|-(3 - x) / 2| + Ae x)) one_pos))).and
        ((ev_nat (4 * x ^ 2 * (-(3 - x) / 2) ^ 2) hy0).and (eventually_ge_atTop 2))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ev
  refine ⟨x, Λ, hx, hx1, hΛ, b₀, fun b hb => ?_⟩
  obtain ⟨⟨⟨v1, v2⟩, v3, v4⟩, v5, v6⟩ := hb₀ b hb
  have hb1 : 1 ≤ b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
  have hL := Lr_pos hK hb1
  have hbL := b_le_Lr (b := b) hK
  have hn := nr_pos hK hb1
  have hd := dm_pos hK hb1 hΛ
  have hgood := pmx_good (Λ := Λ) hx hx1
  have hhas := pmx_has (Λ := (Λ : ℝ)) hx hx1
  have hN := pmx_nrm hK hb1 hΛ x
  refine ⟨v6, s2_ge hK hb1 hx x t (pmx x Λ) false, s2_ge hK hb1 hx x t (pmx x Λ) true, ?_, ?_⟩
  · have s1 : x ^ 2 ≤ (cvA x x (dm Λ K b) K b t).s2 (popn (pmx x Λ) false (dm Λ K b)) := s2_ge hK hb1 hx x t (pmx x Λ) false
    have s2 := (s2_decomp hK hb1 (popn (pmx x Λ) false (dm Λ K b)) (cvA x x (dm Λ K b) K b t)
      (abs_phi_le (d := dm Λ K b) (K := K) (b := b) hx x t)).1
    have s3 : |(cvA x x (dm Λ K b) K b t).Cn (popn (pmx x Λ) false (dm Λ K b))| ≤ y := by
      refine (Cn_easy_le hK hb1 hx x t (pmx x Λ) ?_).trans ?_
      · rw [pmx_sbf hx, pmx_var hx hx1]
        rw [div_le_iff₀ hb', one_mul] at v4
        exact v4.trans hbL
      · rw [pmx_sbf hx]
        exact (div_le_div_of_nonneg_left (by positivity) hb' hbL).trans v5
    obtain ⟨Cv, hCv⟩ : ∃ C, C = (cvA x x (dm Λ K b) K b t).Cn (popn (pmx x Λ) false (dm Λ K b)) := ⟨_, rfl⟩
    obtain ⟨Dv, hDv⟩ : ∃ D, D = (cvA x x (dm Λ K b) K b t).Dn (popn (pmx x Λ) false (dm Λ K b)) := ⟨_, rfl⟩
    rw [← hCv, ← hDv] at s2
    rw [← hCv] at s3
    rw [← hCv, ← hDv]
    rw [s2] at s1
    have s4 : y * (1 + ε) = ε * x ^ 2 := by rw [hy]; field_simp
    have s5 := le_abs_self Cv
    nlinarith
  · intro 𝒰 _ ν _ A B hA' hB' hcov
    have hη : 0 < x / √((K : ℝ) * b) := by positivity
    have k1 := core_lower hK hb1 hd hx x t hgood hhas hN hη ν hA' hB' hcov
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) k1
    have r1 := (rho_dm_le hK hb1 hΛ hx hx1).trans v1
    have r2 := (wErr_dm_le hK hb1 hΛ).trans v2
    have r3 := (e1_le hK hb1 hΛ).trans hΛe
    have hDle := Dn_le hK hb1 hd hx x t hN false
    rw [hhas, pmx_var hx hx1] at hDle
    have r4 : Ae x / Lr K b ≤ x := (div_le_div_of_nonneg_left hA.le hb' hbL).trans v3
    have r5 : (cvA x x (dm Λ K b) K b t).Dn (popn (pmx x Λ) false (dm Λ K b)) ≤ 1 + 2 * x := by nlinarith
    have e2 : 2 * (pmx x Λ).a ^ 2 + (pmx x Λ).s ^ 2 = 2 - x := by
      rw [(pmx_sq hx hx1).1, (pmx_sq hx hx1).2]; ring
    have e3 : α + rho x (pmx x Λ) K b (dm Λ K b) / (x / √((K : ℝ) * b)) + e1 K b (dm Λ K b)
          + (e1 K b (dm Λ K b) + wErr (dm Λ K b) K)
        = α + (rho x (pmx x Λ) K b (dm Λ K b) / (x / √((K : ℝ) * b)) + 2 * e1 K b (dm Λ K b) + wErr (dm Λ K b) K) := by ring
    rw [e2, e3]
    have p1 : 0 ≤ rho x (pmx x Λ) K b (dm Λ K b) / (x / √((K : ℝ) * b)) := by
      refine div_nonneg ?_ hη.le
      unfold rho; rw [pmx_var hx hx1]; positivity
    have p2 : 0 ≤ e1 K b (dm Λ K b) := Real.sqrt_nonneg _
    have p3 : 0 ≤ wErr (dm Λ K b) K := wErr_nonneg _ _
    exact final_num h0 h1 hx hx1 hαx hF hG hn (by linarith) (by linarith) r5

/-- The hard example at sample size `b`, trained by gradient descent with step size `1/T`. -/
noncomputable def pairE (K T Λ : ℕ) (x : ℝ) (hK : 2 ≤ K) (hT : 1 ≤ T) (hΛ : 1 ≤ Λ) (hx : 0 < x) (hx1 : x < 1) (b : ℕ)
    (hb : 2 ≤ b) : Pair.{0} (κx K T Λ x hK hx) where
  easy :=
    { b := b
      two_le_b := hb
      Z := Zs (dm Λ K b)
      Θ := Th (dm Λ K b)
      E := Eo
      P := popn (pmx x Λ) false (dm Λ K b)
      S := evenSpec T x x (dm Λ K b) K b
      hyp := even_hyp hT (pmx_hyp hK (Nat.le_of_succ_le hb) hΛ hx hx1 false T) }
  P₁ := popn (pmx x Λ) true (dm Λ K b)
  h₁ := inferInstance
  hyp₁ := even_hyp hT (pmx_hyp hK (Nat.le_of_succ_le hb) hΛ hx hx1 true T)

theorem plain_price_lower (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} κ, p.easy.b = b ∧
      Plain p.easy ∧ Plain p.hard ∧
      σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
      |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (A B : (Pt κ.K p.easy.b → ℝ) × 𝒰 → ℝ), Measurable A → Measurable B → 1 - α ≤ tableCover p.hard ν A B →
          ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)))
            ≤ tableWidth p.easy ν A B := by
  obtain ⟨t, ht⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨x, Λ, hx, hx1, hΛ, b₀, H⟩ := hard_facts.{v} K hK t h0 h1 hε
  refine ⟨κx K T Λ x hK hx, rfl, rfl, x, hx, b₀, fun b hb => ?_⟩
  obtain ⟨hb2, f1, f2, f3, f4⟩ := H b hb
  have hcv : (evenSpec T x x (dm Λ K b) K b).toCV T = cvA x x (dm Λ K b) K b t := by
    rw [even_toCV T hT x x, ht]
  have hpl : Plain (pairE K T Λ x hK hT hΛ hx hx1 b hb2).easy :=
    ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  refine ⟨pairE K T Λ x hK hT hΛ hx hx1 b hb2, rfl, hpl, hpl, ?_, ?_, ?_, ?_⟩
  · change x ^ 2 ≤ ((evenSpec T x x (dm Λ K b) K b).toCV T).s2 (popn (pmx x Λ) false (dm Λ K b))
    rw [hcv]; exact f1
  · change x ^ 2 ≤ ((evenSpec T x x (dm Λ K b) K b).toCV T).s2 (popn (pmx x Λ) true (dm Λ K b))
    rw [hcv]; exact f2
  · change |((evenSpec T x x (dm Λ K b) K b).toCV T).Cn (popn (pmx x Λ) false (dm Λ K b))|
      ≤ ε * ((evenSpec T x x (dm Λ K b) K b).toCV T).Dn (popn (pmx x Λ) false (dm Λ K b))
    rw [hcv]; exact f3
  · intro 𝒰 _ ν _ A B mA mB hcov
    change 1 - α ≤ ((sampleLaw K b (popn (pmx x Λ) true (dm Λ K b))).prod ν).real
      {q | A ((fun p => ((evenSpec T x x (dm Λ K b) K b).toCV T).loss q.1 p ∅), q.2)
            ≤ ((evenSpec T x x (dm Λ K b) K b).toCV T).Rbar (popn (pmx x Λ) true (dm Λ K b)) q.1 ∧
          ((evenSpec T x x (dm Λ K b) K b).toCV T).Rbar (popn (pmx x Λ) true (dm Λ K b)) q.1
            ≤ B ((fun p => ((evenSpec T x x (dm Λ K b) K b).toCV T).loss q.1 p ∅), q.2)} at hcov
    change ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2)
        * √(((evenSpec T x x (dm Λ K b) K b).toCV T).Dn (popn (pmx x Λ) false (dm Λ K b)) / ((K : ℝ) * b))))
      ≤ ∫⁻ q, ENNReal.ofReal (B ((fun p => ((evenSpec T x x (dm Λ K b) K b).toCV T).loss q.1 p ∅), q.2)
          - A ((fun p => ((evenSpec T x x (dm Λ K b) K b).toCV T).loss q.1 p ∅), q.2))
          ∂(sampleLaw K b (popn (pmx x Λ) false (dm Λ K b))).prod ν
    rw [hcv] at hcov ⊢
    exact f4 𝒰 ν A B mA mB hcov

theorem not_priceOn_plain (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ}
    (hρ : ρ < √2) : ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ N : ℕ, ∀ κ : Const, Below κ₀ κ →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ∀ b, N ≤ b → ¬ PriceOn κ Plain σ α ρ b := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h2 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ρ < √2 - e :=
    ⟨min 1 ((√2 - ρ) / 2), lt_min one_pos (by linarith), min_le_left _ _, by
      have := min_le_right 1 ((√2 - ρ) / 2); linarith⟩
  obtain ⟨κ, hκK, hκT, σ₀, hσ₀, b₀, H⟩ := plain_price_lower.{0} K hK T hT h0 h1 he
  refine ⟨κ, hκK, hκT, σ₀, hσ₀, b₀, fun κ' hκ' σ hσ0 hσ b hb hP => ?_⟩
  obtain ⟨𝒰, _, ν, _, A, B, mA, mB, hAB⟩ := priceOn_mono hκ' hσ0 hσ hP
  obtain ⟨p, hpb, i1, i2, s1, s2, -, hw⟩ := H b hb
  have c1 := (hAB p.hard hpb i2 s2).1
  have c2 := (hAB p.easy hpb i1 s1).2
  have c3 := (hw 𝒰 ν (A p.easy.b) (B p.easy.b) (mA _) (mB _) c1).trans c2
  have hn := p.easy.n_pos
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hsd := (s2_decomp κ.two_le_K (Nat.le_of_succ_le p.easy.two_le_b) p.easy.P p.easy.cv (cond_bdd κ p.easy)).2
  have hD : 0 < p.easy.cv.Dn p.easy.P := by
    have : 0 < (κ.K : ℝ) * p.easy.cv.Dn p.easy.P := lt_of_lt_of_le (by positivity) (s1.trans hsd)
    exact (mul_pos_iff_of_pos_left hK0).1 this
  have hW : 0 < 2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n) := by
    have := Real.sqrt_pos.2 (div_pos hD hn); positivity
  rcases (ENNReal.ofReal_le_ofReal_iff').1 c3 with h | h
  · exact absurd (le_of_mul_le_mul_right h hW) (not_le.2 he2)
  · have : 0 < (√2 - e) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)) :=
      mul_pos (by linarith) hW
    linarith

theorem one_step_price_tight (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = 1 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ κ : Const, Below κ₀ κ → ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      ∃ N : ℕ, ∀ b, N ≤ b → PriceOK κ σ α (√2 + ε) b ∧ ¬ PriceOn κ Plain σ α (√2 - ε) b := by
  obtain ⟨κ₀, hK₀, hT₀, σ₀, hσ₀, N₁, H₁⟩ :=
    not_priceOn_plain K hK 1 le_rfl h0 h1 (ρ := √2 - ε) (by linarith)
  refine ⟨κ₀, hK₀, hT₀, σ₀, hσ₀, fun κ hκ σ hσ hσ' => ?_⟩
  obtain ⟨N₂, H₂⟩ := (one_step_price_exact h0 h1).1 κ (hκ.T.symm.trans hT₀) σ hσ (√2 + ε) (by linarith)
  exact ⟨max N₁ N₂, fun b hb => ⟨H₂ b ((le_max_right _ _).trans hb),
    H₁ κ hκ σ hσ.le hσ' b ((le_max_left _ _).trans hb)⟩⟩

theorem few_fold_price_tight (K : ℕ) (hK : K = 2 ∨ K = 3) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ κ : Const, Below κ₀ κ → ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ Sym σ α (√2 + ε) b ∧ ¬ PriceOn κ Plain σ α (√2 - ε) b := by
  have hK2 : 2 ≤ K := by omega
  obtain ⟨κ₀, hK₀, hT₀, σ₀, hσ₀, N₁, H₁⟩ :=
    not_priceOn_plain K hK2 T hT h0 h1 (ρ := √2 - ε) (by linarith)
  refine ⟨κ₀, hK₀, hT₀, σ₀, hσ₀, fun κ hκ σ hσ hσ' => ?_⟩
  have hm : √(1 + PriceOfTable.muLim κ.K) < √2 + ε := by
    have e : κ.K = K := hκ.K.symm.trans hK₀
    have e2 : PriceOfTable.muLim κ.K = 1 := by
      rw [e]; rcases hK with h | h
      · rw [h]; exact muLim_two
      · rw [h]; exact muLim_three
    have e3 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [e2, e3]; linarith
  obtain ⟨N₂, H₂⟩ := priceOKs_of κ hσ h0 h1 hm
  exact ⟨max N₁ N₂, fun b hb => ⟨H₂ b ((le_max_right _ _).trans hb),
    H₁ κ hκ σ hσ.le hσ' b ((le_max_left _ _).trans hb)⟩⟩

theorem priceOK_any (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : √κ.K < ρ) :
    ∃ N : ℕ, ∀ b, N ≤ b → PriceOK κ σ α ρ b :=
  priceOK_of κ hσ h0 h1 (m := κ.K) (by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K) hρ fun r hr =>
    ⟨0, fun I _ => by
      have h := (s2_decomp κ.two_le_K (Nat.le_of_succ_le I.two_le_b) I.P I.cv (cond_bdd κ I)).2
      linarith⟩

end NetPrice
