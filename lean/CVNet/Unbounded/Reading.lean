import CVNet.Unbounded.QuadraticForms
import CVNet.Unbounded.TangentTable
import CVNet.Unbounded.History
import CVNet.Width.FromL1
/-! # The correction read from a single training pass, for unbounded scores -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- For a procedure `A`, a sample law `P`, a table of readings `D` and `h` sources per fold:
three mean absolute errors are at most `r`, and all integrands are integrable. `chat`: sum of the
errors of `Ĉ_h` and `Ĉ_h^ξ` for `C_n`; `var`, `varSign`: errors of `D̂ + Ĉ_h` and `D̂ + Ĉ_h^ξ`
for `s²`. -/
structure ReadRad (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (r : ℝ) : Prop where
  chat : srcMean h (fun a => ∫ x, |chatOf h a (D x a) - A.Cn P| ∂sampleLaw K b P)
      + srcMean h (fun a => signMean fun ξ => ∫ x, |chatSignOf h a (fun _ => ξ) (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  var : srcMean h (fun a => ∫ x, |A.Dhat x + chatOf h a (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r
  varSign : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r
  intChat : ∀ a ∈ srcs K b h, Integrable (fun x => chatOf h a (D x a)) (sampleLaw K b P)
  intChatSign : ∀ a ∈ srcs K b h, ∀ ξ : Pt K b → Bool, Integrable (fun x => chatSignOf h a (fun _ => ξ) (D x a)) (sampleLaw K b P)
  int : ∀ a ∈ srcs K b h, Integrable (fun x => A.Dhat x + chatOf h a (D x a)) (sampleLaw K b P)
  intSign : ∀ a ∈ srcs K b h, ∀ ξ : Pt K b → Bool,
      Integrable (fun x => A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) (sampleLaw K b P)

/-- The coverage of `|√n (R̂ - R̄)| ≤ z √(V̂ᵗʳ)`, in both forms, differs from `1 - α` by at most
`η`. -/
structure CovRad (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (z α η : ℝ) : Prop where
  det : |srcMean h (fun a => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOf h a (D x a))}) - (1 - α)| ≤ η
  sign : |srcMean h (fun a => signMean fun ξ => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a))}) - (1 - α)| ≤ η

/-- The width of the interval divided by the ideal width `2 z √(s²/n)` differs from 1 by at most
`η` in mean absolute value. -/
structure WidRad (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (η : ℝ) : Prop where
  det : srcMean h (fun a => ∫ x, |√(max (A.Dhat x + chatOf h a (D x a)) 0) / √(A.s2 P) - 1| ∂sampleLaw K b P) ≤ η
  sign : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |√(max (A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) 0) / √(A.s2 P) - 1| ∂sampleLaw K b P) ≤ η

theorem ReadRad.wid {A : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {D : ReadTab Z K b} {h : ℕ} {r σ : ℝ}
    (H : ReadRad A P D h r) (hσ : 0 < σ) (hs : σ ^ 2 ≤ A.s2 P) : WidRad A P D h (r / σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  constructor
  · calc _ ≤ srcMean h (fun a => (∫ x, |A.Dhat x + chatOf h a (D x a) - A.s2 P| ∂sampleLaw K b P) / σ ^ 2) := by
          refine dsg_srcMean_mono fun a ha => ?_
          exact (wid_width_of_L1_max (H.int a ha) (hσ2.trans_le hs)).trans
            (div_le_div_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _) hσ2 hs)
      _ = srcMean h (fun a => ∫ x, |A.Dhat x + chatOf h a (D x a) - A.s2 P| ∂sampleLaw K b P) / σ ^ 2 := dsg_srcMean_div_const _ _ _
      _ ≤ _ := div_le_div_of_nonneg_right H.var hσ2.le
  · calc _ ≤ srcMean h (fun a => signMean fun ξ =>
          (∫ x, |A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a) - A.s2 P| ∂sampleLaw K b P) / σ ^ 2) := by
          refine dsg_srcMean_mono fun a ha => dsg_signMean_mono fun ξ => ?_
          exact (wid_width_of_L1_max (H.intSign a ha ξ) (hσ2.trans_le hs)).trans
            (div_le_div_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _) hσ2 hs)
      _ = srcMean h (fun a => signMean fun ξ =>
          ∫ x, |A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a) - A.s2 P| ∂sampleLaw K b P) / σ ^ 2 := by
          simp only [dsg_signMean_div_const]
          exact dsg_srcMean_div_const _ _ _
      _ ≤ _ := div_le_div_of_nonneg_right H.varSign hσ2.le

end

namespace MInstP
variable {κ : ConstP} (I : MInstP.{u} κ)

/-- Largest absolute value of the table of readings over the columns of the sources. -/
noncomputable def YD (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : ℝ :=
  ⨆ f : Pt κ.K I.b × Pt κ.K I.b, |msk a (I.S.dfold κ.T x a) f|

theorem measurable_YD (a : Fin κ.K → Finset (Fin I.b)) : Measurable (I.YD a) :=
  Measurable.iSup fun f => (measurable_msk (D := fun x : I.Ω => I.S.dfold κ.T x a) a (fun i j => I.measurable_dfold a i j) f).abs

theorem le_YD (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) (i j : Pt κ.K I.b) (hj : j.2 ∈ a j.1) :
    |I.S.dfold κ.T x a i j| ≤ I.YD a x := by
  have h := le_ciSup (f := fun f : Pt κ.K I.b × Pt κ.K I.b => |msk a (I.S.dfold κ.T x a) f|) (Set.finite_range _).bddAbove (i, j)
  have e : |msk a (I.S.dfold κ.T x a) (i, j)| = |I.S.dfold κ.T x a i j| := congrArg _ (ite_eq_left hj)
  exact e.symm.le.trans h

theorem YD_nonneg (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : 0 ≤ I.YD a x := Real.iSup_nonneg fun _ => abs_nonneg _

theorem Y_nonneg (N : ℕ) (x : I.Ω) : 0 ≤ I.Y N x := by
  have p1 : 0 ≤ ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), |I.cv.loss x f.1 (oB f.2)| := Real.iSup_nonneg fun f => abs_nonneg _
  have p2 : 0 ≤ ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P :=
    Real.iSup_nonneg fun f => integral_nonneg fun ζ => by positivity
  unfold Y; linarith

theorem env_tab (κ : ConstP) (N J : ℕ) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ (I : MInstP.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)), 1 ≤ h → h ≤ I.b → (∀ l, (a l).card = h) →
      Env I.cv I.P N J (R * I.n ^ ε) fun x => I.Y N x + I.YD a x := by
  obtain ⟨R₁, hR₁0, hR₁⟩ := env.{u} κ N J hN hε
  obtain ⟨V, dV, pV, hV⟩ := tab_majorant.{u} (κ := κ.cut.multi) κ.C (2 ^ κ.T) κ.c
  obtain ⟨R₂, hR₂0, hR₂⟩ := dV.int_pow J hε
  refine ⟨2 ^ J * (R₁ + R₂), by positivity, fun I h a hh hb ha => ?_⟩
  have h1 : ∀ x : I.Ω, I.YD a x ≤ |V I.J1 ⟨h, a, hh, hb, ha⟩ x| := by
    intro x
    refine Real.iSup_le (fun f => ?_) (abs_nonneg _)
    unfold msk
    split_ifs with hf
    · by_cases hij : f.1.1 = f.2.1
      · have e : I.S.dfold κ.T x a f.1 f.2 = 0 := by unfold MSpec.dfold; exact ite_eq_left hij
        rw [e, abs_zero]; exact abs_nonneg _
      · refine (I.abs_dfold_le x a hij).trans ((le_abs_self _).trans ?_)
        exact (hV I.J1 ⟨h, a, hh, hb, ha⟩ f.1 f.2 x hij hf).trans (le_abs_self _)
    · rw [abs_zero]; exact abs_nonneg _
  obtain ⟨i1, i2⟩ := hR₂ I.J1 ⟨h, a, hh, hb, ha⟩ (I.YD a) (I.measurable_YD a) (I.YD_nonneg a) h1
  have E := (hR₁ I).add (I.measurable_YD a) (I.YD_nonneg a) i1 i2
  have e : 2 ^ J * (R₁ * I.n ^ ε + R₂ * I.J1.n ^ ε) = 2 ^ J * (R₁ + R₂) * I.n ^ ε := by
    show 2 ^ J * (R₁ * I.n ^ ε + R₂ * I.n ^ ε) = _
    ring
  rw [e] at E
  exact E

theorem isCutTab (N : ℕ) (m : ℝ) (hm : 1 ≤ m) (a : Fin κ.K → Finset (Fin I.b)) :
    IsCutTab I.cv a (fun x => I.S.dfold κ.T x a) (fun x => (I.S.cut m).dfold κ.T x a) m fun x => I.Y N x + I.YD a x := by
  have hm0 : 0 < m := by linarith
  have hs : ∀ z, Differentiable ℝ (I.S.score z) := fun z => (I.hyp.score_smooth z).differentiable (by norm_num)
  exact
    { meas := fun i j => I.measurable_dfold a i j
      meas' := fun i j => I.measurable_cut_dfold m hm a i j
      le := fun x i j hj => (I.le_YD a x i j hj).trans (le_add_of_nonneg_left (I.Y_nonneg N x))
      cut_le := fun x i j => by
        rw [I.S.cut_dfold κ.T hs hm0 x a i j, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_deriv_cutφ_le _) (abs_nonneg _)
      cut_eq := fun x i j h => by
        rw [I.S.cut_dfold κ.T hs hm0 x a i j, deriv_cutφ_eq_one, one_mul]
        rw [abs_div, abs_of_pos hm0, div_lt_one hm0]
        exact h }

theorem readRad (κ : ConstP) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : MInstP.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadRad I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Reading.readErr_minst.{u} κ.cut (half_pos hε)
  obtain ⟨C₂, hC₂0, hC₂⟩ := Reading.readOne_minst.{u} κ.cut (half_pos hε)
  set q : ℕ := ⌈16 / ε⌉₊ with hq
  have hq1 : 4 ≤ ε / 4 * q := by
    have h1 : 16 / ε ≤ q := Nat.le_ceil _
    calc (4 : ℝ) = ε / 4 * (16 / ε) := by field_simp; norm_num
      _ ≤ ε / 4 * q := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨R₀, hR₀0, hR₀⟩ := env.{u} κ (q + 1) (q + 2) (by omega) one_pos
  obtain ⟨R, hR0, hR⟩ := env_tab.{u} κ (q + 1) (q + 2) (by omega) one_pos
  have hcc := one_le_cutC
  refine ⟨2 * (8 * cutC ^ (q + 2) * R + 72 * R₀) + (16 * R + 8 * cutC ^ (q + 2) * R + 18 * R₀) + C₁ + C₂, by positivity,
    fun I h hh hb => ?_⟩
  have hK := κ.two_le_K
  have hK1 : 1 ≤ κ.K := by omega
  have hb2 := I.two_le_b
  have hn1 := I.one_le_n
  have hn0 := I.n_pos
  set m : ℝ := I.n ^ (ε / 4) with hm
  have hm1 : 1 ≤ m := level_one hn1 (by positivity)
  have hm0 : 0 < m := by linarith
  have hmq : I.n ^ 4 ≤ m ^ q := level_pow hn1 hq1
  have hc := I.isCutc m hm1
  set r : ℝ := (h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n) with hr
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hr0 : 0 ≤ r := by positivity
  have hW0 : 0 ≤ I.n ^ ε * r := mul_nonneg (Real.rpow_nonneg hn0.le _) hr0
  have B1 : ReadErr (I.cvc m hm1) I.P ((I.S.cut m).dfold κ.T) h (C₁ * I.n ^ (ε / 2) * r) := hC₁ (I.cut m hm1) h hh hb
  have B2 : ReadOne (I.cvc m hm1) I.P ((I.S.cut m).dfold κ.T) h (C₂ * I.n ^ (ε / 2) * r) := hC₂ (I.cut m hm1) h hh hb
  have hm2 : ∀ C : ℝ, m ^ 2 * (C * I.n ^ (ε / 2) * r) = C * (I.n ^ ε * r) := fun C => by
    have h2 : m ^ 2 = I.n ^ (ε / 2) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    have h3 : I.n ^ (ε / 2) * I.n ^ (ε / 2) = I.n ^ ε := by rw [← Real.rpow_add hn0]; congr 1; ring
    rw [h2, ← h3]; ring
  have hinv : 1 / I.n ≤ I.n ^ ε * r := by
    have h1 : 1 / I.n ≤ 1 / √(I.n) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 hn0) ?_
      rw [Real.sqrt_le_left hn0.le]; nlinarith
    have h2 : 1 / √(I.n) ≤ r := by
      have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
      have p2 : 0 ≤ 1 / √(h : ℝ) := by positivity
      rw [hr]; linarith
    exact (h1.trans h2).trans (le_mul_of_one_le_left hr0 (Real.one_le_rpow hn1 hε.le))
  have hdiv : ∀ {c : ℝ}, 0 ≤ c → c / I.n ≤ c * (I.n ^ ε * r) := fun {c} h0 => by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv h0
  have eC : |I.cv.Cn I.P - m ^ 2 * (I.cvc m hm1).Cn I.P| ≤ 72 * R₀ / I.n := by
    refine ((hR₀ I).Cn_err hc hK hb2 (q := q) le_rfl le_rfl).trans ?_
    have h1 := err_shape (n := I.n) (m := m) (c := 72) (R := R₀) (q := q) (k := 1) hn1 (by norm_num) hR₀0 (by norm_num) hm0 hmq
    rwa [pow_one] at h1
  have eS : |I.cv.s2 I.P - m ^ 2 * (I.cvc m hm1).s2 I.P| ≤ 18 * R₀ / I.n :=
    ((hR₀ I).s2_err hc hK hb2 (q := q) le_rfl le_rfl).trans (err_shape (k := 2) hn1 (by norm_num) hR₀0 le_rfl hm0 hmq)
  have eT : 2 * (4 * ((κ.K : ℝ) * I.b) ^ 2) * cutC ^ (q + 2) / m ^ q * (R * I.n ^ (1 : ℝ)) ≤ 8 * cutC ^ (q + 2) * R / I.n := by
    refine le_trans (le_of_eq ?_) (err_shape (n := I.n) (m := m) (c := 8 * cutC ^ (q + 2)) (R := R) (q := q) (k := 2) hn1 (by positivity)
      hR0 le_rfl hm0 hmq)
    show 2 * (4 * I.n ^ 2) * cutC ^ (q + 2) / m ^ q * (R * I.n ^ (1 : ℝ)) = 8 * cutC ^ (q + 2) * I.n ^ 2 / m ^ q * (R * I.n ^ (1 : ℝ))
    ring
  have eD : 16 / m ^ q * (R * I.n ^ (1 : ℝ)) ≤ 16 * R / I.n := by
    have h1 := err_shape (n := I.n) (m := m) (c := 16) (R := R) (q := q) (k := 0) hn1 (by norm_num) hR0 (by norm_num) hm0 hmq
    rwa [pow_zero, mul_one] at h1
  have t1 : ∀ a ∈ srcs κ.K I.b h, ∫ x, |chatOf h a (I.S.dfold κ.T x a) - I.cv.Cn I.P| ∂sampleLaw κ.K I.b I.P
      ≤ (8 * cutC ^ (q + 2) * R / I.n + 72 * R₀ / I.n)
        + m ^ 2 * ∫ x, |chatOf h a ((I.S.cut m).dfold κ.T x a) - (I.cvc m hm1).Cn I.P| ∂sampleLaw κ.K I.b I.P := fun a ha => by
    have ha' := dsg_mem_srcs.1 ha
    have h1 := (hR I h a hh hb ha').tr_tab hm1 (I.isCutTab (q + 1) m hm1 a) (quad_Fdet hK1 hb2 hh hb ha')
      (fun G hG => measurable_Fdet h a hG) (q := q) le_rfl (I.cv.Cn I.P) ((I.cvc m hm1).Cn I.P)
    simp only [Fdet_msk] at h1
    exact h1.trans (add_le_add (add_le_add eT eC) le_rfl)
  have t2 : ∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool,
      ∫ x, |chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) - I.cv.Cn I.P| ∂sampleLaw κ.K I.b I.P
      ≤ (8 * cutC ^ (q + 2) * R / I.n + 72 * R₀ / I.n)
        + m ^ 2 * ∫ x, |chatSignOf h a (fun _ => ξ) ((I.S.cut m).dfold κ.T x a) - (I.cvc m hm1).Cn I.P| ∂sampleLaw κ.K I.b I.P :=
    fun a ha ξ => by
      have ha' := dsg_mem_srcs.1 ha
      have h1 := (hR I h a hh hb ha').tr_tab hm1 (I.isCutTab (q + 1) m hm1 a) (quad_Fsign hK1 hb2 hh hb ha' fun _ => ξ)
        (fun G hG => measurable_Fsign h a (fun _ => ξ) hG) (q := q) le_rfl (I.cv.Cn I.P) ((I.cvc m hm1).Cn I.P)
      simp only [Fsign_msk] at h1
      exact h1.trans (add_le_add (add_le_add eT eC) le_rfl)
  have t3 : ∀ a ∈ srcs κ.K I.b h, Integrable (fun x => I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a)) (sampleLaw κ.K I.b I.P) ∧
      ∫ x, |I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a) - I.cv.s2 I.P| ∂sampleLaw κ.K I.b I.P
      ≤ (16 * R / I.n + 8 * cutC ^ (q + 2) * R / I.n + 18 * R₀ / I.n)
        + m ^ 2 * ∫ x, |(I.cvc m hm1).Dhat x + chatOf h a ((I.S.cut m).dfold κ.T x a) - (I.cvc m hm1).s2 I.P| ∂sampleLaw κ.K I.b I.P :=
    fun a ha => by
      have ha' := dsg_mem_srcs.1 ha
      have h1 := (hR I h a hh hb ha').tr_var hc hK hb2 (I.isCutTab (q + 1) m hm1 a) (quad_Fdet hK1 hb2 hh hb ha')
        (fun G hG => measurable_Fdet h a hG) (q := q) le_rfl (I.cv.s2 I.P) ((I.cvc m hm1).s2 I.P)
      simp only [Fdet_msk] at h1
      exact ⟨h1.1, h1.2.trans (add_le_add (add_le_add (add_le_add eD eT) eS) le_rfl)⟩
  have t4 : ∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool,
      Integrable (fun x => I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)) (sampleLaw κ.K I.b I.P) ∧
      ∫ x, |I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) - I.cv.s2 I.P| ∂sampleLaw κ.K I.b I.P
      ≤ (16 * R / I.n + 8 * cutC ^ (q + 2) * R / I.n + 18 * R₀ / I.n)
        + m ^ 2 * ∫ x, |(I.cvc m hm1).Dhat x + chatSignOf h a (fun _ => ξ) ((I.S.cut m).dfold κ.T x a) - (I.cvc m hm1).s2 I.P|
          ∂sampleLaw κ.K I.b I.P :=
    fun a ha ξ => by
      have ha' := dsg_mem_srcs.1 ha
      have h1 := (hR I h a hh hb ha').tr_var hc hK hb2 (I.isCutTab (q + 1) m hm1 a) (quad_Fsign hK1 hb2 hh hb ha' fun _ => ξ)
        (fun G hG => measurable_Fsign h a (fun _ => ξ) hG) (q := q) le_rfl (I.cv.s2 I.P) ((I.cvc m hm1).s2 I.P)
      simp only [Fsign_msk] at h1
      exact ⟨h1.1, h1.2.trans (add_le_add (add_le_add (add_le_add eD eT) eS) le_rfl)⟩
  have s1 := srcMean_tr hb t1
  have s2 := srcMean_tr hb fun a ha => signMean_tr (t2 a ha)
  have s3 := srcMean_tr hb fun a ha => (t3 a ha).2
  have s4 := srcMean_tr hb fun a ha => signMean_tr fun ξ => (t4 a ha ξ).2
  have p1 : 0 ≤ 8 * cutC ^ (q + 2) * R := by positivity
  have p2 : 0 ≤ 72 * R₀ := by positivity
  have p3 : 0 ≤ 16 * R := by positivity
  have p4 : 0 ≤ 18 * R₀ := by positivity
  have d1 := hdiv p1
  have d2 := hdiv p2
  have d3 := hdiv p3
  have d4 := hdiv p4
  have b1 := (mul_le_mul_of_nonneg_left B2.chat (sq_nonneg m)).trans (hm2 C₂).le
  have b2 := (mul_le_mul_of_nonneg_left B1.var (sq_nonneg m)).trans (hm2 C₁).le
  have b3 := (mul_le_mul_of_nonneg_left B2.var (sq_nonneg m)).trans (hm2 C₂).le
  have w1 : 0 ≤ C₁ * (I.n ^ ε * r) := mul_nonneg hC₁0 hW0
  have w2 : 0 ≤ C₂ * (I.n ^ ε * r) := mul_nonneg hC₂0 hW0
  have v1 := mul_nonneg p1 hW0
  have v2 := mul_nonneg p2 hW0
  have v3 := mul_nonneg p3 hW0
  have v4 := mul_nonneg p4 hW0
  have e : (2 * (8 * cutC ^ (q + 2) * R + 72 * R₀) + (16 * R + 8 * cutC ^ (q + 2) * R + 18 * R₀) + C₁ + C₂) * I.n ^ ε * r
      = 2 * (8 * cutC ^ (q + 2) * R * (I.n ^ ε * r)) + 2 * (72 * R₀ * (I.n ^ ε * r))
        + (16 * R * (I.n ^ ε * r) + 8 * cutC ^ (q + 2) * R * (I.n ^ ε * r) + 18 * R₀ * (I.n ^ ε * r))
        + C₁ * (I.n ^ ε * r) + C₂ * (I.n ^ ε * r) := by ring
  rw [e]
  rw [mul_add] at b1
  exact
    { chat := by linarith
      var := by linarith
      varSign := by linarith
      intChat := fun a ha => by
        have ha' := dsg_mem_srcs.1 ha
        have h1 := ((hR I h a hh hb ha').tab_L1 hm1 (I.isCutTab (q + 1) m hm1 a) (quad_Fdet hK1 hb2 hh hb ha')
          (fun G hG => measurable_Fdet h a hG) (q := q) le_rfl).1
        simp only [Fdet_msk] at h1
        exact h1
      intChatSign := fun a ha ξ => by
        have ha' := dsg_mem_srcs.1 ha
        have h1 := ((hR I h a hh hb ha').tab_L1 hm1 (I.isCutTab (q + 1) m hm1 a) (quad_Fsign hK1 hb2 hh hb ha' fun _ => ξ)
          (fun G hG => measurable_Fsign h a (fun _ => ξ) hG) (q := q) le_rfl).1
        simp only [Fsign_msk] at h1
        exact h1
      int := fun a ha => (t3 a ha).1
      intSign := fun a ha ξ => (t4 a ha ξ).1 }

theorem rate_ok (κ : ConstP) {C τ δ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) : ∃ N : ℕ,
    ∀ (I : MInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      1 ≤ h ∧ h ≤ I.b ∧ C * I.n ^ (τ / 4) * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ≤ δ := by
  obtain ⟨N, hN⟩ := Reading.rate_small.{u} κ.cut.multi (C := 2 * C) (by positivity) hτ hδ
  refine ⟨N, fun I h hb h1 h2 => ?_⟩
  obtain ⟨hh, hhb, hr⟩ := hN I.J1 h hb h1 h2
  have hn := I.n_pos
  refine ⟨hh, hhb, le_trans ?_ hr⟩
  calc C * I.n ^ (τ / 4) * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ C * I.n ^ (τ / 4) * (2 * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))) :=
        mul_le_mul_of_nonneg_left (Reading.rate_le_base I.J1 hh hhb) (by positivity)
    _ = 2 * C * I.n ^ (τ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) := by ring

theorem covRad (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : MInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → CovRad I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨δ, hδ, N₁, H⟩ := cover_family.{u} κ hσ hz hη
  obtain ⟨C, hC0, hC⟩ := readRad.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := rate_ok.{u} κ hC0 hτ hδ
  refine ⟨max N₁ N₂, fun I h hNb h1 h2 hs2 => ?_⟩
  obtain ⟨hh, hb, hr⟩ := hN₂ I h ((le_max_right _ _).trans hNb) h1 h2
  have hN1 := (le_max_left _ _).trans hNb
  have c := hC I h hh hb
  have hne : (srcs κ.K I.b h).Nonempty := Pooled.srcs_nonempty hb
  have hne2 : (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool))).Nonempty := hne.product ⟨fun _ => true, mem_univ _⟩
  constructor
  · exact H I hN1 hs2 (srcs κ.K I.b h) (fun a x => I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a)) hne (fun a ha => c.int a ha)
      (c.var.trans hr)
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool)))
      (fun p x => I.cv.Dhat x + chatSignOf h p.1 (fun _ => p.2) (I.S.dfold κ.T x p.1)) hne2
      (fun p hp => c.intSign p.1 (mem_product.1 hp).1 p.2) (by
        rw [Reading.avg_product (srcs κ.K I.b h) univ (fun a (ξ : Pt κ.K I.b → Bool) =>
          ∫ x, |I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) - I.cv.s2 I.P| ∂I.law)]
        simp only [← Pooled.signMean_eq]
        exact c.varSign.trans hr)
    rw [Reading.avg_product (srcs κ.K I.b h) univ (fun a (ξ : Pt κ.K I.b → Bool) => I.law.real
      {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)|
        ≤ z * √(I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a))})] at h3
    simp only [← Pooled.signMean_eq] at h3
    exact h3

theorem widRad (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : MInstP.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → WidRad I.cv I.P (I.S.dfold κ.T) h η := by
  obtain ⟨C, hC0, hC⟩ := readRad.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N, hN⟩ := rate_ok.{u} κ (δ := η * σ ^ 2) hC0 hτ (by positivity)
  refine ⟨N, fun I h hNb h1 h2 hs2 => ?_⟩
  obtain ⟨hh, hb, hr⟩ := hN I h hNb h1 h2
  have hσ2 : 0 < σ ^ 2 := by positivity
  have w := (hC I h hh hb).wid hσ hs2
  have h3 : C * I.n ^ (τ / 4) * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) / σ ^ 2 ≤ η := by
    rw [div_le_iff₀ hσ2]; exact hr
  exact ⟨w.det.trans h3, w.sign.trans h3⟩

end MInstP

end CVNet
