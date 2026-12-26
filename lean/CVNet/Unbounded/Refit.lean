import CVNet.Unbounded.Envelope
import CVNet.Unbounded.Normal
/-! # Variance estimate and coverage for unbounded scores, with deletion and retraining -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem level_pow {n a : ℝ} (hn : 1 ≤ n) {q : ℕ} (hq : 4 ≤ a * q) : n ^ 4 ≤ (n ^ a) ^ q := by
  rw [← Real.rpow_natCast (n ^ a) q, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast n 4]
  exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)

theorem level_one {n a : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) : 1 ≤ n ^ a := Real.one_le_rpow hn ha

theorem err_shape {n m c R : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hR : 0 ≤ R) {q k : ℕ} (hk : k ≤ 2) (hm : 0 < m) (h : n ^ 4 ≤ m ^ q) :
    c * n ^ k / m ^ q * (R * n ^ (1 : ℝ)) ≤ c * R / n := by
  have hn0 : 0 < n := by linarith
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn0]
  have h1 : n ^ k ≤ n ^ 2 := pow_le_pow_right₀ hn hk
  calc c * n ^ k * (R * n) * n = c * R * (n ^ k * n ^ 2) := by ring
    _ ≤ c * R * (n ^ 2 * n ^ 2) := by gcongr
    _ = c * R * n ^ 4 := by ring
    _ ≤ c * R * m ^ q := by gcongr

theorem L1_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V V' : Ω → ℝ} (m s s' : ℝ)
    (hV : Integrable V μ) (hV' : Integrable V' μ) :
    ∫ x, |V x - s| ∂μ ≤ ∫ x, |V x - m ^ 2 * V' x| ∂μ + m ^ 2 * ∫ x, |V' x - s'| ∂μ + |s - m ^ 2 * s'| := by
  have i2 : Integrable (fun x => |V x - m ^ 2 * V' x|) μ := (hV.sub (hV'.const_mul _)).abs
  have i3 : Integrable (fun x => m ^ 2 * |V' x - s'|) μ := ((hV'.sub (integrable_const s')).abs).const_mul _
  have i4 : Integrable (fun _ : Ω => |s - m ^ 2 * s'|) μ := integrable_const _
  have i23 : Integrable (fun x => |V x - m ^ 2 * V' x| + m ^ 2 * |V' x - s'|) μ := i2.add i3
  have h1 : ∫ x, |V x - s| ∂μ ≤ ∫ x, (|V x - m ^ 2 * V' x| + m ^ 2 * |V' x - s'| + |s - m ^ 2 * s'|) ∂μ := by
    refine integral_mono (hV.sub (integrable_const s)).abs (i23.add i4) fun x => ?_
    show |V x - s| ≤ |V x - m ^ 2 * V' x| + m ^ 2 * |V' x - s'| + |s - m ^ 2 * s'|
    have h2 : V x - s = (V x - m ^ 2 * V' x) + m ^ 2 * (V' x - s') - (s - m ^ 2 * s') := by ring
    rw [h2]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) le_rfl)
    rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
  refine h1.trans (le_of_eq ?_)
  rw [integral_add i23 i4, integral_add i2 i3, integral_const_mul, integral_const, probReal_univ, one_smul]

namespace MInstP
variable {κ : ConstP}

/-- The procedure after the cutoff, on the space of `I` itself. -/
noncomputable def cvc (I : MInstP.{u} κ) (m : ℝ) (hm : 1 ≤ m) : CVArray I.Z κ.K I.b := (I.cut m hm).cv

theorem cvc_phi (I : MInstP.{u} κ) (m : ℝ) (hm : 1 ≤ m) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    (I.cvc m hm).φ x k B ζ = cutφ (I.cv.φ x k B ζ / m) := I.cut_phi m hm x k B ζ

theorem isCutc (I : MInstP.{u} κ) (m : ℝ) (hm : 1 ≤ m) : IsCut I.cv (I.cvc m hm) m := ⟨hm, fun x k B ζ => I.cvc_phi m hm x k B ζ⟩

theorem cvc_bdd (I : MInstP.{u} κ) (m : ℝ) (hm : 1 ≤ m) : ∀ x k B ζ, |(I.cvc m hm).φ x k B ζ| ≤ 2 := fun x k B ζ => by
  rw [I.cvc_phi]; exact abs_cutφ_le_two _

theorem vhat_L1 (κ : ConstP) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : MInstP.{u} κ,
    Integrable (fun x => I.cv.Vhat x) I.law ∧ ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C₁, hC₁⟩ := (linear_multistep_network.{u} κ.cut).2.1 (ε / 2) (half_pos hε)
  set q : ℕ := ⌈16 / ε⌉₊ with hq
  have hq1 : 4 ≤ ε / 4 * q := by
    have h1 : 16 / ε ≤ q := Nat.le_ceil _
    calc (4 : ℝ) = ε / 4 * (16 / ε) := by field_simp; norm_num
      _ ≤ ε / 4 * q := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨R, hR0, hR⟩ := env.{u} κ (q + 1) (q + 2) (by omega) one_pos
  refine ⟨(16 + 32 * 2 ^ q) * R + 18 * R + |C₁|, by positivity, fun I => ?_⟩
  have hK := κ.two_le_K
  have hb := I.two_le_b
  have hn1 := I.one_le_n
  have hn0 := I.n_pos
  set m : ℝ := I.n ^ (ε / 4) with hm
  have hm1 : 1 ≤ m := level_one hn1 (by positivity)
  have hm0 : 0 < m := by linarith
  have hmq : I.n ^ 4 ≤ m ^ q := level_pow hn1 hq1
  have E := hR I
  have hc := I.isCutc m hm1
  obtain ⟨i1, i2, e1⟩ := E.Vhat_L1 hc hK hb (q := q) le_rfl
  have e2 := E.s2_err hc hK hb (q := q) le_rfl le_rfl
  have e3 : ∫ x, |(I.cvc m hm1).Vhat x - (I.cvc m hm1).s2 I.P| ∂I.law ≤ C₁ * I.n ^ (-(1 / 2 : ℝ) + ε / 2) := hC₁ (I.cut m hm1)
  refine ⟨i1, ?_⟩
  set A' := I.cvc m hm1 with hA'
  have hbV : BM A'.Vhat := (A'.bm_Dhat (I.cvc_bdd m hm1)).add (A'.bm_Qcenter (I.cvc_bdd m hm1))
  refine (L1_transfer m (I.cv.s2 I.P) (A'.s2 I.P) i1 hbV.integrable).trans ?_
  have hr : I.n⁻¹ ≤ I.n ^ (-(1 / 2 : ℝ) + ε) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have f1 : ∫ x, |I.cv.Vhat x - m ^ 2 * A'.Vhat x| ∂I.law ≤ (16 + 32 * 2 ^ q) * R * I.n ^ (-(1 / 2 : ℝ) + ε) := by
    refine e1.trans ?_
    have h2 : (16 + 32 * 2 ^ q * ((κ.K : ℝ) * I.b)) / m ^ q * (R * I.n ^ (1 : ℝ))
        ≤ (16 + 32 * 2 ^ q) * I.n ^ 1 / m ^ q * (R * I.n ^ (1 : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
      show 16 + 32 * 2 ^ q * I.n ≤ (16 + 32 * 2 ^ q) * I.n ^ 1
      rw [pow_one, add_mul]; linarith
    refine h2.trans ((err_shape hn1 (by positivity) hR0 (by norm_num) hm0 hmq).trans ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have f2 : |I.cv.s2 I.P - m ^ 2 * A'.s2 I.P| ≤ 18 * R * I.n ^ (-(1 / 2 : ℝ) + ε) := by
    refine e2.trans ((err_shape (k := 2) hn1 (by norm_num) hR0 le_rfl hm0 hmq).trans ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have f3 : m ^ 2 * ∫ x, |A'.Vhat x - A'.s2 I.P| ∂I.law ≤ |C₁| * I.n ^ (-(1 / 2 : ℝ) + ε) := by
    have h2 : m ^ 2 = I.n ^ (ε / 2) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    have h3 : ∫ x, |A'.Vhat x - A'.s2 I.P| ∂I.law ≤ |C₁| * I.n ^ (-(1 / 2 : ℝ) + ε / 2) :=
      e3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hn0.le _))
    calc m ^ 2 * ∫ x, |A'.Vhat x - A'.s2 I.P| ∂I.law ≤ m ^ 2 * (|C₁| * I.n ^ (-(1 / 2 : ℝ) + ε / 2)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = |C₁| * (I.n ^ (ε / 2) * I.n ^ (-(1 / 2 : ℝ) + ε / 2)) := by rw [h2]; ring
      _ = _ := by rw [← Real.rpow_add hn0]; congr 2; ring
  calc _ ≤ (16 + 32 * 2 ^ q) * R * I.n ^ (-(1 / 2 : ℝ) + ε) + |C₁| * I.n ^ (-(1 / 2 : ℝ) + ε) + 18 * R * I.n ^ (-(1 / 2 : ℝ) + ε) :=
        add_le_add (add_le_add f1 f3) f2
    _ = _ := by ring

theorem clt (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ I : MInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
    ∀ u : ℝ, |I.law.real {x | NormalApprox.W I.cv I.P x ≤ u * √(I.cv.s2 I.P)} - (gaussianReal 0 1).real (Set.Iic u)| ≤ η := by
  obtain ⟨δ, hδ, H⟩ := clt_cut.{u} κ.K κ.two_le_K σ hσ η hη
  obtain ⟨C₂, hC₂, hS⟩ := stab_of_training.{u} κ.cut.multi (ε := 1 / 8) (by norm_num)
  obtain ⟨R, hR0, hR⟩ := env.{u} κ 49 50 (by norm_num) one_pos
  obtain ⟨N₁, hN₁⟩ := Pooled.exists_nat_rpow_le C₂ (y := 1 / 8) (by norm_num) hδ
  obtain ⟨N₂, hN₂⟩ := Pooled.exists_nat_rpow_le (18 * R) (y := 1) one_pos hδ
  refine ⟨max N₁ N₂, fun I hNb hs2 => ?_⟩
  have hK := κ.two_le_K
  have hb := I.two_le_b
  have hn1 := I.one_le_n
  have hn0 := I.n_pos
  have hb0 : (0 : ℝ) < I.b := by exact_mod_cast (by omega : 0 < I.b)
  have hbn : (I.b : ℝ) ≤ I.n := by
    have h1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (by omega : 1 ≤ κ.K)
    unfold n; nlinarith
  set m : ℝ := I.n ^ (1 / 12 : ℝ) with hm
  have hm1 : 1 ≤ m := level_one hn1 (by norm_num)
  have hm0 : 0 < m := by linarith
  have hmq : I.n ^ 4 ≤ m ^ 48 := level_pow (q := 48) hn1 (by norm_num)
  have E := hR I
  have hc := I.isCutc m hm1
  obtain ⟨i1, e1⟩ := E.W_L1 hc hK hb (q := 48) (by norm_num) (by norm_num)
  have e2 := E.s2_err hc hK hb (q := 48) (by norm_num) (by norm_num)
  have hsmall : 18 * R / I.n ≤ δ := by
    refine le_trans ?_ (hN₂ I.b ((le_max_right _ _).trans hNb))
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hb0 hbn
  have hSt : (I.cvc m hm1).Stab I.P 2 (C₂ * I.n ^ (1 / 8 : ℝ)) := by
    have h := hS (I.cut m hm1).toInst
    rw [(I.cut m hm1).toInst_cv] at h
    exact h
  refine H I.b I.Z I.P I.cv (I.cvc m hm1) (C₂ * I.n ^ (1 / 8 : ℝ)) m hb hm1 hSt hs2 (Env.measurable_W I.cv I.P) i1 ?_ ?_ ?_
  · refine le_trans ?_ (hN₁ I.b ((le_max_left _ _).trans hNb))
    show m ^ 3 * (C₂ * I.n ^ (1 / 8 : ℝ) / √I.n) ≤ _
    have h1 : m ^ 3 = I.n ^ (1 / 4 : ℝ) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; norm_num
    have h2 : m ^ 3 * (C₂ * I.n ^ (1 / 8 : ℝ) / √I.n) = C₂ * I.n ^ (-(1 / 8) : ℝ) := by
      rw [h1, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hn0, mul_left_comm, ← Real.rpow_add hn0]
      congr 2; norm_num
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)
  · refine (e1.trans ?_).trans hsmall
    have h1 := err_shape (n := I.n) (m := m) (c := 3) (R := R) (k := 1) hn1 (by norm_num) hR0 (by norm_num) hm0 hmq
    rw [pow_one] at h1
    refine h1.trans (div_le_div_of_nonneg_right (by nlinarith) hn0.le)
  · exact (e2.trans (err_shape (k := 2) hn1 (by norm_num) hR0 le_rfl hm0 hmq)).trans hsmall

theorem cover_family (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ I : MInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ {J : Type} (S : Finset J) (V : J → I.Ω → ℝ), S.Nonempty → (∀ j ∈ S, Integrable (V j) I.law) →
        Pooled.avg S (fun j => ∫ x, |V j x - I.cv.s2 I.P| ∂I.law) ≤ δ →
          |Pooled.avg S (fun j => I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V j x)}) - (1 - α)| ≤ η := by
  obtain ⟨δ, hδ, H⟩ := cover_abs.{u} hz σ hσ (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := clt.{u} κ hσ (η := η / 2 / 8) (by positivity)
  refine ⟨δ * (η / 2), by positivity, N, fun I hNb hs2 J S V hne hV hL => ?_⟩
  have hcov : ∀ j ∈ S, |I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V j x)} - (1 - α)|
      ≤ η / 2 + (∫ x, |V j x - I.cv.s2 I.P| ∂I.law) / δ := fun j hj =>
    H I.Ω I.law (NormalApprox.W I.cv I.P) (I.cv.s2 I.P) (Env.measurable_W I.cv I.P) hs2 (hN I hNb hs2) (V j) (hV j hj)
  refine (Pooled.avg_abs_sub_le hne hcov).trans ?_
  have h1 : Pooled.avg S (fun j => ∫ x, |V j x - I.cv.s2 I.P| ∂I.law) / δ ≤ η / 2 := by
    rw [div_le_iff₀ hδ]; linarith
  linarith

theorem cover_vhat (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ,
    ∀ I : MInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → |I.cv.cover I.P z - (1 - α)| ≤ η := by
  obtain ⟨δ, hδ, N, H⟩ := cover_family.{u} κ hσ hz hη
  obtain ⟨C, hC0, hC⟩ := vhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Pooled.exists_nat_rpow_le C (y := 1 / 4) (by norm_num) hδ
  refine ⟨max N N₁, fun I hNb hs2 => ?_⟩
  have hb := I.two_le_b
  have hb0 : (0 : ℝ) < I.b := by exact_mod_cast (by omega : 0 < I.b)
  have hbn : (I.b : ℝ) ≤ I.n := by
    have h1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (by have := κ.two_le_K; omega : 1 ≤ κ.K)
    unfold n; nlinarith
  obtain ⟨i1, e1⟩ := hC I
  have h := H I ((le_max_left _ _).trans hNb) hs2 (J := Unit) {()} (fun _ => I.cv.Vhat) (Finset.singleton_nonempty _)
    (fun _ _ => i1) (by
      have h2 : Pooled.avg {()} (fun _ : Unit => ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law) = ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law := by
        unfold Pooled.avg; simp
      rw [h2]
      refine e1.trans (le_trans ?_ (hN₁ I.b ((le_max_right _ _).trans hNb)))
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have h3 : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) := by norm_num
      rw [h3]
      exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num))
  have h2 : ∀ f : Unit → ℝ, Pooled.avg {()} f = f () := fun f => by unfold Pooled.avg; simp
  rw [h2] at h
  exact h

end MInstP

end CVNet
