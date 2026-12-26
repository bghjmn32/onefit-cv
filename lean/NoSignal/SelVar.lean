import NoSignal.SelMain

/-! Finite-sample form: variance of the error rate over features and labels for a symmetric
label-using rule. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

/-- combined small quantity -/
noncomputable def Esel (τ : ℝ) (b p : ℕ) : ℝ := 18 * τ ^ 2 + 4 * τ + 1 / b + 1 / p

lemma Esel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (b p : ℕ) : 0 ≤ Esel τ b p := by unfold Esel; positivity

/-- smoothing error -/
noncomputable def Smo (E δ : ℝ) : ℝ := δ / 2 * (√(2 * Real.pi) + E * Cd δ)

/-- error of the smoothed covariances -/
noncomputable def Xer (E δ : ℝ) : ℝ := (E * Cd δ ^ 2 + δ * (4 * √(2 * Real.pi))) / Real.pi ^ 2

lemma Smo_nonneg {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) : 0 ≤ Smo E δ := by
  have := Cd_nonneg δ
  unfold Smo; positivity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}

/-- `(1/n) Σ E[A_i A_j]` over ordered pairs of points in different folds -/
noncomputable def qbar (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) (ν : Measure ℝ) : ℝ :=
  (∑ i, ∑ j, if fold i = fold j then 0 else ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν) /
    Fintype.card ι

/-- `(1/n) E (Σ sgn z_i)²`; this is `4 n Var` of the error rate -/
noncomputable def v4 (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) (ν : Measure ℝ) (p : ℕ) : ℝ :=
  (∫ W, (∑ i, sgn (zs fold T W i)) ^ 2 ∂matLaw ι ν p) / Fintype.card ι

lemma sgn_neg (z : ℝ) : sgn (-z) = -sgn z := by
  unfold sgn; rw [Left.sign_neg]; simp

lemma psi_neg (δ z : ℝ) : psi δ (-z) = -psi δ z := by
  unfold psi; rw [neg_div, Real.arctan_neg]; ring

lemma measurable_psi (δ : ℝ) : Measurable (psi δ) := by unfold psi; fun_prop

variable (hν : SymLaw ν) (hT : SelRule fold ν T) {p : ℕ} {τ : ℝ}
include hν hT

variable {b : ℕ} (hcard : ∀ k, #{i | fold i = k} = b) (hp : 1 ≤ p) (ht : TailBd fold ν T p τ)
include hcard hp ht

/-- one score has nearly Gaussian cosine moments -/
lemma cos_z_le (hb : 1 ≤ b) {i j : ι} (hij : fold i ≠ fold j) (u : ℝ) :
    |∫ W, Real.cos (u * zs fold T W i) ∂matLaw ι ν p - Real.exp (-(u ^ 2 / 2))| ≤
      (1 + |u|) ^ 4 * Esel τ b p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hτ := ht.nonneg
  have h1 := int_cos_sum (μ := colLaw ι ν) (measurable_ph (p := p) hT i j u 0) p
  have e : ∀ W : Fin p → ι → ℝ, ∑ a, ph fold T p i j u 0 (W a) = u * zs fold T W i := by
    intro W
    unfold ph zs
    simp only [zero_div, zero_mul, sub_zero]
    rw [← mul_sum]; ring
  simp_rw [e] at h1
  rw [h1]
  have k1 := im_le hν hT hcard hij hp ht hb u 0
  have k3 := re_le hν hT hcard hij hp ht hb u 0
  set x := chr (colLaw ι ν) (ph fold T p i j u 0)
  set c := Real.exp (-((u ^ 2 + 0 ^ 2) / (2 * p))) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have hcp : c ^ p = Real.exp (-(u ^ 2 / 2)) := by
    rw [hc, ← Real.exp_natCast_mul]; congr 1; field_simp; ring
  rw [← hcp]
  have hcn : ‖(c:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have h2 := norm_pow_sub_pow_le (norm_chr_le (μ := colLaw ι ν) (ph fold T p i j u 0)) hcn p
  have h3 := Complex.norm_le_abs_re_add_abs_im (x - c)
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h3
  have h4 : |(x ^ p).re - c ^ p| ≤ ‖x ^ p - (c:ℂ) ^ p‖ := by
    have := Complex.abs_re_le_norm (x ^ p - (c:ℂ) ^ p)
    rwa [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_pow] at this
  have h5 : (p:ℝ) * ‖x - c‖ ≤ (p:ℝ) * |x.re - c| + (p:ℝ) * |x.im| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h3 hp0.le
  simp only [abs_zero, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at k1 k3
  have hu := abs_nonneg u
  have g1 : (|u| * (1 + |u|)) ^ 2 ≤ (1 + |u|) ^ 4 := by
    have : |u| * (1 + |u|) ≤ (1 + |u|) * (1 + |u|) := by gcongr; linarith
    calc _ ≤ ((1 + |u|) * (1 + |u|)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have g2 : (u ^ 2) ^ 2 ≤ (1 + |u|) ^ 4 := by
    calc (u ^ 2) ^ 2 = |u| ^ 4 := by rw [← sq_abs u]; ring
      _ ≤ _ := pow_le_pow_left₀ hu (by linarith) 4
  have g3 : 8 * (τ * |u| * (1 + |u|)) ^ 2 ≤ (1 + |u|) ^ 4 * (18 * τ ^ 2) := by
    have := mul_le_mul_of_nonneg_left g1 (sq_nonneg τ)
    have h0 : 0 ≤ (1 + |u|) ^ 4 * τ ^ 2 := by positivity
    calc _ = 8 * (τ ^ 2 * (|u| * (1 + |u|)) ^ 2) := by ring
      _ ≤ 8 * (τ ^ 2 * (1 + |u|) ^ 4) := by gcongr
      _ ≤ _ := by linarith
  have g4 : (u ^ 2) ^ 2 / (8 * p) ≤ (1 + |u|) ^ 4 * (1 / p) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (1 + |u|) ^ 4 := g2
      _ ≤ (1 + |u|) ^ 4 * 8 := by linarith [show 0 ≤ (1 + |u|) ^ 4 by positivity]
      _ = _ := by field_simp
  have g5 : 0 ≤ (1 + |u|) ^ 4 * (4 * τ + 1 / b) := by positivity
  have hE : (1 + |u|) ^ 4 * Esel τ b p = (1 + |u|) ^ 4 * (18 * τ ^ 2) +
      (1 + |u|) ^ 4 * (4 * τ + 1 / b) + (1 + |u|) ^ 4 * (1 / p) := by unfold Esel; ring
  rw [hE]
  linarith

omit hp ht in
lemma exists_other [Nontrivial κ] (hb : 1 ≤ b) (i : ι) : ∃ j, fold i ≠ fold j := by
  obtain ⟨k, hk⟩ := exists_ne (fold i)
  have : 0 < #{j | fold j = k} := by rw [hcard]; omega
  obtain ⟨j, hj⟩ := card_pos.1 this
  exact ⟨j, fun h => hk ((mem_filter.1 hj).2.symm.trans h.symm)⟩

/-- **finite-sample form of the selection theorem** -/
theorem selection_variance_bound [Nontrivial κ] (hb : 1 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    |v4 fold T ν p - 1 - 2 / Real.pi * qbar fold T ν| ≤
      (1 + Fintype.card κ) * (Smo (Esel τ b p) δ + 2 * √(Smo (Esel τ b p) δ)) +
        Fintype.card κ * Xer (Esel τ b p) δ := by
  have hE := Esel_nonneg ht.nonneg b p
  set E := Esel τ b p with hEdef
  set S := Smo E δ with hSdef
  have hS0 : 0 ≤ S := Smo_nonneg hE hδ
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hcι : Fintype.card ι = Fintype.card κ * b := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fold) (t := univ) fun _ _ => mem_univ _]
    simp_rw [hcard]
    rw [sum_const, card_univ, smul_eq_mul]
  have hK0 : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card κ : ℝ) with hK
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hnK : n = K * b := by rw [hn, hcι]; push_cast; rfl
  have hn0 : 0 < n := by rw [hnK]; positivity
  set μ := matLaw ι ν p with hμ
  have hzm : ∀ i, Measurable fun W : Fin p → ι → ℝ => zs fold T W i := measurable_zs hT
  -- the three functions
  set D : ℝ → ℝ := fun z => sgn z - psi δ z with hD
  have hDm : Measurable D := measurable_sgn.sub (measurable_psi δ)
  have hD1 : ∀ z, |D z| ≤ 2 := fun z => by
    calc _ ≤ |sgn z| + |psi δ z| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_sgn_le_one z) (abs_psi_le_one δ z)
      _ = 2 := by norm_num
  have hDo : ∀ z, D (-z) = -D z := fun z => by
    simp only [hD]; rw [sgn_neg, psi_neg]; ring
  have hlor : ∀ i, ∫ W, δ ^ 2 / (δ ^ 2 + zs fold T W i ^ 2) ∂μ ≤ S := by
    intro i
    obtain ⟨j, hij⟩ := exists_other hν hT hcard hb i
    exact int_lorentz_le (hzm i) hδ (cos_z_le hν hT hcard hp ht hb hij)
  have hlori : ∀ i, Integrable (fun W : Fin p → ι → ℝ => δ ^ 2 / (δ ^ 2 + zs fold T W i ^ 2)) μ := by
    intro i
    refine Integrable.of_bound (Measurable.aestronglyMeasurable
      (measurable_const.div (measurable_const.add ((hzm i).pow_const 2)))) 1 (ae_of_all _ fun W => ?_)
    have : 0 < δ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [sq_nonneg (zs fold T W i)]
  have hbd : ∀ {F : ℝ → ℝ} (_ : Measurable F) {c : ℝ} (_ : ∀ z, |F z| ≤ c) (i : ι),
      MemLp (fun W : Fin p → ι → ℝ => F (zs fold T W i)) 2 μ := fun hF c hc i =>
    MemLp.of_bound (hF.comp (hzm i)).aestronglyMeasurable c (ae_of_all _ fun W => hc _)
  have hDsq : ∀ i, ∫ W, D (zs fold T W i) ^ 2 ∂μ ≤ S := fun i =>
    (integral_mono (hbd hDm hD1 i).integrable_sq (hlori i)
      fun W => sgn_sub_psi_sq_le hδ (zs fold T W i)).trans (hlor i)
  -- totals
  have hB2 : ∫ W, (∑ i, psi δ (zs fold T W i)) ^ 2 ∂μ ≤ K * n := by
    refine (int_total_sq_le hν hT (measurable_psi δ) (abs_psi_le_one δ) (psi_neg δ)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    calc _ ≤ ∑ i : ι, (1:ℝ) := by
          refine sum_le_sum fun i _ => ?_
          calc _ ≤ ∫ W : Fin p → ι → ℝ, (1:ℝ) ∂μ :=
                integral_mono (hbd (measurable_psi δ) (abs_psi_le_one δ) i).integrable_sq
                  (integrable_const _) fun W => by
                    show psi δ (zs fold T W i) ^ 2 ≤ 1
                    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_psi_le_one δ _)
            _ = 1 := by simp
      _ = n := by simp [hn]
  have hD2 : ∫ W, (∑ i, D (zs fold T W i)) ^ 2 ∂μ ≤ K * n * S := by
    refine (int_total_sq_le hν hT hDm hD1 hDo).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    calc _ ≤ ∑ i : ι, S := sum_le_sum fun i _ => hDsq i
      _ = n * S := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hLB : MemLp (fun W : Fin p → ι → ℝ => ∑ i, psi δ (zs fold T W i)) 2 μ :=
    memLp_finsetSum univ fun i _ => hbd (measurable_psi δ) (abs_psi_le_one δ) i
  have hLD : MemLp (fun W : Fin p → ι → ℝ => ∑ i, D (zs fold T W i)) 2 μ :=
    memLp_finsetSum univ fun i _ => hbd hDm hD1 i
  have hAB : |∫ W, (∑ i, sgn (zs fold T W i)) ^ 2 ∂μ - ∫ W, (∑ i, psi δ (zs fold T W i)) ^ 2 ∂μ| ≤
      K * n * (S + 2 * √S) := by
    have j1 := hLB.integrable_sq
    have j2 := hLD.integrable_sq
    have j3 : Integrable (fun W : Fin p → ι → ℝ =>
      (∑ i, psi δ (zs fold T W i)) * ∑ i, D (zs fold T W i)) μ := hLB.integrable_mul hLD
    have j23 : Integrable (fun W : Fin p → ι → ℝ => 2 * ((∑ i, psi δ (zs fold T W i)) *
      ∑ i, D (zs fold T W i)) + (∑ i, D (zs fold T W i)) ^ 2) μ := (j3.const_mul 2).add j2
    have e : ∫ W, (∑ i, sgn (zs fold T W i)) ^ 2 ∂μ = ∫ W, (∑ i, psi δ (zs fold T W i)) ^ 2 ∂μ +
        (2 * ∫ W, (∑ i, psi δ (zs fold T W i)) * ∑ i, D (zs fold T W i) ∂μ +
          ∫ W, (∑ i, D (zs fold T W i)) ^ 2 ∂μ) := by
      rw [← integral_const_mul, ← integral_add (j3.const_mul 2) j2, ← integral_add j1 j23]
      refine integral_congr_ae (ae_of_all _ fun W => ?_)
      have : ∑ i, sgn (zs fold T W i) = ∑ i, psi δ (zs fold T W i) + ∑ i, D (zs fold T W i) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [hD]; ring
      show (∑ i, sgn (zs fold T W i)) ^ 2 = _
      rw [this]; ring
    have h1 := abs_integral_mul_le hLB hLD
    have h2 : √(∫ W, (∑ i, psi δ (zs fold T W i)) ^ 2 ∂μ) * √(∫ W, (∑ i, D (zs fold T W i)) ^ 2 ∂μ) ≤
        K * n * √S := by
      calc _ ≤ √(K * n) * √(K * n * S) := by gcongr
        _ = (√(K * n) * √(K * n)) * √S := by
            rw [Real.sqrt_mul (show 0 ≤ K * n by positivity) S]; ring
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have h3 : 0 ≤ ∫ W, (∑ i, D (zs fold T W i)) ^ 2 ∂μ := integral_nonneg fun W => sq_nonneg _
    rw [e, add_sub_cancel_left]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * (K * n * √S) + K * n * S := by
          rw [abs_mul, abs_two, abs_of_nonneg h3]
          exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)) hD2
      _ = _ := by ring
  -- diagonal
  have hdiag : |∑ i, ∫ W, psi δ (zs fold T W i) ^ 2 ∂μ - n| ≤ n * (S + 2 * √S) := by
    have h1 : ∀ i, |∫ W, psi δ (zs fold T W i) ^ 2 ∂μ - 1| ≤ S + 2 * √S := by
      intro i
      have m1 := hbd measurable_sgn abs_sgn_le_one i
      have m2 := hbd (measurable_psi δ) (abs_psi_le_one δ) i
      have m3 : MemLp (fun W : Fin p → ι → ℝ => sgn (zs fold T W i) + psi δ (zs fold T W i)) 2 μ :=
        m1.add m2
      have m4 := hbd hDm hD1 i
      have c1 := abs_integral_mul_le m4 m3
      have c2 : ∫ W, (sgn (zs fold T W i) + psi δ (zs fold T W i)) ^ 2 ∂μ ≤ 4 := by
        calc _ ≤ ∫ W : Fin p → ι → ℝ, (4:ℝ) ∂μ :=
              integral_mono m3.integrable_sq (integrable_const _) fun W => by
                show (sgn (zs fold T W i) + psi δ (zs fold T W i)) ^ 2 ≤ 4
                have : |sgn (zs fold T W i) + psi δ (zs fold T W i)| ≤ 2 := by
                  calc _ ≤ _ := abs_add_le _ _
                    _ ≤ 1 + 1 := add_le_add (abs_sgn_le_one _) (abs_psi_le_one δ _)
                    _ = 2 := by norm_num
                rw [← sq_abs]
                calc _ ≤ (2:ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
                  _ = 4 := by norm_num
          _ = 4 := by simp
      have c3 : √(∫ W, D (zs fold T W i) ^ 2 ∂μ) *
          √(∫ W, (sgn (zs fold T W i) + psi δ (zs fold T W i)) ^ 2 ∂μ) ≤ √S * 2 := by
        have : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [← this]
        have := hDsq i
        gcongr
      have i1 := m1.integrable_sq
      have i2 := m2.integrable_sq
      have i3 : Integrable (fun W : Fin p → ι → ℝ => D (zs fold T W i) *
        (sgn (zs fold T W i) + psi δ (zs fold T W i))) μ := m4.integrable_mul m3
      have i4 : Integrable (fun W : Fin p → ι → ℝ => 1 - sgn (zs fold T W i) ^ 2) μ :=
        (integrable_const _).sub i1
      have e : 1 - ∫ W, psi δ (zs fold T W i) ^ 2 ∂μ = ∫ W, (1 - sgn (zs fold T W i) ^ 2) ∂μ +
          ∫ W, D (zs fold T W i) * (sgn (zs fold T W i) + psi δ (zs fold T W i)) ∂μ := by
        have h1 : (1:ℝ) = ∫ W : Fin p → ι → ℝ, (1:ℝ) ∂μ := by simp
        rw [← integral_add i4 i3]
        conv_lhs => rw [h1]
        rw [← integral_sub (integrable_const _) i2]
        refine integral_congr_ae (ae_of_all _ fun W => ?_)
        simp only [hD]; ring
      have c4 : ∫ W, (1 - sgn (zs fold T W i) ^ 2) ∂μ ≤ S :=
        (integral_mono i4 (hlori i) fun W => one_sub_sgn_sq_le hδ (zs fold T W i)).trans (hlor i)
      have c5 : 0 ≤ ∫ W, (1 - sgn (zs fold T W i) ^ 2) ∂μ :=
        integral_nonneg fun W => sub_nonneg.2 (sgn_sq_le_one _)
      rw [abs_sub_comm, e]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ S + √S * 2 := by
            rw [abs_of_nonneg c5]; exact add_le_add c4 (c1.trans c3)
        _ = _ := by ring
    have e : ∑ i, ∫ W, psi δ (zs fold T W i) ^ 2 ∂μ - n =
        ∑ i, (∫ W, psi δ (zs fold T W i) ^ 2 ∂μ - 1) := by
      rw [sum_sub_distrib]; simp [hn]
    rw [e]
    calc _ ≤ _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (S + 2 * √S) := sum_le_sum fun i _ => h1 i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- off-diagonal
  have hX0 : 0 ≤ Xer E δ := by unfold Xer; positivity
  have hoff : |(∑ i, ∑ j, if fold i = fold j then 0 else
      ∫ W, psi δ (zs fold T W i) * psi δ (zs fold T W j) ∂μ) -
      2 / Real.pi * ∑ i, ∑ j, (if fold i = fold j then 0 else
        ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν)| ≤ n * (K * Xer E δ) := by
    rw [mul_sum, ← sum_sub_distrib]
    have h1 : ∀ i j, |(if fold i = fold j then 0 else
        ∫ W, psi δ (zs fold T W i) * psi δ (zs fold T W j) ∂μ) -
        2 / Real.pi * (if fold i = fold j then 0 else
          ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν)| ≤ 1 / b * Xer E δ := by
      intro i j
      split_ifs with hf
      · simp only [mul_zero, sub_zero, abs_zero]; positivity
      · exact psi_pair_general (memLp_zs hν hT i) (memLp_zs hν hT j) (hzm i) (hzm j) hδ
          (by positivity) hE (cov_abs_le hν hT hcard hf) (sin_pair_le hν hT hcard hf hp ht hb)
    calc _ ≤ ∑ i, |(∑ j, if fold i = fold j then 0 else
          ∫ W, psi δ (zs fold T W i) * psi δ (zs fold T W j) ∂μ) -
          2 / Real.pi * ∑ j, (if fold i = fold j then 0 else
            ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, 1 / b * Xer E δ := by
          refine sum_le_sum fun i _ => ?_
          rw [mul_sum, ← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h1 i j)
      _ = n * (n * (1 / b * Xer E δ)) := by
          rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ = _ := by rw [hnK]; field_simp
  have htot := int_total_sq (p := p) hν hT (measurable_psi δ) (abs_psi_le_one δ) (psi_neg δ)
  rw [← hμ] at htot
  rw [htot] at hAB
  unfold v4 qbar
  rw [← hμ, ← hn]
  set A2 := ∫ W, (∑ i, sgn (zs fold T W i)) ^ 2 ∂μ
  set P2 := ∑ i, ∫ W, psi δ (zs fold T W i) ^ 2 ∂μ
  set C2 := ∑ i, ∑ j, if fold i = fold j then 0 else
      ∫ W, psi δ (zs fold T W i) * psi δ (zs fold T W j) ∂μ
  set M2 := ∑ i, ∑ j, if fold i = fold j then 0 else
        ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν
  have e : A2 / n - 1 - 2 / Real.pi * (M2 / n) =
      ((A2 - (P2 + C2)) + (P2 - n) + (C2 - 2 / Real.pi * M2)) / n := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ K * n * (S + 2 * √S) + n * (S + 2 * √S) + n * (K * Xer E δ) :=
        add_le_add (add_le_add hAB hdiag) hoff
    _ = _ := by ring

end NoSignal
