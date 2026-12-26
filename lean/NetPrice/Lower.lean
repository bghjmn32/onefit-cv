import NetPrice.Core
/-! # Lower bound: reading only the loss table costs at least `√2` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open PriceOfTable CVNet
universe u v

/-- Two populations, `easy.P` and `P₁`, under the same training rule, sample size and constants. -/
structure Pair (κ : Const) where
  easy : Inst.{u} κ
  P₁ : Measure easy.Z
  [h₁ : IsProbabilityMeasure P₁]
  hyp₁ : GDHyp easy.S P₁ κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp

attribute [instance] Pair.h₁

/-- The instance on the other population; training rule and sample size unchanged. -/
def Pair.hard {κ : Const} (p : Pair.{u} κ) : Inst.{u} κ :=
  { p.easy with P := p.P₁, hP := p.h₁, hyp := p.hyp₁ }

section
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- The loss table: the loss of every sample point under the model of its fold. -/
noncomputable def tbl (x : Pt κ.K I.b → I.Z) : Pt κ.K I.b → ℝ := fun p => I.cv.loss x p ∅

/-- Probability that an interval `[A, B]`, computed from the loss table and an independent seed
`ν`, covers `R̄`. -/
noncomputable def tableCover (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ :=
  (I.law.prod ν).real {q | A (tbl I q.1, q.2) ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ B (tbl I q.1, q.2)}

/-- Expected width of the same interval (a reversed interval counts as width zero). -/
noncomputable def tableWidth (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (B (tbl I q.1, q.2) - A (tbl I q.1, q.2)) ∂I.law.prod ν

end

/-- Variance of `η`. -/
noncomputable def Ae (x : ℝ) : ℝ := (2 - x) ^ 2 / x + 1

/-- Parameters of the hard example, determined by a small number `x` and an integer `Λ`. -/
noncomputable def pmx (x Λ : ℝ) : Pm where
  a := √(1 - x)
  s := √x
  l := (√Λ)⁻¹
  be h := if h then -(2 - x) / √x else -(3 - x) / (2 * √x)
  ga h := √(Ae x - (if h then -(2 - x) / √x else -(3 - x) / (2 * √x)) ^ 2)

section
variable {x Λ : ℝ}

lemma Ae_pos (hx : 0 < x) : 0 < Ae x := by unfold Ae; positivity

lemma pmx_sq (hx : 0 < x) (hx1 : x < 1) : (pmx x Λ).a ^ 2 = 1 - x ∧ (pmx x Λ).s ^ 2 = x :=
  ⟨Real.sq_sqrt (by linarith), Real.sq_sqrt hx.le⟩

lemma pmx_has (hx : 0 < x) (hx1 : x < 1) : (pmx x Λ).a ^ 2 + (pmx x Λ).s ^ 2 = 1 := by
  rw [(pmx_sq hx hx1).1, (pmx_sq hx hx1).2]; ring

lemma pmx_var (hx : 0 < x) (hx1 : x < 1) (h : Bool) : (pmx x Λ).be h ^ 2 + (pmx x Λ).ga h ^ 2 = Ae x := by
  have hs : √x ^ 2 = x := Real.sq_sqrt hx.le
  have h0 : ∀ y : ℝ, y ^ 2 ≤ Ae x → y ^ 2 + √(Ae x - y ^ 2) ^ 2 = Ae x := fun y hy => by
    rw [Real.sq_sqrt (by linarith)]; ring
  cases h
  · refine h0 (-(3 - x) / (2 * √x)) ?_
    unfold Ae
    rw [div_pow, mul_pow, hs, div_add_one hx.ne', div_le_div_iff₀ (by positivity) hx]
    nlinarith [mul_pos hx hx]
  · refine h0 (-(2 - x) / √x) ?_
    unfold Ae
    rw [div_pow, hs, neg_sq]; linarith

lemma pmx_sbt (hx : 0 < x) : (pmx x Λ).s * (pmx x Λ).be true = -(2 - x) := by
  have : 0 < √x := Real.sqrt_pos.2 hx
  show √x * (-(2 - x) / √x) = _
  field_simp

lemma pmx_sbf (hx : 0 < x) : (pmx x Λ).s * (pmx x Λ).be false = -(3 - x) / 2 := by
  have : 0 < √x := Real.sqrt_pos.2 hx
  show √x * (-(3 - x) / (2 * √x)) = _
  field_simp

lemma pmx_good (hx : 0 < x) (hx1 : x < 1) : (pmx x Λ).Good where
  hard := by rw [pmx_sbt hx, (pmx_sq hx hx1).1, (pmx_sq hx hx1).2]; ring
  same := by rw [pmx_sbt hx, pmx_sbf hx, (pmx_sq hx hx1).1]; ring
  var := by rw [pmx_var hx hx1, pmx_var hx hx1]

end

section
variable {K b Λ : ℕ}

/-- Feature dimension. -/
def dm (Λ K b : ℕ) : ℕ := Λ * ((K - 1) * b)

lemma dm_cast (hK : 2 ≤ K) : ((dm Λ K b : ℕ) : ℝ) = Λ * Lr K b := by
  unfold dm Lr; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]

lemma b_le_Lr (hK : 2 ≤ K) : (b : ℝ) ≤ Lr K b := by
  unfold Lr
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  exact le_mul_of_one_le_left (Nat.cast_nonneg b) (by linarith)

lemma Lr_ge (hK : 2 ≤ K) : (K : ℝ) * b ≤ 2 * Lr K b := by
  unfold Lr
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

lemma pmx_nrm (hK : 2 ≤ K) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) (x : ℝ) : Nrm (pmx x Λ) K b (dm Λ K b) := by
  have hL := Lr_pos hK hb
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  show (√(Λ : ℝ))⁻¹ * (Lr K b)⁻¹ = (√(Lr K b))⁻¹ * (√((dm Λ K b : ℕ) : ℝ))⁻¹
  have h1 : (Lr K b)⁻¹ = (√(Lr K b))⁻¹ * (√(Lr K b))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hL.le]
  rw [dm_cast hK, Real.sqrt_mul hΛ'.le, h1, mul_inv]; ring

lemma wErr_nonneg (d m : ℕ) : 0 ≤ wErr d m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact add_nonneg ih (Real.sqrt_nonneg _)

lemma dm_pos (hK : 2 ≤ K) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) : 0 < dm Λ K b := by
  unfold dm; have : 0 < K - 1 := by omega
  positivity

lemma b_le_dm (hK : 2 ≤ K) (hΛ : 1 ≤ Λ) : (b : ℝ) ≤ (dm Λ K b : ℕ) := by
  rw [dm_cast hK]
  have h1 := b_le_Lr (b := b) hK
  have h2 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have h3 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

lemma e1_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) : e1 K b (dm Λ K b) ≤ √(4 * c4 / Λ) := by
  have hL := Lr_pos hK hb
  have hΛ' : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have hc := c4_nonneg
  unfold e1
  refine Real.sqrt_le_sqrt ?_
  rw [dm_cast hK]
  have h1 : (K : ℝ) * b * (c4 / (Λ * Lr K b)) ≤ 2 * Lr K b * (c4 / (Λ * Lr K b)) :=
    mul_le_mul_of_nonneg_right (Lr_ge hK) (by positivity)
  have h2 : 2 * Lr K b * (c4 / (Λ * Lr K b)) = 2 * c4 / Λ := by field_simp
  have h3 : 2 * (2 * c4 / (Λ : ℝ)) = 4 * c4 / Λ := by ring
  linarith

lemma wErr_dm_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    wErr (dm Λ K b) K ≤ (K : ℝ) ^ 2 * √(2 * (c4 + 1)) / √b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc := c4_nonneg
  have hd := b_le_dm (b := b) hK hΛ
  refine (wErr_le _ _).trans ?_
  rw [mul_div_assoc, ← Real.sqrt_div (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hb' hd

lemma rho_dm_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    rho x (pmx x Λ) K b (dm Λ K b) / (x / √((K : ℝ) * b))
      ≤ ((x + x ^ 2 / 4) * Ae x + x ^ 2 / 4 * c4) * √K / x / √b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK' : (0 : ℝ) < K := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  have hL := Lr_pos hK hb
  have hA := Ae_pos hx
  have hc := c4_nonneg
  have h1 : rho x (pmx x Λ) K b (dm Λ K b) ≤ ((x + x ^ 2 / 4) * Ae x + x ^ 2 / 4 * c4) / b := by
    unfold rho
    rw [pmx_var hx hx1, add_div, mul_div_assoc, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA.le hb' (b_le_Lr hK)) (by positivity))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc hb' (b_le_dm hK hΛ)) (by positivity))
  have hsb : 0 < √(b : ℝ) := Real.sqrt_pos.2 hb'
  have hsk : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK'
  rw [Real.sqrt_mul hK'.le]
  rw [div_div_eq_mul_div, div_le_iff₀ hx]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  have h2 : (b : ℝ) = √b * √b := (Real.mul_self_sqrt hb'.le).symm
  obtain ⟨G, hG⟩ : ∃ G, G = (x + x ^ 2 / 4) * Ae x + x ^ 2 / 4 * c4 := ⟨_, rfl⟩
  rw [← hG]
  nth_rewrite 1 [h2]
  field_simp

end

/-- Leading term of the width. -/
noncomputable def Fw (α x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2)) * (√(2 - x) * zq ((α + x) / 2)) - x

lemma choose_x {α ε : ℝ} (h0 : 0 < α) (h1 : α < 1) (hε : 0 < ε) :
    ∃ x, 0 < x ∧ x < 1 ∧ α + x < 1 ∧ 0 < Fw α x ∧ (√2 - ε) * zq (α / 2) * √(1 + 2 * x) < Fw α x := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hs : 0 < √(2 : ℝ) := by positivity
  have c1 : ContinuousAt (Fw α) 0 := by
    have hq : ContinuousAt (fun x : ℝ => zq ((α + x) / 2)) 0 := by
      refine ContinuousAt.comp (g := zq) (f := fun x : ℝ => (α + x) / 2) ?_ (by fun_prop)
      simp only [add_zero]
      exact zq_continuousAt (by linarith) (by linarith)
    unfold Fw
    have he : ContinuousAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) 0 := by fun_prop
    have hr : ContinuousAt (fun x : ℝ => √(2 - x)) 0 := by fun_prop
    exact (he.mul (hr.mul hq)).sub continuousAt_id
  have e0 : Fw α 0 = √2 * zq (α / 2) := by unfold Fw; simp
  have c2 : ContinuousAt (fun x : ℝ => (√2 - ε) * zq (α / 2) * √(1 + 2 * x)) 0 := by fun_prop
  have t1 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Fw α x := c1.eventually (lt_mem_nhds (by rw [e0]; positivity))
  have t2 : ∀ᶠ x in 𝓝 (0 : ℝ), (√2 - ε) * zq (α / 2) * √(1 + 2 * x) < Fw α x := by
    refine c2.eventually_lt c1 ?_
    rw [e0]; simp only [mul_zero, add_zero, Real.sqrt_one, mul_one]
    nlinarith
  have t3 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 := gt_mem_nhds one_pos
  have t4 : ∀ᶠ x in 𝓝 (0 : ℝ), α + x < 1 := by
    have : ContinuousAt (fun x : ℝ => α + x) 0 := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using h1))
  have t5 := ((t1.and t2).and (t3.and t4)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨x, ⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := (t5.and self_mem_nhdsWithin).exists
  exact ⟨x, a5, a3, a4, a1, a2⟩

lemma ev_sqrt (M : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ b : ℕ in atTop, M / √(b : ℝ) ≤ y := by
  have h : Tendsto (fun b : ℕ => M / √(b : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop M
  exact (h.eventually (gt_mem_nhds hy)).mono fun b hb => hb.le

lemma ev_nat (M : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ b : ℕ in atTop, M / (b : ℝ) ≤ y := by
  have h : Tendsto (fun b : ℕ => M / (b : ℝ)) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop M
  exact (h.eventually (gt_mem_nhds hy)).mono fun b hb => hb.le

lemma zq_anti {q q' : ℝ} (h0 : 0 < q) (h : q ≤ q') (h1 : q' < 1) : zq q' ≤ zq q := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (zq_strictAnti h0 h h1).le

lemma final_num {α ε x n R D : ℝ} (h0 : 0 < α) (_h1 : α < 1) (hx : 0 < x) (_hx1 : x < 1) (hαx : α + x < 1) (hF : 0 < Fw α x)
    (hG : (√2 - ε) * zq (α / 2) * √(1 + 2 * x) < Fw α x) (hn : 0 < n) (hR0 : 0 ≤ R) (hR : R ≤ x) (hD : D ≤ 1 + 2 * x) :
    (√2 - ε) * (2 * zq (α / 2) * √(D / n))
      ≤ Real.exp (-(x ^ 2 / 2)) * (2 * √((2 - x) / n) * zq ((α + R) / 2)) - 2 * (x / √n) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have hq : zq ((α + x) / 2) ≤ zq ((α + R) / 2) := zq_anti (by linarith) (by linarith) (by linarith)
  have e2 : √((2 - x) / n) = √(2 - x) / √n := Real.sqrt_div (by linarith) n
  have hs2 : 0 ≤ √(2 - x) := Real.sqrt_nonneg _
  have hE := Real.exp_pos (-(x ^ 2 / 2))
  have h2 : 2 / √n * Fw α x ≤ Real.exp (-(x ^ 2 / 2)) * (2 * √((2 - x) / n) * zq ((α + R) / 2)) - 2 * (x / √n) := by
    rw [e2]
    have h3 : Real.exp (-(x ^ 2 / 2)) * (√(2 - x) * zq ((α + x) / 2)) ≤ Real.exp (-(x ^ 2 / 2)) * (√(2 - x) * zq ((α + R) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hs2) hE.le
    have h4 : 2 / √n * Fw α x ≤ 2 / √n * (Real.exp (-(x ^ 2 / 2)) * (√(2 - x) * zq ((α + R) / 2)) - x) :=
      mul_le_mul_of_nonneg_left (by unfold Fw; linarith) (by positivity)
    refine h4.trans (le_of_eq ?_)
    ring
  refine le_trans ?_ h2
  have hD' : √(D / n) ≤ √(1 + 2 * x) / √n := by
    rw [← Real.sqrt_div (by linarith)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hD hn.le)
  rcases le_total 0 (√2 - ε) with hs | hs
  · calc (√2 - ε) * (2 * zq (α / 2) * √(D / n)) ≤ (√2 - ε) * (2 * zq (α / 2) * (√(1 + 2 * x) / √n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' (by positivity)) hs
      _ = 2 / √n * ((√2 - ε) * zq (α / 2) * √(1 + 2 * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG.le (by positivity)
  · have h5 : (√2 - ε) * (2 * zq (α / 2) * √(D / n)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (by positivity)
    exact h5.trans (by positivity)

/-- The constants shared by the hard examples. -/
noncomputable def κx (K T Λ : ℕ) (x : ℝ) (hK : 2 ≤ K) (hx : 0 < x) : Const where
  K := K
  T := T
  c := 0
  A := 1
  C₀ := 1
  C := 1 + 1 / x + |x|
  M := 1 + 1 / x + |x|
  Cp := Cpf (1 + Ae x) (Λ + 1)
  two_le_K := hK
  one_le_A := le_rfl
  one_le_C₀ := le_rfl
  one_le_C := by have : 0 < 1 / x := by positivity
                 have := abs_nonneg x; linarith
  one_le_M := by have : 0 < 1 / x := by positivity
                 have := abs_nonneg x; linarith
  one_le_Cp := fun q => one_le_Cpf _ (by positivity) q

lemma pmx_hyp {K b Λ : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (h : Bool) (T : ℕ) :
    GDHyp (oneSpec x x (dm Λ K b) K b) (popn (pmx x Λ) h (dm Λ K b)) T 1 1 (1 + 1 / x + |x|) (1 + 1 / x + |x|) 0
      (Cpf (1 + Ae x) (Λ + 1)) := by
  have hA := Ae_pos hx
  have hΛ' : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hn : 1 ≤ (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  refine oneSpec_hyp (by positivity) (by positivity) hx hx1.le x (pmx x Λ) h ?_ ?_ ?_ hn ?_ T
  · show ((√(Λ : ℝ))⁻¹) ^ 2 ≤ _
    rw [inv_pow, Real.sq_sqrt (by linarith)]
    have := inv_le_one_of_one_le₀ hΛ'
    linarith
  · rw [(pmx_sq hx hx1).1]; linarith
  · rw [pmx_var hx hx1]; linarith
  · rw [Nat.cast_add, Nat.cast_one, dm_cast hK]
    have h1 : Lr K b ≤ (K : ℝ) * b := by unfold Lr; have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
                                         nlinarith
    have h2 : (Λ : ℝ) * Lr K b ≤ Λ * ((K : ℝ) * b) := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith

/-- The hard example at sample size `b`. -/
noncomputable def pairx (K T Λ : ℕ) (x : ℝ) (hK : 2 ≤ K) (hΛ : 1 ≤ Λ) (hx : 0 < x) (hx1 : x < 1) (b : ℕ) (hb : 2 ≤ b) :
    Pair.{0} (κx K T Λ x hK hx) where
  easy :=
    { b := b
      two_le_b := hb
      Z := Zs (dm Λ K b)
      Θ := Th (dm Λ K b)
      E := Eo
      P := popn (pmx x Λ) false (dm Λ K b)
      S := oneSpec x x (dm Λ K b) K b
      hyp := pmx_hyp hK (Nat.le_of_succ_le hb) hΛ hx hx1 false T }
  P₁ := popn (pmx x Λ) true (dm Λ K b)
  h₁ := inferInstance
  hyp₁ := pmx_hyp hK (Nat.le_of_succ_le hb) hΛ hx hx1 true T

theorem one_step_price_lower (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} κ, p.easy.b = b ∧
      (∀ k k', p.easy.S.init k = p.easy.S.init k') ∧ (∀ k t s, p.easy.S.wt k t s = 1) ∧
      σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
      |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (A B : (Pt κ.K p.easy.b → ℝ) × 𝒰 → ℝ),
        Measurable A → Measurable B → 1 - α ≤ tableCover p.hard ν A B →
          ENNReal.ofReal ((√2 - ε) * (2 * zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n))) ≤ tableWidth p.easy ν A B := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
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
  refine ⟨κx K (t + 1) Λ x hK hx, rfl, rfl, x, hx, b₀, fun b hb => ?_⟩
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
  refine ⟨pairx K (t + 1) Λ x hK hΛ hx hx1 b v6, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact s2_ge hK hb1 hx x t (pmx x Λ) false
  · exact s2_ge hK hb1 hx x t (pmx x Λ) true
  · -- `|C| ≤ ε D`
    have s1 : x ^ 2 ≤ (cvA x x (dm Λ K b) K b t).s2 (popn (pmx x Λ) false (dm Λ K b)) := s2_ge hK hb1 hx x t (pmx x Λ) false
    have s2 := (s2_decomp hK hb1 (popn (pmx x Λ) false (dm Λ K b)) (cvA x x (dm Λ K b) K b t)
      (abs_phi_le (d := dm Λ K b) (K := K) (b := b) hx x t)).1
    have s3 : |(cvA x x (dm Λ K b) K b t).Cn (popn (pmx x Λ) false (dm Λ K b))| ≤ y := by
      refine (Cn_easy_le hK hb1 hx x t (pmx x Λ) ?_).trans ?_
      · rw [pmx_sbf hx, pmx_var hx hx1]
        rw [div_le_iff₀ hb', one_mul] at v4
        exact v4.trans hbL
      · rw [pmx_sbf hx]
        exact (div_le_div_of_nonneg_left (by positivity) hb' hbL).trans v5
    show |(cvA x x (dm Λ K b) K b t).Cn (popn (pmx x Λ) false (dm Λ K b))|
      ≤ ε * (cvA x x (dm Λ K b) K b t).Dn (popn (pmx x Λ) false (dm Λ K b))
    obtain ⟨Cv, hCv⟩ : ∃ C, C = (cvA x x (dm Λ K b) K b t).Cn (popn (pmx x Λ) false (dm Λ K b)) := ⟨_, rfl⟩
    obtain ⟨Dv, hDv⟩ : ∃ D, D = (cvA x x (dm Λ K b) K b t).Dn (popn (pmx x Λ) false (dm Λ K b)) := ⟨_, rfl⟩
    rw [← hCv, ← hDv] at s2
    rw [← hCv] at s3
    rw [← hCv, ← hDv]
    rw [s2] at s1
    have s4 : y * (1 + ε) = ε * x ^ 2 := by rw [hy]; field_simp
    have s5 := le_abs_self Cv
    nlinarith
  ·
    intro 𝒰 _ ν _ A B hA' hB' hcov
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

end NetPrice
