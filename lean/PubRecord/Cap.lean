import PubRecord.SymUp
/-! # The largest true variance of a difference, given the individual standard errors -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Multiplies the losses pointwise by a constant. -/
def scale (c : ℝ) (A : CVArray Z K b) : CVArray Z K b where
  φ x k B ζ := c * A.φ x k B ζ
  reads k B B' x x' h h' := by rw [A.reads k B B' x x' h h']
  meas k B := (A.meas k B).const_mul c

/-- Linear combination `t · first + u · second`. -/
def lin (t u : ℝ) (A A' : CVArray Z K b) : CVArray Z K b := (scale t A).sub (scale (-u) A')

/-- Covariance of the two errors (times `n`): `S₁₂ = n·E[(R̂¹ - R̄¹)(R̂² - R̄²)]`. -/
noncomputable def Sxy (A A' : CVArray Z K b) (P : Measure Z) : ℝ :=
  ((K : ℝ) * b) * ∫ x, (A.Rhat x - A.Rbar P x) * (A'.Rhat x - A'.Rbar P x) ∂CVNet.sampleLaw K b P

variable (A A' : CVArray Z K b) (P : Measure Z)

lemma Dxy_self : Dxy A A P = A.Dn P := by
  unfold Dxy CVArray.Dn CVArray.condVar
  simp only [sq]

lemma Sxy_self : Sxy A A P = A.s2 P := by
  unfold Sxy CVArray.s2
  simp only [sq]

lemma scale_risk (c : ℝ) (x : CVNet.Pt K b → Z) (k : Fin K) : (scale c A).risk P x k ∅ = c * A.risk P x k ∅ :=
  integral_const_mul _ _

lemma scale_Dxy (c d : ℝ) : Dxy (scale c A) (scale d A') P = c * d * Dxy A A' P := by
  have h : ∀ (k : Fin K) (x : CVNet.Pt K b → Z),
      ∫ ζ, ((scale c A).φ x k ∅ ζ - (scale c A).risk P x k ∅) * ((scale d A').φ x k ∅ ζ - (scale d A').risk P x k ∅) ∂P
        = c * d * ∫ ζ, (A.φ x k ∅ ζ - A.risk P x k ∅) * (A'.φ x k ∅ ζ - A'.risk P x k ∅) ∂P := fun k x => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    show (c * A.φ x k ∅ ζ - (scale c A).risk P x k ∅) * (d * A'.φ x k ∅ ζ - (scale d A').risk P x k ∅) = _
    rw [scale_risk, scale_risk]; ring
  unfold Dxy
  simp only [h, integral_const_mul, ← mul_sum]
  ring

lemma scale_Dn (c : ℝ) : (scale c A).Dn P = c ^ 2 * A.Dn P := by
  rw [← Dxy_self, scale_Dxy, Dxy_self]; ring

lemma scale_Rhat (c : ℝ) (x : CVNet.Pt K b → Z) : (scale c A).Rhat x = c * A.Rhat x := by
  have h : ∀ p, (scale c A).loss x p ∅ = c * A.loss x p ∅ := fun p => rfl
  unfold CVArray.Rhat
  simp only [h, ← mul_sum, mul_div_assoc]

lemma scale_Rbar (c : ℝ) (x : CVNet.Pt K b → Z) : (scale c A).Rbar P x = c * A.Rbar P x := by
  unfold CVArray.Rbar
  simp only [scale_risk, ← mul_sum, mul_div_assoc]

lemma scale_Sxy (c d : ℝ) : Sxy (scale c A) (scale d A') P = c * d * Sxy A A' P := by
  have h : ∀ x : CVNet.Pt K b → Z, (c * A.Rhat x - c * A.Rbar P x) * (d * A'.Rhat x - d * A'.Rbar P x)
      = c * d * ((A.Rhat x - A.Rbar P x) * (A'.Rhat x - A'.Rbar P x)) := fun x => by ring
  unfold Sxy
  simp only [scale_Rhat, scale_Rbar, h, integral_const_mul]
  ring

lemma scale_s2 (c : ℝ) : (scale c A).s2 P = c ^ 2 * A.s2 P := by
  rw [← Sxy_self, scale_Sxy, Sxy_self]; ring

variable {M M' : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hM' : ∀ x k B ζ, |A'.φ x k B ζ| ≤ M') [IsProbabilityMeasure P]
include hM hM'

theorem s2_sub (hK : 2 ≤ K) (hb : 2 ≤ b) : (A.sub A').s2 P = A.s2 P + A'.s2 P - 2 * Sxy A A' P := by
  obtain ⟨b1, -⟩ := err_mean A hM P hK hb
  obtain ⟨b2, -⟩ := err_mean A' hM' P hK hb
  have i1 : Integrable (fun x => (A.Rhat x - A.Rbar P x) ^ 2) (CVNet.sampleLaw K b P) := (b1.pow 2).integrable
  have i2 : Integrable (fun x => (A'.Rhat x - A'.Rbar P x) ^ 2) (CVNet.sampleLaw K b P) := (b2.pow 2).integrable
  have i3 : Integrable (fun x => 2 * ((A.Rhat x - A.Rbar P x) * (A'.Rhat x - A'.Rbar P x))) (CVNet.sampleLaw K b P) :=
    ((b1.mul b2).const_mul 2).integrable
  have i12 : Integrable (fun x => (A.Rhat x - A.Rbar P x) ^ 2 + (A'.Rhat x - A'.Rbar P x) ^ 2) (CVNet.sampleLaw K b P) := i1.add i2
  have e : ∀ x : CVNet.Pt K b → Z, ((A.sub A').Rhat x - (A.sub A').Rbar P x) ^ 2
      = ((A.Rhat x - A.Rbar P x) ^ 2 + (A'.Rhat x - A'.Rbar P x) ^ 2)
        - 2 * ((A.Rhat x - A.Rbar P x) * (A'.Rhat x - A'.Rbar P x)) := fun x => by
    rw [CVArray.sub_Rhat, CVArray.sub_Rbar _ _ P hM hM']; ring
  unfold CVArray.s2 Sxy
  simp_rw [e]
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul]
  ring

omit hM' [IsProbabilityMeasure P] in
lemma scale_bdd (c : ℝ) : ∀ x k B ζ, |(scale c A).φ x k B ζ| ≤ |c| * M := fun x k B ζ => by
  show |c * A.φ x k B ζ| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x k B ζ) (abs_nonneg _)

omit [IsProbabilityMeasure P] in
lemma lin_bdd (t u : ℝ) : ∀ x k B ζ, |(lin t u A A').φ x k B ζ| ≤ |t| * M + |-u| * M' := fun x k B ζ =>
  (abs_sub _ _).trans (add_le_add (scale_bdd A hM t x k B ζ) (scale_bdd A' hM' (-u) x k B ζ))

lemma lin_Dn (t u : ℝ) : (lin t u A A').Dn P = t ^ 2 * A.Dn P + 2 * t * u * Dxy A A' P + u ^ 2 * A'.Dn P := by
  unfold lin
  rw [Dn_sub _ _ (scale_bdd A hM t) (scale_bdd A' hM' (-u)) P, scale_Dn, scale_Dn, scale_Dxy]
  ring

lemma lin_s2 (hK : 2 ≤ K) (hb : 2 ≤ b) (t u : ℝ) :
    (lin t u A A').s2 P = t ^ 2 * A.s2 P + 2 * t * u * Sxy A A' P + u ^ 2 * A'.s2 P := by
  unfold lin
  rw [s2_sub _ _ P (scale_bdd A hM t) (scale_bdd A' hM' (-u)) hK hb, scale_s2, scale_s2, scale_Sxy]
  ring
end

lemma quad_det {a c p : ℝ} (h : ∀ t u : ℝ, 0 ≤ t ^ 2 * a + 2 * t * u * p + u ^ 2 * c) : 0 ≤ a ∧ 0 ≤ c ∧ p ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  refine ⟨ha, hc, ?_⟩
  have h1 := h (-p) a
  have h2 := h c (-p)
  have h3 := h 1 (-p)
  have h4 := h (-p) 1
  rcases ha.eq_or_lt with h0 | h0
  · rcases hc.eq_or_lt with h5 | h5
    · subst h0; subst h5; nlinarith
    · have : 0 ≤ c * (a * c - p ^ 2) := by nlinarith
      nlinarith [(mul_nonneg_iff_of_pos_left h5).1 this]
  · have : 0 ≤ a * (a * c - p ^ 2) := by nlinarith
    nlinarith [(mul_nonneg_iff_of_pos_left h0).1 this]

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

theorem pair_matrix (h : Symm J) (t u : ℝ) :
    0 ≤ t ^ 2 * J.cvA.s2 J.P + 2 * t * u * Sxy J.cvA J.cvB J.P + u ^ 2 * J.cvB.s2 J.P ∧
    t ^ 2 * J.cvA.s2 J.P + 2 * t * u * Sxy J.cvA J.cvB J.P + u ^ 2 * J.cvB.s2 J.P
      ≤ (1 + mu κ₁.K J.b) * (t ^ 2 * J.cvA.Dn J.P + 2 * t * u * Dxy J.cvA J.cvB J.P + u ^ 2 * J.cvB.Dn J.P) := by
  have hb : 1 ≤ J.b := Nat.le_of_succ_le J.two_le_b
  have k₀ : Fin κ₁.K := ⟨0, Nat.lt_of_lt_of_le Nat.two_pos κ₁.two_le_K⟩
  have hB := lin_bdd J.cvA J.cvB J.bdd_A J.bdd_B t u
  have h1 := NetPrice.Cn_le_mu_mul (lin t u J.cvA J.cvB) J.P hB
    (ℓ := fun M z => t * NetPrice.mrule J.S (J.S.init k₀) κ₁.T M z - -u * NetPrice.mrule J.S' (J.S'.init k₀) κ₂.T M z)
    (fun x k ζ => congrArg₂ (fun a c : ℝ => t * a - -u * c) (NetPrice.phi_eq J.S h.1.1 h.1.2 κ₁.T k₀ x k ζ)
      (NetPrice.phi_eq J.S' h.2.1 h.2.2 κ₂.T k₀ x k ζ)) κ₁.two_le_K hb
  have h2 := (s2_decomp κ₁.two_le_K hb J.P (lin t u J.cvA J.cvB) hB).1
  have h3 : 0 ≤ (lin t u J.cvA J.cvB).s2 J.P :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  rw [← lin_s2 J.cvA J.cvB J.P J.bdd_A J.bdd_B κ₁.two_le_K J.two_le_b, ← lin_Dn J.cvA J.cvB J.P J.bdd_A J.bdd_B]
  exact ⟨h3, by linarith⟩

/-- The largest possible true variance of the difference: the minimum of `(s₁+s₂)²`, `m·d` and
`s₁²+s₂²-m(d₁+d₂-d)+2√((md₁-s₁²)(md₂-s₂²))`. The arguments are the factor `m = 1+μ_{K,b}`, the
true variances `s₁² s₂²` of the two learners, their within-fold variances `d₁ d₂`, and the
within-fold variance `d` of the difference (`d₁+d₂-d = 2𝖣₁₂`). -/
noncomputable def cap (m s₁ s₂ d₁ d₂ d : ℝ) : ℝ :=
  min ((√s₁ + √s₂) ^ 2) (min (m * d) (s₁ + s₂ - m * (d₁ + d₂ - d) + 2 * (√(m * d₁ - s₁) * √(m * d₂ - s₂))))

/-- The value of `cap` for a pair of runs. -/
noncomputable def capOf : ℝ :=
  cap (1 + mu κ₁.K J.b) (J.cvA.s2 J.P) (J.cvB.s2 J.P) (J.cvA.Dn J.P) (J.cvB.Dn J.P) (J.diff.Dn J.P)

lemma abs_le_sqrt_mul {a c p : ℝ} (ha : 0 ≤ a) (h : p ^ 2 ≤ a * c) : |p| ≤ √a * √c := by
  rw [← Real.sqrt_mul ha]
  exact Real.abs_le_sqrt h

theorem s2_le_cap (h : Symm J) : J.diff.s2 J.P ≤ capOf J := by
  have e1 : J.diff.s2 J.P = J.cvA.s2 J.P + J.cvB.s2 J.P - 2 * Sxy J.cvA J.cvB J.P :=
    s2_sub J.cvA J.cvB J.P J.bdd_A J.bdd_B κ₁.two_le_K J.two_le_b
  have e2 : J.diff.Dn J.P = J.cvA.Dn J.P + J.cvB.Dn J.P - 2 * Dxy J.cvA J.cvB J.P := Dn_sub J.cvA J.cvB J.bdd_A J.bdd_B J.P
  obtain ⟨a1, a2, a3⟩ := quad_det fun t u => (pair_matrix J h t u).1
  obtain ⟨b1, b2, b3⟩ := quad_det (a := (1 + mu κ₁.K J.b) * J.cvA.Dn J.P - J.cvA.s2 J.P)
    (c := (1 + mu κ₁.K J.b) * J.cvB.Dn J.P - J.cvB.s2 J.P)
    (p := (1 + mu κ₁.K J.b) * Dxy J.cvA J.cvB J.P - Sxy J.cvA J.cvB J.P) fun t u => by
      have := (pair_matrix J h t u).2; nlinarith
  have c1 := (abs_le.1 (abs_le_sqrt_mul a1 a3)).1
  have c2 := (abs_le.1 (abs_le_sqrt_mul b1 b3)).2
  unfold capOf cap
  refine le_min ?_ (le_min (sym_diff J h).2 ?_)
  · have s1 := Real.sq_sqrt a1
    have s2 := Real.sq_sqrt a2
    rw [e1]; nlinarith
  · rw [e1, e2]; nlinarith

lemma capOf_le_table : capOf J ≤ (1 + mu κ₁.K J.b) * J.diff.Dn J.P := (min_le_right _ _).trans (min_le_left _ _)
lemma capOf_le_sum : capOf J ≤ (√(J.cvA.s2 J.P) + √(J.cvB.s2 J.P)) ^ 2 := min_le_left _ _

theorem own_right {d ρ : ℝ} (hd : 0 < d) (h1 : J.cvA.s2 J.P = d) (h2 : J.cvB.s2 J.P = d) (h3 : J.cvA.Dn J.P = d)
    (h4 : J.cvB.Dn J.P = d) (hρ : lossCorr J.cvA J.cvB J.P = ρ) (hρ1 : ρ < 1) :
    J.diff.Dn J.P = 2 * (1 - ρ) * d ∧ J.diff.s2 J.P ≤ 2 / (1 - ρ) * J.diff.Dn J.P := by
  have e1 : J.diff.s2 J.P = J.cvA.s2 J.P + J.cvB.s2 J.P - 2 * Sxy J.cvA J.cvB J.P :=
    s2_sub J.cvA J.cvB J.P J.bdd_A J.bdd_B κ₁.two_le_K J.two_le_b
  have e2 : J.diff.Dn J.P = J.cvA.Dn J.P + J.cvB.Dn J.P - 2 * Dxy J.cvA J.cvB J.P := Dn_sub J.cvA J.cvB J.bdd_A J.bdd_B J.P
  have e3 : Dxy J.cvA J.cvB J.P = ρ * d := by
    unfold lossCorr at hρ
    rw [h3, h4, Real.sqrt_mul_self hd.le, div_eq_iff hd.ne'] at hρ
    exact hρ
  have q : ∀ t u : ℝ, 0 ≤ t ^ 2 * J.cvA.s2 J.P + 2 * t * u * Sxy J.cvA J.cvB J.P + u ^ 2 * J.cvB.s2 J.P := fun t u => by
    rw [← lin_s2 J.cvA J.cvB J.P J.bdd_A J.bdd_B κ₁.two_le_K J.two_le_b]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h5 := q 1 1
  have e4 : J.diff.Dn J.P = 2 * (1 - ρ) * d := by rw [e2, e3, h3, h4]; ring
  refine ⟨e4, ?_⟩
  have h6 : (0 : ℝ) < 1 - ρ := by linarith
  rw [e4, e1, h1, h2]
  rw [h1, h2] at h5
  have : 2 / (1 - ρ) * (2 * (1 - ρ) * d) = 4 * d := by field_simp; ring
  rw [this]; linarith
end

lemma le_sq_sqrt (a : ℝ) : a ≤ √a ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [Real.sq_sqrt h]
  · exact h.trans (sq_nonneg _)

lemma sq_sqrt_max (a : ℝ) : √a ^ 2 = max a 0 := by
  rcases le_total 0 a with h | h
  · rw [Real.sq_sqrt h, max_eq_left h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]; norm_num

lemma sqrt_near {a a' p : ℝ} (h : |a' - a| ≤ p) : √a' ≤ √a + √p ∧ √a ≤ √a' + √p := by
  have hp : 0 ≤ p := (abs_nonneg _).trans h
  have h1 := abs_le.1 h
  have h2 := Real.sq_sqrt hp
  have k1 := le_sq_sqrt a
  have k2 := le_sq_sqrt a'
  have n1 := Real.sqrt_nonneg a
  have n2 := Real.sqrt_nonneg a'
  have n3 := Real.sqrt_nonneg p
  exact ⟨Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg n1 n3]⟩,
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg n2 n3]⟩⟩

lemma sqrt_mul_near {a c a' c' p q G : ℝ} (ha : √a ≤ G) (hc : √c ≤ G) (hp : |a' - a| ≤ p) (hq : |c' - c| ≤ q) :
    |√a' * √c' - √a * √c| ≤ G * (√p + √q) + (p + q) / 2 := by
  obtain ⟨a1, a2⟩ := sqrt_near hp
  obtain ⟨c1, c2⟩ := sqrt_near hq
  have hp0 : 0 ≤ p := (abs_nonneg _).trans hp
  have hq0 : 0 ≤ q := (abs_nonneg _).trans hq
  have sp := Real.sq_sqrt hp0
  have sq' := Real.sq_sqrt hq0
  have n1 := Real.sqrt_nonneg a
  have n2 := Real.sqrt_nonneg c
  have n1' := Real.sqrt_nonneg a'
  have n2' := Real.sqrt_nonneg c'
  have np := Real.sqrt_nonneg p
  have nq := Real.sqrt_nonneg q
  have am : √p * √q ≤ (p + q) / 2 := by nlinarith [sq_nonneg (√p - √q)]
  have g1 : √a * √q ≤ G * √q := mul_le_mul_of_nonneg_right ha nq
  have g2 : √c * √p ≤ G * √p := mul_le_mul_of_nonneg_right hc np
  have u1 : √a' * √c' ≤ (√a + √p) * (√c + √q) := mul_le_mul a1 c1 n2' (by positivity)
  have u2 : √a * √c ≤ √a * √c' + √a * √q := by nlinarith [mul_le_mul_of_nonneg_left c2 n1]
  have u3 : √a * √c' ≤ √a' * √c' + √p * √c' := by nlinarith [mul_le_mul_of_nonneg_right a2 n2']
  have u4 : √p * √c' ≤ √p * √c + √p * √q := by nlinarith [mul_le_mul_of_nonneg_left c1 np]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma sqrt_le_lin {θ p : ℝ} (hθ : 0 < θ) (hp : 0 ≤ p) : √p ≤ θ + p / θ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : (θ + p / θ) ^ 2 = θ ^ 2 + 2 * p + (p / θ) ^ 2 := by field_simp; ring
  rw [e]; nlinarith [sq_nonneg θ, sq_nonneg (p / θ)]

lemma cap_close {m s₁ s₂ d₁ d₂ d s₁' s₂' d₁' d₂' d' G θ p₁ p₂ p : ℝ} (hm : 0 ≤ m) (h1 : √s₁ ≤ G) (h2 : √s₂ ≤ G)
    (h3 : √(m * d₁ - s₁) ≤ G) (h4 : √(m * d₂ - s₂) ≤ G) (hθ : 0 < θ) (hp₁ : m * |d₁' - d₁| + |s₁' - s₁| ≤ p₁)
    (hp₂ : m * |d₂' - d₂| + |s₂' - s₂| ≤ p₂) (hp : m * |d' - d| ≤ p) :
    |cap m s₁' s₂' d₁' d₂' d' - cap m s₁ s₂ d₁ d₂ d| ≤ 4 * G * θ + (2 + 2 * G / θ) * (p₁ + p₂) + p := by
  have hG : 0 ≤ G := (Real.sqrt_nonneg _).trans h1
  have r1 : 0 ≤ m * |d₁' - d₁| := by positivity
  have r2 : 0 ≤ m * |d₂' - d₂| := by positivity
  have r3 : 0 ≤ m * |d' - d| := by positivity
  have t1 := abs_nonneg (s₁' - s₁)
  have t2 := abs_nonneg (s₂' - s₂)
  have q1 : 0 ≤ p₁ := by linarith
  have q2 : 0 ≤ p₂ := by linarith
  have q3 : 0 ≤ p := by linarith
  have w1 := sqrt_le_lin hθ q1
  have w2 := sqrt_le_lin hθ q2
  have w3 : G * (√p₁ + √p₂) ≤ 2 * G * θ + G / θ * (p₁ + p₂) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add w1 w2) hG).trans (le_of_eq ?_); ring
  have e0 : 4 * G * θ + (2 + 2 * G / θ) * (p₁ + p₂) = 2 * (2 * G * θ + G / θ * (p₁ + p₂)) + 2 * (p₁ + p₂) := by ring
  have md : ∀ y y' : ℝ, |m * y' - m * y| = m * |y' - y| := fun y y' => by rw [← mul_sub, abs_mul, abs_of_nonneg hm]
  have f1 : |(√s₁' + √s₂') ^ 2 - (√s₁ + √s₂) ^ 2| ≤ 4 * G * θ + (2 + 2 * G / θ) * (p₁ + p₂) := by
    have k1 : |√s₁' ^ 2 - √s₁ ^ 2| ≤ p₁ := by
      rw [sq_sqrt_max, sq_sqrt_max]; exact (abs_max_sub_max_le_abs _ _ _).trans (by linarith)
    have k2 : |√s₂' ^ 2 - √s₂ ^ 2| ≤ p₂ := by
      rw [sq_sqrt_max, sq_sqrt_max]; exact (abs_max_sub_max_le_abs _ _ _).trans (by linarith)
    have k3 := sqrt_mul_near h1 h2 (show |s₁' - s₁| ≤ p₁ by linarith) (show |s₂' - s₂| ≤ p₂ by linarith)
    have l1 := abs_le.1 k1
    have l2 := abs_le.1 k2
    have l3 := abs_le.1 k3
    rw [e0]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have f2 : |m * d' - m * d| ≤ p := by rw [md]; exact hp
  have f3 : |(s₁' + s₂' - m * (d₁' + d₂' - d') + 2 * (√(m * d₁' - s₁') * √(m * d₂' - s₂')))
      - (s₁ + s₂ - m * (d₁ + d₂ - d) + 2 * (√(m * d₁ - s₁) * √(m * d₂ - s₂)))|
      ≤ 4 * G * θ + (2 + 2 * G / θ) * (p₁ + p₂) + p := by
    have m1 := md d₁ d₁'
    have m2 := md d₂ d₂'
    have j1 : |(m * d₁' - s₁') - (m * d₁ - s₁)| ≤ p₁ := by
      have e : (m * d₁' - s₁') - (m * d₁ - s₁) = (m * d₁' - m * d₁) - (s₁' - s₁) := by ring
      rw [e]; exact (abs_sub _ _).trans (by rw [m1]; exact hp₁)
    have j2 : |(m * d₂' - s₂') - (m * d₂ - s₂)| ≤ p₂ := by
      have e : (m * d₂' - s₂') - (m * d₂ - s₂) = (m * d₂' - m * d₂) - (s₂' - s₂) := by ring
      rw [e]; exact (abs_sub _ _).trans (by rw [m2]; exact hp₂)
    have l1 := abs_le.1 j1
    have l2 := abs_le.1 j2
    have l3 := abs_le.1 (sqrt_mul_near h3 h4 j1 j2)
    have l4 := abs_le.1 f2
    rw [e0]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have big : 0 ≤ 4 * G * θ + (2 + 2 * G / θ) * (p₁ + p₂) := (abs_nonneg _).trans f1
  unfold cap
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (f1.trans (by linarith)) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (f2.trans (by linarith)) f3)

end PubRecord
