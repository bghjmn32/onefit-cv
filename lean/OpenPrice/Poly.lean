import OpenPrice.Defs
import OpenPrice.UniformPerturb
/-! # Constants, the statement of the limit theorem, and the closed form as a polynomial

With `p` noise features everything depends on the signs only through the `2^n` counts of sign patterns. Written in the
centred and scaled counts `v`, in `ε = p^{-1/2}` and in the normal numbers, the held-out residuals and the target are
`λ₀ - ε Y` and `λ₀² - 2 λ₀ ε X` with *polynomials* `Y`, `X`; nothing is divided by `ε`. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

/-! ## Constants -/

/-- The numbers that fix the training rule and the hard population. -/
structure Prm (h : ℕ) where
  κ : ℝ
  A : ℝ
  r₀ : ℝ
  σ₀ : ℝ
  τH : ℝ
  u : Fin h → ℝ

/-- Number of training points `L = (K-1) b`. -/
def Lr (K b : ℕ) : ℝ := (((K - 1) * b : ℕ) : ℝ)
/-- Number of training points shared by two models, `m = (K-2) b`. -/
def mr (K b : ℕ) : ℝ := (((K - 2) * b : ℕ) : ℝ)

namespace Prm
variable {h : ℕ} (π : Prm h) (K b : ℕ)

/-- `κ₁ = κ - A`. -/
def κ₁ : ℝ := π.κ - π.A
/-- `c̄ = A (2 - κ)`. -/
def cb : ℝ := π.A * (2 - π.κ)
/-- `λ₀ = r₀ (1 - c̄)`. -/
def lam0 : ℝ := π.r₀ * (1 - π.cb)
/-- `a_h = A κ₁ r₀`. -/
def ah : ℝ := π.A * π.κ₁ * π.r₀
/-- `a_w = κ₁ r₀ (2 - κ) (-1)^h q! / ∏ u_l` with `q = 2 h + 1`. -/
noncomputable def aw : ℝ := π.κ₁ * π.r₀ * (2 - π.κ) * (-1) ^ h * ((2 * h + 1).factorial : ℝ) / ∏ l, π.u l
/-- `D = σ₀² + a_w² C(L, q)`. -/
noncomputable def D : ℝ := π.σ₀ ^ 2 + π.aw ^ 2 * (((K - 1) * b).choose (2 * h + 1) : ℝ)
/-- `C = a_w² L C(m, q - 1)`. -/
noncomputable def C : ℝ := π.aw ^ 2 * (Lr K b * (((K - 2) * b).choose (2 * h) : ℝ))
/-- `β`: the common covariance of the held-out residuals. -/
noncomputable def β : ℝ := (1 - π.cb) ^ 2 * π.τH ^ 2 + π.aw ^ 2 * (((K - 2) * b).choose (2 * h) : ℝ)
  + π.ah ^ 2 * (2 * mr K b * (mr K b - 1) / Lr K b ^ 2)
  + π.σ₀ ^ 2 / b * (-2 * (π.cb / (K - 1)) * (1 + π.cb / (K - 1)) + (π.cb / (K - 1)) ^ 2 * K)
/-- `ϖ = (D + C - c̄ σ₀²) / n`. -/
noncomputable def ϖ : ℝ := (π.D K b + π.C K b - π.cb * π.σ₀ ^ 2) / (K * b)
/-- `γ = 1 - ϖ / (D/n + β)`. -/
noncomputable def γ : ℝ := 1 - π.ϖ K b / (π.D K b / (K * b) + π.β K b)
/-- `s² = (D + C)/n - ϖ² / (D/n + β)`. -/
noncomputable def s2 : ℝ := (π.D K b + π.C K b) / (K * b) - π.ϖ K b ^ 2 / (π.D K b / (K * b) + π.β K b)

/-- `t_l = L² / (r₀² (κ - 1) u_l)`. -/
noncomputable def tl (l : Fin h) : ℝ := Lr K b ^ 2 / (π.r₀ ^ 2 * (π.κ - 1) * π.u l)

/-- The constants of the dynamics for `p` noise features: `a₀ = κ₁ L / p`. -/
noncomputable def cst (p : ℕ) : Cst h := ⟨π.A, π.κ₁ * Lr K b / p, π.tl K b⟩

/-- The conditions on the constants; `star` is the calibration `(★)`. -/
structure Valid : Prop where
  κ_gt : 1 < π.κ
  κ_lt : π.κ < 2
  A_pos : 0 < π.A
  κ₁_pos : 0 < π.κ₁
  cb_lt : π.cb < 1
  r₀_pos : 0 < π.r₀
  σ₀_pos : 0 < π.σ₀
  τH_pos : 0 < π.τH
  u_pos : ∀ l, 0 < π.u l
  fac : ∀ t : ℝ, signPoly (((K - 1) * b : ℕ) : ℝ) t (2 * h + 1) = t * ∏ l, (t ^ 2 - π.u l)
  star : π.σ₀ ^ 2 * ((1 + π.cb / (K - 1)) ^ 2 - 1) / b
      + π.ah ^ 2 * (2 * (Lr K b * (Lr K b - 1) - mr K b * (mr K b - 1)) / Lr K b ^ 2)
    = π.aw ^ 2 * (((K - 2) * b).choose (2 * h) : ℝ)
  β_pos : 0 < π.β K b

end Prm

/-! ## The laws in the limit theorem -/

/-- `ε = p^{-1/2}`. -/
noncomputable def eps (p : ℕ) : ℝ := (√(p : ℝ))⁻¹

/-- Law of `(τ̂, g, ζ)`: a normal location with variance `τ_H²`, `n` standard normal numbers and `p × n` fair coins, all
independent. -/
noncomputable def drawLaw (K b p : ℕ) (τH : ℝ) : Measure (ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :=
  (gaussianReal 0 (Real.toNNReal (τH ^ 2))).prod
    ((stdG (Pt K b)).prod (Measure.pi fun _ : Fin p => Measure.pi fun _ : Pt K b => signCoin))

/-- Residuals before training: `r_i = r₀ - ε (τ̂ + σ₀ g_i)`. -/
noncomputable def res0 {K b h : ℕ} (π : Prm h) (p : ℕ) (τ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) : ℝ :=
  π.r₀ - eps p * (τ + π.σ₀ * g i)

/-- Held-out residuals and target as a function of `(τ̂, g, ζ)`. -/
noncomputable def hardMap {K b h : ℕ} (π : Prm h) (p : ℕ) (q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :
    (Pt K b → ℝ) × ℝ :=
  (fun i => resOut (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) i,
    riskBar (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) (π.r₀ - eps p * q.1) (eps p ^ 2 * π.σ₀ ^ 2))

/-- `J_p`: joint law of the held-out residuals and the target on the hard population, `τ̂ ~ N(0, τ_H²)`. -/
noncomputable def hardLaw (K b : ℕ) {h : ℕ} (π : Prm h) (p : ℕ) : Measure ((Pt K b → ℝ) × ℝ) :=
  (drawLaw K b p π.τH).map (hardMap π p)

/-- `Q_p`: law of `(λ₀ - ε (ϑ + √D g_i))_i` with `ϑ ~ N(0, β)`, which is exactly the law of the held-out residuals on the
easy population. -/
noncomputable def easyLaw (K b : ℕ) {h : ℕ} (π : Prm h) (p : ℕ) : Measure (Pt K b → ℝ) :=
  ((gaussianReal 0 (Real.toNNReal (π.β K b))).prod (stdG (Pt K b))).map
    fun q i => π.lam0 - eps p * (q.1 + √(π.D K b) * q.2 i)

/-- Predicted centre of the target given the table: `G(t) = λ₀² - 2 λ₀ γ (λ₀ - avg t)`. -/
noncomputable def centre (K b : ℕ) {h : ℕ} (π : Prm h) (t : Pt K b → ℝ) : ℝ :=
  π.lam0 ^ 2 - 2 * π.lam0 * π.γ K b * (π.lam0 - (∑ i, t i) / (K * b))

/-- Statement of the limit theorem `limit_tv`. -/
def LimitTV (K b : ℕ) {h : ℕ} (π : Prm h) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
    TVLe ((hardLaw K b π p).map Prod.fst) (easyLaw K b π p) η ∧
    TVLe (hardLaw K b π p) (gaussTarget (easyLaw K b π p) (centre K b π)
      (Real.toNNReal ((2 * π.lam0 * eps p) ^ 2 * π.s2 K b))) η

/-! ## Sign patterns -/

/-- A sign pattern on the `n` data points. -/
abbrev Typ (K b : ℕ) := Pt K b → Bool

/-- The vector of signs of a pattern. -/
def sv {K b : ℕ} (σ : Typ K b) (j : Pt K b) : ℝ := sg (σ j)

/-- Average over all patterns. -/
noncomputable def Av {K b : ℕ} (φ : Typ K b → ℝ) : ℝ := (∑ σ, φ σ) / (Fintype.card (Typ K b) : ℝ)

section Patterns
variable {K b : ℕ}

lemma sg_cases (t : Bool) : sg t = 1 ∨ sg t = -1 := by cases t <;> simp [sg]
lemma sg_sq (t : Bool) : sg t ^ 2 = 1 := by cases t <;> simp [sg]
lemma sg_inj {s t : Bool} (e : sg s = sg t) : s = t := by
  cases s <;> cases t <;> simp [sg] at e ⊢ <;> norm_num at e

lemma sv_inj {σ τ : Typ K b} (e : sv σ = sv τ) : σ = τ := funext fun j => sg_inj (congrFun e j)
lemma sv_sq (σ : Typ K b) (j : Pt K b) : sv σ j ^ 2 = 1 := sg_sq _

/-- The pattern of a vector of signs. -/
noncomputable def pat (s : Pt K b → ℝ) : Typ K b := fun j => decide (s j = 1)

lemma sv_pat {s : Pt K b → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) : sv (pat s) = s := by
  funext j
  unfold sv pat
  rcases hs j with e | e
  · simp [e, sg]
  · rw [e]; norm_num [sg]

lemma card_Typ_pos : (0 : ℝ) < Fintype.card (Typ K b) := by exact_mod_cast Fintype.card_pos

lemma Av_add (φ ψ : Typ K b → ℝ) : Av (fun σ => φ σ + ψ σ) = Av φ + Av ψ := by
  unfold Av; rw [Finset.sum_add_distrib, add_div]
lemma Av_mul_left (c : ℝ) (φ : Typ K b → ℝ) : Av (fun σ => c * φ σ) = c * Av φ := by
  unfold Av; rw [← Finset.mul_sum, mul_div_assoc]
lemma Av_mul_right (c : ℝ) (φ : Typ K b → ℝ) : Av (fun σ => φ σ * c) = Av φ * c := by
  simp only [mul_comm _ c, Av_mul_left]
lemma Av_sum {τ : Type*} (s : Finset τ) (φ : τ → Typ K b → ℝ) : Av (fun σ => ∑ t ∈ s, φ t σ) = ∑ t ∈ s, Av (φ t) := by
  unfold Av; rw [Finset.sum_comm, Finset.sum_div]
lemma Av_const (c : ℝ) : Av (fun _ : Typ K b => c) = c := by
  unfold Av
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc, mul_div_cancel₀ _ card_Typ_pos.ne']

/-- The monomial of a set of points. -/
def chi (E : Finset (Pt K b)) (σ : Typ K b) : ℝ := ∏ j ∈ E, sv σ j

lemma sum_sg : ∑ t : Bool, sg t = 0 := by simp [sg]

lemma Av_chi (E : Finset (Pt K b)) : Av (chi E) = if E = ∅ then 1 else 0 := by
  have e : ∀ σ : Typ K b, chi E σ = ∏ j, if j ∈ E then sg (σ j) else 1 := fun σ => by
    unfold chi sv; rw [Fintype.prod_ite_mem]
  have e2 : ∑ σ : Typ K b, chi E σ = ∏ j : Pt K b, ∑ t : Bool, (if j ∈ E then sg t else 1) := by
    simp only [e]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  unfold Av
  rw [e2]
  by_cases hE : E = ∅
  · subst hE
    simp
  · obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.1 hE
    have z : ∑ t : Bool, (if j ∈ E then sg t else 1) = 0 := by simp only [hj, ite_true]; exact sum_sg
    rw [Finset.prod_eq_zero (Finset.mem_univ j) z, ite_eq_right hE, zero_div]

lemma chi_mul (E F : Finset (Pt K b)) (σ : Typ K b) : chi E σ * chi F σ = chi (symmDiff E F) σ := by
  classical
  have e : ∀ (E : Finset (Pt K b)), chi E σ = ∏ j, if j ∈ E then sv σ j else 1 := fun E => by
    unfold chi; rw [Fintype.prod_ite_mem]
  rw [e, e, e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := sv_sq σ j
  by_cases h1 : j ∈ E <;> by_cases h2 : j ∈ F <;> simp [h1, h2, Finset.mem_symmDiff]
  rw [← pow_two, h]

lemma Av_chi_mul (E F : Finset (Pt K b)) : Av (fun σ => chi E σ * chi F σ) = if E = F then 1 else 0 := by
  simp only [chi_mul]
  have := Av_chi (symmDiff E F)
  rw [show (fun σ => chi (symmDiff E F) σ) = chi (symmDiff E F) from rfl, this]
  simp only [← Finset.bot_eq_empty, symmDiff_eq_bot]

lemma Av_sv_mul (i j : Pt K b) : Av (fun σ => sv σ i * sv σ j) = if i = j then 1 else 0 := by
  have := Av_chi_mul ({i} : Finset (Pt K b)) {j}
  simpa [chi] using this

/-- A function that ignores coordinate `i` is orthogonal to coordinate `i`. -/
lemma Av_flip (i : Pt K b) (φ : (Pt K b → ℝ) → ℝ) (hφ : ∀ s s', (∀ j, j ≠ i → s j = s' j) → φ s = φ s') :
    Av (fun σ : Typ K b => φ (sv σ) * sv σ i) = 0 := by
  have h : ∑ σ : Typ K b, φ (sv σ) * sv σ i = 0 := by
    refine Finset.sum_involution (fun σ _ => Function.update σ i (!σ i)) (fun σ _ => ?_) (fun σ _ _ he => ?_)
      (fun _ _ => Finset.mem_univ _) (fun σ _ => ?_)
    · rw [hφ (sv (Function.update σ i (!σ i))) (sv σ) fun j hj => by unfold sv; rw [Function.update_of_ne hj]]
      unfold sv
      rw [Function.update_self, sg_not]; ring
    · have := congrFun he i
      rw [Function.update_self] at this
      cases hσ : σ i <;> simp [hσ] at this
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
  unfold Av; rw [h, zero_div]

end Patterns

end OpenPrice
