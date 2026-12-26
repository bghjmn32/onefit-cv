import OpenInterp.RefI
/-! # Choice of the constants

For every number of folds `K ≥ 3`, fold size `b ≥ 1` and common multiplier `s₀ > 0` there are constants that satisfy `Valid`
and `(★)`, whose factor `C / D` is as close as desired to its largest value `ratioS K b s₀` and whose conditional variance
`s²` is as close as desired to `(D + C) / n`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

namespace CovC
section Inequality
variable {K b : ℕ} {s : ℝ}

lemma GI_pos (hs : 0 < s) : 0 < GI K b s := by
  have h1 := Real.sinh_pos_iff.2 hs
  have h2 := Real.cosh_pos s
  have h3 := Real.cosh_pos (2 * s)
  unfold GI; positivity

/-- The inequality behind the choice: in the variables `y = sinh² s`, `u = cosh^m 2s`, `v = cosh^{m-1} 2s`. -/
lemma key_ineq {m b y u v : ℝ} (hb : 0 < b) (hm : b ≤ m) (hy : 0 < y) (hv : 0 < v) (hu : u = (1 + 2 * y) * v)
    (hB : 1 + m * (2 * y) ≤ u) :
    (m + b) * (y * (u + 1) / 2) < 2 * ((1 + y) * (u - 1) / 2 + m * (y * (1 + y) * v) + (b - 1) * (y * (u - 1)) / 2) := by
  have h1 : 0 < b * y := mul_pos hb hy
  have h2 : b * y ≤ m * y := mul_le_mul_of_nonneg_right hm hy.le
  have h3 : 0 ≤ u - 1 := by nlinarith
  have h4 : 0 ≤ b * y * (u - 1) := mul_nonneg h1.le h3
  have h5 : 0 ≤ m * y * (u - 1) := mul_nonneg (h1.le.trans h2) h3
  have h6 : 0 < m * y * v := mul_pos (h1.trans_le h2) hv
  have e : 2 * ((1 + y) * (u - 1) / 2 + m * (y * (1 + y) * v) + (b - 1) * (y * (u - 1)) / 2) - (m + b) * (y * (u + 1) / 2)
      = (u - 1) + b * y * (u - 1) / 2 - b * y + m * y * (u - 1) / 2 + m * y * v := by
    rw [hu]; ring
  nlinarith

lemma cosh_two_eq (s : ℝ) : Real.cosh (2 * s) = 1 + 2 * Real.sinh s ^ 2 := by
  rw [Real.cosh_two_mul, Real.cosh_sq]; ring

/-- `L Γ_n < 2 χ_n`. -/
lemma GI_lt_XI (hK : 3 ≤ K) (hb : 1 ≤ b) (hs : 0 < s) : Lr K b * GI K b s < 2 * XI K b s := by
  have hm : 1 ≤ (K - 2) * b := Nat.mul_pos (by omega) (by omega)
  have hmb : b ≤ (K - 2) * b := Nat.le_mul_of_pos_left _ (by omega)
  have Lm : Lr K b = mr K b + b := by
    unfold Lr mr
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
    simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]; push_cast; ring
  have hmb' : (b : ℝ) ≤ mr K b := by unfold mr; exact_mod_cast hmb
  have hy : 0 < Real.sinh s ^ 2 := by have := Real.sinh_pos_iff.2 hs; positivity
  have hv : 0 < Real.cosh (2 * s) ^ ((K - 2) * b - 1) := pow_pos (Real.cosh_pos _) _
  have hu : Real.cosh (2 * s) ^ ((K - 2) * b) = (1 + 2 * Real.sinh s ^ 2) * Real.cosh (2 * s) ^ ((K - 2) * b - 1) := by
    rw [← cosh_two_eq, ← pow_succ', Nat.sub_add_cancel hm]
  have hB : 1 + mr K b * (2 * Real.sinh s ^ 2) ≤ Real.cosh (2 * s) ^ ((K - 2) * b) := by
    rw [cosh_two_eq]
    exact one_add_mul_le_pow (by linarith) _
  have key := key_ineq (by exact_mod_cast hb : (0 : ℝ) < b) hmb' hy hv hu hB
  have hc : 0 < Real.cosh s ^ (2 * b - 2) := pow_pos (Real.cosh_pos _) _
  have ec : Real.cosh s ^ (2 * b) = Real.cosh s ^ (2 * b - 2) * (1 + Real.sinh s ^ 2) := by
    rw [add_comm, ← Real.cosh_sq, ← pow_add, Nat.sub_add_cancel (by omega)]
  have h := mul_lt_mul_of_pos_left key hc
  unfold GI XI
  rw [Lm, ec]
  linarith

lemma XI_pos (hK : 3 ≤ K) (hb : 1 ≤ b) (hs : 0 < s) : 0 < XI K b s := by
  have h1 := GI_lt_XI hK hb hs
  have h2 := mul_pos (Lr_pos (by omega : 2 ≤ K) hb) (GI_pos (K := K) (b := b) hs)
  linarith

/-- The right-hand side of `(★)` divided by `θ²`. -/
noncomputable def PI (K b : ℕ) (s g : ℝ) : ℝ :=
  GI K b s - 2 * g * XI K b s / Lr K b - g ^ 2 * (VI K b s - CI K b s) / Lr K b ^ 2

/-- A share `g` of the common shift for which `(★)` holds with little independent noise: `x = σ₀² / θ²` is as small as desired. -/
lemma exists_shareI (hK : 3 ≤ K) (hb : 1 ≤ b) (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g x : ℝ, 0 < g ∧ g < 1 ∧ 0 < x ∧ x < δ ∧ x * (2 * g + g ^ 2 / ((K : ℝ) - 1)) / Lr K b = PI K b s g := by
  have hL := Lr_pos (by omega : 2 ≤ K) hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have G0 := GI_pos (K := K) (b := b) hs
  have X0 := XI_pos hK hb hs
  have GX := GI_lt_XI hK hb hs
  have V0 : 0 ≤ VI K b s - CI K b s := by linarith [CI_le_VI (b := b) (by omega : 2 ≤ K) s]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (VI K b s - CI K b s) / Lr K b ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * XI K b s / Lr K b := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have a0 : 0 < a := by rw [ha]; positivity
  have aG : GI K b s < a := by rw [ha, lt_div_iff₀ hL]; linarith
  have eP : ∀ g, PI K b s g = GI K b s - g * a - g ^ 2 * q := fun g => by unfold PI; rw [hq, ha]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = GI K b s / (2 * (a + q)) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (GI K b s / 2) (δ * m / Lr K b) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min (by positivity) (by positivity)
  have t1 : t ≤ GI K b s / 2 := by rw [ht]; exact min_le_left _ _
  have t2 : t * Lr K b ≤ δ * m := by
    have : t ≤ δ * m / Lr K b := by rw [ht]; exact min_le_right _ _
    rwa [le_div_iff₀ hL] at this
  have cP : ContinuousOn (PI K b s) (Set.Icc 0 1) := by
    have : PI K b s = fun g => GI K b s - g * a - g ^ 2 * q := funext eP
    rw [this]; fun_prop
  obtain ⟨g, ⟨hg0, hg1⟩, hg⟩ := intermediate_value_Icc' zero_le_one cP (show t ∈ Set.Icc (PI K b s 1) (PI K b s 0) by
    rw [eP, eP]; constructor <;> nlinarith)
  rw [eP] at hg
  have g0 : 0 < g := by
    refine lt_of_le_of_ne hg0 fun e => ?_
    rw [← e] at hg; nlinarith
  have g1 : g < 1 := by
    refine lt_of_le_of_ne hg1 fun e => ?_
    rw [e] at hg; nlinarith
  have gm : m ≤ g := by
    rw [hm, div_le_iff₀ (by positivity)]
    have : g ^ 2 * q ≤ g * q := mul_le_mul_of_nonneg_right (by nlinarith) q0
    nlinarith
  have den : 0 < 2 * g + g ^ 2 / ((K : ℝ) - 1) := by positivity
  refine ⟨g, t * Lr K b / (2 * g + g ^ 2 / ((K : ℝ) - 1)), g0, g1, by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ den]
    have h1 : 0 < δ * (g ^ 2 / ((K : ℝ) - 1)) := by positivity
    have h2 : δ * m ≤ δ * g := mul_le_mul_of_nonneg_left gm hδ.le
    have h3 : 0 < δ * g := mul_pos hδ g0
    calc t * Lr K b ≤ δ * g := t2.trans h2
      _ < δ * (2 * g + g ^ 2 / ((K : ℝ) - 1)) := by rw [mul_add]; linarith
  · rw [div_mul_cancel₀ _ den.ne', mul_div_cancel_right₀ _ hL.ne', eP, hg]

end Inequality

/-! ## The constants -/

section Constants
variable {K b : ℕ}

/-- `T₁ = s (1 + L sinh² s) / (sinh s cosh s)`. -/
noncomputable def T1 (K b : ℕ) (s : ℝ) : ℝ := s * (1 + Lr K b * Real.sinh s ^ 2) / (Real.sinh s * Real.cosh s)
/-- `λ₀ = (1 - g) / (1 + (T₁ - 1) g)`. -/
noncomputable def lamOf (K b : ℕ) (s g : ℝ) : ℝ := (1 - g) / (1 + (T1 K b s - 1) * g)
/-- `θ = λ₀ / (sinh s cosh^{L-1} s)`. -/
noncomputable def theOf (K b : ℕ) (s g : ℝ) : ℝ := lamOf K b s g / (Real.sinh s * Real.cosh s ^ ((K - 1) * b - 1))
/-- The constants with multiplier `s`, share `g₁ = g`, independent noise `σ₀² = θ² x` and spread `τ` of the location. -/
noncomputable def prmC (K b : ℕ) (s g x τ : ℝ) : IPrm :=
  ⟨(1 - lamOf K b s g) / (Lr K b * s), theOf K b s g, s, theOf K b s g * √x, τ⟩

lemma tone_pos {s : ℝ} (hs : 0 < s) : 0 < T1 K b s := by
  have h1 := Real.sinh_pos_iff.2 hs
  have h2 := Real.cosh_pos s
  have h3 : 0 ≤ Lr K b := by unfold Lr; positivity
  unfold T1; positivity

lemma lamOf_mem {s g : ℝ} (hs : 0 < s) (g0 : 0 < g) (g1 : g < 1) : 0 < lamOf K b s g ∧ lamOf K b s g < 1 := by
  have h := mul_pos (tone_pos (K := K) (b := b) hs) g0
  have d : 0 < 1 + (T1 K b s - 1) * g := by linarith
  unfold lamOf
  exact ⟨div_pos (by linarith) d, by rw [div_lt_one d]; linarith⟩

lemma prmC_lam0 {s g x τ : ℝ} (hs : 0 < s) : (prmC K b s g x τ).lam0 K b = lamOf K b s g := by
  have h1 := Real.sinh_pos_iff.2 hs
  have h2 := Real.cosh_pos s
  show theOf K b s g * (Real.sinh s * Real.cosh s ^ ((K - 1) * b - 1)) = _
  unfold theOf
  exact div_mul_cancel₀ _ (by positivity)

lemma prmC_g1 (hK : 3 ≤ K) (hb : 1 ≤ b) {s g x τ : ℝ} (hs : 0 < s) (g0 : 0 < g) (g1 : g < 1) :
    (prmC K b s g x τ).g1 K b = g := by
  have h1 := Real.sinh_pos_iff.2 hs
  have h2 := Real.cosh_pos s
  have hL := Lr_pos (by omega : 2 ≤ K) hb
  have hT := tone_pos (K := K) (b := b) hs
  have hL2 : 2 ≤ (K - 1) * b := (by omega : 2 ≤ K - 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have d : 0 < 1 + (T1 K b s - 1) * g := by linarith [mul_pos hT g0]
  have d' := d.ne'
  have e0 : 1 - lamOf K b s g = T1 K b s * g / (1 + (T1 K b s - 1) * g) := by
    unfold lamOf; rw [eq_div_iff d', sub_mul, div_mul_cancel₀ _ d']; ring
  have e1 : (1 - lamOf K b s g) / (Lr K b * s) * Lr K b = T1 K b s * g / ((1 + (T1 K b s - 1) * g) * s) := by
    rw [e0]; field_simp
  have e2 : theOf K b s g * (Real.cosh s ^ ((K - 1) * b - 2) * (1 + Lr K b * Real.sinh s ^ 2))
      = (1 - g) * T1 K b s / ((1 + (T1 K b s - 1) * g) * s) := by
    have e3 : Real.cosh s ^ ((K - 1) * b - 1) = Real.cosh s ^ ((K - 1) * b - 2) * Real.cosh s := by
      rw [← pow_succ]; congr 1; omega
    have e4 : 1 + Lr K b * Real.sinh s ^ 2 = T1 K b s * (Real.sinh s * Real.cosh s) / s := by
      unfold T1; field_simp
    unfold theOf lamOf
    rw [e3, e4]
    field_simp
  show (1 - lamOf K b s g) / (Lr K b * s) * Lr K b / ((1 - lamOf K b s g) / (Lr K b * s) * Lr K b
    + theOf K b s g * (Real.cosh s ^ ((K - 1) * b - 2) * (1 + Lr K b * Real.sinh s ^ 2))) = g
  have e5 : T1 K b s * g / ((1 + (T1 K b s - 1) * g) * s) + (1 - g) * T1 K b s / ((1 + (T1 K b s - 1) * g) * s)
      = T1 K b s / ((1 + (T1 K b s - 1) * g) * s) := by rw [← add_div]; congr 1; ring
  rw [e1, e2, e5, div_div_div_cancel_right₀ (mul_pos d hs).ne', mul_div_cancel_left₀ _ hT.ne']

lemma theOf_pos {s g : ℝ} (hs : 0 < s) (g0 : 0 < g) (g1 : g < 1) : 0 < theOf K b s g := by
  have h1 := Real.sinh_pos_iff.2 hs
  have h2 := Real.cosh_pos s
  have h3 := (lamOf_mem (K := K) (b := b) hs g0 g1).1
  unfold theOf; positivity

lemma prmC_valid (hK : 3 ≤ K) (hb : 1 ≤ b) {s g x τ : ℝ} (hs : 0 < s) (g0 : 0 < g) (g1 : g < 1) (x0 : 0 < x) (t0 : 0 < τ) :
    (prmC K b s g x τ).Valid K b := by
  have hL := Lr_pos (by omega : 2 ≤ K) hb
  have h3 := lamOf_mem (K := K) (b := b) hs g0 g1
  have h4 := theOf_pos (K := K) (b := b) hs g0 g1
  exact
    { A_pos := div_pos (by linarith) (mul_pos hL hs)
      θ_pos := h4
      s₀_pos := hs
      σ₀_pos := mul_pos h4 (Real.sqrt_pos.2 x0)
      τH_pos := t0
      norm := by
        rw [prmC_lam0 hs]
        show (1 - lamOf K b s g) / (Lr K b * s) * Lr K b * s + _ = 1
        field_simp
        ring }

end Constants
end CovC

open CovC

/-- **Choice of the constants.** -/
theorem exists_prmI {K b : ℕ} (hK : 3 ≤ K) (hb : 1 ≤ b) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ π : IPrm, π.s₀ = s ∧ π.Valid K b ∧ π.StarEq K b ∧ |π.C K b / π.D K b - ratioS K b s| ≤ δ ∧
      (1 - δ) * ((π.D K b + π.C K b) / ((K : ℝ) * b)) ≤ π.ss K b := by
  have hL := Lr_pos (by omega : 2 ≤ K) hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hL1 : (K - 1) * b ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
  have G0 := GI_pos (K := K) (b := b) hs
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (Real.cosh (2 * s) ^ ((K - 1) * b) - 1) / 2 := ⟨_, rfl⟩
  have E0 : 0 < E := by
    have : 1 < Real.cosh (2 * s) ^ ((K - 1) * b) := one_lt_pow₀ (Real.one_lt_cosh.2 (by positivity)) hL1
    rw [hE]; linarith
  have rE : ratioS K b s = Lr K b * GI K b s / E := by
    rw [hE]; unfold ratioS GI
    have : Real.cosh (2 * s) ^ ((K - 1) * b) - 1 ≠ 0 := by rw [hE] at E0; linarith
    field_simp
  obtain ⟨g, x, g0, g1, x0, hx, hstar⟩ := exists_shareI hK hb hs (δ := δ * E ^ 2 / (Lr K b * GI K b s)) (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = theOf K b s g := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact theOf_pos hs g0 g1
  have s2 : (θ * √x) ^ 2 = θ ^ 2 * x := by rw [mul_pow, Real.sq_sqrt x0.le]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = θ ^ 2 * (x + E) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((1 - g) * (θ ^ 2 * x) + θ ^ 2 * (E + Lr K b * GI K b s - g * XI K b s)) / (K * b) := ⟨_, rfl⟩
  obtain ⟨τ, t0, _, t2⟩ := exists_tau (c := 1 - g) (D' := D / (K * b))
    (β₀ := g ^ 2 * (θ ^ 2 * x) / Lr K b + (g * θ / Lr K b) ^ 2 * VI K b s) (w := w)
    (e := δ * ((D + θ ^ 2 * (Lr K b * GI K b s)) / (K * b))) (by linarith) (by positivity)
  obtain ⟨π, hπ⟩ : ∃ π : IPrm, π = prmC K b s g x τ := ⟨_, rfl⟩
  have vg : π.g1 K b = g := by rw [hπ]; exact prmC_g1 hK hb hs g0 g1
  have vs : π.s₀ = s := by rw [hπ]; rfl
  have vθ : π.θ = θ := by rw [hπ, hθ]; rfl
  have vσ : π.σ₀ ^ 2 = θ ^ 2 * x := by rw [← s2, hπ, hθ]; rfl
  have vτ : π.τH = τ := by rw [hπ]; rfl
  have vE : π.En K b = E := by rw [hE, ← vs]; rfl
  have vD : π.D K b = D := by unfold IPrm.D; rw [vσ, vθ, vE, hD]; ring
  have vC : π.C K b = θ ^ 2 * (Lr K b * GI K b s) := by rw [← vθ, ← vs]; rfl
  refine ⟨π, vs, by rw [hπ]; exact prmC_valid hK hb hs g0 g1 x0 t0, ?_, ?_, ?_⟩
  · unfold IPrm.StarEq
    rw [vg, vσ, vθ, vs]
    unfold PI at hstar
    rw [← hstar]; ring
  · have e : π.C K b / π.D K b - ratioS K b s = -(Lr K b * GI K b s * x / ((x + E) * E)) := by
      rw [vC, vD, rE, hD]; field_simp; ring
    rw [e, abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hx
    nlinarith [mul_pos hδ (mul_pos x0 E0)]
  · unfold IPrm.ss IPrm.vpi IPrm.bet
    rw [vg, vσ, vθ, vs, vE, vD, vC, vτ, ← hw]
    rw [add_assoc] at *
    linarith

end OpenInterp
