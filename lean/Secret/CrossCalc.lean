import Secret.Basic
/-! # Families of random variables: moments bounded uniformly, and mean squares that vanish

`UB μ f`: every moment of `f p` is bounded by a constant that does not depend on the parameter
`p`. `SM μ 𝓕 f`: the mean square of `f p` is eventually as small as desired along the filter `𝓕`.
Rules: `UB` is stable under sums, products and powers; `SM` is stable under sums and under
multiplication by a family in `UB`. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace Secret

/-- Domination by two nonnegative functions with known integrals. -/
theorem lint_dom {A : Type*} [MeasurableSpace A] (μ : Measure A) {h f g : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (f0 : ∀ a, 0 ≤ f a) (g0 : ∀ a, 0 ≤ g a) {α β F G : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hle : ∀ a, h a ≤ α * f a + β * g a) (Hf : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal F)
    (Hg : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ ENNReal.ofReal G) : ∫⁻ a, ENNReal.ofReal (h a) ∂μ ≤ ENNReal.ofReal (α * F + β * G) := by
  have e : ∀ a, ENNReal.ofReal (α * f a + β * g a) = ENNReal.ofReal α * ENNReal.ofReal (f a) + ENNReal.ofReal β * ENNReal.ofReal (g a) := fun a => by
    rw [ENNReal.ofReal_add (mul_nonneg hα (f0 a)) (mul_nonneg hβ (g0 a)), ENNReal.ofReal_mul hα, ENNReal.ofReal_mul hβ]
  calc _ ≤ ∫⁻ a, (ENNReal.ofReal α * ENNReal.ofReal (f a) + ENNReal.ofReal β * ENNReal.ofReal (g a)) ∂μ :=
        lintegral_mono fun a => (ENNReal.ofReal_le_ofReal (hle a)).trans_eq (e a)
    _ = ENNReal.ofReal α * ∫⁻ a, ENNReal.ofReal (f a) ∂μ + ENNReal.ofReal β * ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
        rw [lintegral_add_left (hf.ennreal_ofReal.const_mul _), lintegral_const_mul _ hf.ennreal_ofReal, lintegral_const_mul _ hg.ennreal_ofReal]
    _ ≤ ENNReal.ofReal α * ENNReal.ofReal F + ENNReal.ofReal β * ENNReal.ofReal G := by gcongr
    _ = _ := by rw [ENNReal.ofReal_add (mul_nonneg hα hF) (mul_nonneg hβ hG), ENNReal.ofReal_mul hα, ENNReal.ofReal_mul hβ]

section Calc
variable {P : Type*} {Ω : P → Type*} [∀ p, MeasurableSpace (Ω p)] {μ : ∀ p, Measure (Ω p)} {𝓕 : Filter P} {f g h : ∀ p, Ω p → ℝ}

/-- Moments of every order bounded uniformly in the parameter. -/
def UB (μ : ∀ p, Measure (Ω p)) (f : ∀ p, Ω p → ℝ) : Prop :=
  (∀ p, Measurable (f p)) ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ p, ∫⁻ ω, ENNReal.ofReal (|f p ω| ^ m) ∂μ p ≤ ENNReal.ofReal C

/-- Mean square eventually as small as desired. -/
def SM (μ : ∀ p, Measure (Ω p)) (𝓕 : Filter P) (f : ∀ p, Ω p → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ p in 𝓕, ∫⁻ ω, ENNReal.ofReal (f p ω ^ 2) ∂μ p ≤ ENNReal.ofReal ρ

namespace UB

theorem get (hf : UB μ f) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∫⁻ ω, ENNReal.ofReal (|f p ω| ^ m) ∂μ p ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := hf.2 m
  exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

theorem dom (hf : UB μ f) (hg : UB μ g) (hh : ∀ p, Measurable (h p))
    (H : ∀ m : ℕ, ∃ (c : ℝ) (m₁ m₂ : ℕ), 0 ≤ c ∧ ∀ p ω, |h p ω| ^ m ≤ c * |f p ω| ^ m₁ + c * |g p ω| ^ m₂) : UB μ h := by
  refine ⟨hh, fun m => ?_⟩
  obtain ⟨c, m₁, m₂, hc, hle⟩ := H m
  obtain ⟨F, F0, hF⟩ := hf.get m₁
  obtain ⟨G, G0, hG⟩ := hg.get m₂
  exact ⟨c * F + c * G, fun p => lint_dom (μ p) ((hf.1 p).abs.pow_const _) ((hg.1 p).abs.pow_const _) (fun _ => by positivity)
    (fun _ => by positivity) hc hc F0 G0 (hle p) (hF p) (hG p)⟩

theorem add (hf : UB μ f) (hg : UB μ g) : UB μ fun p ω => f p ω + g p ω := by
  refine hf.dom hg (fun p => (hf.1 p).add (hg.1 p)) fun m => ⟨2 ^ m, m, m, by positivity, fun p ω => ?_⟩
  rw [← mul_add]
  have h1 : |f p ω + g p ω| ≤ 2 * max |f p ω| |g p ω| := (abs_add_le _ _).trans (by linarith [le_max_left |f p ω| |g p ω|, le_max_right |f p ω| |g p ω|])
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 m).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice |f p ω| |g p ω| with e | e <;> rw [e]
  · linarith [pow_nonneg (abs_nonneg (g p ω)) m]
  · linarith [pow_nonneg (abs_nonneg (f p ω)) m]

theorem mul (hf : UB μ f) (hg : UB μ g) : UB μ fun p ω => f p ω * g p ω := by
  refine hf.dom hg (fun p => (hf.1 p).mul (hg.1 p)) fun m => ⟨1, 2 * m, 2 * m, zero_le_one, fun p ω => ?_⟩
  rw [abs_mul, mul_pow, pow_mul', pow_mul']
  nlinarith [sq_nonneg (|f p ω| ^ m - |g p ω| ^ m), sq_nonneg (|f p ω| ^ m), sq_nonneg (|g p ω| ^ m)]

theorem mono (hf : UB μ f) (hh : ∀ p, Measurable (h p)) (H : ∀ p ω, |h p ω| ≤ |f p ω|) : UB μ h := by
  refine hf.dom hf hh fun m => ⟨1, m, m, zero_le_one, fun p ω => ?_⟩
  have := pow_le_pow_left₀ (abs_nonneg _) (H p ω) m
  linarith [pow_nonneg (abs_nonneg (f p ω)) m]

theorem congr (hf : UB μ f) (H : ∀ p ω, h p ω = f p ω) : UB μ h := by
  have e : h = f := funext fun p => funext (H p)
  rw [e]; exact hf

theorem scal [∀ p, IsProbabilityMeasure (μ p)] {s : P → ℝ} {c : ℝ} (hs : ∀ p, |s p| ≤ c) : UB μ fun p _ => s p := by
  refine ⟨fun p => measurable_const, fun m => ⟨c ^ m, fun p => ?_⟩⟩
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hs p) m)

theorem const [∀ p, IsProbabilityMeasure (μ p)] (c : ℝ) : UB μ fun _ _ => c := scal fun _ => le_refl |c|

theorem pow [∀ p, IsProbabilityMeasure (μ p)] (hf : UB μ f) (k : ℕ) : UB μ fun p ω => f p ω ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using const (μ := μ) 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem neg [∀ p, IsProbabilityMeasure (μ p)] (hf : UB μ f) : UB μ fun p ω => - f p ω :=
  hf.mono (fun p => (hf.1 p).neg) fun _p _ω => (abs_neg _).le

/-- Even moments suffice. -/
theorem of_even [∀ p, IsProbabilityMeasure (μ p)] (hf : ∀ p, Measurable (f p))
    (H : ∀ m : ℕ, ∃ C : ℝ, ∀ p, ∫⁻ ω, ENNReal.ofReal (f p ω ^ (2 * m)) ∂μ p ≤ ENNReal.ofReal C) : UB μ f := by
  refine ⟨hf, fun m => ?_⟩
  obtain ⟨C, hC⟩ := H m
  refine ⟨1 * 1 + 1 * max C 0, fun p => lint_dom (μ p) (f := fun _ => 1) (g := fun ω => f p ω ^ (2 * m)) measurable_const ((hf p).pow_const _)
    (fun _ => zero_le_one) (fun ω => (even_two_mul m).pow_nonneg _) zero_le_one zero_le_one zero_le_one (le_max_right _ _) (fun ω => ?_) ?_
    ((hC p).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))⟩
  · have e : f p ω ^ (2 * m) = (|f p ω| ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2, (even_two_mul m).pow_abs]
    rw [e]; nlinarith [sq_nonneg (|f p ω| ^ m - 1), pow_nonneg (abs_nonneg (f p ω)) m]
  · rw [lintegral_const, measure_univ, mul_one]

/-- Nonnegative variables: moments without absolute values suffice. -/
theorem of_nonneg (hf : ∀ p, Measurable (f p)) (f0 : ∀ p ω, 0 ≤ f p ω)
    (H : ∀ m : ℕ, ∃ C : ℝ, ∀ p, ∫⁻ ω, ENNReal.ofReal (f p ω ^ m) ∂μ p ≤ ENNReal.ofReal C) : UB μ f :=
  ⟨hf, fun m => by simpa only [abs_of_nonneg (f0 _ _)] using H m⟩

end UB

namespace SM

theorem congr (hf : SM μ 𝓕 f) (H : ∀ p ω, h p ω = f p ω) : SM μ 𝓕 h := by
  have e : h = f := funext fun p => funext (H p)
  rw [e]; exact hf

theorem add (hf : SM μ 𝓕 f) (hg : SM μ 𝓕 g) (mf : ∀ p, Measurable (f p)) (mg : ∀ p, Measurable (g p)) : SM μ 𝓕 fun p ω => f p ω + g p ω := by
  intro ρ hρ
  filter_upwards [hf (ρ / 4) (by positivity), hg (ρ / 4) (by positivity)] with p h1 h2
  refine (lint_dom (μ p) ((mf p).pow_const 2) ((mg p).pow_const 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (α := 2) (β := 2)
    (by norm_num) (by norm_num) (by positivity) (by positivity) (fun ω => ?_) h1 h2).trans (ENNReal.ofReal_le_ofReal (by linarith))
  nlinarith [sq_nonneg (f p ω - g p ω)]

/-- A small mean square times a family with bounded moments. -/
theorem mul_ub (hf : SM μ 𝓕 f) (uf : UB μ f) (ug : UB μ g) : SM μ 𝓕 fun p ω => f p ω * g p ω := by
  intro ρ hρ
  obtain ⟨C, C0, hC⟩ := ((uf.mul ug).mul ug).get 2
  set t : ℝ := (C + 1) / ρ with ht
  have t0 : 0 < t := by positivity
  filter_upwards [hf (ρ / (2 * t)) (by positivity)] with p h1
  refine (lint_dom (μ p) ((uf.1 p).pow_const 2) (((((uf.1 p).mul (ug.1 p)).mul (ug.1 p))).abs.pow_const 2) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (α := t) (β := 1 / (2 * t)) t0.le (by positivity) (by positivity) C0 (fun ω => ?_) h1 (hC p)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · rw [sq_abs]
    set a := f p ω
    set c := g p ω
    have e : t * a ^ 2 + 1 / (2 * t) * (a * c * c) ^ 2 - (a * c) ^ 2 = (1 / (2 * t)) * a ^ 2 * ((t - c ^ 2) ^ 2 + t ^ 2) := by
      field_simp; ring
    have : 0 ≤ (1 / (2 * t)) * a ^ 2 * ((t - c ^ 2) ^ 2 + t ^ 2) := by positivity
    show (a * c) ^ 2 ≤ t * a ^ 2 + 1 / (2 * t) * (a * c * c) ^ 2
    linarith
  · have e1 : t * (ρ / (2 * t)) = ρ / 2 := by field_simp
    have e2 : 1 / (2 * t) * C ≤ ρ / 2 := by
      rw [ht]
      have : 1 / (2 * ((C + 1) / ρ)) * C = ρ / 2 * (C / (C + 1)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    linarith

theorem ub_mul (hf : SM μ 𝓕 f) (uf : UB μ f) (ug : UB μ g) : SM μ 𝓕 fun p ω => g p ω * f p ω :=
  (hf.mul_ub uf ug).congr fun _ _ => mul_comm _ _

/-- A vanishing scalar times a family with bounded moments. -/
theorem of_scal {s : P → ℝ} (hs : Tendsto s 𝓕 (𝓝 0)) (uf : UB μ f) : SM μ 𝓕 fun p ω => s p * f p ω := by
  intro ρ hρ
  obtain ⟨C, C0, hC⟩ := uf.get 2
  have hs2 : Tendsto (fun p => s p ^ 2) 𝓕 (𝓝 0) := by simpa using hs.pow 2
  have h1 : ∀ᶠ p in 𝓕, s p ^ 2 < ρ / (C + 1) := hs2.eventually_lt_const (by positivity)
  filter_upwards [h1] with p h2
  refine (lint_dom (μ p) (h := fun ω => (s p * f p ω) ^ 2) ((uf.1 p).abs.pow_const 2) ((uf.1 p).abs.pow_const 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (α := s p ^ 2) (β := 0) (sq_nonneg _) le_rfl C0 C0 (fun ω => ?_) (hC p) (hC p)).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [sq_abs, mul_pow]; linarith
  · rw [zero_mul, add_zero]
    calc s p ^ 2 * C ≤ ρ / (C + 1) * C := mul_le_mul_of_nonneg_right h2.le C0
      _ = ρ * (C / (C + 1)) := by ring
      _ ≤ ρ := mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).2 (by linarith))

/-- A family whose mean square has a vanishing bound. -/
theorem of_bound {s : P → ℝ} (hs : Tendsto s 𝓕 (𝓝 0)) (H : ∀ p, ∫⁻ ω, ENNReal.ofReal (f p ω ^ 2) ∂μ p ≤ ENNReal.ofReal (s p)) : SM μ 𝓕 f := by
  intro ρ hρ
  filter_upwards [hs.eventually_lt_const hρ] with p h2
  exact (H p).trans (ENNReal.ofReal_le_ofReal h2.le)

/-- Powers of a family that is close to a constant. -/
theorem pow_sub [∀ p, IsProbabilityMeasure (μ p)] {q : ℝ} (hf : SM μ 𝓕 fun p ω => f p ω - q) (uf : UB μ f) (m : ℕ) :
    SM μ 𝓕 fun p ω => f p ω ^ m - q ^ m := by
  have u1 : UB μ fun p ω => f p ω - q := by simpa only [sub_eq_add_neg] using uf.add (UB.const (-q))
  induction m with
  | zero => intro ρ hρ; simp
  | succ m ih =>
    have u2 : UB μ fun p ω => f p ω ^ m - q ^ m := by simpa only [sub_eq_add_neg] using (uf.pow m).add (UB.const (-q ^ m))
    refine ((hf.mul_ub u1 (uf.pow m)).add (ih.mul_ub u2 (UB.const q)) (u1.mul (uf.pow m)).1 (u2.mul (UB.const q)).1).congr fun p ω => ?_
    ring

end SM

end Calc

end Secret
