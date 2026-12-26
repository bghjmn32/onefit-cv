import CVNet.Reading.OneSign
import CVNet.Reading.HistoryPasses
/-! # The estimator with random signs -/

open MeasureTheory Finset

namespace CVNet
universe u

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

/-- The single-sign estimator `Ĉ_h^ξ`: `ξ_j = sg (ξ (l, j))` for `j ∈ A_l`, one sign
per source shared by all fold pairs. -/
noncomputable def ChatRad (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) : ℝ :=
  (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
    ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
      * (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i))

theorem ChatRad_eq (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) :
    I.ChatRad h a ξ x = I.ChatXi h a (fun _ => ξ) x := rfl

theorem ChatRad_congr (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) {ξ ξ' : Pt κ.K I.b → Bool} (x : Pt κ.K I.b → I.Z)
    (hξ : ∀ l, ∀ j ∈ a l, ξ (l, j) = ξ' (l, j)) : I.ChatRad h a ξ x = I.ChatRad h a ξ' x := by
  unfold ChatRad
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs
  · rfl
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    · exact sum_congr rfl fun j hj => by rw [hξ l j hj]
    · exact sum_congr rfl fun j hj => by rw [hξ l j hj]

theorem signMean_ChatRad (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) :
    signMean (fun ξ => I.ChatRad h a ξ x) = I.Chat h a x := by
  unfold ChatRad Chat
  rw [dsg_signMean_const_mul, dsg_signMean_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [dsg_signMean_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact dsg_signMean_const 0
  · simp only [hkl, ite_false]
    exact Reading.pair_sign_mean l (a k) (a l) (fun i j => center (I.S.dfold κ.T x a) (k, i) (l, j))
      fun j i => center (I.S.dfold κ.T x a) (l, j) (k, i)

/-- One tangent pass and one adjoint pass per ordered pair of folds: `Ĉ_h^ξ` uses only `foldFwd k
l` (one tangent pass for the signed sum of the `h` sources of fold `l`, with the points `A_l`
deleted) and `adjQ l` (one adjoint pass for the signed sum of the `h` test points of fold `l`,
with the points `A_k` deleted). The number of passes does not depend on `h`. -/
theorem ChatRad_two_pass (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) :
    I.ChatRad h a ξ x =
      (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
        ∑ i ∈ a k, looCenter (fun u => inner ℝ (I.S.readGrad κ.T x (k, u)) (I.S.foldFwd κ.T x a ξ k l)) i
          * - ∑ r ∈ range κ.T, I.S.wt l r (k, i) *
              inner ℝ (I.S.adjQ x l (LSpec.exc a k) κ.T (I.S.foldSeed κ.T x a ξ l) r)
                (I.S.pgrad r (x (k, i)) (I.S.query x l ∅ r)) :=
  I.ChatXi_two_pass h a (fun _ => ξ) x

theorem n_pos' : 0 < I.n := by
  have h3 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have h4 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  show (0 : ℝ) < (κ.K : ℝ) * I.b
  nlinarith

theorem one_le_n' : 1 ≤ I.n := by
  have h3 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have h4 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  show (1 : ℝ) ≤ (κ.K : ℝ) * I.b
  nlinarith

end LInst

/-- Main concentration bound for the estimator `Ĉ_h^ξ`, one sign per source. The table of
constants `κ` is fixed; training follows the linear-history rule, tangents follow the tangent
recursion with the points `R_{k,l} = A_l` deleted, and the estimators are `Ĉ_h` and `Ĉ_h^ξ`. (1)
For every `ε > 0` there is a constant `C` such that for all instances with these constants and
all `1 ≤ h ≤ b` each of `E|Ĉ_h - C_n| + E|Ĉ_h^ξ - C_n|`, `E|D̂ + Ĉ_h - s²|` and `E|D̂ + Ĉ_h^ξ -
s²|` is at most `C n^ε (h/n + h^{-1/2} + n^{-1/2})`; expectations are over the sample (`∂I.law`),
the sources (`srcMean h`) and the signs (`signMean`). (2) For all `σ, τ, η > 0` there is `N` such
that for `b ≥ N`, `b^τ ≤ h ≤ b^{1-τ}` and `s² ≥ σ²` the coverage of both intervals is within `η`
of `1 - α`. -/
theorem trace_reading_history_rad (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => signMean fun ξ => ∫ x, |I.ChatRad h a ξ x - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.Chat h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.ChatRad h a ξ x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.Chat h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.ChatRad h a ξ x)}) - (1 - α)|
            ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C₁, hC₁0, hC₁⟩ := Reading.readErr_linst.{u} κ hε
    obtain ⟨C₂, hC₂0, hC₂⟩ := Reading.readOne_linst.{u} κ hε
    refine ⟨C₁ + C₂, fun I h hh hb => ?_⟩
    have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg I.n_pos'.le _
    have hn := I.n_pos'
    have hr : 0 ≤ (h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n) := by positivity
    have k1 : C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ (C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hr
    have k2 : C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ (C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hr
    have h1 := hC₁ I h hh hb
    have h2 := hC₂ I h hh hb
    exact ⟨h2.chat.trans k2, h1.var.trans k1, h2.var.trans k2⟩
  · obtain ⟨N₁, hN₁⟩ := Reading.readCov_linst.{u} κ hσ hz hτ hη
    obtain ⟨N₂, hN₂⟩ := Reading.covOne_linst.{u} κ hσ hz hτ hη
    refine ⟨max N₁ N₂, fun I h hb h1 h2 hs => ?_⟩
    exact ⟨(hN₁ I h ((le_max_left _ _).trans hb) h1 h2 hs).det, (hN₂ I h ((le_max_right _ _).trans hb) h1 h2 hs).sign⟩

theorem trace_reading_history_rad_two_thirds (κ : Const) {ε c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      c₁ * I.n ^ (2 / 3 : ℝ) ≤ h → (h : ℝ) ≤ c₂ * I.n ^ (2 / 3 : ℝ) →
        srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
            + srcMean h (fun a => signMean fun ξ => ∫ x, |I.ChatRad h a ξ x - I.cv.Cn I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) ∧
        srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.ChatRad h a ξ x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C, hC0, hC⟩ := Reading.readOne_linst.{u} κ hε
  refine ⟨C * (c₂ + 1 / √c₁ + 1), by positivity, fun I h hh hb h1 h2 => ?_⟩
  have hn : 0 < I.n := I.n_pos'
  have hr := Reading.rate_two_thirds I.one_le_n' hc₁ h1 h2
  have key : C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ C * (c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3 : ℝ) + ε) := by
    rw [Real.rpow_add hn]
    calc C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ C * I.n ^ ε * ((c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have h5 := hC I h hh hb
  exact ⟨h5.chat.trans key, h5.var.trans key⟩

theorem trace_reading_history_rad_Icc (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h →
      (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
            (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0 / I.n))
            (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0 / I.n))}) - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := (trace_reading_history_rad.{u} κ).2 σ hσ z α hz τ hτ η hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h5 := (hN I h hb h1 h2 hs).2
  simp only [abs_le_iff_mem_Icc I.n_pos'] at h5
  exact h5

theorem trace_reading_history_rad_wellposed {κ : Const} (I : LInst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (ξ : Pt κ.K I.b → Bool) :
    (ReadWell I.cv I.P (I.S.dfold κ.T) h a fun _ => ξ) ∧ Integrable (fun x => I.ChatRad h a ξ x) I.law := by
  have w := trace_reading_history_wellposed I hh hb ha fun _ => ξ
  refine ⟨w, ?_⟩
  have key : ∀ f : (Pt κ.K I.b → I.Z) → ℝ, (Measurable f ∧ ∀ q : ℕ, Integrable (fun x => |f x| ^ q) I.law) →
      Integrable f I.law := fun f hf => by
    have h1 := hf.2 1
    simp only [pow_one] at h1
    exact (integrable_norm_iff hf.1.aestronglyMeasurable).1 h1
  have h1 := ((key _ w.varSign).sub (key _ w.var)).add (key _ w.chat)
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  show (I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) - (I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a)))
      + chatOf h a (I.S.dfold κ.T x a) = chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)
  ring

end CVNet
