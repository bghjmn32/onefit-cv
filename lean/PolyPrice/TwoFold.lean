import PolyPrice.Headline
import NetPrice.Sym
import CVNet.TwoFolds.TwoPasses
/-! # The headline with a reading of two folds -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open PriceOfTable hiding Pt
open CVNet
universe u v

section
variable {κ : Const} (I : Inst.{u} κ)

/-- Variance estimate that reads two folds only: the within-fold sample variance `D̂` (from the
loss table) plus `Ĉ^{pair,ξ}_{kl}`, computed by one forward pass (trajectory of fold `k`) and one
backward pass (trajectory of fold `l`). -/
noncomputable def VtwoFold (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : I.Ω) : ℝ :=
  I.cv.Dhat x + I.S.twoPass κ.T h k l x (a k) (a l) (fun j => ξ (l, j)) (fun t => I.S.par x k ∅ t) (fun t => I.S.par x l ∅ t)

/-- Probability that the two-fold interval `R̂ ± z√(V/n)` covers `R̄`, averaged over the data,
the draw of sources and the signs. -/
noncomputable def pairCover (h : ℕ) (k l : Fin κ.K) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun ξ => I.law.real
    {x | I.cv.Rhat x - z * √(VtwoFold I h k l a ξ x / I.n) ≤ I.cv.Rbar I.P x ∧
      I.cv.Rbar I.P x ≤ I.cv.Rhat x + z * √(VtwoFold I h k l a ξ x / I.n)}

/-- Mean distance between the two-fold variance estimate and a number `s`; values in `[0, ∞]`,
equal to `∞` when not integrable. -/
noncomputable def pairErr (h : ℕ) (k l : Fin κ.K) (s : ℝ) : ℝ≥0∞ :=
  (∑ a ∈ srcs κ.K I.b h, ∑ ξ : Pt κ.K I.b → Bool, ∫⁻ x, ENNReal.ofReal |VtwoFold I h k l a ξ x - s| ∂I.law)
    / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))

/-- Expected width of the two-fold interval; values in `[0, ∞]`, equal to `∞` when not
integrable. -/
noncomputable def pairWidth (h : ℕ) (k l : Fin κ.K) (z : ℝ) : ℝ≥0∞ :=
  (∑ a ∈ srcs κ.K I.b h, ∑ ξ : Pt κ.K I.b → Bool, ∫⁻ x, ENNReal.ofReal (2 * (z * √(VtwoFold I h k l a ξ x / I.n))) ∂I.law)
    / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))

lemma VtwoFold_eq (h : ℕ) {k l : Fin κ.K} (hkl : k ≠ l) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : I.Ω) :
    VtwoFold I h k l a ξ x = I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ := by
  unfold VtwoFold
  rw [I.S.ChatPairRad_eq_twoPass κ.T h hkl x a ξ]

lemma foldSym_of_sym (h : NetPrice.Sym I) : I.FoldSym := ⟨h.1, AlignedWt.of_full h.2⟩

end

section
variable {κ : Const} (I : Inst.{u} κ)

lemma width_gen {V : I.Ω → ℝ} (hV : Integrable V I.law) {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (2 * (z * √(V x / I.n))) ∂I.law
      ≤ ENNReal.ofReal (2 * z * √(s / I.n) * (1 + (∫ x, |V x - s| ∂I.law) / (2 * s))) := by
  have hn := I.n_pos
  have hsn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have hi : Integrable (fun x => |V x - s|) I.law := (hV.sub (integrable_const s)).abs
  have hj : Integrable (fun x => 2 * z * √(s / I.n) * (1 + |V x - s| / (2 * s))) I.law :=
    ((integrable_const 1).add (hi.div_const _)).const_mul _
  have hp : ∀ x, 2 * (z * √(V x / I.n)) ≤ 2 * z * √(s / I.n) * (1 + |V x - s| / (2 * s)) := fun x => by
    have h := sqrt_near hs (V x)
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * z / √(I.n))
    calc 2 * (z * (√(V x) / √(I.n))) = 2 * z / √(I.n) * √(V x) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : ∫ x, 2 * z * √(s / I.n) * (1 + |V x - s| / (2 * s)) ∂I.law
      = 2 * z * √(s / I.n) * ∫ x, (1 + |V x - s| / (2 * s)) ∂I.law := integral_const_mul _ _
  have h2 : ∫ x, (1 + |V x - s| / (2 * s)) ∂I.law = ∫ x, (1 : ℝ) ∂I.law + ∫ x, |V x - s| / (2 * s) ∂I.law :=
    integral_add (integrable_const 1) (hi.div_const _)
  rw [h1, h2, integral_div, integral_const, probReal_univ, one_smul]

lemma avg_ofReal_le {h : ℕ} (hhb : h ≤ I.b) (F : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → ℝ≥0∞)
    (G : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → ℝ) (hG : ∀ a e, 0 ≤ G a e)
    (H : ∀ a ∈ srcs κ.K I.b h, ∀ e, F a e ≤ ENNReal.ofReal (G a e)) :
    (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, F a e) / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))
      ≤ ENNReal.ofReal (srcMean h fun a => signMean fun e => G a e) := by
  have hcard : 0 < (srcs κ.K I.b h).card := Finset.card_pos.2 (Pooled.srcs_nonempty hhb)
  have hN0 : (0 : ℝ) < (srcs κ.K I.b h).card * 2 ^ (κ.K * I.b) := by positivity
  have h1 : (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, F a e)
      ≤ ENNReal.ofReal (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, G a e) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun e _ => hG a e]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => hG a e]
    exact Finset.sum_le_sum fun e _ => H a ha e
  have h2 : (((srcs κ.K I.b h).card : ℝ≥0∞) * 2 ^ (κ.K * I.b)) = ENNReal.ofReal ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [h2]
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hN0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold srcMean signMean
  rw [← Finset.sum_div, div_div, mul_comm (2 ^ (κ.K * I.b) : ℝ)]

end

/-- Range of the number of sources. -/
def SrcOK (ρ : ℝ) (b h : ℕ) : Prop := (b : ℝ) ^ ρ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - ρ)

theorem pair_cover (κ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, N ≤ I.b → SrcOK ρ I.b h → σ ^ 2 ≤ I.cv.s2 I.P →
      |pairCover I h k l (zq (α / 2)) - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := (trace_reading_two_folds.{u} κ).2 σ hσ _ α (isTwoSided_zq h0 h1) ρ hρ η hη
  refine ⟨N, fun I hI k l hkl h hb hr hs => ?_⟩
  have h2 := (hN I hI k l hkl h hb hr.1 hr.2 hs).2
  simp only [← abs_le_iff_mem_Icc I.n_pos] at h2
  unfold pairCover
  simp only [cover_iff I.n_pos, VtwoFold_eq I h hkl]
  exact h2

theorem pair_err (κ : Const) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, N ≤ I.b → SrcOK ρ I.b h →
      ∀ D : ℝ, |I.cv.s2 I.P - D| ≤ t → pairErr I h k l D ≤ ENNReal.ofReal (2 * t) := by
  obtain ⟨N, hN⟩ := Reading.two_folds_small.{u} κ hρ ht
  refine ⟨N, fun I hI k l hkl h hNb hr D hD => ?_⟩
  obtain ⟨hh, hhb, -, h0⟩ := hN I hI k l hkl h hNb hr.1 hr.2
  have ht0 : 0 ≤ t := ht.le
  have hX : ∀ (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool),
      0 ≤ ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law := fun a ξ => integral_nonneg fun x => abs_nonneg _
  unfold pairErr
  refine (avg_ofReal_le I hhb _ (fun a ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law + t)
    (fun a ξ => add_nonneg (hX a ξ) ht0) fun a ha ξ => ?_).trans ?_
  · simp only [VtwoFold_eq I h hkl]
    have hi : Integrable (fun x => |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P|) I.law :=
      ((((Pooled.am_Dhat I).add (Reading.am_ChatPairRad ⟨h, a, hh, hhb, Pooled.mem_srcs.1 ha⟩ k l ξ)).integrable).sub (integrable_const _)).abs
    have hj : Integrable (fun x => |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| + t) I.law := hi.add (integrable_const t)
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      ((abs_sub_le _ (I.cv.s2 I.P) D).trans (add_le_add_right hD _))).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x => by positivity),
      integral_add hi (integrable_const t), integral_const, probReal_univ, one_smul]
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [dsg_signMean_add, dsg_signMean_const]
    rw [dsg_srcMean_add, dsg_srcMean_const hhb]
    linarith

theorem pair_width (κ : Const) {z : ℝ} (hz : 0 < z) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, N ≤ I.b → SrcOK ρ I.b h → σ ^ 2 ≤ I.cv.s2 I.P →
      pairWidth I h k l z ≤ ENNReal.ofReal ((1 + η) * (2 * z * √(I.cv.s2 I.P / I.n))) := by
  obtain ⟨N, hN⟩ := Reading.two_folds_small.{u} κ hρ (show 0 < 2 * σ ^ 2 * η by positivity)
  refine ⟨N, fun I hI k l hkl h hNb hr hs => ?_⟩
  obtain ⟨hh, hhb, -, h0⟩ := hN I hI k l hkl h hNb hr.1 hr.2
  have hs0 : 0 < I.cv.s2 I.P := lt_of_lt_of_le (by positivity) hs
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * z * √(I.cv.s2 I.P / I.n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hX : ∀ (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool),
      0 ≤ ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law := fun a ξ => integral_nonneg fun x => abs_nonneg _
  unfold pairWidth
  refine (avg_ofReal_le I hhb _ (fun a ξ => c * (1 + (∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law)
    / (2 * I.cv.s2 I.P))) (fun a ξ => by have := hX a ξ; positivity) fun a ha ξ => ?_).trans ?_
  · simp only [VtwoFold_eq I h hkl]
    rw [hc]
    exact width_gen I (((Pooled.am_Dhat I).add (Reading.am_ChatPairRad ⟨h, a, hh, hhb, Pooled.mem_srcs.1 ha⟩ k l ξ)).integrable) hz hs0
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [dsg_signMean_const_mul, dsg_signMean_add, dsg_signMean_const, dsg_signMean_div_const]
    rw [dsg_srcMean_const_mul, dsg_srcMean_add, dsg_srcMean_const hhb, dsg_srcMean_div_const, ← hc, mul_comm (1 + η)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc0
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The main theorem with a reading of two folds only. For every number of folds `K ≥ 2`, number
of steps `T ≥ 1`, level `α ∈ (0,1)` and accuracy `ε > 0`, with `c = cKT K T` (1 for one step,
`μ_K` for two or more), there are a table of constants `κ`, a margin `δ > 0` and, for every `b ≥
2`, a pair of populations `D b` (one training rule with step size 1, full batch and one initial
value for all folds) such that the following holds. (1) The reading of two folds is accurate
uniformly on the symmetric class: for all instances with true variance at least `σ²` (one initial
value for all folds, sample weights that depend only on the position inside the fold), any two
folds `k ≠ l` fixed in advance, `b^ρ ≤ h ≤ b^{1-ρ}` and all large enough sample sizes, the
interval that keeps the training trajectories of the folds `k`, `l` only and uses one forward and
one backward pass has coverage within `η` of `1-α` and expected width at most
`(1+η)·2z_{α/2}√(s²/n)`. (2) Keeping only the loss tables costs the factor `√(1+c)`, as in part
(2) of `headline`. (3) On the same pairs `D b` the reading of two folds costs the factor 1:
coverage at least `1-α-ε` on both populations, a variance estimate close to `1+c` on the hard and
to the within-fold variance `D` on the easy population with mean absolute error at most `ε`, and
expected width at most `1+ε` times the textbook width on the easy population. (4) The reading of
all pairs of folds also costs the factor 1, as in part (3) of `headline`. (5) The factor in (2)
cannot be larger, as in part (4) of `headline`. -/
theorem headline_two_folds (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym →
        ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, N ≤ I.b → SrcOK ρ I.b h → σ ^ 2 ≤ I.cv.s2 I.P →
          |pairCover I h k l (zq (α / 2)) - (1 - α)| ≤ η ∧
          pairWidth I h k l (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (k l : Fin κ.K) (h : ℕ), N ≤ b → k ≠ l → SrcOK ρ b h →
          1 - α - ε ≤ pairCover (D b hb).hard h k l (zq (α / 2)) ∧
          1 - α - ε ≤ pairCover (D b hb).easy h k l (zq (α / 2)) ∧
          pairErr (D b hb).hard h k l (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          pairErr (D b hb).easy h k l (D b hb).dE ≤ ENNReal.ofReal ε ∧
          pairWidth (D b hb).easy h k l (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := cKT_nonneg hK T
  obtain ⟨x, hx, h2x, hx1, -⟩ := exists_small hc hε
  have hxε : x ≤ ε := by linarith
  obtain ⟨κ, hκK, hκT, -, δ, D, hδ, hpay, hread, hatt⟩ := headline.{0, v} K T hK hT hα hα1 hx
  have hmono : ∀ (b : ℕ) (hb : 2 ≤ b) {p q : ℝ}, p ≤ q →
      ENNReal.ofReal (p * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))
        ≤ ENNReal.ofReal (q * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n))) := fun b hb p q hpq =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpq (by positivity))
  refine ⟨κ, hκK, hκT, fun σ hσ ρ hρ η hη => ?_, δ, D, hδ, fun b hb => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_⟩
  · obtain ⟨N₁, h1⟩ := pair_cover.{u} κ hα hα1 hσ hρ hη
    obtain ⟨N₂, h2⟩ := pair_width.{u} κ hz hσ hρ hη
    exact ⟨max N₁ N₂, fun I hI k l hkl h hb hr hs => ⟨h1 I hI k l hkl h ((le_max_left _ _).trans hb) hr hs,
      h2 I hI k l hkl h ((le_max_right _ _).trans hb) hr hs⟩⟩
  · exact ⟨(hpay b hb).1, (hpay b hb).2.1.mono hxε, (hpay b hb).2.2.mono hz.le (by linarith)⟩
  · obtain ⟨N₁, h1⟩ := pair_cover.{0} κ hα hα1 (show (0 : ℝ) < 1 / 2 by norm_num) hρ hε
    obtain ⟨N₂, h2⟩ := pair_width.{0} κ hz (show (0 : ℝ) < 1 / 2 by norm_num) hρ hx
    obtain ⟨N₃, h3⟩ := pair_err.{0} κ hρ hx
    refine ⟨max N₁ (max N₂ N₃), fun b hb k l h hN hkl hr => ?_⟩
    have near := (hpay b hb).2.1
    have hN₂ : N₂ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₃ : N₃ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have yH : (D b hb).hard.FoldSym := foldSym_of_sym _ ⟨(D b hb).sameInit, (D b hb).fullBatch⟩
    have yE : (D b hb).easy.FoldSym := foldSym_of_sym _ ⟨(D b hb).sameInit, (D b hb).fullBatch⟩
    have sH : ((1 : ℝ) / 2) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := le_trans (by norm_num) near.s2H_ge
    have sE : ((1 : ℝ) / 2) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := le_trans (by norm_num) near.s2E_ge
    have c1 := (abs_le.1 (h1 (D b hb).hard yH k l hkl h ((le_max_left _ _).trans hN) hr sH)).1
    have c2 := (abs_le.1 (h1 (D b hb).easy yE k l hkl h ((le_max_left _ _).trans hN) hr sE)).1
    refine ⟨by linarith, by linarith, (h3 (D b hb).hard yH k l hkl h hN₃ hr _ near.s2H).trans (ENNReal.ofReal_le_ofReal h2x),
      (h3 (D b hb).easy yE k l hkl h hN₃ hr _ near.s2E_dE).trans (ENNReal.ofReal_le_ofReal h2x),
      (h2 (D b hb).easy yE k l hkl h hN₂ hr sE).trans ?_⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hn := (D b hb).easy.n_pos
    have hd : 0 < (D b hb).dE := lt_of_lt_of_le (by norm_num) near.dE_ge
    have h3 : √((D b hb).s2E) ≤ √((D b hb).dE) * (1 + x) := by
      refine (sqrt_near hd (D b hb).s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have h4 : |(D b hb).s2E - (D b hb).dE| / (2 * (D b hb).dE) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [near.s2E_dE, near.dE_ge]
      linarith
    have h5 : √((D b hb).s2E / (D b hb).easy.n) ≤ (1 + x) * √((D b hb).dE / (D b hb).easy.n) := by
      rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, ← mul_div_assoc, mul_comm (1 + x)]
      exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
    show (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)) ≤ _
    calc (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))
        ≤ (1 + x) * (2 * zq (α / 2) * ((1 + x) * √((D b hb).dE / (D b hb).easy.n))) := by gcongr
      _ = ((1 + x) * (1 + x)) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx1 (by positivity)
  · obtain ⟨N, h1⟩ := hread ρ hρ
    refine ⟨N, fun b hb h w all hN hr => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1 b hb h w all hN hr
    exact ⟨by linarith, by linarith, a3.trans (ENNReal.ofReal_le_ofReal hxε), a4.trans (ENNReal.ofReal_le_ofReal hxε),
      a5.trans (hmono b hb (by linarith))⟩
  · obtain ⟨N, h1⟩ := hatt
    refine ⟨N, fun b hb hN => ?_⟩
    obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := h1 b hb hN
    exact ⟨A, B, a1, a2, a3, a4, a5.trans (hmono b hb (by linarith))⟩

theorem two_folds_nonvacuous (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∀ b : ℕ, 2 ≤ b → ∃ I : Inst.{0} κ, I.b = b ∧ NetPrice.Sym I ∧ I.FoldSym ∧
      ((1 : ℝ) / 2) ^ 2 ≤ I.cv.s2 I.P := by
  obtain ⟨κ, hκK, hκT, -, δ, D, -, hpay, -, -⟩ :=
    headline.{0, 0} K T hK hT (α := 1 / 2) (ε := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨κ, hκK, hκT, fun b hb => ⟨(D b hb).hard, rfl, ⟨(D b hb).sameInit, (D b hb).fullBatch⟩,
    foldSym_of_sym _ ⟨(D b hb).sameInit, (D b hb).fullBatch⟩, le_trans (by norm_num) (hpay b hb).2.1.s2H_ge⟩⟩

end PolyPrice
