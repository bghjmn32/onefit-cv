import NetPrice.Upper
import CVNet.TraceMain
/-! # The price of discarding the training run, for one-step training -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open PriceOfTable CVNet
universe u v
variable {κ : Const}

theorem exists_eta {ρ m : ℝ} (hm : 0 < m) (h : √m < ρ) : ∃ η : ℝ, 0 < η ∧ (1 + η) ^ 2 * √m ≤ ρ := by
  have hs : 0 < √m := Real.sqrt_pos.2 hm
  refine ⟨min 1 ((ρ - √m) / (3 * √m)), lt_min one_pos (div_pos (by linarith) (by positivity)), ?_⟩
  set η := min 1 ((ρ - √m) / (3 * √m)) with hη
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η ≤ (ρ - √m) / (3 * √m) := min_le_right _ _
  have h0 : 0 < η := lt_min one_pos (div_pos (by linarith) (by positivity))
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) hs.le]

theorem one_step_price_upper (κ : Const) (hT : κ.T = 1) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ I : Inst.{u} κ,
      I.cv.Cn I.P ≤ I.cv.Dn I.P + C₀ * I.n ^ (-(1 / 2) + ε)) ∧
    (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α - η ≤ tableCover I ν (loT (zq (α / 2)) 2) (hiT (zq (α / 2)) 2) ∧
        tableWidth I ν (loT (zq (α / 2)) 2) (hiT (zq (α / 2)) 2)
          ≤ ENNReal.ofReal ((1 + η) * √2 * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)))) ∧
    (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α ≤ tableCover I ν (loT ((1 + η) * zq (α / 2)) 2) (hiT ((1 + η) * zq (α / 2)) 2) ∧
        tableWidth I ν (loT ((1 + η) * zq (α / 2)) 2) (hiT ((1 + η) * zq (α / 2)) 2)
          ≤ ENNReal.ofReal ((1 + η) ^ 2 * √2 * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)))) := by
  have hz := twoSided_zq h0 h1
  refine ⟨fun ε hε => one_step_cn hT hε, fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨r, hr, N₁, H₁⟩ := cover_factor.{u} κ hσ hz (mb := 2) (by norm_num) hη
    obtain ⟨N₂, H₂⟩ := width_factor.{u, v} κ hσ hη
    obtain ⟨N₃, H₃⟩ := s2_one.{u} hT hr
    refine ⟨max N₁ (max N₂ N₃), fun I hNb hs2 𝒰 _ ν _ => ⟨?_, ?_⟩⟩
    · rw [cover_rule I ν]
      exact H₁ I ((le_max_left _ _).trans hNb) hs2 2 (by norm_num) le_rfl
        (H₃ I (((le_max_right _ _).trans (le_max_right _ _)).trans hNb))
    · exact H₂ I (((le_max_left _ _).trans (le_max_right _ _)).trans hNb) hs2 2 (by norm_num) _ hz.1.le 𝒰 ν
  · obtain ⟨r, hr, N₁, H₁⟩ := table_interval.{u, v} κ hσ h0 h1 (mb := 2) (by norm_num) hη
    obtain ⟨N₂, H₂⟩ := s2_one.{u} hT hr
    exact ⟨max N₁ N₂, fun I hNb hs2 𝒰 _ ν _ => H₁ I ((le_max_left _ _).trans hNb) hs2 2 (by norm_num) le_rfl
      (H₂ I ((le_max_right _ _).trans hNb)) 𝒰 ν⟩

/-- The factor `ρ` is achievable with `b` samples per fold: some measurable interval, computed
from the loss table and an independent seed, covers `R̄` with probability at least `1-α` and has
expected width at most `ρ` times the textbook width `2 z_{α/2} √(D_n/n)` on every instance of the
class (constants `κ`, `b` samples per fold, true variance at least `σ²`). -/
def PriceOK (κ : Const) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (A B : (b : ℕ) → (Pt κ.K b → ℝ) × 𝒰 → ℝ), (∀ b, Measurable (A b)) ∧ (∀ b, Measurable (B b)) ∧
      ∀ I : Inst.{0} κ, I.b = b → σ ^ 2 ≤ I.cv.s2 I.P →
        1 - α ≤ tableCover I ν (A I.b) (B I.b) ∧
        tableWidth I ν (A I.b) (B I.b) ≤ ENNReal.ofReal (ρ * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)))

theorem priceOK_of (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {m ρ : ℝ} (hm : 0 < m)
    (hρ : √m < ρ) (hle : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ I : Inst.{0} κ, N ≤ I.b → I.cv.s2 I.P ≤ m * I.cv.Dn I.P + r) :
    ∃ N : ℕ, ∀ b, N ≤ b → PriceOK κ σ α ρ b := by
  obtain ⟨η, hη, hη2⟩ := exists_eta hm hρ
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, N₁, H₁⟩ := table_interval.{0, 0} κ hσ h0 h1 hm.le hη
  obtain ⟨N₂, H₂⟩ := hle r hr
  refine ⟨max N₁ N₂, fun b hb => ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    fun b => loT ((1 + η) * zq (α / 2)) m, fun b => hiT ((1 + η) * zq (α / 2)) m,
    fun b => measurable_loT _ _, fun b => measurable_hiT _ _, fun I hI hs2 => ?_⟩⟩
  have hNb : max N₁ N₂ ≤ I.b := by rw [hI]; exact hb
  obtain ⟨a1, a2⟩ := H₁ I ((le_max_left _ _).trans hNb) hs2 m hm.le le_rfl (H₂ I ((le_max_right _ _).trans hNb))
    Unit (Measure.dirac ())
  refine ⟨a1, a2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right hη2 (by positivity)

theorem not_priceOK (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : ρ < √2) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ b, N ≤ b → ¬ PriceOK κ σ α ρ b := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h2 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ρ < √2 - e :=
    ⟨min 1 ((√2 - ρ) / 2), lt_min one_pos (by linarith), min_le_left _ _, by
      have := min_le_right 1 ((√2 - ρ) / 2); linarith⟩
  obtain ⟨κ, hκK, hκT, σ, hσ, b₀, H⟩ := one_step_price_lower.{0} K hK T hT h0 h1 he
  refine ⟨κ, hκK, hκT, σ, hσ, b₀, fun b hb => ?_⟩
  rintro ⟨𝒰, _, ν, _, A, B, mA, mB, hAB⟩
  obtain ⟨p, hpb, -, -, s1, s2, -, hw⟩ := H b hb
  have c1 := (hAB p.hard hpb s2).1
  have c2 := (hAB p.easy hpb s1).2
  have c3 := (hw 𝒰 ν (A p.easy.b) (B p.easy.b) (mA _) (mB _) c1).trans c2
  have hn := p.easy.n_pos
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hsd := (s2_decomp κ.two_le_K (Nat.le_of_succ_le p.easy.two_le_b) p.easy.P p.easy.cv (cond_bdd κ p.easy)).2
  have hD : 0 < p.easy.cv.Dn p.easy.P := by
    have : 0 < (κ.K : ℝ) * p.easy.cv.Dn p.easy.P := lt_of_lt_of_le (by positivity) (s1.trans hsd)
    exact (mul_pos_iff_of_pos_left hK0).1 this
  have hW : 0 < 2 * zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n) := by
    have := Real.sqrt_pos.2 (div_pos hD hn); positivity
  rcases (ENNReal.ofReal_le_ofReal_iff').1 c3 with h | h
  · exact absurd (le_of_mul_le_mul_right h hW) (not_le.2 he2)
  · have : 0 < (√2 - e) * (2 * zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)) := mul_pos (by linarith) hW
    linarith

theorem one_step_price_exact {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (∀ κ : Const, κ.T = 1 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, √2 < ρ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOK κ σ α ρ b) ∧
    (∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, ρ < √2 → ∃ κ : Const, κ.K = K ∧ κ.T = 1 ∧ ∃ σ : ℝ, 0 < σ ∧
      ∃ N : ℕ, ∀ b, N ≤ b → ¬ PriceOK κ σ α ρ b) :=
  ⟨fun κ hT _ hσ _ hρ => priceOK_of κ hσ h0 h1 two_pos hρ fun _ hr => s2_one hT hr,
    fun K hK _ hρ => not_priceOK K hK 1 le_rfl h0 h1 hρ⟩

theorem two_fold_price_exact {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (∀ κ : Const, κ.K = 2 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, √2 < ρ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOK κ σ α ρ b) ∧
    (∀ T : ℕ, 1 ≤ T → ∀ ρ : ℝ, ρ < √2 → ∃ κ : Const, κ.K = 2 ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧
      ∃ N : ℕ, ∀ b, N ≤ b → ¬ PriceOK κ σ α ρ b) :=
  ⟨fun κ hK _ hσ _ hρ => priceOK_of κ hσ h0 h1 two_pos hρ fun r hr => ⟨0, fun I _ => by
      have := s2_two hK I; linarith⟩,
    fun T hT _ hρ => not_priceOK 2 le_rfl T hT h0 h1 hρ⟩

theorem trace_width (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ,
    ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      |w - 1| ≤ 2 * h / I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ z, 0 ≤ z →
        srcMean h (fun a => signMean fun e => ∫ x, 2 * z * √(I.Vtr h w all a e x / I.n) ∂I.law)
          ≤ (1 + η) * (2 * z * √(I.cv.s2 I.P / I.n)) := by
  obtain ⟨C, hC0, hL⟩ := Pooled.trace_L1.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N, hN⟩ := Pooled.exists_nat_rpow_le (2 * C * (κ.K : ℝ) ^ (τ / 4)) (y := τ / 4) (by positivity)
    (show 0 < η * σ ^ 2 by positivity)
  refine ⟨N, fun I h w all hNb h1 h2 hw hs2 z hz => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb1 : (1 : ℝ) ≤ I.b := by have := I.two_le_b; exact_mod_cast (by omega : 1 ≤ I.b)
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos hb1
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 hτ.le).trans h1
    exact_mod_cast this
  have hhb : h ≤ I.b := by
    have : (h : ℝ) ≤ I.b := h2.trans (by
      calc (I.b : ℝ) ^ (1 - τ) ≤ (I.b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = I.b := Real.rpow_one _)
    exact_mod_cast this
  set s := I.cv.s2 I.P with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs2
  have hrs : 0 < √s := Real.sqrt_pos.2 hs0
  have hrs2 : √s * √s = s := Real.mul_self_sqrt hs0.le
  have hE : srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law) ≤ η * s := by
    refine ((hL I h w all hh hhb hw).trans (le_trans ?_ (hN I.b hNb))).trans
      (mul_le_mul_of_nonneg_left hs2 hη.le)
    have h3 := Pooled.rate_le (by exact_mod_cast hb1) hh h1 h2
    have e : I.n ^ (τ / 4) = (κ.K : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (τ / 4) := by
      unfold Inst.n; exact Real.mul_rpow hK0.le hb0.le
    have e2 : (I.b : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (-(τ / 2)) = (I.b : ℝ) ^ (-(τ / 4)) := by
      rw [← Real.rpow_add hb0]; congr 1; ring
    calc C * I.n ^ (τ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))
        ≤ C * I.n ^ (τ / 4) * (2 * (I.b : ℝ) ^ (-(τ / 2))) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hC0 (Real.rpow_nonneg hn.le _))
      _ = 2 * C * (κ.K : ℝ) ^ (τ / 4) * ((I.b : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (-(τ / 2))) := by rw [e]; ring
      _ = _ := by rw [e2]
  set c : ℝ := 2 * z / √(I.n) with hc
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ a ∈ srcs κ.K I.b h, ∀ e : Pt κ.K I.b → Bool,
      ∫ x, 2 * z * √(I.Vtr h w all a e x / I.n) ∂I.law
        ≤ c * √s + c / √s * ∫ x, |I.Vtr h w all a e x - s| ∂I.law := by
    intro a ha e
    let q : SrcIx I := ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hw⟩
    have iV : Integrable (fun x => I.Vtr h w all a e x) I.law := (Pooled.am_Vtr I q e).integrable
    have iA : Integrable (fun x => |I.Vtr h w all a e x - s|) I.law := (iV.sub (integrable_const _)).abs
    have pt : ∀ x, 2 * z * √(I.Vtr h w all a e x / I.n) ≤ c * √s + c / √s * |I.Vtr h w all a e x - s| := by
      intro x
      have e1 : √(I.Vtr h w all a e x / I.n) = √(I.Vtr h w all a e x) / √(I.n) := Real.sqrt_div' _ hn.le
      have h4 : √(I.Vtr h w all a e x) ≤ √s + |I.Vtr h w all a e x - s| / √s := by
        have h5 : 0 ≤ |I.Vtr h w all a e x - s| / √s := by positivity
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h6 : √s * (|I.Vtr h w all a e x - s| / √s) = |I.Vtr h w all a e x - s| := by field_simp
        have h7 := le_abs_self (I.Vtr h w all a e x - s)
        nlinarith [abs_nonneg (I.Vtr h w all a e x - s)]
      calc 2 * z * √(I.Vtr h w all a e x / I.n) = c * √(I.Vtr h w all a e x) := by rw [e1, hc]; ring
        _ ≤ c * (√s + |I.Vtr h w all a e x - s| / √s) := mul_le_mul_of_nonneg_left h4 hc0
        _ = _ := by ring
    have h8 := integral_mono_of_nonneg (μ := I.law) (f := fun x => 2 * z * √(I.Vtr h w all a e x / I.n))
      (Filter.Eventually.of_forall fun x => by positivity)
      ((integrable_const (c * √s)).add (iA.const_mul (c / √s))) (Filter.Eventually.of_forall pt)
    refine h8.trans (le_of_eq ?_)
    have h9 := integral_add (integrable_const (μ := I.law) (c * √s)) (iA.const_mul (c / √s))
    rw [integral_const, probReal_univ, one_smul, integral_const_mul] at h9
    exact h9
  have h10 : srcMean h (fun a => signMean fun e => ∫ x, 2 * z * √(I.Vtr h w all a e x / I.n) ∂I.law)
      ≤ c * √s + c / √s * srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law) := by
    have g1 : ∀ a ∈ srcs κ.K I.b h, signMean (fun e => ∫ x, 2 * z * √(I.Vtr h w all a e x / I.n) ∂I.law)
        ≤ c * √s + c / √s * signMean (fun e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law) := by
      intro a ha
      rw [Pooled.signMean_eq, Pooled.signMean_eq]
      refine (Pooled.avg_mono fun e _ => key a ha e).trans (le_of_eq ?_)
      rw [Pooled.avg_add, Pooled.avg_const ⟨fun _ => true, Finset.mem_univ _⟩, Pooled.avg_const_mul]
    rw [Pooled.srcMean_eq, Pooled.srcMean_eq]
    refine (Pooled.avg_mono g1).trans (le_of_eq ?_)
    rw [Pooled.avg_add, Pooled.avg_const (Pooled.srcs_nonempty hhb), Pooled.avg_const_mul]
  refine h10.trans ?_
  have h11 : c / √s * srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law)
      ≤ c / √s * (η * s) := mul_le_mul_of_nonneg_left hE (by positivity)
  have h12 : c / √s * (η * s) = η * (c * √s) := by
    have : s / √s = √s := Real.div_sqrt
    calc c / √s * (η * s) = η * (c * (s / √s)) := by ring
      _ = _ := by rw [this]
  have h13 : 2 * z * √(s / I.n) = c * √s := by rw [Real.sqrt_div' _ hn.le, hc]; ring
  rw [h13]
  linarith

theorem headline_one_step (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = 1 ∧ ∃ σ : ℝ, 0 < σ ∧
      (∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} κ, p.easy.b = b ∧
        (∀ k k', p.easy.S.init k = p.easy.S.init k') ∧ (∀ k t s, p.easy.S.wt k t s = 1) ∧
        σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
        |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (A B : (Pt κ.K p.easy.b → ℝ) × 𝒰 → ℝ), Measurable A → Measurable B → 1 - α ≤ tableCover p.hard ν A B →
            ENNReal.ofReal ((√2 - ε) * (2 * zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)))
              ≤ tableWidth p.easy ν A B) ∧
      (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ I : Inst.{0} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          1 - α ≤ tableCover I ν (loT ((1 + η) * zq (α / 2)) 2) (hiT ((1 + η) * zq (α / 2)) 2) ∧
          tableWidth I ν (loT ((1 + η) * zq (α / 2)) 2) (hiT ((1 + η) * zq (α / 2)) 2)
            ≤ ENNReal.ofReal ((√2 + ε) * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)))) ∧
      (∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ (I : Inst.{0} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b →
        (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → |w - 1| ≤ 2 * h / I.b → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ zq (α / 2) * √(I.Vtr h w all a e x)}) - (1 - α)| ≤ ε ∧
          srcMean h (fun a => signMean fun e => ∫ x, 2 * zq (α / 2) * √(I.Vtr h w all a e x / I.n) ∂I.law)
            ≤ (1 + ε) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκK, hκT, σ, hσ, b₀, H⟩ := one_step_price_lower.{v} K hK 1 le_rfl h0 h1 hε
  refine ⟨κ, hκK, hκT, σ, hσ, ⟨b₀, H⟩, ?_, fun τ hτ => ?_⟩
  · obtain ⟨η, hη, hη2⟩ := exists_eta (m := 2) (ρ := √2 + ε) two_pos (by linarith)
    obtain ⟨N, HN⟩ := (one_step_price_upper.{0, v} κ hκT hσ h0 h1).2.2 η hη
    refine ⟨η, hη, N, fun I hNb hs2 𝒰 _ ν _ => ?_⟩
    obtain ⟨a1, a2⟩ := HN I hNb hs2 𝒰 ν
    exact ⟨a1, a2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hη2 (by positivity)))⟩
  · obtain ⟨N₁, H₁⟩ := (trace_reading.{0} κ).2 σ hσ _ α (twoSided_zq h0 h1) τ hτ ε hε
    obtain ⟨N₂, H₂⟩ := trace_width.{0} κ hσ hτ hε
    exact ⟨max N₁ N₂, fun I h w all hNb a1 a2 a3 a4 => ⟨H₁ I h w all ((le_max_left _ _).trans hNb) a1 a2 a3 a4,
      H₂ I h w all ((le_max_right _ _).trans hNb) a1 a2 a3 a4 _ hz.le⟩⟩

end NetPrice
