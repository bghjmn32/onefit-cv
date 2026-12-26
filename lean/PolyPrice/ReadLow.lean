import PolyPrice.ReadSide
/-! # Lower bound for the width of the interval read from the training run -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable CVNet
universe u v

lemma sqrt_near_low {s : ℝ} (hs : 0 < s) (V : ℝ) : √s * (1 - |V - s| / s) ≤ √V := by
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  rcases le_or_gt s (|V - s|) with h | h
  · have h1 : 1 ≤ |V - s| / s := (one_le_div hs).2 h
    have h2 : √s * (1 - |V - s| / s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
    exact h2.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le ?_
    have h0 : 0 ≤ |V - s| / s := by positivity
    have h1 : |V - s| / s < 1 := (div_lt_one hs).2 h
    have e : s * (|V - s| / s) = |V - s| := by field_simp
    rw [mul_pow, Real.sq_sqrt hs.le]
    have h2 : (1 - |V - s| / s) ^ 2 ≤ 1 - |V - s| / s := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hs.le
    have h4 : s * (1 - |V - s| / s) = s - |V - s| := by rw [mul_sub, mul_one, e]
    have h5 := neg_abs_le (V - s)
    linarith

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  · rw [integral_undef hf, ENNReal.ofReal_zero]; exact bot_le

lemma ofReal_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ S, f i) ≤ ∑ i ∈ S, ENNReal.ofReal (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)

lemma width_one_ge {κ : Const} (I : Inst.{u} κ) (q : SrcIx I) (e : Pt κ.K I.b → Bool) {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (2 * z * √(s / I.n) * (1 - (∫ x, |I.Vtr q.h q.w q.all q.a e x - s| ∂I.law) / s))
      ≤ ∫⁻ x, ENNReal.ofReal (2 * (z * √(I.Vtr q.h q.w q.all q.a e x / I.n))) ∂I.law := by
  have hn := I.n_pos
  have hsn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have hi : Integrable (fun x => |I.Vtr q.h q.w q.all q.a e x - s|) I.law :=
    ((Pooled.am_Vtr I q e).integrable.sub (integrable_const s)).abs
  have hp : ∀ x, 2 * z * √(s / I.n) * (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s)
      ≤ 2 * (z * √(I.Vtr q.h q.w q.all q.a e x / I.n)) := fun x => by
    have h := sqrt_near_low hs (I.Vtr q.h q.w q.all q.a e x)
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * z / √(I.n))
    calc 2 * z * (√s / √(I.n)) * (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s)
        = 2 * z / √(I.n) * (√s * (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h1 : ∫ x, 2 * z * √(s / I.n) * (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s) ∂I.law
      = 2 * z * √(s / I.n) * ∫ x, (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s) ∂I.law := integral_const_mul _ _
  have h2 : ∫ x, (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s) ∂I.law
      = ∫ x, (1 : ℝ) ∂I.law - ∫ x, |I.Vtr q.h q.w q.all q.a e x - s| / s ∂I.law :=
    integral_sub (integrable_const 1) (hi.div_const _)
  have h3 : 2 * z * √(s / I.n) * (1 - (∫ x, |I.Vtr q.h q.w q.all q.a e x - s| ∂I.law) / s)
      = ∫ x, 2 * z * √(s / I.n) * (1 - |I.Vtr q.h q.w q.all q.a e x - s| / s) ∂I.law := by
    rw [h1, h2, integral_div, integral_const, probReal_univ, one_smul]
  rw [h3]
  exact (ofReal_integral_le _).trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x))

theorem readWidth_ge {κ : Const} (I : Inst.{u} κ) {h : ℕ} {w : ℝ} (all : Bool) (hh : 1 ≤ h) (hhb : h ≤ I.b)
    (hw : |w - 1| ≤ 2 * h / I.b) {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (2 * z * √(s / I.n) *
      (1 - srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law) / s)) ≤ readWidth I h w all z := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * z * √(s / I.n) := ⟨_, rfl⟩
  let X : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → ℝ := fun a e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law
  have hcard : 0 < (srcs κ.K I.b h).card := Finset.card_pos.2 (Pooled.srcs_nonempty hhb)
  have hN0 : (0 : ℝ) < (srcs κ.K I.b h).card * 2 ^ (κ.K * I.b) := by positivity
  have h1 : ENNReal.ofReal (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, c * (1 - X a e / s))
      ≤ ∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool,
          ∫⁻ x, ENNReal.ofReal (2 * (z * √(I.Vtr h w all a e x / I.n))) ∂I.law := by
    refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun a ha => (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_))
    rw [hc]
    exact width_one_ge I ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hw⟩ e hz hs
  have h2 : (((srcs κ.K I.b h).card : ℝ≥0∞) * 2 ^ (κ.K * I.b)) = ENNReal.ofReal ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  unfold readWidth
  rw [h2]
  refine le_trans ?_ (ENNReal.div_le_div_right h1 _)
  rw [← ENNReal.ofReal_div_of_pos hN0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h3 : (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, c * (1 - X a e / s)) / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))
      = srcMean h fun a => signMean fun e => c * (1 - X a e / s) := by
    unfold srcMean signMean
    rw [← Finset.sum_div, div_div, mul_comm (2 ^ (κ.K * I.b) : ℝ)]
  rw [h3, ← hc]
  have h4 : ∀ a, signMean (fun e => c * (1 - X a e / s)) = c * (1 - signMean (fun e => X a e) / s) := fun a => by
    have e1 : (fun e => c * (1 - X a e / s)) = fun e => c * (1 + X a e * (-(1 / s))) := by funext e; ring
    rw [e1, Pooled.signMean_eq, Pooled.signMean_eq, Pooled.avg_const_mul, Pooled.avg_add, Pooled.avg_const ⟨fun _ => true, Finset.mem_univ _⟩]
    have e2 : Pooled.avg Finset.univ (fun e => X a e * (-(1 / s))) = Pooled.avg Finset.univ (fun e => X a e) * (-(1 / s)) := by
      unfold Pooled.avg; rw [← Finset.sum_mul]; ring
    rw [e2]; ring
  simp only [h4]
  have e1 : (fun a => c * (1 - signMean (fun e => X a e) / s)) = fun a => c * (1 + signMean (fun e => X a e) * (-(1 / s))) := by
    funext a; ring
  rw [e1, Pooled.srcMean_eq, Pooled.srcMean_eq, Pooled.avg_const_mul, Pooled.avg_add, Pooled.avg_const (Pooled.srcs_nonempty hhb)]
  have e2 : Pooled.avg (srcs κ.K I.b h) (fun a => signMean (fun e => X a e) * (-(1 / s)))
      = Pooled.avg (srcs κ.K I.b h) (fun a => signMean fun e => X a e) * (-(1 / s)) := by
    unfold Pooled.avg; rw [← Finset.sum_mul]; ring
  rw [e2]
  show c * (1 - Pooled.avg (srcs κ.K I.b h) (fun a => signMean fun e => X a e) / s) = _
  ring

theorem read_width_ge (κ : Const) {z : ℝ} (hz : 0 < z) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
      ENNReal.ofReal ((1 - η) * (2 * z * √(I.cv.s2 I.P / I.n))) ≤ readWidth I h w all z := by
  obtain ⟨N, hN⟩ := read_L1.{u} κ hρ (show 0 < σ ^ 2 * η by positivity)
  refine ⟨N, fun I h w all hb hr hs => ?_⟩
  have hs0 : 0 < I.cv.s2 I.P := lt_of_lt_of_le (by positivity) hs
  obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two I.two_le_b)
  refine (ENNReal.ofReal_le_ofReal ?_).trans (readWidth_ge I all hh hhb hr.2.2 hz hs0)
  rw [mul_comm (1 - η)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := hN I h w all hb hr
  have h2 : srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / I.cv.s2 I.P ≤ η := by
    rw [div_le_iff₀ hs0]
    nlinarith
  linarith

lemma readOK_sqrt {b : ℕ} (hb : 16 ≤ b) {ρ : ℝ} (hρ : ρ ≤ 1 / 4) : ReadOK ρ b (Nat.sqrt b) 1 := by
  have hb0 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hbp : (0 : ℝ) < b := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (b : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have q4 : q ^ 4 = b := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hbp.le]; norm_num
  have q2 : 2 ≤ q := by
    by_contra h
    push Not at h
    have : q ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ h hq0.le (by norm_num)
    rw [q4] at this; norm_num at this; linarith
  have s1 : ((Nat.sqrt b : ℕ) : ℝ) ^ 2 ≤ b := by exact_mod_cast (by have := Nat.sqrt_le' b; simpa using this : Nat.sqrt b ^ 2 ≤ b)
  have s2 : (b : ℝ) < ((Nat.sqrt b : ℕ) + 1 : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt' b
    exact_mod_cast this
  have hs0 : (0 : ℝ) ≤ (Nat.sqrt b : ℕ) := Nat.cast_nonneg _
  have lo : q ^ 2 - 1 < (Nat.sqrt b : ℕ) := by
    have : q ^ 2 < (Nat.sqrt b : ℕ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [← pow_mul]; norm_num; rw [q4]; exact s2)
    linarith
  have hi : ((Nat.sqrt b : ℕ) : ℝ) ≤ q ^ 2 :=
    le_of_sq_le_sq (by rw [← pow_mul]; norm_num; rw [q4]; exact s1) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · calc (b : ℝ) ^ ρ ≤ (b : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hρ
      _ = q := hq.symm
      _ ≤ q ^ 2 - 1 := by nlinarith
      _ ≤ _ := lo.le
  · calc ((Nat.sqrt b : ℕ) : ℝ) ≤ q ^ 2 := hi
      _ ≤ q ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = (b : ℝ) ^ (3 / 4 : ℝ) := by
          rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hbp.le]; norm_num
      _ ≤ (b : ℝ) ^ (1 - ρ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  · rw [sub_self, abs_zero]; positivity

/-- Keeping the training run costs exactly the factor 1. Uniformly over all instances of the
class given by `κ` with true variance at least `σ²`: for large sample sizes the coverage of the
interval read from the training run is within `η` of `1-α`, and the ratio of its expected width
to the true width `2z_{α/2}√(s²/n)` lies in `[1-η, 1+η]`. -/
theorem read_ratio (κ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
      |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
      ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) ≤ readWidth I h w all (zq (α / 2)) ∧
      readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨N₁, H₁⟩ := read_cover.{u} κ h0 h1 hσ hρ hη
  obtain ⟨N₂, H₂⟩ := read_width_ge.{u} κ hz hσ hρ hη
  obtain ⟨N₃, H₃⟩ := read_width.{u} κ hz hσ hρ hη
  exact ⟨max N₁ (max N₂ N₃), fun I h w all hb hr hs =>
    ⟨H₁ I h w all ((le_max_left _ _).trans hb) hr hs,
      H₂ I h w all (((le_max_left _ _).trans (le_max_right _ _)).trans hb) hr hs,
      H₃ I h w all (((le_max_right _ _).trans (le_max_right _ _)).trans hb) hr hs⟩⟩

end PolyPrice
