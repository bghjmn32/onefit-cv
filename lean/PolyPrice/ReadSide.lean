import PolyPrice.Duo
/-! # Keeping the training run: uniform coverage and width -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable CVNet
universe u

lemma isTwoSided_zq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : IsTwoSided (zq (α / 2)) α := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨hz, ?_⟩
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal gauss_one_ne_zero
  have e1 : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  have e2 := Phi_neg (zq (α / 2))
  have e3 : (gaussianReal 0 1).real (Set.Iio (-(zq (α / 2)))) = Phi (-(zq (α / 2))) := measureReal_congr Iio_ae_eq_Iic
  have e4 : Set.Iio (-(zq (α / 2))) ∪ Set.Icc (-(zq (α / 2))) (zq (α / 2)) = Set.Iic (zq (α / 2)) :=
    Set.Iio_union_Icc_eq_Iic (by linarith)
  have hd : Disjoint (Set.Iio (-(zq (α / 2)))) (Set.Icc (-(zq (α / 2))) (zq (α / 2))) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_le.2 hx)
  have e5 := measureReal_union (μ := gaussianReal 0 1) hd measurableSet_Icc
  rw [e4, e3] at e5
  have e6 : (gaussianReal 0 1).real (Set.Iic (zq (α / 2))) = Phi (zq (α / 2)) := rfl
  linarith

section
variable {κ : Const} (I : Inst.{u} κ)

lemma cover_iff {n : ℝ} (hn : 0 < n) (z V r R : ℝ) :
    (r - z * √(V / n) ≤ R ∧ R ≤ r + z * √(V / n)) ↔ |√n * (r - R)| ≤ z * √V := by
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have e : z * √(V / n) = z * √V / √n := by rw [Real.sqrt_div' V hn.le, mul_div_assoc]
  rw [e, abs_mul, abs_of_pos hs, mul_comm (√n), ← le_div_iff₀ hs, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma readCover_eq (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) :
    readCover I h w all z = srcMean h fun a => signMean fun e => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h w all a e x)} := by
  unfold readCover
  simp only [cover_iff I.n_pos]

end

theorem read_cover (κ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
      |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := (trace_reading.{u} κ).2 σ hσ _ α (isTwoSided_zq h0 h1) ρ hρ η hη
  refine ⟨N, fun I h w all hb hr hs => ?_⟩
  rw [readCover_eq]
  exact hN I h w all hb hr.1 hr.2.1 hr.2.2 hs

lemma ReadOK.range {ρ : ℝ} (hρ : 0 < ρ) {b h : ℕ} {w : ℝ} (hb : 1 ≤ b) (hr : ReadOK ρ b h w) : 1 ≤ h ∧ h ≤ b := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 hρ.le).trans hr.1
    exact_mod_cast this
  · have : (h : ℝ) ≤ b := hr.2.1.trans (by
      calc (b : ℝ) ^ (1 - ρ) ≤ (b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = b := Real.rpow_one _)
    exact_mod_cast this

theorem read_L1 (κ : Const) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w →
      srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) ≤ t := by
  obtain ⟨C, hC⟩ := (trace_reading.{u} κ).1 (ρ / 4) (by positivity)
  obtain ⟨N, hN⟩ := Pooled.exists_nat_rpow_le (2 * |C| * (κ.K : ℝ) ^ (ρ / 4)) (y := ρ / 4) (by positivity) ht
  refine ⟨N, fun I h w all hNb hr => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb : 1 ≤ I.b := le_trans one_le_two I.two_le_b
  have hb0 : (0 : ℝ) < I.b := by exact_mod_cast hb
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  obtain ⟨hh, hhb⟩ := hr.range hρ hb
  refine (hC I h w all hh hhb hr.2.2).trans (le_trans ?_ (hN I.b hNb))
  have h3 := Pooled.rate_le hb hh hr.1 hr.2.1
  have h4 : 0 ≤ √((h : ℝ) / I.b) + 1 / √(h : ℝ) := by positivity
  have hp : 0 ≤ I.n ^ (ρ / 4) := Real.rpow_nonneg hn.le _
  have e : I.n ^ (ρ / 4) = (κ.K : ℝ) ^ (ρ / 4) * (I.b : ℝ) ^ (ρ / 4) := by
    unfold Inst.n; exact Real.mul_rpow hK0.le hb0.le
  have e2 : (I.b : ℝ) ^ (ρ / 4) * (I.b : ℝ) ^ (-(ρ / 2)) = (I.b : ℝ) ^ (-(ρ / 4)) := by
    rw [← Real.rpow_add hb0]; congr 1; ring
  calc C * I.n ^ (ρ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))
      ≤ |C| * I.n ^ (ρ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hp) h4
    _ ≤ |C| * I.n ^ (ρ / 4) * (2 * (I.b : ℝ) ^ (-(ρ / 2))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C) hp)
    _ = 2 * |C| * (κ.K : ℝ) ^ (ρ / 4) * ((I.b : ℝ) ^ (ρ / 4) * (I.b : ℝ) ^ (-(ρ / 2))) := by rw [e]; ring
    _ = _ := by rw [e2]

lemma sqrt_near {s : ℝ} (hs : 0 < s) (V : ℝ) : √V ≤ √s * (1 + |V - s| / (2 * s)) := by
  have h0 : 0 ≤ |V - s| / (2 * s) := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hs.le]
  have h1 : s * (1 + |V - s| / (2 * s)) ^ 2 = s + |V - s| + s * (|V - s| / (2 * s)) ^ 2 := by field_simp; ring
  rw [h1]
  have h2 : 0 ≤ s * (|V - s| / (2 * s)) ^ 2 := by positivity
  linarith [le_abs_self (V - s)]

lemma width_one {κ : Const} (I : Inst.{u} κ) (q : SrcIx I) (e : Pt κ.K I.b → Bool) {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (2 * (z * √(I.Vtr q.h q.w q.all q.a e x / I.n))) ∂I.law
      ≤ ENNReal.ofReal (2 * z * √(s / I.n) * (1 + (∫ x, |I.Vtr q.h q.w q.all q.a e x - s| ∂I.law) / (2 * s))) := by
  have hn := I.n_pos
  have hsn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have hi : Integrable (fun x => |I.Vtr q.h q.w q.all q.a e x - s|) I.law :=
    ((Pooled.am_Vtr I q e).integrable.sub (integrable_const s)).abs
  have hj : Integrable (fun x => 2 * z * √(s / I.n) * (1 + |I.Vtr q.h q.w q.all q.a e x - s| / (2 * s))) I.law :=
    ((integrable_const 1).add (hi.div_const _)).const_mul _
  have hp : ∀ x, 2 * (z * √(I.Vtr q.h q.w q.all q.a e x / I.n))
      ≤ 2 * z * √(s / I.n) * (1 + |I.Vtr q.h q.w q.all q.a e x - s| / (2 * s)) := fun x => by
    have h := sqrt_near hs (I.Vtr q.h q.w q.all q.a e x)
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * z / √(I.n))
    calc 2 * (z * (√(I.Vtr q.h q.w q.all q.a e x) / √(I.n))) = 2 * z / √(I.n) * √(I.Vtr q.h q.w q.all q.a e x) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : ∫ x, 2 * z * √(s / I.n) * (1 + |I.Vtr q.h q.w q.all q.a e x - s| / (2 * s)) ∂I.law
      = 2 * z * √(s / I.n) * ∫ x, (1 + |I.Vtr q.h q.w q.all q.a e x - s| / (2 * s)) ∂I.law := integral_const_mul _ _
  have h2 : ∫ x, (1 + |I.Vtr q.h q.w q.all q.a e x - s| / (2 * s)) ∂I.law
      = ∫ x, (1 : ℝ) ∂I.law + ∫ x, |I.Vtr q.h q.w q.all q.a e x - s| / (2 * s) ∂I.law :=
    integral_add (integrable_const 1) (hi.div_const _)
  rw [h1, h2, integral_div, integral_const, probReal_univ, one_smul]

theorem readWidth_le {κ : Const} (I : Inst.{u} κ) {h : ℕ} {w : ℝ} (all : Bool) (hh : 1 ≤ h) (hhb : h ≤ I.b)
    (hw : |w - 1| ≤ 2 * h / I.b) {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : 0 < s) :
    readWidth I h w all z ≤ ENNReal.ofReal (2 * z * √(s / I.n) *
      (1 + srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law) / (2 * s))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * z * √(s / I.n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  let X : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → ℝ := fun a e => ∫ x, |I.Vtr h w all a e x - s| ∂I.law
  have hX : ∀ a e, 0 ≤ X a e := fun a e => integral_nonneg fun x => abs_nonneg _
  have hcard : 0 < (srcs κ.K I.b h).card := Finset.card_pos.2 (Pooled.srcs_nonempty hhb)
  have hN0 : (0 : ℝ) < (srcs κ.K I.b h).card * 2 ^ (κ.K * I.b) := by positivity
  have h1 : (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool,
      ∫⁻ x, ENNReal.ofReal (2 * (z * √(I.Vtr h w all a e x / I.n))) ∂I.law)
      ≤ ENNReal.ofReal (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, c * (1 + X a e / (2 * s))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun e _ => by have := hX a e; positivity]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by have := hX a e; positivity]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hc]
    exact width_one I ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hw⟩ e hz hs
  have h2 : (((srcs κ.K I.b h).card : ℝ≥0∞) * 2 ^ (κ.K * I.b)) = ENNReal.ofReal ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  unfold readWidth
  rw [h2]
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hN0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h3 : (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, c * (1 + X a e / (2 * s))) / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))
      = srcMean h fun a => signMean fun e => c * (1 + X a e / (2 * s)) := by
    unfold srcMean signMean
    rw [← Finset.sum_div, div_div, mul_comm (2 ^ (κ.K * I.b) : ℝ)]
  rw [h3, ← hc]
  have h4 : ∀ a, signMean (fun e => c * (1 + X a e / (2 * s))) = c * (1 + signMean (fun e => X a e) / (2 * s)) := fun a => by
    rw [Pooled.signMean_eq, Pooled.signMean_eq, Pooled.avg_const_mul, Pooled.avg_add, Pooled.avg_const ⟨fun _ => true, Finset.mem_univ _⟩]
    congr 2
    unfold Pooled.avg; rw [← Finset.sum_div]; ring
  simp only [h4]
  rw [Pooled.srcMean_eq, Pooled.srcMean_eq, Pooled.avg_const_mul, Pooled.avg_add, Pooled.avg_const (Pooled.srcs_nonempty hhb)]
  congr 2
  unfold Pooled.avg; rw [← Finset.sum_div]; ring

theorem read_err (κ : Const) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w → ∀ D : ℝ, |I.cv.s2 I.P - D| ≤ t →
      readErr I h w all D ≤ ENNReal.ofReal (2 * t) := by
  obtain ⟨N, hN⟩ := read_L1.{u} κ hρ ht
  refine ⟨N, fun I h w all hNb hr D hD => ?_⟩
  obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two I.two_le_b)
  have h0 := hN I h w all hNb hr
  let X : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → ℝ := fun a e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law
  have hX : ∀ a e, 0 ≤ X a e := fun a e => integral_nonneg fun x => abs_nonneg _
  have ht0 : 0 ≤ t := ht.le
  have hcard : 0 < (srcs κ.K I.b h).card := Finset.card_pos.2 (Pooled.srcs_nonempty hhb)
  have hN0 : (0 : ℝ) < (srcs κ.K I.b h).card * 2 ^ (κ.K * I.b) := by positivity
  have one : ∀ a ∈ srcs κ.K I.b h, ∀ e : Pt κ.K I.b → Bool,
      ∫⁻ x, ENNReal.ofReal |I.Vtr h w all a e x - D| ∂I.law ≤ ENNReal.ofReal (X a e + t) := fun a ha e => by
    have hi : Integrable (fun x => |I.Vtr h w all a e x - I.cv.s2 I.P|) I.law :=
      ((Pooled.am_Vtr I ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hr.2.2⟩ e).integrable.sub (integrable_const _)).abs
    have hj : Integrable (fun x => |I.Vtr h w all a e x - I.cv.s2 I.P| + t) I.law := hi.add (integrable_const t)
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      ((abs_sub_le _ (I.cv.s2 I.P) D).trans (add_le_add_right hD _))).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x => by positivity),
      integral_add hi (integrable_const t), integral_const, probReal_univ, one_smul]
  have h1 : (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, ∫⁻ x, ENNReal.ofReal |I.Vtr h w all a e x - D| ∂I.law)
      ≤ ENNReal.ofReal (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, (X a e + t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun e _ => by have := hX a e; positivity]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by have := hX a e; positivity]
    exact Finset.sum_le_sum fun e _ => one a ha e
  have h2 : (((srcs κ.K I.b h).card : ℝ≥0∞) * 2 ^ (κ.K * I.b)) = ENNReal.ofReal ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  unfold readErr
  rw [h2]
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hN0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool, (X a e + t)) / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))
      = srcMean h fun a => signMean fun e => X a e + t := by
    unfold srcMean signMean
    rw [← Finset.sum_div, div_div, mul_comm (2 ^ (κ.K * I.b) : ℝ)]
  rw [h3]
  have h4 : ∀ a, signMean (fun e => X a e + t) = signMean (fun e => X a e) + t := fun a => by
    rw [Pooled.signMean_eq, Pooled.signMean_eq, Pooled.avg_add, Pooled.avg_const ⟨fun _ => true, Finset.mem_univ _⟩]
  simp only [h4]
  rw [Pooled.srcMean_eq, Pooled.avg_add, Pooled.avg_const (Pooled.srcs_nonempty hhb), ← Pooled.srcMean_eq]
  show srcMean h (fun a => signMean fun e => X a e) + t ≤ 2 * t
  have h5 : srcMean h (fun a => signMean fun e => X a e) ≤ t := h0
  linarith

theorem read_width (κ : Const) {z : ℝ} (hz : 0 < z) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
      readWidth I h w all z ≤ ENNReal.ofReal ((1 + η) * (2 * z * √(I.cv.s2 I.P / I.n))) := by
  obtain ⟨N, hN⟩ := read_L1.{u} κ hρ (show 0 < 2 * σ ^ 2 * η by positivity)
  refine ⟨N, fun I h w all hb hr hs => ?_⟩
  have hs0 : 0 < I.cv.s2 I.P := lt_of_lt_of_le (by positivity) hs
  obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two I.two_le_b)
  refine (readWidth_le I all hh hhb hr.2.2 hz hs0).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm (1 + η)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := hN I h w all hb hr
  have h2 : srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / (2 * I.cv.s2 I.P) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end PolyPrice
