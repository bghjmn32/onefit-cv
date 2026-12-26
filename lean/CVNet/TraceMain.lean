import CVNet.ReadTan
import CVNet.Comb
import CVNet.StatD
import CVNet.PooledReading.LinearError
import CVNet.PooledReading.SourceError
import CVNet.PooledReading.SignError
/-! # Main theorem: error bars read from a single training pass -/

open MeasureTheory Finset

namespace CVNet
universe u

namespace Pooled
open ScoreAux

theorem avg_abs_sub_le {α : Type*} {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ} {c d δ : ℝ}
    (h : ∀ i ∈ s, |f i - c| ≤ d + g i / δ) : |avg s f - c| ≤ d + avg s g / δ := by
  have h1 : avg s f ≤ avg s (fun i => (c + d) + δ⁻¹ * g i) := avg_mono fun i hi => by
    have := (abs_le.1 (h i hi)).2
    rw [div_eq_inv_mul] at this
    linarith
  have h2 : avg s (fun i => (c - d) + -δ⁻¹ * g i) ≤ avg s f := avg_mono fun i hi => by
    have := (abs_le.1 (h i hi)).1
    rw [div_eq_inv_mul] at this
    linarith
  rw [avg_add, avg_const hs, avg_const_mul] at h1 h2
  rw [abs_le, div_eq_inv_mul]
  constructor <;> linarith

theorem npow_half_le {κ : Const} (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (ε : ℝ) :
    I.n ^ (-(1 / 2 : ℝ) + ε) ≤ I.n ^ ε * √((h : ℝ) / I.b) := by
  have hn : 0 < I.n := I.n_pos
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hbn : (I.b : ℝ) ≤ I.n := b_le_n I
  rw [add_comm, Real.rpow_add hn]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  calc (I.n)⁻¹ ≤ (I.b : ℝ)⁻¹ := inv_anti₀ hb0 hbn
    _ = 1 / I.b := (one_div _).symm
    _ ≤ h / I.b := div_le_div_of_nonneg_right hh1 hb0.le

theorem int_abs_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : AM μ f) (hg : AM μ g) : ∫ x, |f x + g x| ∂μ ≤ ∫ x, |f x| ∂μ + ∫ x, |g x| ∂μ := by
  rw [← integral_add hf.abs.integrable hg.abs.integrable]
  exact integral_mono (hf.add hg).abs.integrable (hf.abs.integrable.add hg.abs.integrable)
    fun x => abs_add_le _ _

theorem split_L1 {κ : Const} (I : Inst.{u} κ) (q : SrcIx I) (e : Pt κ.K I.b → Bool) :
    ∫ x, |I.Vtr q.h q.w q.all q.a e x - I.cv.s2 I.P| ∂I.law
      ≤ ∫ x, |I.S.ChatSign κ.T q.h q.w q.all x q.a e - I.S.Chat κ.T q.h q.w q.all x q.a| ∂I.law
        + (∫ x, |QA I q.h q.a x - Qform (I.cv.delTable x)| ∂I.law
        + (∫ x, |I.S.Chat κ.T q.h q.w q.all x q.a - QA I q.h q.a x| ∂I.law
        + (∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law
        + ∫ x, |Qform (I.cv.delTable x) - I.cv.Cn I.P| ∂I.law))) := by
  have hs2 := (s2_decomp κ.two_le_K (le_trans one_le_two I.two_le_b) I.P I.cv (cond_bdd κ I)).1
  have b1 := am_sub (am_ChatSign I q e) (am_Chat I q)
  have b2 := am_sub (am_QA I q.h q.a) (am_Qform I)
  have b3 := am_sub (am_Chat I q) (am_QA I q.h q.a)
  have b4 := am_sub (am_Dhat I) (AM.const (I.cv.Dn I.P))
  have b5 := am_sub (am_Qform I) (AM.const (I.cv.Cn I.P))
  have hx : ∀ x, I.Vtr q.h q.w q.all q.a e x - I.cv.s2 I.P
      = (I.S.ChatSign κ.T q.h q.w q.all x q.a e - I.S.Chat κ.T q.h q.w q.all x q.a)
        + ((QA I q.h q.a x - Qform (I.cv.delTable x))
        + ((I.S.Chat κ.T q.h q.w q.all x q.a - QA I q.h q.a x)
        + ((I.cv.Dhat x - I.cv.Dn I.P) + (Qform (I.cv.delTable x) - I.cv.Cn I.P)))) := by
    intro x
    rw [hs2]; unfold Inst.Vtr; ring
  simp only [hx]
  exact (int_abs_add_le b1 (b2.add (b3.add (b4.add b5)))).trans (add_le_add le_rfl
    ((int_abs_add_le b2 (b3.add (b4.add b5))).trans (add_le_add le_rfl
      ((int_abs_add_le b3 (b4.add b5)).trans (add_le_add le_rfl (int_abs_add_le b4 b5))))))

theorem trace_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), 1 ≤ h → h ≤ I.b → |w - 1| ≤ 2 * h / I.b →
      srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Dhat_L1.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := Qd_L1.{u} κ hε
  obtain ⟨C₃, hC₃0, hC₃⟩ := line_L1.{u} κ hε
  obtain ⟨C₄, hC₄0, hC₄⟩ := design_L1.{u} κ hε
  obtain ⟨C₅, hC₅0, hC₅⟩ := sign_L1.{u} κ hε
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by positivity, fun I h w all hh hb hw => ?_⟩
  have hn : 0 < I.n := I.n_pos
  set N : ℝ := I.n ^ ε with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn _
  set ρ : ℝ := √((h : ℝ) / I.b) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set s : ℝ := 1 / √(h : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hhalf : I.n ^ (-(1 / 2 : ℝ) + ε) ≤ N * ρ := npow_half_le I hh ε
  have hD : ∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law ≤ C₁ * (N * ρ) :=
    (hC₁ I).2.trans (mul_le_mul_of_nonneg_left hhalf hC₁0)
  have hQ : ∫ x, |Qform (I.cv.delTable x) - I.cv.Cn I.P| ∂I.law ≤ C₂ * (N * ρ) :=
    (hC₂ I).2.trans (mul_le_mul_of_nonneg_left hhalf hC₂0)
  have h1 : ∀ a ∈ srcs κ.K I.b h,
      signMean (fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law)
        ≤ (C₅ * N * s + (C₁ + C₂ + C₃) * (N * ρ))
          + ∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law := by
    intro a ha
    let q : SrcIx I := ⟨h, a, w, all, hh, hb, mem_srcs.1 ha, hw⟩
    have h3 : ∫ x, |I.S.Chat κ.T h w all x a - QA I h a x| ∂I.law ≤ C₃ * N * ρ := hC₃ I q
    have h5 : signMean (fun e => ∫ x, |I.S.ChatSign κ.T h w all x a e
        - I.S.Chat κ.T h w all x a| ∂I.law) ≤ C₅ * N * s := hC₅ I q
    calc signMean (fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law)
        ≤ signMean (fun e => (∫ x, |I.S.ChatSign κ.T h w all x a e
              - I.S.Chat κ.T h w all x a| ∂I.law)
            + (∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law
              + (∫ x, |I.S.Chat κ.T h w all x a - QA I h a x| ∂I.law
              + (∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law
              + ∫ x, |Qform (I.cv.delTable x) - I.cv.Cn I.P| ∂I.law)))) := by
          rw [signMean_eq, signMean_eq]
          exact avg_mono fun e _ => split_L1 I q e
      _ = signMean (fun e => ∫ x, |I.S.ChatSign κ.T h w all x a e
              - I.S.Chat κ.T h w all x a| ∂I.law)
            + (∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law
              + (∫ x, |I.S.Chat κ.T h w all x a - QA I h a x| ∂I.law
              + (∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law
              + ∫ x, |Qform (I.cv.delTable x) - I.cv.Cn I.P| ∂I.law))) := by
          rw [signMean_eq, signMean_eq, avg_add, avg_const ⟨fun _ => true, Finset.mem_univ _⟩]
      _ ≤ _ := by linarith
  calc srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law)
      ≤ srcMean h (fun a => (C₅ * N * s + (C₁ + C₂ + C₃) * (N * ρ))
          + ∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law) := by
        rw [srcMean_eq, srcMean_eq]; exact avg_mono h1
    _ = (C₅ * N * s + (C₁ + C₂ + C₃) * (N * ρ))
          + srcMean h (fun a => ∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law) := by
        rw [srcMean_eq, srcMean_eq, avg_add, avg_const (srcs_nonempty hb)]
    _ ≤ (C₅ * N * s + (C₁ + C₂ + C₃) * (N * ρ)) + C₄ * N * s := add_le_add le_rfl (hC₄ I h hh hb)
    _ ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * N * (ρ + s) := by
        have e1 : 0 ≤ (C₄ + C₅) * (N * ρ) := by positivity
        have e2 : 0 ≤ (C₁ + C₂ + C₃) * (N * s) := by positivity
        nlinarith

theorem rate_le {b h : ℕ} (hb : 1 ≤ b) (hh : 1 ≤ h) {τ : ℝ} (h1 : (b : ℝ) ^ τ ≤ h)
    (h2 : (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) :
    √((h : ℝ) / b) + 1 / √(h : ℝ) ≤ 2 * (b : ℝ) ^ (-(τ / 2)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have e : (b : ℝ) ^ (-(τ / 2)) = √((b : ℝ) ^ (-τ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb0.le]; congr 1; ring
  have a1 : √((h : ℝ) / b) ≤ (b : ℝ) ^ (-(τ / 2)) := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hb0]
    refine h2.trans (le_of_eq ?_)
    rw [show (1 - τ) = -τ + 1 by ring, Real.rpow_add hb0, Real.rpow_one]
  have a2 : 1 / √(h : ℝ) ≤ (b : ℝ) ^ (-(τ / 2)) := by
    rw [e, Real.rpow_neg hb0.le, Real.sqrt_inv, ← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hb0 _)) (Real.sqrt_le_sqrt h1)
  linarith

theorem exists_nat_rpow_le (c : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b → c * (b : ℝ) ^ (-y) ≤ t := by
  have h := ((tendsto_rpow_neg_atTop hy).const_mul c).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds ht))
  exact ⟨N, fun b hb => (hN b hb).le⟩

theorem trace_cover (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ,
      ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        |w - 1| ≤ 2 * h / I.b → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h w all a e x)}) - (1 - α)| ≤ η := by
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ hz (η / 2) (half_pos hη)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂0, hL⟩ := trace_L1.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_le C₁ (y := 1 / 4) (by norm_num) hδ
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_le (2 * C₂ * (κ.K : ℝ) ^ (τ / 4)) (y := τ / 4) (by positivity)
    (mul_pos hδ (half_pos hη))
  refine ⟨max N₁ N₂, fun I h w all hNb h1 h2 hw hs2 => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb1 : (1 : ℝ) ≤ I.b := one_le_b_real I
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos hb1
  have hbn : (I.b : ℝ) ≤ I.n := b_le_n I
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  -- `1 ≤ h ≤ b`
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 hτ.le).trans h1
    exact_mod_cast this
  have hhb : h ≤ I.b := by
    have : (h : ℝ) ≤ I.b := h2.trans (by
      calc (I.b : ℝ) ^ (1 - τ) ≤ (I.b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = I.b := Real.rpow_one _)
    exact_mod_cast this
  -- `Λ / √n ≤ δ`
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans ?_ (hN₁ I.b ((le_max_left _ _).trans hNb))
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) ≤ _
    have e : I.n ^ (1 / 4 : ℝ) / √(I.n) = I.n ^ (-(1 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
    rw [mul_div_assoc, e]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)
  have hE : srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law)
      ≤ δ * (η / 2) := by
    refine (hL I h w all hh hhb hw).trans (le_trans ?_ (hN₂ I.b ((le_max_right _ _).trans hNb)))
    have h3 := rate_le (by exact_mod_cast hb1) hh h1 h2
    have e : I.n ^ (τ / 4) = (κ.K : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (τ / 4) := by
      unfold Inst.n; exact Real.mul_rpow hK0.le hb0.le
    have e2 : (I.b : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (-(τ / 2)) = (I.b : ℝ) ^ (-(τ / 4)) := by
      rw [← Real.rpow_add hb0]; congr 1; ring
    calc C₂ * I.n ^ (τ / 4) * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))
        ≤ C₂ * I.n ^ (τ / 4) * (2 * (I.b : ℝ) ^ (-(τ / 2))) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hC₂0 (Real.rpow_nonneg hn.le _))
      _ = 2 * C₂ * (κ.K : ℝ) ^ (τ / 4) * ((I.b : ℝ) ^ (τ / 4) * (I.b : ℝ) ^ (-(τ / 2))) := by rw [e]; ring
      _ = _ := by rw [e2]
  have hcov : ∀ a ∈ srcs κ.K I.b h, ∀ e : Pt κ.K I.b → Bool,
      |I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h w all a e x)} - (1 - α)|
        ≤ η / 2 + (∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / δ := by
    intro a ha e
    let q : SrcIx I := ⟨h, a, w, all, hh, hhb, mem_srcs.1 ha, hw⟩
    exact H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 hΛ (I.Vtr h w all a e)
      (am_Vtr I q e).integrable
  have h4 : ∀ a ∈ srcs κ.K I.b h,
      |signMean (fun e => I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)|
          ≤ z * √(I.Vtr h w all a e x)}) - (1 - α)|
        ≤ η / 2 + signMean (fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / δ := by
    intro a ha
    rw [signMean_eq, signMean_eq]
    exact avg_abs_sub_le ⟨fun _ => true, Finset.mem_univ _⟩ fun e _ => hcov a ha e
  have h5 := avg_abs_sub_le (srcs_nonempty (K := κ.K) hhb) h4
  rw [← srcMean_eq, ← srcMean_eq] at h5
  refine h5.trans ?_
  have h6 : srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / δ
      ≤ η / 2 := by
    rw [div_le_iff₀ hδ]; linarith
  linarith

end Pooled

/-- Main theorem for reading the correction from a single training pass. The number of folds, the
number of steps and all constants are fixed; the statement is uniform over all sample sizes,
dimensions, training procedures and laws that satisfy `GDHyp`, and over all numbers `1 ≤ h ≤ b`
of sources per fold. (1) `E|V̂ᵗʳ - s²| ≤ C_ε n^ε (√(h/b) + 1/√h)`, averaged over the data, the
choice of the sources and the signs. (2) For `b^τ ≤ h ≤ b^{1-τ}` and `s² ≥ σ²`, the coverage of
`R̂ ± z √(V̂ᵗʳ/n)` tends to `1 - α` uniformly over the instances. The requirement on `w` holds
for `w = 1` and for `w = 1/(1-h/b)` with `h ≤ b/2`. -/
theorem trace_reading (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), 1 ≤ h → h ≤ I.b →
      |w - 1| ≤ 2 * h / I.b →
        srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        |w - 1| ≤ 2 * h / I.b → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h w all a e x)}) - (1 - α)| ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => Pooled.trace_cover κ hσ hz hτ hη⟩
  obtain ⟨C, _, hC⟩ := Pooled.trace_L1.{u} κ hε
  exact ⟨C, hC⟩

end CVNet
