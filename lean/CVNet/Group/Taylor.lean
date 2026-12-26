import Mathlib
/-! # Mean value estimates on balls for `C³` functions -/

namespace CVNet
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem grp_norms (f : E → F) {Q : ℝ} {p : E} (h : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f p‖ ≤ Q) :
    ‖f p‖ ≤ Q ∧ ‖fderiv ℝ f p‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ Q := by
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  · have := h 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  · have := h 2 (by norm_num)
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this

theorem grp_lip (g : E → F) (hg : Differentiable ℝ g) {r Q : ℝ}
    (h : ∀ e, ‖e‖ ≤ r → ‖fderiv ℝ g e‖ ≤ Q) {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖g y - g x‖ ≤ Q * ‖y - x‖ :=
  (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hg z) (fun z hz => h z (by simpa using hz)) (by simpa using hx) (by simpa using hy)

theorem grp_lipD (g : E → F) (hg : ContDiff ℝ 2 g) {r Q : ℝ}
    (h : ∀ e, ‖e‖ ≤ r → ‖iteratedFDeriv ℝ 2 g e‖ ≤ Q) {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ Q * ‖y - x‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  refine grp_lip (fderiv ℝ g) (h1.differentiable (by norm_num)) (fun e he => ?_) hx hy
  have := h e he
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this

theorem grp_lip' (g : E → F) (hg : Differentiable ℝ g) {x y : E} {φ : E →L[ℝ] F} {C : ℝ}
    (h : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - φ‖ ≤ C) : ‖g y - g x - φ (y - x)‖ ≤ C * ‖y - x‖ :=
  (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z _ => hg z) h (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

theorem grp_seg_ball {r : ℝ} {x y z : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hz : z ∈ segment ℝ x y) :
    ‖z‖ ≤ r := by
  have := (convex_closedBall (0 : E) r).segment_subset (by simpa using hx) (by simpa using hy) hz
  simpa using this

theorem grp_seg_left {x y z : E} (hz : z ∈ segment ℝ x y) : ‖z - x‖ ≤ ‖y - x‖ :=
  norm_sub_le_of_mem_segment hz

theorem grp_seg_right {x y z : E} (hz : z ∈ segment ℝ x y) : ‖z - y‖ ≤ ‖y - x‖ := by
  rw [segment_symm] at hz
  rw [norm_sub_rev y x]
  exact norm_sub_le_of_mem_segment hz

theorem grp_diff (f : E → F) (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 f ∧ ContDiff ℝ 2 (fderiv ℝ f) ∧ Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ⟨hf.of_le (by norm_num), h1, hf.differentiable (by norm_num), h1.differentiable (by norm_num)⟩

variable (f : E → F) (hf : ContDiff ℝ 3 f) {ρ Q : ℝ}
  (hQ : ∀ e, ‖e‖ ≤ 3 * ρ → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ Q)
include hf hQ

theorem grp_lips {x y : E} (hx : ‖x‖ ≤ 3 * ρ) (hy : ‖y‖ ≤ 3 * ρ) :
    ‖f y - f x‖ ≤ Q * ‖y - x‖ ∧ ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ Q * ‖y - x‖ ∧
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ Q * ‖y - x‖ := by
  obtain ⟨c0, c1, d0, -⟩ := grp_diff f hf
  refine ⟨grp_lip f d0 (fun e he => (grp_norms f (hQ e he)).2.1) hx hy,
    grp_lipD f c0 (fun e he => hQ e he 2 (by norm_num)) hx hy,
    grp_lipD (fderiv ℝ f) c1 (fun e he => ?_) hx hy⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hQ e he 3 (by norm_num)

theorem grp_taylor_one {p q : E} (hp : ‖p‖ ≤ ρ) (hq : ‖q‖ ≤ ρ) :
    ‖f p - f q‖ ≤ Q * ‖p - q‖ ∧ ‖f p - f q - fderiv ℝ f p (p - q)‖ ≤ Q * ‖p - q‖ ^ 2 := by
  obtain ⟨-, -, d0, d1⟩ := grp_diff f hf
  have LL := fun {x y : E} => grp_lips f hf hQ (x := x) (y := y)
  have hρ : 0 ≤ ρ := (norm_nonneg p).trans hp
  have hp3 : ‖p‖ ≤ 3 * ρ := by linarith
  have hq3 : ‖q‖ ≤ 3 * ρ := by linarith
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ p hp3 0 (by norm_num))
  refine ⟨(LL hq3 hp3).1, ?_⟩
  have key : ∀ z ∈ segment ℝ q p, ‖fderiv ℝ f z - fderiv ℝ f p‖ ≤ Q * ‖p - q‖ := by
    intro z hz
    refine (LL hp3 (grp_seg_ball hq3 hp3 hz)).2.1.trans ?_
    exact mul_le_mul_of_nonneg_left (grp_seg_right hz) hQ0
  refine (grp_lip' f d0 key).trans (le_of_eq ?_)
  ring

theorem grp_taylor_two {p pa pb pab : E}
    (hp : ‖p‖ ≤ ρ) (hpa : ‖pa‖ ≤ ρ) (hpb : ‖pb‖ ≤ ρ) (hpab : ‖pab‖ ≤ ρ) :
    ‖f p - f pa - f pb + f pab‖ ≤ Q * (‖p - pa‖ * ‖p - pb‖ + ‖p - pa - pb + pab‖) ∧
    ‖f p - f pa - f pb + f pab - fderiv ℝ f p (p - pa - pb + pab)
        - fderiv ℝ (fderiv ℝ f) p (p - pa) (p - pb)‖
      ≤ Q * (‖p - pa‖ + ‖p - pb‖ + ‖p - pa - pb + pab‖)
          * (‖p - pa - pb + pab‖ + ‖p - pa‖ * ‖p - pb‖) := by
  obtain ⟨-, -, d0, d1⟩ := grp_diff f hf
  have LL := fun {x y : E} => grp_lips f hf hQ (x := x) (y := y)
  have hρ : 0 ≤ ρ := (norm_nonneg p).trans hp
  have hp3 : ‖p‖ ≤ 3 * ρ := by linarith
  have hpab3 : ‖pab‖ ≤ 3 * ρ := by linarith
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ p hp3 0 (by norm_num))
  obtain ⟨a, ha⟩ : ∃ a, a = p - pa := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = p - pb := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = pb - a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = p - pa - pb + pab := ⟨_, rfl⟩
  have hec : pab - c = e := by rw [hc, he, ha]; abel
  have hcp : ‖c - p‖ ≤ ‖a‖ + ‖b‖ := by
    have : c - p = -(a + b) := by rw [hc, hb]; abel
    rw [this, norm_neg]; exact norm_add_le _ _
  have ha2 : ‖a‖ ≤ 2 * ρ := by
    rw [ha]; exact (norm_sub_le _ _).trans (by linarith)
  have hc3 : ‖c‖ ≤ 3 * ρ := by
    rw [hc]; exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E → F, Φ = fun x => f x - f (x - a) := ⟨_, rfl⟩
  have dsh : Differentiable ℝ fun x : E => f (x - a) :=
    d0.comp (differentiable_id.sub_const a)
  have dΦ : Differentiable ℝ Φ := by rw [hΦ]; exact d0.sub dsh
  have fΦ : ∀ z, fderiv ℝ Φ z = fderiv ℝ f z - fderiv ℝ f (z - a) := by
    intro z
    rw [hΦ, fderiv_fun_sub (d0 z) (dsh z), fderiv_comp_sub]
  have split : f p - f pa - f pb + f pab = (Φ p - Φ pb) + (f pab - f c) := by
    have h1 : p - a = pa := by rw [ha]; abel
    rw [hΦ]; simp only [h1, ← hc]; abel
  have segb : ∀ z ∈ segment ℝ pb p, ‖z‖ ≤ ρ := fun z hz => grp_seg_ball hpb hp hz
  have segb3 : ∀ z ∈ segment ℝ pb p, ‖z‖ ≤ 3 * ρ := fun z hz => (segb z hz).trans (by linarith)
  have segba : ∀ z ∈ segment ℝ pb p, ‖z - a‖ ≤ 3 * ρ := fun z hz =>
    (norm_sub_le _ _).trans (by linarith [segb z hz])
  have hbn : ‖p - pb‖ = ‖b‖ := by rw [hb]
  rw [← he, ← ha, ← hb, split]
  constructor
  · have k1 : ‖Φ p - Φ pb‖ ≤ Q * ‖a‖ * ‖b‖ := by
      have := (convex_segment (𝕜 := ℝ) pb p).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ)
        (C := Q * ‖a‖) (fun z _ => dΦ z) (fun z hz => by
          rw [fΦ]
          refine (LL (segba z hz) (segb3 z hz)).2.1.trans (le_of_eq ?_)
          rw [sub_sub_cancel]) (left_mem_segment ℝ pb p) (right_mem_segment ℝ pb p)
      rwa [hbn] at this
    have k2 : ‖f pab - f c‖ ≤ Q * ‖e‖ := by
      have := (LL hc3 hpab3).1
      rwa [hec] at this
    calc ‖(Φ p - Φ pb) + (f pab - f c)‖ ≤ ‖Φ p - Φ pb‖ + ‖f pab - f c‖ := norm_add_le _ _
      _ ≤ Q * ‖a‖ * ‖b‖ + Q * ‖e‖ := add_le_add k1 k2
      _ = Q * (‖a‖ * ‖b‖ + ‖e‖) := by ring
  · have k1 : ‖Φ p - Φ pb - fderiv ℝ (fderiv ℝ f) p a b‖ ≤ Q * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖ := by
      have := grp_lip' Φ dΦ (x := pb) (y := p) (φ := fderiv ℝ (fderiv ℝ f) p a)
        (C := Q * (‖a‖ + ‖b‖) * ‖a‖) (fun z hz => by
          rw [fΦ]
          have h := grp_lip' (fderiv ℝ f) d1 (x := z - a) (y := z) (φ := fderiv ℝ (fderiv ℝ f) p)
            (C := Q * (‖a‖ + ‖b‖)) (fun v hv => by
              refine (LL hp3 (grp_seg_ball (segba z hz) (segb3 z hz) hv)).2.2.trans ?_
              refine mul_le_mul_of_nonneg_left ?_ hQ0
              have e1 : v - p = (v - z) + (z - p) := by abel
              have e2 : ‖v - z‖ ≤ ‖a‖ := by
                have := grp_seg_right hv
                rwa [sub_sub_cancel] at this
              have e3 : ‖z - p‖ ≤ ‖b‖ := by
                have := grp_seg_right hz
                rwa [hbn] at this
              rw [e1]; exact (norm_add_le _ _).trans (add_le_add e2 e3))
          rwa [sub_sub_cancel] at h)
      rwa [← hb] at this
    have k2 : ‖f pab - f c - fderiv ℝ f p e‖ ≤ Q * (‖a‖ + ‖b‖ + ‖e‖) * ‖e‖ := by
      have := grp_lip' f d0 (x := c) (y := pab) (φ := fderiv ℝ f p)
        (C := Q * (‖a‖ + ‖b‖ + ‖e‖)) (fun z hz => by
          refine (LL hp3 (grp_seg_ball hc3 hpab3 hz)).2.1.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hQ0
          have e1 : z - p = (z - c) + (c - p) := by abel
          have e2 : ‖z - c‖ ≤ ‖e‖ := by
            have := grp_seg_left hz
            rwa [hec] at this
          rw [e1]; refine (norm_add_le _ _).trans ?_; linarith)
      rwa [hec] at this
    have e0 : (Φ p - Φ pb) + (f pab - f c) - fderiv ℝ f p e - fderiv ℝ (fderiv ℝ f) p a b
        = (Φ p - Φ pb - fderiv ℝ (fderiv ℝ f) p a b) + (f pab - f c - fderiv ℝ f p e) := by abel
    rw [e0]
    have na := norm_nonneg a
    have nb := norm_nonneg b
    have ne := norm_nonneg e
    calc _ ≤ Q * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖ + Q * (‖a‖ + ‖b‖ + ‖e‖) * ‖e‖ :=
          (norm_add_le _ _).trans (add_le_add k1 k2)
      _ ≤ Q * (‖a‖ + ‖b‖ + ‖e‖) * (‖e‖ + ‖a‖ * ‖b‖) := by
          have : 0 ≤ Q * ‖e‖ * (‖a‖ * ‖b‖) := by positivity
          nlinarith [this]

end
end CVNet
