import Secret.PostRot
import Secret.PostOne
import Secret.PostMom
import Secret.Mix
/-! # The posterior comparison with everything but one hidden matrix held fixed -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K d : ℕ}

/-- Output weights as a function of the hidden matrix. -/
def Wm (B r : Fin K → Fin d → ℝ) (h : Fin d × Fin d → ℝ) : Fin K → Fin d → ℝ := fun k i => r k i + mv h (B k) i

/-- Sum of the output weights. -/
def Ws (W : Fin K → Fin d → ℝ) : Fin d → ℝ := fun i => ∑ k, W k i

theorem measurable_Wm (B r : Fin K → Fin d → ℝ) : Measurable (Wm B r) := by unfold Wm mv; fun_prop

theorem measurable_Ws : Measurable (Ws (K := K) (d := d)) := by unfold Ws; fun_prop

theorem Ws_Wm (B r : Fin K → Fin d → ℝ) (h : Fin d × Fin d → ℝ) : Ws (Wm B r h) = fun i => ∑ k, r k i + mv h (fun j => ∑ k, B k j) i := by
  funext i
  unfold Ws Wm mv
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

theorem _root_.Measurable.dotv {A : Type*} [MeasurableSpace A] {ι : Type*} [Fintype ι] {f g : A → ι → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dot (f a) (g a) :=
  Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

/-- Elementary bound for the difference of the two centres. -/
theorem centre_le {ϑ ρ s m X1 X2 D S : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (_hs1 : s ≤ 1) (hm : 0 < m) (h1 : |ϑ * X1| ≤ s * m) (h2 : |ϑ * (X2 - D)| ≤ s * m)
    (h3 : ρ * |ϑ * D| ≤ s * m) (hS : m / 2 ≤ S) :
    |(-(ϑ / (1 + ρ) * (X1 + X2))) - (-(ϑ * D))| / S ≤ 6 * s := by
  have h0 : (0 : ℝ) < 1 + ρ := by positivity
  have e1 : (-(ϑ / (1 + ρ) * (X1 + X2))) - (-(ϑ * D)) = (1 + ρ)⁻¹ * (-(ϑ * X1) + -(ϑ * (X2 - D)) + ρ * (ϑ * D)) := by field_simp; ring
  have h4 : |(-(ϑ / (1 + ρ) * (X1 + X2))) - (-(ϑ * D))| ≤ 3 * (s * m) := by
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 h0)]
    have h5 : |-(ϑ * X1) + -(ϑ * (X2 - D)) + ρ * (ϑ * D)| ≤ 3 * (s * m) := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (-(ϑ * X1)) (-(ϑ * (X2 - D)))
      rw [abs_neg, abs_neg] at this
      rw [abs_mul ρ, abs_of_nonneg hρ]
      linarith
    calc _ ≤ 1 * |-(ϑ * X1) + -(ϑ * (X2 - D)) + ρ * (ϑ * D)| := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (abs_nonneg _)
      _ ≤ _ := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (half_pos hm) hS
  rw [div_le_iff₀ hS0]
  have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 6 * s)
  linarith

/-- **One hidden matrix.** The remaining part of the unknown mean enters both the output weights
(through `ϑ g ⊗ B p`) and the error; it may be replaced by independent noise. -/
theorem post_fixed (hd : 1 ≤ d) (B r : Fin K → Fin d → ℝ) (p : Fin d → ℝ) {ϑ s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hq : 0 < dot (fun j => ∑ k, B k j) (fun j => ∑ k, B k j)) (hρs : ϑ ^ 2 * dot p p * √d ≤ s ^ 3) :
    TVLe (((gs (Fin d × Fin d)).prod (gs (Fin d))).map fun y =>
        (Wm B r (fun a => y.1 a + ϑ * p a.2 * y.2 a.1), -dot y.2 (Ws (Wm B r (fun a => y.1 a + ϑ * p a.2 * y.2 a.1)))))
      (((gs (Fin d × Fin d)).prod (gaussianReal 0 1)).map fun y =>
        (Wm B r y.1, -(ϑ * (d * dot p (fun j => ∑ k, B k j))) + √(dot (Ws (Wm B r y.1)) (Ws (Wm B r y.1))) * y.2)) (13 * s + 96 / d) := by
  set q : Fin d → ℝ := fun j => ∑ k, B k j with hqd
  set r0 : Fin d → ℝ := fun i => ∑ k, r k i with hr0
  set ρ := ϑ ^ 2 * dot p p with hρ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 hd'
  have hp0 := dot_self_nonneg p
  have hr00 := dot_self_nonneg r0
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ s ^ 3 := le_trans (by nlinarith) hρs
  have hs3 : s ^ 3 ≤ s := by nlinarith [sq_nonneg s, mul_pos hs hs]
  have hρs' : ρ ≤ s := hρ1.trans hs3
  set M := dot r0 r0 + d * dot q q with hM
  have hM0 : 0 < M := by positivity
  set m := √M with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 hM0
  have hm2 : m ^ 2 = M := Real.sq_sqrt hM0.le
  have hV : ∀ h, Ws (Wm B r h) = fun i => r0 i + mv h q i := fun h => Ws_Wm B r h
  -- first step: rotate, then forget the shift of the hidden matrix
  let Ξ : (Fin d × Fin d → ℝ) × (Fin d → ℝ) → (Fin K → Fin d → ℝ) × ℝ := fun y => (Wm B r y.1, -dot y.2 (Ws (Wm B r y.1)))
  have mW : Measurable (fun y : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => Wm B r y.1) := (measurable_Wm B r).comp measurable_fst
  have mΞ : Measurable Ξ := mW.prodMk ((measurable_snd.dotv (measurable_Ws.comp mW)).neg)
  have m1 : Measurable fun q : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => ((fun s : Fin d × Fin d => q.1 s + ϑ * p s.2 * q.2 s.1), q.2) := by fun_prop
  have m2 : Measurable fun q : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => (q.1, fun i => ϑ / (1 + ρ) * ∑ j, p j * q.1 (i, j) + (√(1 + ρ))⁻¹ * q.2 i) := by fun_prop
  have s1 := (rot_close p ϑ hρ).map mΞ
  rw [Measure.map_map mΞ m1, Measure.map_map mΞ m2] at s1
  -- second step: compare the errors for a fixed hidden matrix
  let F : (Fin d × Fin d → ℝ) × (Fin d → ℝ) → (Fin K → Fin d → ℝ) × ℝ := fun y =>
    (Wm B r y.1, -(ϑ / (1 + ρ) * dot (mv y.1 p) (Ws (Wm B r y.1))) - (√(1 + ρ))⁻¹ * dot y.2 (Ws (Wm B r y.1)))
  let F' : (Fin d × Fin d → ℝ) × ℝ → (Fin K → Fin d → ℝ) × ℝ := fun y =>
    (Wm B r y.1, -(ϑ * (d * dot p q)) + √(dot (Ws (Wm B r y.1)) (Ws (Wm B r y.1))) * y.2)
  have mF : Measurable F := mW.prodMk ((((((measurable_mv p).comp measurable_fst).dotv (measurable_Ws.comp mW)).const_mul _).neg).sub
    ((measurable_snd.dotv (measurable_Ws.comp mW)).const_mul _))
  have mW' : Measurable (fun y : (Fin d × Fin d → ℝ) × ℝ => Wm B r y.1) := (measurable_Wm B r).comp measurable_fst
  have mF' : Measurable F' := mW'.prodMk ((measurable_const).add
    ((((measurable_Ws.comp mW').dotv (measurable_Ws.comp mW')).sqrt).mul measurable_snd))
  have eF : (Ξ ∘ fun q : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => (q.1, fun i => ϑ / (1 + ρ) * ∑ j, p j * q.1 (i, j) + (√(1 + ρ))⁻¹ * q.2 i)) = F := by
    funext y
    refine Prod.ext rfl ?_
    simp only [Function.comp, Ξ, F]
    have : (fun i => ϑ / (1 + ρ) * ∑ j, p j * y.1 (i, j) + (√(1 + ρ))⁻¹ * y.2 i) = fun i => ϑ / (1 + ρ) * mv y.1 p i + (√(1 + ρ))⁻¹ * y.2 i := rfl
    rw [this, NetPrice.dot_add_left, NetPrice.dot_smul_left, NetPrice.dot_smul_left]
    ring
  rw [eF] at s1
  let G : Set (Fin d × Fin d → ℝ) := {h | (|ϑ * dot (mv h p) r0| ≤ s * m ∧ |ϑ * (dot (mv h p) (mv h q) - d * dot p q)| ≤ s * m) ∧
    (|dot (mv h q) r0| ≤ M / 8 ∧ |dot (mv h q) (mv h q) - d * dot q q| ≤ M / 4)}
  have n1 : Measurable fun h : Fin d × Fin d → ℝ => dot (mv h p) r0 := (measurable_mv p).dotv measurable_const
  have n2 : Measurable fun h : Fin d × Fin d → ℝ => dot (mv h p) (mv h q) := (measurable_mv p).dotv (measurable_mv q)
  have n3 : Measurable fun h : Fin d × Fin d → ℝ => dot (mv h q) r0 := (measurable_mv q).dotv measurable_const
  have n4 : Measurable fun h : Fin d × Fin d → ℝ => dot (mv h q) (mv h q) := (measurable_mv q).dotv (measurable_mv q)
  have mG : MeasurableSet G :=
    ((measurableSet_le (n1.const_mul ϑ).abs measurable_const).inter (measurableSet_le ((n2.sub_const _).const_mul ϑ).abs measurable_const)).inter
      ((measurableSet_le n3.abs measurable_const).inter (measurableSet_le (n4.sub_const _).abs measurable_const))
  have hdq : d * dot q q ≤ M := by linarith
  have hrM : dot r0 r0 ≤ M := by have : 0 ≤ (d : ℝ) * dot q q := by positivity
                                 linarith
  have hCS : dot p q ^ 2 ≤ dot p p * dot q q := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ p q
    simpa only [dot, sq] using this
  have hG : (gs (Fin d × Fin d)).real Gᶜ ≤ 3 * s + 96 / d := by
    have c1 := cheb (gs (Fin d × Fin d)) (f := fun h => ϑ * dot (mv h p) r0) (v := ρ * M) (s := s * m)
      (by simp only [mul_pow]; exact (mse_lin p r0).1.const_mul _) (by positivity) (by
        simp only [mul_pow]; rw [integral_const_mul, (mse_lin p r0).2, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hrM hρ0)
    have c2 := cheb (gs (Fin d × Fin d)) (f := fun h => ϑ * (dot (mv h p) (mv h q) - d * dot p q)) (v := 2 * ρ * M) (s := s * m)
      (by simp only [mul_pow]; exact (mse_quad p q).1.const_mul _) (by positivity) (by
        simp only [mul_pow]; rw [integral_const_mul, (mse_quad p q).2]
        have e1 : ϑ ^ 2 * (d * (dot p p * dot q q + dot p q ^ 2)) ≤ ϑ ^ 2 * (d * (dot p p * dot q q + dot p p * dot q q)) := by
          have : 0 ≤ ϑ ^ 2 * (d : ℝ) := by positivity
          nlinarith
        refine e1.trans ?_
        have e2 : ϑ ^ 2 * (d * (dot p p * dot q q + dot p p * dot q q)) = 2 * ρ * (d * dot q q) := by rw [hρ]; ring
        rw [e2]; exact mul_le_mul_of_nonneg_left hdq (by positivity))
    have c3 := cheb (gs (Fin d × Fin d)) (f := fun h => dot (mv h q) r0) (v := M ^ 2 / d) (s := M / 8) (mse_lin q r0).1 (by positivity) (by
        rw [(mse_lin q r0).2, le_div_iff₀ hd0]
        calc dot q q * dot r0 r0 * d = (d * dot q q) * dot r0 r0 := by ring
          _ ≤ M * M := mul_le_mul hdq hrM hr00 hM0.le
          _ = M ^ 2 := by ring)
    have c4 := cheb (gs (Fin d × Fin d)) (f := fun h => dot (mv h q) (mv h q) - d * dot q q) (v := 2 * M ^ 2 / d) (s := M / 4) (mse_quad q q).1 (by positivity) (by
        rw [(mse_quad q q).2, le_div_iff₀ hd0]
        calc d * (dot q q * dot q q + dot q q ^ 2) * d = 2 * ((d * dot q q) * (d * dot q q)) := by ring
          _ ≤ 2 * (M * M) := mul_le_mul_of_nonneg_left (mul_le_mul hdq hdq (by positivity) hM0.le) (by norm_num)
          _ = 2 * M ^ 2 := by ring)
    have hsub : Gᶜ ⊆ ({h | ¬ |ϑ * dot (mv h p) r0| ≤ s * m} ∪ {h | ¬ |ϑ * (dot (mv h p) (mv h q) - d * dot p q)| ≤ s * m}) ∪
        ({h | ¬ |dot (mv h q) r0| ≤ M / 8} ∪ {h | ¬ |dot (mv h q) (mv h q) - d * dot q q| ≤ M / 4}) := by
      intro h hh
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hh hc
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans
      ((add_le_add (add_le_add c1 c2) (add_le_add c3 c4)).trans ?_)))
    have b1 : ρ * M / (s * m) ^ 2 = ρ / s ^ 2 := by rw [mul_pow, hm2]; field_simp
    have b2 : 2 * ρ * M / (s * m) ^ 2 = 2 * (ρ / s ^ 2) := by rw [mul_pow, hm2]; field_simp
    have b3 : ρ / s ^ 2 ≤ s := by rw [div_le_iff₀ (by positivity)]; calc ρ ≤ s ^ 3 := hρ1
                                                                      _ = s * s ^ 2 := by ring
    have b4 : M ^ 2 / d / (M / 8) ^ 2 + 2 * M ^ 2 / d / (M / 4) ^ 2 = 96 / d := by field_simp; norm_num
    rw [b1, b2, b4]
    linarith
  have s2 := tvLe_mix (gs (Fin d × Fin d)) (gs (Fin d)) (gaussianReal 0 1) mF mF' mG (a := 8 * s) (by positivity) hG fun h hh => by
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hh
    have hVh := hV h
    set V := Ws (Wm B r h) with hVd
    have hVV : dot V V = dot r0 r0 + 2 * dot (mv h q) r0 + dot (mv h q) (mv h q) := by
      rw [hVh, NetPrice.dot_add_left, NetPrice.dot_add_right, NetPrice.dot_add_right, dot_comm r0 (mv h q)]; ring
    have hVM : M / 2 ≤ dot V V := by
      rw [hVV]; have := (abs_le.1 g3).1; have := (abs_le.1 g4).1; linarith
    have hS : m / 2 ≤ √(dot V V) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, hm2]; linarith
    have hpV : dot (mv h p) V = dot (mv h p) r0 + dot (mv h p) (mv h q) := by rw [hVh, NetPrice.dot_add_right]
    let ft : ℝ → (Fin K → Fin d → ℝ) × ℝ := fun x => (Wm B r h, x)
    have mft : Measurable ft := measurable_const.prodMk measurable_id
    have mg : Measurable fun g : Fin d → ℝ => -(ϑ / (1 + ρ) * dot (mv h p) V) - (√(1 + ρ))⁻¹ * dot g V :=
      measurable_const.sub ((measurable_id.dotv measurable_const).const_mul _)
    have k1 := (one_dim V (-(ϑ / (1 + ρ) * dot (mv h p) V)) (-(ϑ * (d * dot p q))) hρ0 (lt_of_lt_of_le (by positivity) hVM)).map mft
    rw [Measure.map_map mft mg, Measure.map_map mft (by fun_prop)] at k1
    refine TVLe.mono k1 ?_
    have g5 : ρ * |ϑ * (d * dot p q)| ≤ s * m := by
      have a1 : |ϑ * (d * dot p q)| ≤ √d * (√ρ * m) := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow √(d : ℝ), mul_pow √ρ, Real.sq_sqrt hd0.le, Real.sq_sqrt hρ0, hm2]
        calc (ϑ * (d * dot p q)) ^ 2 = ϑ ^ 2 * d ^ 2 * dot p q ^ 2 := by ring
          _ ≤ ϑ ^ 2 * d ^ 2 * (dot p p * dot q q) := mul_le_mul_of_nonneg_left hCS (by positivity)
          _ = d * (ρ * (d * dot q q)) := by rw [hρ]; ring
          _ ≤ d * (ρ * M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdq hρ0) hd0.le
      have a2 : √ρ ≤ 1 := Real.sqrt_le_one.2 (hρs'.trans hs1)
      calc ρ * |ϑ * (d * dot p q)| ≤ ρ * (√d * (√ρ * m)) := mul_le_mul_of_nonneg_left a1 hρ0
        _ = (ρ * √d) * (√ρ * m) := by ring
        _ ≤ s ^ 3 * (1 * m) := mul_le_mul hρs (mul_le_mul_of_nonneg_right a2 hm0.le) (by positivity) (by positivity)
        _ ≤ s * m := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hs3 hm0.le
    have k2 := centre_le hρ0 hs hs1 hm0 g1 g2 g5 hS
    rw [← hpV] at k2
    have k3 : √2 * ρ ≤ 2 * s := by
      have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      exact mul_le_mul this hρs' hρ0 (by norm_num)
    linarith
  refine TVLe.mono (s1.trans s2) ?_
  have k4 : √(2 * (d * ρ ^ 2)) ≤ 2 * s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have a1 : (ρ * √d) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (hρs.trans hs3) 2
    rw [mul_pow, Real.sq_sqrt hd0.le] at a1
    nlinarith [sq_nonneg s]
  linarith

end Secret
