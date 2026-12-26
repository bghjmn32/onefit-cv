import PubRecord.Close
/-! # An exactly linear Gaussian block -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {K b r d : ℕ}

lemma tab_zero (hd : Bool) (tau lam kap : ℝ) (f : Fl K b 0 r d) (p : Pt K b) :
    tab hd tau lam kap f p = tau * f.2.2.1 p + lam * tk p.1 (rh kap f) := by
  unfold tab; simp

lemma mn_tab_zero (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) (tau lam kap : ℝ) (f : Fl K b 0 r d) :
    mn (tab hd tau lam kap f) = tau * mn f.2.2.1 + lam * mn (rh kap f) := by
  have hn := nr_pos hK hb
  have hK0 : (K : ℝ) ≠ 0 := by have : 0 < K := by omega
                               exact_mod_cast this.ne'
  have e2 : ∑ p : Pt K b, lam * tk p.1 (rh kap f) = ((K : ℝ) * b) * (lam * mn (rh kap f)) := by
    rw [← mean_tk hK hb, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  have e1 : ∑ p, tab hd tau lam kap f p = tau * ∑ p, f.2.2.1 p + ((K : ℝ) * b) * (lam * mn (rh kap f)) := by
    simp only [tab_zero]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, e2]
  show ((K : ℝ) * b)⁻¹ * ∑ p, tab hd tau lam kap f p = tau * (((K : ℝ) * b)⁻¹ * ∑ p, f.2.2.1 p) + lam * mn (rh kap f)
  rw [e1, mul_add, inv_mul_cancel_left₀ hn.ne']
  ring

lemma dirU_dot (a c g : ℝ) (x y : Pt K b → ℝ) :
    dot (dirU a c g) (Sum.elim x y) = g * a * ∑ p, x p + g * c * ∑ p, y p := by
  unfold NetPrice.dot dirU
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

theorem lin_law (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) {tau : ℝ} (ht : 0 < tau) :
    (flM K b 0 r d).map (fun f => (tab hd tau (-2 * tau) (1 / 2) f, tgt (-2 * tau) (1 / 2) f))
      = gaussTarget ((flM K b 0 r d).map (tab hd tau (-2 * tau) (1 / 2))) mn (Real.toNNReal (tau ^ 2 / ((K : ℝ) * b))) := by
  have hn := nr_pos hK hb
  have hsn : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  obtain ⟨g, hg⟩ : ∃ g, g = (2 * √((K : ℝ) * b))⁻¹ := ⟨_, rfl⟩
  have hg2 : g ^ 2 * (4 * ((K : ℝ) * b)) = 1 := by
    rw [hg, inv_pow, mul_pow, Real.sq_sqrt hn.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact inv_mul_cancel₀ (by positivity)
  have hg1 : g ^ 2 * (((K : ℝ) * b) * ((2 : ℝ) ^ 2 + 0 ^ 2)) = 1 := by rw [← hg2]; ring
  have hdir : (1 / 2 : ℝ) * 2 + √(1 - (1 / 2 : ℝ) ^ 2) * 0 = 1 := by norm_num
  have hta : tau * 2 = -(-2 * tau) := by ring
  have mt := measurable_tabP (K := K) (b := b) (m := 0) (r := r) (d := d) hd tau (-2 * tau) (1 / 2)
  have mg := measurable_tgtP (K := K) (b := b) (m := 0) (r := r) (d := d) (-2 * tau) (1 / 2)
  have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
  have mp := mp_rsF (K := K) (b := b) (m := 0) (r := r) (d := d) (dirU_unit hg1)
  have e : (fun f : Fl K b 0 r d => (tab hd tau (-2 * tau) (1 / 2) f, tgt (-2 * tau) (1 / 2) f)) ∘ rsF 2 0 g
      = fun w : Fl K b 0 r d × ℝ => (tab hd tau (-2 * tau) (1 / 2) w.1,
          mn (tab hd tau (-2 * tau) (1 / 2) w.1) + (-2 * tau * g) * w.2) := by
    funext w
    obtain ⟨f, z⟩ := w
    refine Prod.ext ?_ ?_
    · show tab hd tau (-2 * tau) (1 / 2) (rsF 2 0 g (f, z)) = tab hd tau (-2 * tau) (1 / 2) f
      rw [rsF_eq]; exact tab_shf hK hb hd hdir hta _ f
    · show tgt (-2 * tau) (1 / 2) (rsF 2 0 g (f, z)) = mn (tab hd tau (-2 * tau) (1 / 2) f) + (-2 * tau * g) * z
      rw [tgt_rsF hK hb (-2 * tau) g hdir, mn_tab_zero hK hb, dirU_dot]
      have e3 : g ^ 2 * 4 = ((K : ℝ) * b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hg2]; ring)
      have e4 : tgt (-2 * tau) (1 / 2) f = -2 * tau * mn (rh (1 / 2) f) := rfl
      have e5 : mn f.2.2.1 = g ^ 2 * 4 * ∑ p, f.2.2.1 p := by rw [e3]; rfl
      rw [e4, e5]
      ring
  have h1 : (flM K b 0 r d).map (fun f => (tab hd tau (-2 * tau) (1 / 2) f, tgt (-2 * tau) (1 / 2) f))
      = ((flM K b 0 r d).prod (gaussianReal 0 1)).map fun w => (tab hd tau (-2 * tau) (1 / 2) w.1,
          mn (tab hd tau (-2 * tau) (1 / 2) w.1) + (-2 * tau * g) * w.2) := by
    rw [← e, ← Measure.map_map (mt.prodMk mg) mp.measurable, mp.map_eq]
  have hv : (gaussianReal 0 1).map (fun z => (-2 * tau * g) * z) = gaussianReal 0 (Real.toNNReal (tau ^ 2 / ((K : ℝ) * b))) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      rw [Real.coe_toNNReal _ (by positivity)]
      have e3 : g ^ 2 * 4 = ((K : ℝ) * b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hg2]; ring)
      have e6 : (2 * tau * g) ^ 2 = tau ^ 2 / ((K : ℝ) * b) := by
        rw [div_eq_mul_inv, ← e3]; ring
      simpa using e6
  have mc : Measurable fun z : ℝ => (-2 * tau * g) * z := by fun_prop
  rw [h1]
  unfold gaussTarget
  rw [← hv, Measure.map_prod_map _ _ mt mc, Measure.map_map (measurable_gaussShift mgn) (mt.prodMap mc)]
  rfl

lemma Yx_zero (tau : ℝ) (k : Fin K) (x : Pt K b → Zp 0 r d) (ζ : Zp 0 r d) : Yx tau k x ζ = tau * ζ.2.2.1 := by
  unfold Yx Yf; simp

lemma mp_xi2 (hd : Bool) (kap : ℝ) : MeasurePreserving (fun q : (Pt K b → Zp 0 r d) × Zp 0 r d => q.2.2.2.1)
    ((sampleLaw K b (popP hd kap 0 r d)).prod (popP hd kap 0 r d)) (gaussianReal 0 1) :=
  (mp_xi hd kap).comp measurePreserving_snd

lemma mp_xiV (hd : Bool) (kap : ℝ) : MeasurePreserving (fun (x : Pt K b → Zp 0 r d) a => (x a).2.2.1)
    (sampleLaw K b (popP hd kap 0 r d)) (gs (Pt K b)) :=
  measurePreserving_pi (fun _ => popP hd kap 0 r d) (fun _ => gaussianReal 0 1) fun _ => mp_xi hd kap

theorem mdl_zero (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) (tau lam : ℝ) :
    Mdl (popP hd kap 0 r d) (Yx (K := K) (b := b) tau) (tx lam) (m4 * tau ^ 4 + m4 * lam ^ 4) (2 * lam ^ 2) (tau ^ 2) := by
  have hm4 := one_le_m4
  have h1 : 0 ≤ m4 * lam ^ 4 := by positivity
  have h2 : 0 ≤ m4 * tau ^ 4 := by positivity
  refine
    { mY := measurable_Yx tau
      mt := measurable_tx lam
      oY := mo_Yx tau
      oYx := fun k x => mo_Yf_z tau _ _
      ot := mo_tx hk lam
      loc := loc_Yx tau
      sym := fun k x => Yf_sym hd kap tau _ _
      Y4 := fun k => ?_
      t4 := fun k => (tx_mom hK hb hk lam k).2.trans (by linarith)
      t2 := fun k => (tx_mom hK hb hk lam k).1
      Y2 := fun k => ?_ }
  · have e := mp_int (mp_xi2 (K := K) (b := b) (r := r) (d := d) hd kap) (F := fun y : ℝ => (tau * y) ^ 4) (by fun_prop)
    have e1 : ∫ y : ℝ, (tau * y) ^ 4 ∂gaussianReal 0 1 = m4 * tau ^ 4 := by
      simp only [mul_pow]
      rw [integral_const_mul, gauss_four]
      simp; ring
    simp only [Yx_zero]
    rw [e1] at e
    linarith
  · have e := mp_int (mp_xi2 (K := K) (b := b) (r := r) (d := d) hd kap) (F := fun y : ℝ => (tau * y) ^ 2) (by fun_prop)
    have e1 : ∫ y : ℝ, (tau * y) ^ 2 ∂gaussianReal 0 1 = tau ^ 2 := by
      simp only [mul_pow]
      rw [integral_const_mul, gauss_two]
      simp
    simp only [Yx_zero]
    rw [e1] at e
    exact e

end

theorem stat_zero {K : ℕ} (hK : 2 ≤ K) (tau lam : ℝ) : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (b T : ℕ), 1 ≤ b → 1 ≤ T → ∀ H : ℝ, 1 ≤ H →
    |((specP H tau lam 0 1 ((K - 1) * b) K b).toCV T).s2 (popP true (1 / 2) 0 1 ((K - 1) * b)) - tau ^ 2|
        ≤ (tau ^ 2 + 32 * K * C₄) / H ∧
    |((specP H tau lam 0 1 ((K - 1) * b) K b).toCV T).Dn (popP true (1 / 2) 0 1 ((K - 1) * b)) - tau ^ 2|
        ≤ (tau ^ 2 + 32 * C₄) / H ∧
    Integrable (fun f => |((specP H tau lam 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b)) (smp true (1 / 2) f)
        - tgt lam (1 / 2) f|) (flM K b 0 1 ((K - 1) * b)) ∧
    √((K : ℝ) * b) * ∫ f, |((specP H tau lam 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b)) (smp true (1 / 2) f)
        - tgt lam (1 / 2) f| ∂flM K b 0 1 ((K - 1) * b) ≤ (6 * lam ^ 2 + C₄) / H := by
  have hm4 := one_le_m4
  refine ⟨m4 * tau ^ 4 + m4 * lam ^ 4, by positivity, fun b T hb hT H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  have hd0 : 1 ≤ (K - 1) * b := Nat.mul_pos (by omega) hb
  have hcw := cw_eq hK hb
  have hn := nr_pos hK hb
  have hs : stp 1 ≤ T := by have : stp 1 = 1 := rfl
                            omega
  have M := mdl_zero (r := 1) (d := (K - 1) * b) hK hb true (kap := 1 / 2) (by norm_num) tau lam
  have hφ := fun x k ζ => phi_x (K := K) (b := b) (m := 0) (d := (K - 1) * b) (le_refl 1) H tau lam hs x k ζ
  have hM := fun x k B ζ => bdd_x (K := K) (b := b) (m := 0) (r := 1) (d := (K - 1) * b) hH0 tau lam T x k B ζ
  have mpS := mp_smp (K := K) (b := b) (m := 0) (r := 1) (d := (K - 1) * b) true (1 / 2)
  have hV : (∫ x, (∑ p : Pt K b, Yx tau p.1 x (x p)) ^ 2 ∂sampleLaw K b (popP true (1 / 2) 0 1 ((K - 1) * b))) / ((K : ℝ) * b)
      = tau ^ 2 := by
    have e := mp_int (mp_xiV (K := K) (b := b) (r := 1) (d := (K - 1) * b) true (1 / 2))
      ((measurable_dot (fun _ : Pt K b => tau)).pow_const 2).aestronglyMeasurable
    rw [integral_dot_sq] at e
    have e1 : ∀ x : Pt K b → Zp 0 1 ((K - 1) * b), ∑ p : Pt K b, Yx tau p.1 x (x p) = dot (fun _ : Pt K b => tau) fun a => (x a).2.2.1 := by
      intro x; simp only [Yx_zero]; rfl
    have e2 : dot (fun _ : Pt K b => tau) (fun _ => tau) = ((K : ℝ) * b) * tau ^ 2 := by
      unfold NetPrice.dot
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    simp only [e1]
    rw [e2] at e
    rw [div_eq_iff hn.ne']
    exact e.trans (mul_comm _ _)
  have h1 := M.s2_near hφ hM hH hK hb
  rw [hV] at h1
  have h2 := M.Dn_near hφ hM hH hK
  obtain ⟨i3, h3⟩ := M.Rbar_near hφ hM hH hK hb
  have e : ∀ f : Fl K b 0 1 ((K - 1) * b), (∑ k, tx lam k (smp true (1 / 2) f)) / (K : ℝ) = tgt lam (1 / 2) f := by
    intro f
    simp only [tx_smp]
    rw [← Finset.mul_sum]
    unfold tgt
    rw [← mean_tk hK hb]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · have := (mpS.integrable_comp i3.aestronglyMeasurable).2 i3
    refine this.congr (ae_of_all _ fun f => ?_)
    simp only [Function.comp, e]
  · rw [← mp_int mpS i3.aestronglyMeasurable] at h3
    simp only [e] at h3
    refine h3.trans (le_of_eq ?_)
    ring

theorem lin_move {K : ℕ} (hK : 2 ≤ K) {b T : ℕ} (hb : 1 ≤ b) (hT : 1 ≤ T) {tau y H C₄ : ℝ} (ht : 0 < tau) (hy : 0 < y) (hy1 : y ≤ 1)
    (hH : 1 ≤ H)
    (hint : Integrable (fun f => |((specP H tau (-2 * tau) 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b))
        (smp true (1 / 2) f) - tgt (-2 * tau) (1 / 2) f|) (flM K b 0 1 ((K - 1) * b)))
    (herr : √((K : ℝ) * b) * ∫ f, |((specP H tau (-2 * tau) 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b))
        (smp true (1 / 2) f) - tgt (-2 * tau) (1 / 2) f| ∂flM K b 0 1 ((K - 1) * b) ≤ (6 * (-2 * tau) ^ 2 + C₄) / H)
    (y1 : 2 * (tau ^ 2 + 2 * (-2 * tau) ^ 2) / H ≤ y / 4)
    (y2 : (4 / y + 1) * 2 / |-2 * tau| * (6 * (-2 * tau) ^ 2 + C₄) / H ≤ y / 4)
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((flM K b 0 1 ((K - 1) * b)).prod ν) {w | ((tab true tau (-2 * tau) (1 / 2) w.1, w.2),
        ((specP H tau (-2 * tau) 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b)) (smp true (1 / 2) w.1)) ∈ C}
      ≤ ((flM K b 0 1 ((K - 1) * b)).prod ν) {w | ((tab true tau (-2 * tau) (1 / 2) w.1, w.2), tgt (-2 * tau) (1 / 2) w.1) ∈ C}
        + ENNReal.ofReal y := by
  have hH0 : 0 < H := by linarith
  have hn := nr_pos hK hb
  have hsn : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  obtain ⟨l, hl⟩ : ∃ l, l = -2 * tau := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := by rw [hl]; nlinarith
  have hs : stp 1 ≤ T := by have : stp 1 = 1 := rfl
                            omega
  have hdir : (1 / 2 : ℝ) * 2 + √(1 - (1 / 2 : ℝ) ^ 2) * 0 = 1 := by norm_num
  have hta : tau * 2 = -l := by rw [hl]; ring
  have hmd := mdl_zero (r := 1) (d := (K - 1) * b) hK hb true (kap := 1 / 2) (by norm_num) tau l
  rw [← hl] at hint herr y1 y2 ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = (2 * √((K : ℝ) * b))⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ^ 2 * (((K : ℝ) * b) * ((2 : ℝ) ^ 2 + 0 ^ 2)) = 1 := by
    rw [hg, inv_pow, mul_pow, Real.sq_sqrt hn.le]
    have : (2 : ℝ) ^ 2 * ((K : ℝ) * b) ≠ 0 := by positivity
    rw [show ((K : ℝ) * b) * ((2 : ℝ) ^ 2 + 0 ^ 2) = (2 : ℝ) ^ 2 * ((K : ℝ) * b) by ring]
    exact inv_mul_cancel₀ this
  have hM : 1 ≤ 4 / y := by rw [le_div_iff₀ hy]; linarith
  have key := set_hard (m := 0) (r := 1) (d := (K - 1) * b) hK hb (le_refl 1) (cw_eq (b := b) hK hb) hs hH0 hl0 true hdir hta hg0.ne' hg1 hM
    (measurable_tabP true tau l (1 / 2)) (measurable_tgtP l (1 / 2)) ν hC
  refine key.trans (add_le_add_right ?_ _)
  have mpS := mp_smp (K := K) (b := b) (m := 0) (r := 1) (d := (K - 1) * b) true (1 / 2)
  have e1 : ∫⁻ f, ENNReal.ofReal (1 - slp (popP true (1 / 2) 0 1 ((K - 1) * b)) H (Yx (K := K) (b := b) tau) (tx l) (smp true (1 / 2) f))
      ∂flM K b 0 1 ((K - 1) * b) ≤ ENNReal.ofReal (y / 4) := by
    have msl : Measurable (slp (popP true (1 / 2) 0 1 ((K - 1) * b)) H (Yx (K := K) (b := b) tau) (tx l)) :=
      measurable_slp hmd.mY hmd.mt
    rw [mpS.lintegral_comp (f := fun z => ENNReal.ofReal (1 - slp (popP true (1 / 2) 0 1 ((K - 1) * b)) H (Yx (K := K) (b := b) tau) (tx l) z))
      (measurable_const.sub msl).ennreal_ofReal]
    exact (hmd.slp_near hH hK hb).trans (ENNReal.ofReal_le_ofReal y1)
  have e2 : ENNReal.ofReal (1 / (4 / y) ^ 2) ≤ ENNReal.ofReal (y / 4) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_pow, one_div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have e3 : ENNReal.ofReal ((4 / y + 1) / |l * g|) * ∫⁻ f, ENNReal.ofReal
      |((specP H tau l 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b)) (smp true (1 / 2) f) - tgt l (1 / 2) f|
        ∂flM K b 0 1 ((K - 1) * b) ≤ ENNReal.ofReal (y / 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun f => abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ y2)
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ f, |((specP H tau l 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b))
        (smp true (1 / 2) f) - tgt l (1 / 2) f| ∂flM K b 0 1 ((K - 1) * b) := ⟨_, rfl⟩
    rw [← hJ] at herr ⊢
    have hla : 0 < |l| := abs_pos.2 hl0
    have e : (4 / y + 1) / |l * g| * J = (4 / y + 1) * 2 / |l| * (√((K : ℝ) * b) * J) := by
      rw [abs_mul, abs_of_pos hg0, hg]
      field_simp
    rw [e]
    have hA : 0 ≤ (4 / y + 1) * 2 / |l| := by positivity
    exact (mul_le_mul_of_nonneg_left herr hA).trans (le_of_eq (mul_div_assoc _ _ _).symm)
  calc _ ≤ ENNReal.ofReal (y / 4) + ENNReal.ofReal (y / 4) + ENNReal.ofReal (y / 4) := add_le_add (add_le_add e1 e2) e3
    _ = ENNReal.ofReal (y / 4 + y / 4 + y / 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal (by linarith)

end PubRecord
