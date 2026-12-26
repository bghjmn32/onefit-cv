import PolyPrice.PathRule
import PolyPrice.TrainKap
/-! # The rule with unit step size satisfies the hypotheses -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

section
variable {I J E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A family `F a`, `a` arbitrary, that is three times continuously differentiable with
polynomial bounds, uniform in `a`, on the derivatives of order zero to three. -/
def UB (F : I → E → ℝ) : Prop :=
  (∀ a, ContDiff ℝ 3 (F a)) ∧ ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (F a) e‖ ≤ C * (1 + ‖e‖) ^ c

omit [NormedSpace ℝ E] in
lemma one_le_base (e : E) : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]

lemma UB.mul {F G : I → E → ℝ} (hF : UB F) (hG : UB G) : UB fun a e => F a e * G a e := by
  obtain ⟨sF, c₁, C₁, h₁, b₁⟩ := hF
  obtain ⟨sG, c₂, C₂, h₂, b₂⟩ := hG
  refine ⟨fun a => (sF a).mul (sG a), c₁ + c₂, 8 * (C₁ * C₂), by positivity, fun a e i hi => ?_⟩
  have hp : (0 : ℝ) ≤ (1 + ‖e‖) ^ (c₁ + c₂) := by positivity
  have hs : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by exact_mod_cast Nat.sum_range_choose i
  have h8 : (2 : ℝ) ^ i ≤ 8 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
  refine (norm_iteratedFDeriv_mul_le (sF a) (sG a) e (by exact_mod_cast hi)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (F a) e‖ * ‖iteratedFDeriv ℝ (i - j) (G a) e‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (C₁ * C₂ * (1 + ‖e‖) ^ (c₁ + c₂)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (mul_le_mul (b₁ a e j (hj'.trans hi)) (b₂ a e (i - j) ((Nat.sub_le _ _).trans hi)) (norm_nonneg _)
          (by positivity)).trans (le_of_eq ?_)
        rw [pow_add]; ring
    _ = 2 ^ i * (C₁ * C₂ * (1 + ‖e‖) ^ (c₁ + c₂)) := by rw [← Finset.sum_mul, hs]
    _ ≤ 8 * (C₁ * C₂ * (1 + ‖e‖) ^ (c₁ + c₂)) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = 8 * (C₁ * C₂) * (1 + ‖e‖) ^ (c₁ + c₂) := by ring

lemma UB.add {F G : I → E → ℝ} (hF : UB F) (hG : UB G) : UB fun a e => F a e + G a e := by
  obtain ⟨sF, c₁, C₁, h₁, b₁⟩ := hF
  obtain ⟨sG, c₂, C₂, h₂, b₂⟩ := hG
  refine ⟨fun a => (sF a).add (sG a), max c₁ c₂, C₁ + C₂, by positivity, fun a e i hi => ?_⟩
  have hi' : ((i : ℕ) : ℕ∞ω) ≤ 3 := by exact_mod_cast hi
  have e1 : iteratedFDeriv ℝ i (fun e => F a e + G a e) e = iteratedFDeriv ℝ i (F a) e + iteratedFDeriv ℝ i (G a) e :=
    iteratedFDeriv_add_apply ((sF a).of_le hi').contDiffAt ((sG a).of_le hi').contDiffAt
  rw [e1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (b₁ a e i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_base e) (le_max_left _ _)) h₁)
  · exact (b₂ a e i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_base e) (le_max_right _ _)) h₂)

lemma UB.const {s : I → ℝ} {M : ℝ} (hM : 0 ≤ M) (hs : ∀ a, |s a| ≤ M) : UB fun a (_ : E) => s a := by
  refine ⟨fun a => contDiff_const, 0, M, hM, fun a e i _ => ?_⟩
  rw [pow_zero, mul_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hs a
  · rw [iteratedFDeriv_const_of_ne hi.ne']
    simpa using hM

lemma UB.sum {ι : Type*} (S : Finset ι) {F : ι → I → E → ℝ} (h : ∀ i, UB (F i)) : UB fun a e => ∑ i ∈ S, F i a e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact UB.const (s := fun _ => 0) le_rfl (fun _ => by simp)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma UB.of_temperate {f : E → ℝ} (h : f.HasTemperateGrowth) : UB fun (_ : I) => f := by
  obtain ⟨c, C, hC, hb⟩ := h.norm_iteratedFDeriv_le_uniform 3
  exact ⟨fun _ => h.1.of_le three_le, c, C, hC, fun _ e i hi => hb i hi e⟩

lemma UB.reindex {F : I → E → ℝ} (h : UB F) (g : J → I) : UB fun a => F (g a) := by
  obtain ⟨s, c, C, hC, hb⟩ := h
  exact ⟨fun a => s (g a), c, C, hC, fun a => hb (g a)⟩

lemma UB.comp_clm {F : I → E → ℝ} (h : UB F) (L : E' →L[ℝ] E) (hL : ∀ e, ‖L e‖ ≤ ‖e‖) : UB fun a e => F a (L e) := by
  obtain ⟨s, c, C, hC, hb⟩ := h
  have hL1 : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun e => by rw [one_mul]; exact hL e
  refine ⟨fun a => (s a).comp L.contDiff, c, C, hC, fun a e i hi => ?_⟩
  have e1 : iteratedFDeriv ℝ i (fun e => F a (L e)) e = (iteratedFDeriv ℝ i (F a) (L e)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (s a) e (by exact_mod_cast hi)
  rw [e1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL1)).trans ?_
  refine (hb a (L e) i hi).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact pow_le_pow_left₀ (by positivity) (by linarith [hL e]) c

end

section
variable {m r d K b T : ℕ}

/-- The score depends on the sample only through the offset `a = τ e` and the noise `ξ`. -/
noncomputable def scoreF (m r T : ℕ) (H lam : ℝ) (q : ℝ × (Fin T → ℝ)) (e : Ec m r) : ℝ :=
  gate T (clk e) * sq H (poly lam (stp r) (drp e) + q.1) + ∑ t : Fin T, gate t (clk e) * sq H (q.2 t)

lemma scoreC_eq (H tau lam : ℝ) (z : Zc m r d T) : scoreC H tau lam T z = scoreF m r T H lam (tau * z.1.2.2.1, z.2) := rfl

lemma ub_gate (I : Type*) (t : ℕ) : UB fun (_ : I) (e : Ec m r) => gate t (clk e) := by
  have h : (fun e : Ec m r => gate t (clk e)).HasTemperateGrowth :=
    (temperate_gate t).comp (clk (ι := Ox m r)).hasTemperateGrowth
  exact UB.of_temperate h

lemma ub_poly (m r : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) : UB fun (a : ℝ) (e : Ep m r) => sq H (poly lam (stp r) e + a) := by
  obtain ⟨c, C, hC, -, h⟩ := consts m r hH lam
  refine ⟨fun a => ?_, c, C, by linarith, h⟩
  have h1 : ContDiff ℝ 3 fun e : Ep m r => poly lam (stp r) e + a :=
    ((temperate_poly lam (stp r)).1.of_le three_le).add contDiff_const
  exact (smooth_sq hH).comp h1

lemma ub_polyC (m r T : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) :
    UB fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => sq H (poly lam (stp r) (drp e) + q.1) := by
  have h := (ub_poly m r hH lam).comp_clm (drp (ι := Ox m r)) norm_drp_le
  exact UB.reindex (F := fun (a : ℝ) (e : Ec m r) => sq H (poly lam (stp r) (drp e) + a)) h fun q : ℝ × (Fin T → ℝ) => q.1

lemma ub_noise (m r T : ℕ) {H : ℝ} (hH : 0 < H) (t : Fin T) :
    UB fun (q : ℝ × (Fin T → ℝ)) (_ : Ec m r) => sq H (q.2 t) :=
  UB.const hH.le fun q => abs_sq_le hH (q.2 t)

lemma ub_last (m r T : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) :
    UB fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => gate T (clk e) * sq H (poly lam (stp r) (drp e) + q.1) :=
  UB.mul (F := fun (_ : ℝ × (Fin T → ℝ)) (e : Ec m r) => gate T (clk e))
    (G := fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => sq H (poly lam (stp r) (drp e) + q.1)) (ub_gate _ T) (ub_polyC m r T hH lam)

lemma ub_early (m r T : ℕ) {H : ℝ} (hH : 0 < H) (t : Fin T) :
    UB fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => gate t (clk e) * sq H (q.2 t) :=
  UB.mul (F := fun (_ : ℝ × (Fin T → ℝ)) (e : Ec m r) => gate t (clk e))
    (G := fun (q : ℝ × (Fin T → ℝ)) (_ : Ec m r) => sq H (q.2 t)) (ub_gate _ t) (ub_noise m r T hH t)

lemma ub_scoreF (m r T : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) : UB (scoreF m r T H lam) := by
  have e : scoreF m r T H lam = fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) =>
      (fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => gate T (clk e) * sq H (poly lam (stp r) (drp e) + q.1)) q e
        + (fun (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => ∑ t : Fin T, gate t (clk e) * sq H (q.2 t)) q e := by
    funext q e; unfold scoreF; rfl
  rw [e]
  refine UB.add (ub_last m r T hH lam) ?_
  exact UB.sum (univ : Finset (Fin T)) (F := fun (t : Fin T) (q : ℝ × (Fin T → ℝ)) (e : Ec m r) => gate t (clk e) * sq H (q.2 t))
    fun t => ub_early m r T hH t

lemma scoreF_bdd {H : ℝ} (hH : 0 < H) (lam : ℝ) (q : ℝ × (Fin T → ℝ)) (e : Ec m r) :
    |scoreF m r T H lam q e| ≤ ((T : ℝ) + 1) * H := by
  have hg : ∀ (t : ℕ) (x : ℝ), |gate t (clk e) * sq H x| ≤ H := fun t x => by
    rw [abs_mul, abs_of_nonneg (gate_nonneg _ _)]
    exact (mul_le_mul (gate_le_one _ _) (abs_sq_le hH x) (abs_nonneg _) zero_le_one).trans (one_mul H).le
  unfold scoreF
  refine (abs_add_le _ _).trans ?_
  have h2 : |∑ t : Fin T, gate t (clk e) * sq H (q.2 t)| ≤ T * H := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun (t : Fin T) _ => hg t (q.2 t)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [hg T (poly lam (stp r) (drp e) + q.1)]

theorem constsC (m r T : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) : ∃ (c : ℕ) (C : ℝ), 1 ≤ C ∧
    (∀ e : Ec m r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (gradC : Ec m r → Ec m r) e‖ ≤ C * (1 + ‖e‖) ^ c) ∧
    ∀ (q : ℝ × (Fin T → ℝ)) (e : Ec m r), ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (scoreF m r T H lam q) e‖ ≤ C * (1 + ‖e‖) ^ c := by
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := (temperate_gradC (m := m) (r := r)).norm_iteratedFDeriv_le_uniform 3
  obtain ⟨-, c₂, C₂, hC₂, h₂⟩ := ub_scoreF m r T hH lam
  have mono : ∀ (e : Ec m r) {c c' : ℕ}, c ≤ c' → (1 + ‖e‖) ^ c ≤ (1 + ‖e‖) ^ c' := fun e c c' h =>
    pow_le_pow_right₀ (one_le_base e) h
  refine ⟨max c₁ c₂, max 1 (max C₁ C₂), le_max_left _ _, fun e i hi => ?_, fun q e i hi => ?_⟩
  · exact (h₁ i hi e).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (mono e (le_max_left _ _)) (by positivity)
      (by positivity))
  · exact (h₂ q e i hi).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (mono e (le_max_right _ _))
      (by positivity) (by positivity))

/-- The population: the original one, with `T` further independent standard normals attached to
every sample. -/
noncomputable def popC (hd : Bool) (kap : ℝ) (m r d T : ℕ) : Measure (Zc m r d T) := (popP hd kap m r d).prod (gs (Fin T))

instance (hd : Bool) (kap : ℝ) : IsProbabilityMeasure (popC hd kap m r d T) := by unfold popC; infer_instance

lemma mp_fstC (hd : Bool) (kap : ℝ) : MeasurePreserving (Prod.fst : Zc m r d T → Zp m r d) (popC hd kap m r d T) (popP hd kap m r d) :=
  measurePreserving_fst

theorem gf_popC (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) :
    GF (popC hd kap m r d T) (rdC : Zc m r d T → _) (Dfe m r d) (fun o z => Xfe m r d o z.1) (fun o θ => Ufe m r d o (drp θ)) := by
  have h := gf_pop (m := m) (r := r) (d := d) hd hk
  have mf := mp_fstC (m := m) (r := r) (d := d) (T := T) hd kap
  refine ⟨fun o => (h.mX o).comp measurable_fst, fun o w => ?_, fun o θ => ?_, fun z θ => ?_, fun θ => ?_⟩
  · have e : (fun z : Zc m r d T => dot w (Xfe m r d o z.1)) = (fun z => dot w (Xfe m r d o z)) ∘ Prod.fst := rfl
    have mg : Measurable fun z => dot w (Xfe m r d o z) := (measurable_dot w).comp (h.mX o)
    rw [e, ← Measure.map_map mg measurable_fst, mf.map_eq, h.law]
  · exact (h.u_le o (drp θ)).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_drp_le θ) 2)
  · rw [rdC_app, normsq_xl, drp_app, clk_app, normsq_xl θ]
    linarith [h.read_le z.1 (drp θ)]
  · exact ((measurable_app (clk θ)).comp ((measurable_rdP (drp θ)).comp measurable_fst)).norm

lemma norm_initC : ‖app (mkT 0 0 (fun _ => 1) 0 : Tp m r d) 0‖ = √(m : ℝ) := by
  have h := normsq_xl (app (mkT 0 0 (fun _ => 1) 0 : Tp m r d) 0)
  rw [drp_app, clk_app, norm_init, Real.sq_sqrt (Nat.cast_nonneg m)] at h
  rw [← Real.sqrt_sq (norm_nonneg (app (mkT 0 0 (fun _ => 1) 0 : Tp m r d) 0)), h]
  norm_num

/-- The table of constants: it contains only `K, T, m, r, H, λ`, not `b`. -/
noncomputable def tabC (K T m r : ℕ) (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (lam : ℝ) : Const where
  K := K
  T := T
  c := (constsC m r T hH lam).choose
  A := 1
  C₀ := max 1 √(m : ℝ)
  C := (constsC m r T hH lam).choose_spec.choose
  M := max 1 (((T : ℝ) + 1) * H)
  Cp := Cpk m r
  two_le_K := hK
  one_le_A := le_rfl
  one_le_C₀ := le_max_left _ _
  one_le_C := (constsC m r T hH lam).choose_spec.choose_spec.1
  one_le_M := le_max_left _ _
  one_le_Cp := one_le_Cpk m r

theorem hyp_allC (hK : 2 ≤ K) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1)
    (T m r : ℕ) (hdL : (d : ℝ) ≤ (K : ℝ) * b) :
    GDHyp (specC H tau lam m r d K b T) (popC hd kap m r d T) T (tabC K T m r hK hH lam).A (tabC K T m r hK hH lam).C₀
      (tabC K T m r hK hH lam).C (tabC K T m r hK hH lam).M (tabC K T m r hK hH lam).c (tabC K T m r hK hH lam).Cp := by
  have hn : 1 ≤ (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hG := gf_popC (m := m) (r := r) (d := d) (T := T) hd hk
  have hdir := fun q ϑ => hG.dir_all q ϑ
  have hop := fun q => hG.op_all (K := K) (b := b) hn (fun o => by
    rcases o with (i | i) | (i | i) | h | u
    · exact hdL
    · exact hdL
    · exact hdL
    · exact hdL
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]) q
  have c1 := fun q => Cdr_nonneg (Fintype.card (Ofe m r)) q
  have c2 := fun q => Cor_nonneg (Fintype.card (Ofe m r)) q
  obtain ⟨-, hgr, hsc⟩ := (constsC m r T hH lam).choose_spec.choose_spec
  exact
    { init_le := fun k => by
        have : (specC H tau lam m r d K b T).init k = app (mkT 0 0 (fun _ => 1) 0) 0 := rfl
        rw [this, norm_initC]; exact le_max_right _ _
      keep_le := fun t _ => by simp [specC, tabC]
      mom_le := fun t _ => by simp [specC, tabC]
      lr_le := fun t _ => by simp [specC, tabC]
      ext_le := fun t _ => by simp [specC, tabC]
      wt_le := fun k t _ s => by simp [specC, tabC]
      grad_smooth := fun z => (temperate_gradC (m := m) (r := r)).1.of_le (three_le)
      grad_le := fun z e i hi => hgr e i hi
      score_smooth := fun z => (ub_scoreF m r T hH lam).1 (tau * z.1.2.2.1, z.2)
      score_le := fun z e i hi => hsc (tau * z.1.2.2.1, z.2) e i hi
      score_bdd := fun z e => (scoreF_bdd hH lam (tau * z.1.2.2.1, z.2) e).trans (le_max_right _ _)
      dir_int := fun q ϑ => (hdir q ϑ).1
      dir_mom := fun q ϑ => (hdir q ϑ).2.trans
        (mul_le_mul_of_nonneg_right (by have := c2 q; show _ ≤ Cpk m r q; unfold Cpk; linarith) (by positivity))
      op_int := fun q => (hop q).1
      op_mom := fun q => (hop q).2.trans
        (mul_le_mul_of_nonneg_right (by have := c1 q; show _ ≤ Cpk m r q; unfold Cpk; linarith) (by positivity)) }

end
end PolyPrice.Train
