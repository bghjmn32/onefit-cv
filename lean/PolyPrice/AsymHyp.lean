import PolyPrice.AsymTab
import PolyPrice.PathHyp
/-! # The star-shaped training rule satisfies the hypotheses -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

lemma ub_sqf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : f.HasTemperateGrowth) {H : ℝ} (hH : 0 < H) :
    UB fun (a : ℝ) (e : E) => sq H (f e + a) := by
  obtain ⟨c₂, C₂, hC₂, h₂⟩ := hf.norm_iteratedFDeriv_le_uniform 3
  obtain ⟨C₃, hC₃, h₃⟩ := sq_deriv_bdd hH
  have hg : ContDiff ℝ 3 (sq H) := smooth_sq hH
  have hf3 : ∀ a : ℝ, ContDiff ℝ 3 fun e : E => f e + a := fun a => (hf.1.of_le three_le).add contDiff_const
  refine ⟨fun a => hg.comp (hf3 a), c₂ * 3, 6 * C₃ * (1 + C₂) ^ 3, by positivity, fun a e i hi => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
  have hD1 : 1 ≤ (1 + C₂) * (1 + ‖e‖) ^ c₂ := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hx)
  have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j (fun e : E => f e + a) e‖ ≤ ((1 + C₂) * (1 + ‖e‖) ^ c₂) ^ j := by
    intro j hj hji
    rw [iteratedFDeriv_add_const_apply hj]
    refine (h₂ j (hji.trans hi) e).trans ?_
    refine le_trans ?_ (le_self_pow₀ hD1 (by omega))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 := norm_iteratedFDeriv_comp_le hg (hf3 a) (n := i) (by exact_mod_cast hi) e
    (fun j hj => h₃ j (hj.trans hi) (f e + a)) hD
  refine h4.trans ?_
  have h5 : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ Nat.factorial 3 := Nat.factorial_le hi
    have h6 : Nat.factorial 3 = 6 := by norm_num [Nat.factorial]
    exact_mod_cast this.trans h6.le
  have h6 : ((1 + C₂) * (1 + ‖e‖) ^ c₂) ^ i ≤ (1 + C₂) ^ 3 * (1 + ‖e‖) ^ (c₂ * 3) := by
    refine (pow_le_pow_right₀ hD1 hi).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  calc (i.factorial : ℝ) * C₃ * ((1 + C₂) * (1 + ‖e‖) ^ c₂) ^ i
      ≤ 6 * C₃ * ((1 + C₂) ^ 3 * (1 + ‖e‖) ^ (c₂ * 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h5 hC₃) h6 (by positivity) (by positivity)
    _ = 6 * C₃ * (1 + C₂) ^ 3 * (1 + ‖e‖) ^ (c₂ * 3) := by ring

section
variable {m r d b M T : ℕ}

/-- The score for the clock reading `n`; the sample enters only through `q = (τ ξ,
ξ^{(0..T-1)})`. -/
noncomputable def scFA (m r M T : ℕ) (H lam : ℝ) (n : ℕ) (q : ℝ × (Fin T → ℝ)) (e : Ey m r) : ℝ :=
  if (dec r M T n).2 = T then sq H (polA M lam (dec r M T n).1 e + q.1)
  else if h : (dec r M T n).2 < T then sq H (q.2 ⟨(dec r M T n).2, h⟩) else 0

/-- The score; the sample enters only through `q`. -/
noncomputable def scoreFA (m r M T : ℕ) (H lam : ℝ) (q : ℝ × (Fin T → ℝ)) (e : Ez m r) : ℝ :=
  ∑ n ∈ range (Nc r M T), gate n (clk e) * scFA m r M T H lam n q (drp e)

lemma scoreA_eq (H tau lam : ℝ) (z : Zc m r d T) : scoreA H tau lam M T z = scoreFA m r M T H lam (tau * z.1.2.2.1, z.2) := rfl

lemma ub_scFA {H : ℝ} (hH : 0 < H) (lam : ℝ) (n : ℕ) : UB (scFA m r M T H lam n) := by
  by_cases h1 : (dec r M T n).2 = T
  · have e : scFA m r M T H lam n = fun (q : ℝ × (Fin T → ℝ)) (e : Ey m r) => sq H (polA M lam (dec r M T n).1 e + q.1) := by
      funext q e; unfold scFA; rw [ite_eq_left h1]
    rw [e]
    exact UB.reindex (F := fun (a : ℝ) (e : Ey m r) => sq H (polA M lam (dec r M T n).1 e + a)) (ub_sqf (temperate_polA M lam _) hH)
      fun q : ℝ × (Fin T → ℝ) => q.1
  · by_cases h2 : (dec r M T n).2 < T
    · have e : scFA m r M T H lam n = fun (q : ℝ × (Fin T → ℝ)) (_ : Ey m r) => sq H (q.2 ⟨(dec r M T n).2, h2⟩) := by
        funext q e; unfold scFA; rw [ite_eq_right h1, dite_eq_left h2]
      rw [e]
      exact UB.const hH.le fun q => abs_sq_le hH _
    · have e : scFA m r M T H lam n = fun (_ : ℝ × (Fin T → ℝ)) (_ : Ey m r) => (0 : ℝ) := by
        funext q e; unfold scFA; rw [ite_eq_right h1, dite_eq_right h2]
      rw [e]
      exact UB.const (s := fun _ => 0) le_rfl fun _ => by simp

lemma ub_gateX (I : Type*) (t : ℕ) : UB fun (_ : I) (e : Ez m r) => gate t (clk e) := by
  have h : (fun e : Ez m r => gate t (clk e)).HasTemperateGrowth :=
    (temperate_gate t).comp (clk (ι := Oy m r)).hasTemperateGrowth
  exact UB.of_temperate h

lemma ub_scoreFA {H : ℝ} (hH : 0 < H) (lam : ℝ) : UB (scoreFA m r M T H lam) :=
  UB.sum (range (Nc r M T)) (F := fun n (q : ℝ × (Fin T → ℝ)) (e : Ez m r) => gate n (clk e) * scFA m r M T H lam n q (drp e))
    fun n => UB.mul (F := fun (_ : ℝ × (Fin T → ℝ)) (e : Ez m r) => gate n (clk e))
      (G := fun (q : ℝ × (Fin T → ℝ)) (e : Ez m r) => scFA m r M T H lam n q (drp e)) (ub_gateX _ n)
      ((ub_scFA hH lam n).comp_clm (drp (ι := Oy m r)) norm_drp_le)

lemma scFA_bdd {H : ℝ} (hH : 0 < H) (lam : ℝ) (n : ℕ) (q : ℝ × (Fin T → ℝ)) (e : Ey m r) : |scFA m r M T H lam n q e| ≤ H := by
  unfold scFA
  split_ifs
  · exact abs_sq_le hH _
  · exact abs_sq_le hH _
  · simpa using hH.le

lemma scoreFA_bdd {H : ℝ} (hH : 0 < H) (lam : ℝ) (q : ℝ × (Fin T → ℝ)) (e : Ez m r) :
    |scoreFA m r M T H lam q e| ≤ (Nc r M T : ℝ) * H := by
  have hg : ∀ n : ℕ, |gate n (clk e) * scFA m r M T H lam n q (drp e)| ≤ H := fun n => by
    rw [abs_mul, abs_of_nonneg (gate_nonneg _ _)]
    exact (mul_le_mul (gate_le_one _ _) (scFA_bdd hH lam n q _) (abs_nonneg _) zero_le_one).trans (one_mul H).le
  unfold scoreFA
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => hg n).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem constsA (m r M T : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) : ∃ (c : ℕ) (C : ℝ), 1 ≤ C ∧
    (∀ e : Ez m r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (gradA m r M T : Ez m r → Ez m r) e‖ ≤ C * (1 + ‖e‖) ^ c) ∧
    ∀ (q : ℝ × (Fin T → ℝ)) (e : Ez m r), ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (scoreFA m r M T H lam q) e‖ ≤ C * (1 + ‖e‖) ^ c := by
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := (temperate_gradA m r M T).norm_iteratedFDeriv_le_uniform 3
  obtain ⟨-, c₂, C₂, hC₂, h₂⟩ := ub_scoreFA (m := m) (r := r) (M := M) (T := T) hH lam
  have mono : ∀ (e : Ez m r) {c c' : ℕ}, c ≤ c' → (1 + ‖e‖) ^ c ≤ (1 + ‖e‖) ^ c' := fun e c c' h =>
    pow_le_pow_right₀ (one_le_base e) h
  refine ⟨max c₁ c₂, max 1 (max C₁ C₂), le_max_left _ _, fun e i hi => ?_, fun q e i hi => ?_⟩
  · exact (h₁ i hi e).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (mono e (le_max_left _ _)) (by positivity)
      (by positivity))
  · exact (h₂ q e i hi).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (mono e (le_max_right _ _))
      (by positivity) (by positivity))

/-- Indices of the feature family: the original ones and one label feature per step. -/
abbrev Oyf (m r : ℕ) := Ofe m (r * r) ⊕ Fin r
/-- Dimension of each feature. -/
def Dfy (m r d : ℕ) : Oyf m r → ℕ
  | .inl o => Dfe m (r * r) d o
  | .inr _ => 1
/-- The features: the original ones copied slot by slot; all label features are `ρ`. -/
noncomputable def Xfy (m r d T : ℕ) : ∀ o : Oyf m r, Zc m r d T → Fin (Dfy m r d o) → ℝ
  | .inl o => fun z => Xfe m (r * r) d o (dup z).1
  | .inr _ => fun z _ => z.1.2.2.2
/-- The matching parameter blocks. -/
noncomputable def Ufy (m r d : ℕ) : ∀ o : Oyf m r, Tz m r d → Fin (Dfy m r d o) → ℝ
  | .inl o => fun θ => Ufe m (r * r) d o (mnP (drp θ))
  | .inr u => fun θ _ => lbP (drp θ) u

lemma normsq_y (θ : Ty m r d) : ‖θ‖ ^ 2 = ‖mnP θ‖ ^ 2 + ∑ u, lbP θ u ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_y, real_inner_self_eq_norm_sq]
  simp only [_root_.sq]

lemma normsq_rdY (z : Zc m r d T) (θ : Ty m r d) : ‖rdY z θ‖ ^ 2
    = ‖rdP (dup z).1 (mnP θ)‖ ^ 2 + (∑ u, (z.1.2.2.2 * lbP θ u) ^ 2 + ∑ u, lbP θ u ^ 2) := by
  have h := Fintype.sum_sum_type (fun o : Fin r ⊕ Fin r => ‖(rdY z θ).ofLp (.inr o)‖ ^ 2)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, h, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma norm_mnP_le (θ : Tz m r d) : ‖mnP (drp θ)‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
  rw [normsq_xl θ, normsq_y (drp θ)]
  have h : 0 ≤ ∑ u, lbP (drp θ) u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  nlinarith [sq_nonneg (clk θ)]

theorem gf_popA (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) :
    GF (popC hd kap m r d T) (rdA : Zc m r d T → _) (Dfy m r d) (Xfy m r d T) (Ufy m r d) := by
  have h := gf_pop (m := m) (r := r * r) (d := d) hd hk
  have g := gf_popC (m := m) (r := r) (d := d) (T := T) hd hk
  refine ⟨?_, ?_, ?_, fun z θ => ?_, fun θ => ((measurable_app (clk θ)).comp (measurable_rdY (drp θ))).norm⟩
  · rintro (o | u)
    · exact ((h.mX o).comp measurable_fst).comp measurable_dup
    · exact g.mX (.inr (.inr (.inr ())))
  · rintro (((i | i) | (i | i) | l | u) | u) w
    · exact g.law (.inl (.inl (i.1, sl i.2))) w
    · exact g.law (.inl (.inr (i.1, sl i.2))) w
    · exact g.law (.inr (.inl (.inl (i.1, sl i.2)))) w
    · exact g.law (.inr (.inl (.inr (i.1, sl i.2)))) w
    · exact g.law (.inr (.inr (.inl l))) w
    · exact g.law (.inr (.inr (.inr u))) w
    · exact g.law (.inr (.inr (.inr ()))) w
  · rintro (o | u) θ
    · exact (h.u_le o (mnP (drp θ))).trans (norm_mnP_le θ)
    · have e : dot (Ufy m r d (.inr u) θ) (Ufy m r d (.inr u) θ) = lbP (drp θ) u ^ 2 := by
        show ∑ _j : Fin 1, lbP (drp θ) u * lbP (drp θ) u = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, _root_.sq]
      rw [e, normsq_xl θ, normsq_y (drp θ)]
      have h1 : lbP (drp θ) u ^ 2 ≤ ∑ u, lbP (drp θ) u ^ 2 :=
        Finset.single_le_sum (fun u _ => sq_nonneg (lbP (drp θ) u)) (Finset.mem_univ u)
      nlinarith [sq_nonneg (clk θ), sq_nonneg ‖mnP (drp θ)‖]
  · rw [rdA_app, normsq_xl, drp_app, clk_app, normsq_rdY, normsq_xl θ, normsq_y (drp θ), Fintype.sum_sum_type]
    have h1 := h.read_le (dup z).1 (mnP (drp θ))
    have h2 : ∀ u : Fin r, dot (Ufy m r d (.inr u) θ) (Xfy m r d T (.inr u) z) ^ 2 = (z.1.2.2.2 * lbP (drp θ) u) ^ 2 := fun u => by
      have e : dot (Ufy m r d (.inr u) θ) (Xfy m r d T (.inr u) z) = z.1.2.2.2 * lbP (drp θ) u := by
        show ∑ _j : Fin 1, lbP (drp θ) u * z.1.2.2.2 = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, mul_comm]
      rw [e]
    simp only [h2]
    have h3 : ∑ o : Ofe m (r * r), dot (Ufy m r d (.inl o) θ) (Xfy m r d T (.inl o) z) ^ 2
        = ∑ o : Ofe m (r * r), dot (Ufe m (r * r) d o (mnP (drp θ))) (Xfe m (r * r) d o (dup z).1) ^ 2 := rfl
    rw [h3]
    linarith

/-- Moment constants. -/
noncomputable def Cpy (m r q : ℕ) : ℝ := 1 + (Cdr (Fintype.card (Oyf m r)) q + Cor (Fintype.card (Oyf m r)) q)

lemma one_le_Cpy (m r q : ℕ) : 1 ≤ Cpy m r q := by
  have h1 := Cdr_nonneg (Fintype.card (Oyf m r)) q
  have h2 := Cor_nonneg (Fintype.card (Oyf m r)) q
  unfold Cpy; linarith

/-- The table of constants: it contains only `r = K - 1, T, m, M, H, λ`, not `b`. -/
noncomputable def tabA (m r M T : ℕ) (hr : 1 ≤ r) {H : ℝ} (hH : 0 < H) (lam : ℝ) : Const where
  K := r + 1
  T := T
  c := (constsA m r M T hH lam).choose
  A := 2
  C₀ := max 1 √(m : ℝ)
  C := (constsA m r M T hH lam).choose_spec.choose
  M := max 1 ((Nc r M T : ℝ) * H)
  Cp := Cpy m r
  two_le_K := by omega
  one_le_A := by norm_num
  one_le_C₀ := le_max_left _ _
  one_le_C := (constsA m r M T hH lam).choose_spec.choose_spec.1
  one_le_M := le_max_left _ _
  one_le_Cp := one_le_Cpy m r

lemma wtA_abs (hM0 : 0 < M) (hrM : r ≤ M) (k : Fin (r + 1)) (t : ℕ) (a : Pt (r + 1) b) : |wtA M b k t a| ≤ 2 := by
  have h1 : (r : ℝ) / M ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hM0)]; exact_mod_cast hrM
  unfold wtA
  split_ifs
  · rw [abs_of_pos (om_pos M _)]; linarith [om_le M a.1]
  · simp

lemma norm_initA : ‖app (mkY (mkT 0 0 (fun _ => 1) 0 : Tp m (r * r) d) 0) 0‖ = √(m : ℝ) := by
  have h := normsq_xl (app (mkY (mkT 0 0 (fun _ => 1) 0 : Tp m (r * r) d) 0) 0)
  rw [drp_app, clk_app, normsq_y, mnP_mkY, lbP_mkY, norm_init, Real.sq_sqrt (Nat.cast_nonneg m)] at h
  rw [← Real.sqrt_sq (norm_nonneg (app (mkY (mkT 0 0 (fun _ => 1) 0 : Tp m (r * r) d) 0) 0)), h]
  simp

theorem hyp_allA (hr : 1 ≤ r) (hb : 1 ≤ b) (hM0 : 0 < M) (hrM : r ≤ M) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hd : Bool)
    {kap : ℝ} (hk : kap ^ 2 ≤ 1) (hdL : (d : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * b) :
    GDHyp (specA H tau lam m r d b M T) (popC hd kap m r d T) T (tabA m r M T hr hH lam).A (tabA m r M T hr hH lam).C₀
      (tabA m r M T hr hH lam).C (tabA m r M T hr hH lam).M (tabA m r M T hr hH lam).c (tabA m r M T hr hH lam).Cp := by
  have hn : 1 ≤ ((r + 1 : ℕ) : ℝ) * b := by
    have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hG := gf_popA (m := m) (r := r) (d := d) (T := T) hd hk
  have hdir := fun q ϑ => hG.dir_all q ϑ
  have hop := fun q => hG.op_all (K := r + 1) (b := b) hn (fun o => by
    rcases o with ((i | i) | (i | i) | h | u) | u
    · exact hdL
    · exact hdL
    · exact hdL
    · exact hdL
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]) q
  have c1 := fun q => Cdr_nonneg (Fintype.card (Oyf m r)) q
  have c2 := fun q => Cor_nonneg (Fintype.card (Oyf m r)) q
  obtain ⟨-, hgr, hsc⟩ := (constsA m r M T hH lam).choose_spec.choose_spec
  exact
    { init_le := fun k => by
        have : (specA H tau lam m r d b M T).init k = app (mkY (mkT 0 0 (fun _ => 1) 0) 0) 0 := rfl
        rw [this, norm_initA]; exact le_max_right _ _
      keep_le := fun t _ => by show |(1 : ℝ)| ≤ 2; norm_num
      mom_le := fun t _ => by show |(0 : ℝ)| ≤ 2; norm_num
      lr_le := fun t _ => by show |(1 : ℝ)| ≤ 2; norm_num
      ext_le := fun t _ => by show |(0 : ℝ)| ≤ 2; norm_num
      wt_le := fun k t _ s => wtA_abs hM0 hrM k t s
      grad_smooth := fun z => (temperate_gradA m r M T).1.of_le (three_le)
      grad_le := fun z e i hi => hgr e i hi
      score_smooth := fun z => (ub_scoreFA (m := m) (r := r) (M := M) (T := T) hH lam).1 (tau * z.1.2.2.1, z.2)
      score_le := fun z e i hi => hsc (tau * z.1.2.2.1, z.2) e i hi
      score_bdd := fun z e => (scoreFA_bdd hH lam (tau * z.1.2.2.1, z.2) e).trans (le_max_right _ _)
      dir_int := fun q ϑ => (hdir q ϑ).1
      dir_mom := fun q ϑ => (hdir q ϑ).2.trans
        (mul_le_mul_of_nonneg_right (by have := c2 q; show _ ≤ Cpy m r q; unfold Cpy; linarith) (by positivity))
      op_int := fun q => (hop q).1
      op_mom := fun q => (hop q).2.trans
        (mul_le_mul_of_nonneg_right (by have := c1 q; show _ ≤ Cpy m r q; unfold Cpy; linarith) (by positivity)) }

end
end PolyPrice.Asym
