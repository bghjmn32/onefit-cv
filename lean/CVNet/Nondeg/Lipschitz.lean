import CVNet.Nondeg.TanhVariance
/-! # Lipschitz bounds for `tanh` networks as functions of the readout -/

open MeasureTheory Finset

namespace CVNet

theorem nd_lip_of_le {f : ℝ → ℝ} (h : ∀ a b, a ≤ b → |f a - f b| ≤ |a - b|) (a b : ℝ) : |f a - f b| ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · exact h a b hab
  · rw [abs_sub_comm (f a), abs_sub_comm a]; exact h b a hab

theorem nd_tanh_lip (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hd : ∀ x : ℝ, HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    intro x
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hc
    have e : (fun y => Real.sinh y / Real.cosh y) = Real.tanh := by
      funext y; rw [Real.tanh_eq_sinh_div_cosh]
    rw [e] at h
    have e2 : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 = 1 / Real.cosh x ^ 2 := by
      have := Real.cosh_sq x
      congr 1; nlinarith
    rwa [e2] at h
  have hb : ∀ x : ℝ, ‖1 / Real.cosh x ^ 2‖ ≤ 1 := by
    intro x
    have h1 : 1 ≤ Real.cosh x ^ 2 := one_le_pow₀ (Real.one_le_cosh x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ h1 (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh) (C := 1) (s := Set.univ)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hb x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa using h

theorem nd_prob1_lip (a b : ℝ) : |prob1 a - prob1 b| ≤ |a - b| := by
  refine nd_lip_of_le (f := prob1) (fun a b hab => ?_) a b
  have hu := Real.exp_pos (-a)
  have hv := Real.exp_pos (-b)
  have huv : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hval : prob1 a - prob1 b = -((Real.exp (-a) - Real.exp (-b)) / ((1 + Real.exp (-a)) * (1 + Real.exp (-b)))) := by
    unfold prob1; field_simp; ring
  have h1 : (Real.exp (-a) - Real.exp (-b)) / ((1 + Real.exp (-a)) * (1 + Real.exp (-b)))
      ≤ (Real.exp (-a) - Real.exp (-b)) / Real.exp (-a) :=
    div_le_div_of_nonneg_left (by linarith) hu (by nlinarith)
  have h2 : (Real.exp (-a) - Real.exp (-b)) / Real.exp (-a) = 1 - Real.exp (-(b - a)) := by
    rw [sub_div, div_self hu.ne', ← Real.exp_sub]; congr 2; ring
  have h3 := Real.add_one_le_exp (-(b - a))
  have h0 : 0 ≤ (Real.exp (-a) - Real.exp (-b)) / ((1 + Real.exp (-a)) * (1 + Real.exp (-b))) :=
    div_nonneg (by linarith) (by positivity)
  rw [hval, abs_neg, abs_of_nonneg h0, abs_of_nonpos (by linarith)]
  linarith

theorem nd_logis_lip (y : Bool) (a b : ℝ) : |logis y a - logis y b| ≤ |a - b| := by
  refine nd_lip_of_le (f := logis y) (fun a b hab => ?_) a b
  have ha : 0 < 1 + Real.exp a := by positivity
  have hb : 0 < 1 + Real.exp b := by positivity
  have h1 : Real.log (1 + Real.exp a) ≤ Real.log (1 + Real.exp b) :=
    Real.log_le_log ha (by linarith [Real.exp_le_exp.mpr hab])
  have h2 : Real.log (1 + Real.exp b) ≤ (b - a) + Real.log (1 + Real.exp a) := by
    rw [← Real.log_exp (b - a), ← Real.log_mul (Real.exp_pos _).ne' ha.ne']
    refine Real.log_le_log hb ?_
    have h3 : Real.exp (b - a) * Real.exp a = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
    have h4 : 1 ≤ Real.exp (b - a) := Real.one_le_exp (by linarith)
    nlinarith
  rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
  unfold logis
  cases y
  · simp only [lab, Bool.false_eq_true, ite_false]
    rw [abs_le]; constructor <;> linarith
  · simp only [lab, ite_true]
    rw [abs_le]; constructor <;> linarith

section
variable {m H : ℕ}

theorem nd_abs_hid_le (e : Rd m H) (l : ℕ) (i : Fin m) : |hid e l i| ≤ 1 := by
  cases l <;> exact (Real.abs_tanh_lt_one _).le

theorem nd_abs_coord_le (v : Up m H) (ix : UpIx m H) : |v ix| ≤ ‖v‖ := PiLp.norm_apply_le v ix

theorem nd_abs_wmat_le (v : Up m H) (l : ℕ) (i j : Fin m) : |wmat v l i j| ≤ ‖v‖ := by
  unfold wmat; split_ifs
  · exact nd_abs_coord_le v _
  · simp

theorem nd_abs_wmat_sub_le (v v' : Up m H) (l : ℕ) (i j : Fin m) : |wmat v l i j - wmat v' l i j| ≤ ‖v - v'‖ := by
  unfold wmat; split_ifs
  · exact nd_abs_coord_le (v - v') _
  · simp

theorem nd_abs_bias_sub_le (v v' : Up m H) (l : ℕ) (i : Fin m) : |bias v l i - bias v' l i| ≤ ‖v - v'‖ := by
  unfold bias; split_ifs
  · exact nd_abs_coord_le (v - v') _
  · simp

theorem nd_norm_snd_sub_le (e e' : Rd m H) : ‖e.snd - e'.snd‖ ≤ ‖e - e'‖ := WithLp.norm_snd_le _ (e - e')

theorem nd_abs_fst_sub_le (e e' : Rd m H) (i : Fin m) : |e.fst i - e'.fst i| ≤ ‖e - e'‖ :=
  (PiLp.norm_apply_le (e - e').fst i).trans (WithLp.norm_fst_le _ (e - e'))

theorem nd_abs_sum_mul_sub_le (w w' h h' : Fin m → ℝ) {D V L : ℝ} (hw : ∀ j, |w j - w' j| ≤ D) (hh : ∀ j, |h j| ≤ 1)
    (hw' : ∀ j, |w' j| ≤ V) (hd : ∀ j, |h j - h' j| ≤ L * D) (hV : 0 ≤ V) :
    |∑ j, w j * h j - ∑ j, w' j * h' j| ≤ m * (1 + V * L) * D := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj : ∀ j ∈ (univ : Finset (Fin m)), |w j * h j - w' j * h' j| ≤ (1 + V * L) * D := by
    intro j _
    have e : w j * h j - w' j * h' j = (w j - w' j) * h j + w' j * (h j - h' j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |w j - w' j| * |h j| ≤ D * 1 :=
      mul_le_mul (hw j) (hh j) (abs_nonneg _) ((abs_nonneg _).trans (hw j))
    have h2 : |w' j| * |h j - h' j| ≤ V * (L * D) := mul_le_mul (hw' j) (hd j) (abs_nonneg _) hV
    linarith
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  simp [mul_assoc]

theorem nd_hid_lip (m H : ℕ) {V : ℝ} (hV : 0 ≤ V) : ∀ l : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ e e' : Rd m H, ‖e.snd‖ ≤ V → ‖e'.snd‖ ≤ V →
    ∀ i, |hid e l i - hid e' l i| ≤ L * ‖e - e'‖
  | 0 => by
    refine ⟨2, by norm_num, fun e e' _ _ i => ?_⟩
    refine (nd_tanh_lip _ _).trans ?_
    have h1 := nd_abs_fst_sub_le e e' i
    have h2 := (nd_abs_bias_sub_le e.snd e'.snd 0 i).trans (nd_norm_snd_sub_le e e')
    calc |e.fst i + bias e.snd 0 i - (e'.fst i + bias e'.snd 0 i)|
        = |(e.fst i - e'.fst i) + (bias e.snd 0 i - bias e'.snd 0 i)| := by congr 1; ring
      _ ≤ |e.fst i - e'.fst i| + |bias e.snd 0 i - bias e'.snd 0 i| := abs_add_le _ _
      _ ≤ 2 * ‖e - e'‖ := by linarith
  | l + 1 => by
    obtain ⟨L, hL, h⟩ := nd_hid_lip m H hV l
    refine ⟨m * (1 + V * L) + 1, by positivity, fun e e' he he' i => ?_⟩
    refine (nd_tanh_lip _ _).trans ?_
    have h1 := nd_abs_sum_mul_sub_le (fun j => wmat e.snd l i j) (fun j => wmat e'.snd l i j) (hid e l) (hid e' l)
      (D := ‖e - e'‖) (V := V) (L := L)
      (fun j => (nd_abs_wmat_sub_le e.snd e'.snd l i j).trans (nd_norm_snd_sub_le e e')) (nd_abs_hid_le e l)
      (fun j => (nd_abs_wmat_le e'.snd l i j).trans he') (h e e' he he') hV
    have h2 := (nd_abs_bias_sub_le e.snd e'.snd (l + 1) i).trans (nd_norm_snd_sub_le e e')
    calc |(∑ j, wmat e.snd l i j * hid e l j) + bias e.snd (l + 1) i
          - ((∑ j, wmat e'.snd l i j * hid e' l j) + bias e'.snd (l + 1) i)|
        = |(∑ j, wmat e.snd l i j * hid e l j - ∑ j, wmat e'.snd l i j * hid e' l j)
            + (bias e.snd (l + 1) i - bias e'.snd (l + 1) i)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (m * (1 + V * L) + 1) * ‖e - e'‖ := by linarith

theorem nd_netOut_lip (m H : ℕ) {V : ℝ} (hV : 0 ≤ V) : ∃ L : ℝ, 0 ≤ L ∧ ∀ e e' : Rd m H, ‖e.snd‖ ≤ V → ‖e'.snd‖ ≤ V →
    |netOut e - netOut e'| ≤ L * ‖e - e'‖ := by
  obtain ⟨L, hL, h⟩ := nd_hid_lip m H hV H
  refine ⟨m * (1 + V * L) + 1, by positivity, fun e e' he he' => ?_⟩
  have h1 := nd_abs_sum_mul_sub_le (fun i => e.snd (.inr (.inr (.inl i)))) (fun i => e'.snd (.inr (.inr (.inl i))))
    (hid e H) (hid e' H) (D := ‖e - e'‖) (V := V) (L := L)
    (fun i => (nd_abs_coord_le (e.snd - e'.snd) (.inr (.inr (.inl i)))).trans (nd_norm_snd_sub_le e e')) (nd_abs_hid_le e H)
    (fun i => (nd_abs_coord_le e'.snd _).trans he') (h e e' he he') hV
  have h2 : |e.snd (.inr (.inr (.inr ()))) - e'.snd (.inr (.inr (.inr ())))| ≤ ‖e - e'‖ :=
    (nd_abs_coord_le (e.snd - e'.snd) (.inr (.inr (.inr ())))).trans (nd_norm_snd_sub_le e e')
  unfold netOut
  calc |(∑ i, e.snd (.inr (.inr (.inl i))) * hid e H i) + e.snd (.inr (.inr (.inr ())))
        - ((∑ i, e'.snd (.inr (.inr (.inl i))) * hid e' H i) + e'.snd (.inr (.inr (.inr ()))))|
      = |(∑ i, e.snd (.inr (.inr (.inl i))) * hid e H i - ∑ i, e'.snd (.inr (.inr (.inl i))) * hid e' H i)
          + (e.snd (.inr (.inr (.inr ()))) - e'.snd (.inr (.inr (.inr ()))))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (m * (1 + V * L) + 1) * ‖e - e'‖ := by linarith

theorem nd_netGrad_bdd (m H : ℕ) {V : ℝ} (hV : 0 ≤ V) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (y : Bool) (e : Rd m H), ‖e.snd‖ ≤ V →
    ‖netGrad m H y e‖ ≤ G := by
  obtain ⟨L, hL, h⟩ := nd_netOut_lip m H (V := V + 1) (by linarith)
  refine ⟨L, hL, fun y e he => ?_⟩
  have h1 : ‖netGrad m H y e‖ = ‖fderiv ℝ (fun e : Rd m H => logis y (netOut e)) e‖ := by
    unfold netGrad gradient
    exact LinearIsometryEquiv.norm_map _ _
  rw [h1]
  refine norm_fderiv_le_of_lip' ℝ hL ?_
  have hc : Continuous fun e' : Rd m H => ‖e'.snd‖ := (WithLp.sndL 2 ℝ _ _).continuous.norm
  have ho : ∀ᶠ e' in nhds e, ‖e'.snd‖ < V + 1 := hc.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [ho] with e' he'
  rw [Real.norm_eq_abs]
  exact (nd_logis_lip y _ _).trans (h e' e he'.le (by linarith))

end
end CVNet
