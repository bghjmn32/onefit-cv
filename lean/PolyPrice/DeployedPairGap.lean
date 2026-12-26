import PolyPrice.DeployedPair
/-! # On the hard pair the deployed risk is the average fold risk up to `O(1/(H √n))`

`pair_gap`: `√n E|R(f_n) - R̄| ≤ C / H`, where `H` is the height at which the score is squashed and `C` depends on
`K, r, m, τ, λ` only: not on the sample size, not on the number of steps, and the same for the two populations. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d K b : ℕ} {hd : Bool} {kap : ℝ}

lemma mo_Wa (i : Sl m r) (j : Fin d) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => Wa x i j :=
  (Mo.sum _ fun a => mo_xB a i j).cmul _
lemma mo_Va (i : Sl m r) (j : Fin d) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => Va x i j :=
  (Mo.sum _ fun a => ((mo_xg a i.1).mul (Mo.prod _ fun _ => Mo.dotm (mo_xA a _) (mo_Wa _))).mul (mo_xA a i j)).cmul _
lemma mo_ta (hk : kap ^ 2 ≤ 1) (lam : ℝ) : Mo (sampleLaw K b (popP hd kap m r d)) (ta lam) :=
  ((Mo.sum _ fun a => mo_xr hk a).cmul _).cmul _
lemma mo_pla (h : Fin m) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => pl (Wa x) h :=
  Mo.prod _ fun s => Mo.dotm (mo_Wa (h, s)) (mo_Wa (h, s))
lemma mo_vla (i : Sl m r) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => dot (Va x i) (Va x i) :=
  Mo.dotm (mo_Va i) (mo_Va i)

/-- The mean square, over a new point, of the deployed score before the shift and the squashing. -/
noncomputable def Sa (tau : ℝ) (x : Pt K b → Zp m r d) : ℝ :=
  an m r ^ 2 * (∑ h, pl (Wa x) h + ∑ i, dot (Va x i) (Va x i)) + tau ^ 2

lemma mo_Sa (tau : ℝ) : Mo (sampleLaw K b (popP hd kap m r d)) (Sa tau) :=
  (((Mo.sum _ fun h => mo_pla h).add (Mo.sum _ fun i => mo_vla i)).cmul _).add (Mo.const _)

lemma Sa_sq_le (hm : 1 ≤ m) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (x : Pt K b → Zp m r d) :
    Sa tau x ^ 2 ≤ 4 * m * ∑ h, pl (Wa x) h ^ 2 + 4 * (m * r) * ∑ i, dot (Va x i) (Va x i) ^ 2 + 2 := by
  have c1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m))) (f := fun h => pl (Wa x) h)
  have c2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Sl m r))) (f := fun i => dot (Va x i) (Va x i))
  have e1 : ((univ : Finset (Sl m r)).card : ℝ) = (m : ℝ) * r := by simp
  have e2 : ((univ : Finset (Fin m)).card : ℝ) = m := by simp
  rw [e2] at c1
  rw [e1] at c2
  have p0 : 0 ≤ ∑ h, pl (Wa x) h := Finset.sum_nonneg fun h _ => pl_nonneg _ _
  have q0 : 0 ≤ ∑ i, dot (Va x i) (Va x i) := Finset.sum_nonneg fun i _ => dot_self_nonneg _
  have ha := an_sq_le_one hm r
  have ha0 := sq_nonneg (an m r)
  have t0 := sq_nonneg tau
  unfold Sa
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ h, pl (Wa x) h := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, dot (Va x i) (Va x i) := ⟨_, rfl⟩
  rw [← hP] at c1 p0 ⊢
  rw [← hQ] at c2 q0 ⊢
  have h1 : an m r ^ 2 * (P + Q) + tau ^ 2 ≤ P + Q + 1 := by nlinarith
  have h2 : 0 ≤ an m r ^ 2 * (P + Q) + tau ^ 2 := by positivity
  calc (an m r ^ 2 * (P + Q) + tau ^ 2) ^ 2 ≤ (P + Q + 1) ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ ≤ 4 * P ^ 2 + 4 * Q ^ 2 + 2 := by nlinarith [sq_nonneg (P - Q), sq_nonneg (P + Q - 1)]
    _ ≤ _ := by linarith

/-- **The second moment of `Sa` is bounded, uniformly in the sample size.** -/
theorem Sa_mom (hK : 1 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m b d : ℕ), 1 ≤ m → 1 ≤ b → 1 ≤ d → (d : ℝ) ≤ (K : ℝ) * b →
    ∀ (hd : Bool) (kap tau : ℝ), tau ^ 2 ≤ 1 →
      ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ 4 * m * (m * C) + 4 * (m * r) * (m * r * C) + 2 := by
  obtain ⟨C, hC⟩ := len_mom (K + 1) r (by omega) hr
  refine ⟨|C|, abs_nonneg C, fun m b d hm hb hd0 hdn hd kap tau ht => ?_⟩
  obtain ⟨hc, c0, c1⟩ := cr0_spec hK hb hd0 hdn
  have mp : MeasurePreserving (fun f : Fl (K + 1) b m r d => dropL (smp hd kap f)) (flM (K + 1) b m r d)
      (sampleLaw K b (popP hd kap m r d)) := (mp_dropL _).comp (mp_smp hd kap)
  have hCa := le_abs_self C
  have shrink : ∀ {a I : ℝ}, 0 ≤ I → a ≤ 1 → I ≤ C → a * I ≤ |C| := fun h0 h1 h2 =>
    (mul_le_of_le_one_left h0 h1).trans (h2.trans hCa)
  have cc : cr0 K b d * cr0 K b d ≤ 1 := by nlinarith
  have cc0 : 0 ≤ cr0 K b d * cr0 K b d := by positivity
  have s1 : ∀ h, ∫ x, pl (Wa x) h ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ |C| := by
    intro h
    obtain ⟨-, h2, -⟩ := hC m b d hb hd0 h (Fin.last K)
    rw [← mp_int mp ((mo_pla h).pow 2).aes]
    have e : ∀ f : Fl (K + 1) b m r d, pl (Wa (dropL (smp hd kap f))) h ^ 2 = ((cr0 K b d * cr0 K b d) ^ r) ^ 2
        * (∏ s, dot (wv (cw (K + 1) b d) (f.1.2.1 (h, s)) (Fin.last K)) (wv (cw (K + 1) b d) (f.1.2.1 (h, s)) (Fin.last K))) ^ 2 := by
      intro f
      rw [← mul_pow]
      congr 1
      unfold pl
      have e1 : ∀ s, dot (Wa (dropL (smp hd kap f)) (h, s)) (Wa (dropL (smp hd kap f)) (h, s)) = (cr0 K b d * cr0 K b d)
          * dot (wv (cw (K + 1) b d) (f.1.2.1 (h, s)) (Fin.last K)) (wv (cw (K + 1) b d) (f.1.2.1 (h, s)) (Fin.last K)) := by
        intro s
        rw [Wa_drop hd kap hc, dot_smul_left, dot_smul_right, ← mul_assoc]; rfl
      simp only [e1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [e]
    rw [integral_const_mul]
    exact shrink (integral_nonneg fun f => sq_nonneg _) (pow_le_one₀ (by positivity) (pow_le_one₀ cc0 cc)) h2
  have s2 : ∀ i, ∫ x, dot (Va x i) (Va x i) ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ |C| := by
    intro i
    obtain ⟨-, -, h3⟩ := hC m b d hb hd0 i.1 (Fin.last K)
    obtain ⟨-, h2⟩ := h3 i.2
    rw [← mp_int mp ((mo_vla i).pow 2).aes]
    have e : ∀ f : Fl (K + 1) b m r d, dot (Va (dropL (smp hd kap f)) i) (Va (dropL (smp hd kap f)) i) ^ 2
        = (cr0 K b d ^ r * cr0 K b d ^ r) ^ 2 * dot (vv f i.1 i.2 (Fin.last K)) (vv f i.1 i.2 (Fin.last K)) ^ 2 := by
      intro f
      rw [Va_drop hd kap hc, dot_smul_left, dot_smul_right, ← mul_assoc, mul_pow]; rfl
    simp only [e]
    rw [integral_const_mul]
    have h4 : cr0 K b d ^ r * cr0 K b d ^ r ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ cc0 cc
    exact shrink (integral_nonneg fun f => sq_nonneg _) (pow_le_one₀ (by positivity) h4) h2
  have i1 : Integrable (fun x : Pt K b → Zp m r d => ∑ h, pl (Wa x) h ^ 2) (sampleLaw K b (popP hd kap m r d)) :=
    (Mo.sum _ fun h => (mo_pla h).pow 2).int
  have i2 : Integrable (fun x : Pt K b → Zp m r d => ∑ i, dot (Va x i) (Va x i) ^ 2) (sampleLaw K b (popP hd kap m r d)) :=
    (Mo.sum _ fun i => (mo_vla i).pow 2).int
  have i3 : Integrable (fun x : Pt K b → Zp m r d => 4 * (m : ℝ) * ∑ h, pl (Wa x) h ^ 2
      + 4 * ((m : ℝ) * r) * ∑ i, dot (Va x i) (Va x i) ^ 2) (sampleLaw K b (popP hd kap m r d)) := (i1.const_mul _).add (i2.const_mul _)
  have i5 : Integrable (fun x : Pt K b → Zp m r d => 4 * (m : ℝ) * ∑ h, pl (Wa x) h ^ 2
      + 4 * ((m : ℝ) * r) * ∑ i, dot (Va x i) (Va x i) ^ 2 + 2) (sampleLaw K b (popP hd kap m r d)) := i3.add (integrable_const 2)
  refine (integral_mono ((mo_Sa tau).pow 2).int i5 fun x => Sa_sq_le hm ht x).trans ?_
  have e3 : ∫ x : Pt K b → Zp m r d, (4 * (m : ℝ) * ∑ h, pl (Wa x) h ^ 2 + 4 * ((m : ℝ) * r) * ∑ i, dot (Va x i) (Va x i) ^ 2 + 2)
      ∂sampleLaw K b (popP hd kap m r d)
      = 4 * (m : ℝ) * ∑ h, ∫ x, pl (Wa x) h ^ 2 ∂sampleLaw K b (popP hd kap m r d)
        + 4 * ((m : ℝ) * r) * ∑ i, ∫ x, dot (Va x i) (Va x i) ^ 2 ∂sampleLaw K b (popP hd kap m r d) + 2 := by
    rw [integral_add i3 (integrable_const _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun h _ => ((mo_pla h).pow 2).int, integral_finsetSum _ fun i _ => ((mo_vla i).pow 2).int]
    simp only [integral_const, probReal_univ, one_smul]
  rw [e3]
  have t1 : ∑ h : Fin m, ∫ x, pl (Wa x) h ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ m * |C| := by
    refine (Finset.sum_le_sum fun h _ => s1 h).trans (le_of_eq ?_); simp
  have t2 : ∑ i : Sl m r, ∫ x, dot (Va x i) (Va x i) ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ m * r * |C| := by
    refine (Finset.sum_le_sum fun i _ => s2 i).trans (le_of_eq ?_); simp
  have t3 := mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 4 * m)
  have t4 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 4 * (m * r))
  linarith

lemma ta_mom (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : kap ^ 2 ≤ 1) (lam : ℝ) :
    ((K : ℝ) * b) * ∫ x, ta lam x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ 2 * lam ^ 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn := nr_pos hK hb
  have h1 : ∀ x : Pt K b → Zp m r d, ta lam x ^ 2 ≤ (∑ k, tx lam k x ^ 2) / K := by
    intro x
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => tx lam k x)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [← ta_eq hK hb, div_pow, div_le_div_iff₀ (by positivity) hK0]
    nlinarith
  have i1 : Integrable (fun x : Pt K b → Zp m r d => (∑ k, tx lam k x ^ 2) / (K : ℝ)) (sampleLaw K b (popP hd kap m r d)) :=
    (Mo.sum _ fun k => (mo_tx hk lam k).pow 2).int.div_const _
  refine (mul_le_mul_of_nonneg_left (integral_mono ((mo_ta hk lam).pow 2).int i1 h1) hn.le).trans ?_
  rw [integral_div, integral_finsetSum _ fun k _ => ((mo_tx hk lam k).pow 2).int, ← mul_div_assoc, div_le_iff₀ hK0, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => (tx_mom hK hb hk lam k).1).trans (le_of_eq ?_)
  simp [mul_comm]

/-- The deployed risk, in the coordinates without the noise. -/
noncomputable def Ra (hd : Bool) (kap H tau lam : ℝ) (x : Pt K b → Zp m r d) : ℝ :=
  ∫ ζ, sq H (Yf tau (Wa x) (Va x) ζ + ta lam x) ∂popP hd kap m r d

/-- The pointwise bound on `√n |R(f_n) - λ ρ̄|`. -/
noncomputable def Ga (H tau lam : ℝ) (x : Pt K b → Zp m r d) : ℝ :=
  (((K : ℝ) * b) * ta lam x ^ 2 + Sa tau x ^ 2) / H ^ 2 + 2 * (((K : ℝ) * b) * ta lam x ^ 2) / H

lemma measurable_Yf (tau : ℝ) (W V : Fs m r d) : Measurable (Yf tau W V) := by
  have h : Yf tau W V = Yc tau W V ∘ prj := rfl
  rw [h]
  exact (measurable_Yc tau W V).comp measurable_prj

lemma Ra_near {H : ℝ} (hH : 0 < H) (hn1 : 1 ≤ (K : ℝ) * b) (tau lam : ℝ) (x : Pt K b → Zp m r d) :
    √((K : ℝ) * b) * |Ra hd kap H tau lam x - ta lam x| ≤ Ga H tau lam x := by
  obtain ⟨R, hR⟩ : ∃ R, R = √((K : ℝ) * b) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = (K : ℝ) * b := by rw [hR]; exact Real.sq_sqrt (by linarith)
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_sqrt.2 hn1
  have hRn : R ≤ (K : ℝ) * b := by rw [← hR2]; nlinarith
  rw [← hR]
  have h1 := mul_le_mul_of_nonneg_left (sq_mean_near (measurable_Yf tau (Wa x) (Va x)) (mo_Yf_z (hd := hd) (kap := kap) tau _ _)
    (Yf_sym hd kap tau _ _) hH (ta lam x)) (by linarith : 0 ≤ R)
  rw [show ∫ ζ, Yf tau (Wa x) (Va x) ζ ^ 2 ∂popP hd kap m r d = Sa tau x from int_Yf_two tau _ _] at h1
  refine h1.trans ?_
  unfold Ga
  obtain ⟨q, hq⟩ : ∃ q, q = Sa tau x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ta lam x := ⟨_, rfl⟩
  rw [← hq, ← ht]
  have h4 : 2 * (R * |t| * q) ≤ ((K : ℝ) * b) * t ^ 2 + q ^ 2 := by
    have := sq_nonneg (R * |t| - q)
    have e : (R * |t|) ^ 2 = ((K : ℝ) * b) * t ^ 2 := by rw [mul_pow, hR2, sq_abs]
    nlinarith
  have h5 : R * t ^ 2 ≤ ((K : ℝ) * b) * t ^ 2 := mul_le_mul_of_nonneg_right hRn (sq_nonneg _)
  have e : R * (2 * |t| * q / H ^ 2 + 2 * t ^ 2 / H) = 2 * (R * |t| * q) / H ^ 2 + 2 * (R * t ^ 2) / H := by ring
  rw [e]
  exact add_le_add (div_le_div_of_nonneg_right h4 (by positivity)) (div_le_div_of_nonneg_right (by linarith) hH.le)

lemma Ga_mom (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : kap ^ 2 ≤ 1) (tau lam : ℝ) {H B : ℝ} (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hS : ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ B) :
    Integrable (Ga H tau lam) (sampleLaw K b (popP hd kap m r d)) ∧
      ∫ x, Ga H tau lam x ∂sampleLaw K b (popP hd kap m r d) ≤ (6 * lam ^ 2 + B) / H := by
  have hH0 : 0 < H := by linarith
  have i1 : Integrable (fun x : Pt K b → Zp m r d => ((K : ℝ) * b) * ta lam x ^ 2) (sampleLaw K b (popP hd kap m r d)) :=
    ((mo_ta hk lam).pow 2).int.const_mul _
  have i2 : Integrable (fun x : Pt K b → Zp m r d => Sa tau x ^ 2) (sampleLaw K b (popP hd kap m r d)) := ((mo_Sa tau).pow 2).int
  have i3 : Integrable (fun x : Pt K b → Zp m r d => (((K : ℝ) * b) * ta lam x ^ 2 + Sa tau x ^ 2) / H ^ 2)
      (sampleLaw K b (popP hd kap m r d)) := (i1.add i2).div_const _
  have i4 : Integrable (fun x : Pt K b → Zp m r d => 2 * (((K : ℝ) * b) * ta lam x ^ 2) / H)
      (sampleLaw K b (popP hd kap m r d)) := (i1.const_mul 2).div_const _
  refine ⟨i3.add i4, ?_⟩
  have t1 := ta_mom (m := m) (r := r) (d := d) (hd := hd) hK hb hk lam
  unfold Ga
  rw [integral_add i3 i4, integral_div, integral_add i1 i2, integral_div, integral_const_mul, integral_const_mul,
    integral_const_mul]
  obtain ⟨u, hu⟩ : ∃ u, u = ((K : ℝ) * b) * ∫ x, ta lam x ^ 2 ∂sampleLaw K b (popP hd kap m r d) := ⟨_, rfl⟩
  rw [← hu] at t1 ⊢
  have a1 : (u + ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d)) / H ^ 2 ≤ (2 * lam ^ 2 + B) / H :=
    div_le_div₀ (by positivity) (by linarith) hH0 (by nlinarith)
  have a2 : 2 * u / H ≤ 4 * lam ^ 2 / H := div_le_div_of_nonneg_right (by linarith) hH0.le
  calc _ ≤ (2 * lam ^ 2 + B) / H + 4 * lam ^ 2 / H := add_le_add a1 a2
    _ = _ := by ring

end

/-- **On the hard pair the deployed risk is the average fold risk up to `O(1/(H √n))`**, uniformly in the sample size, the number of
steps and the population. -/
theorem pair_gap {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b T : ℕ), 1 ≤ b → stp r ≤ T → ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 → ∀ H : ℝ, 1 ≤ H → ∀ k : Fin K,
      √((K : ℝ) * b) * ∫ x, |∫ ζ, (specC H tau lam m r ((K - 1) * b) K b T).score ζ ((specC H tau lam m r ((K - 1) * b) K b T).read ζ
            ((specC H tau lam m r ((K - 1) * b) K b T).wrun (specC H tau lam m r ((K - 1) * b) K b T).allWt
              ((specC H tau lam m r ((K - 1) * b) K b T).init k) x T).1) ∂popC hd kap m r ((K - 1) * b) T
          - ((specC H tau lam m r ((K - 1) * b) K b T).toCV T).Rbar (popC hd kap m r ((K - 1) * b) T) x|
        ∂sampleLaw K b (popC hd kap m r ((K - 1) * b) T) ≤ C / H := by
  obtain ⟨C₁, hC₁, h1⟩ := Sa_mom (K := K) (r := r) (by omega) hr
  obtain ⟨C₂, hC₂, h2⟩ := mdl_pop (K := K) (r := r) hK hr
  have hm4 := one_le_m4
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * (m : ℝ) * (m * C₁) + 4 * (m * r) * (m * r * C₁) + 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hC40 : 0 ≤ C4 C₂ lam m r := by unfold C4; positivity
  refine ⟨(6 * lam ^ 2 + B) + (3 * (2 * lam ^ 2) + C4 C₂ lam m r), by positivity, fun b T hb hT hd kap hk H hH k => ?_⟩
  have hH0 : 0 < H := by linarith
  have hd0 : 1 ≤ (K - 1) * b := Nat.mul_pos (by omega) hb
  have hdn : (((K - 1) * b : ℕ) : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1)
  have hn := nr_pos hK hb
  have hn1 : 1 ≤ (K : ℝ) * b := by
    have a1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have a2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have M := h2 m hm tau lam ht b ((K - 1) * b) hb hd0 (cw_eq hK hb) hd kap hk
  obtain ⟨i3, h3⟩ := M.Rbar_near (fun x k ζ => phi_x (K := K) (b := b) (m := m) (d := (K - 1) * b) hr H tau lam hT x k ζ)
    (fun x k B ζ => bdd_x (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) hH0 tau lam T x k B ζ) hH hK hb
  simp only [ta_eq hK hb] at i3 h3
  obtain ⟨i4, h4⟩ := Ga_mom (hd := hd) hK hb hk tau lam hH hB0 ((h1 m b ((K - 1) * b) hm hb hd0 hdn hd kap tau ht).trans_eq hB.symm)
  have mL := mp_lift (K := K) (b := b) (mp_fstC (m := m) (r := r) (d := (K - 1) * b) (T := T) hd kap)
  obtain ⟨F, hF⟩ : ∃ F : (Pt K b → Zp m r ((K - 1) * b)) → ℝ, F = fun x => Ga H tau lam x + √((K : ℝ) * b)
      * |((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) x - ta lam x| := ⟨_, rfl⟩
  have iF : Integrable F (sampleLaw K b (popP hd kap m r ((K - 1) * b))) := by rw [hF]; exact i4.add (i3.const_mul _)
  have pt : ∀ x : Pt K b → Zc m r ((K - 1) * b) T,
      √((K : ℝ) * b) * |∫ ζ, (specC H tau lam m r ((K - 1) * b) K b T).score ζ ((specC H tau lam m r ((K - 1) * b) K b T).read ζ
            ((specC H tau lam m r ((K - 1) * b) K b T).wrun (specC H tau lam m r ((K - 1) * b) K b T).allWt
              ((specC H tau lam m r ((K - 1) * b) K b T).init k) x T).1) ∂popC hd kap m r ((K - 1) * b) T
          - ((specC H tau lam m r ((K - 1) * b) K b T).toCV T).Rbar (popC hd kap m r ((K - 1) * b) T) x| ≤ F fun p => (x p).1 := by
    intro x
    obtain ⟨x', hx'⟩ : ∃ x', x' = fun p => (x p).1 := ⟨_, rfl⟩
    have e1 : ∫ ζ, (specC H tau lam m r ((K - 1) * b) K b T).score ζ ((specC H tau lam m r ((K - 1) * b) K b T).read ζ
            ((specC H tau lam m r ((K - 1) * b) K b T).wrun (specC H tau lam m r ((K - 1) * b) K b T).allWt
              ((specC H tau lam m r ((K - 1) * b) K b T).init k) x T).1) ∂popC hd kap m r ((K - 1) * b) T = Ra hd kap H tau lam x' := by
      simp only [lossC_all hK hb hr H tau lam hT]
      rw [← hx']
      exact mp_int (mp_fstC hd kap) (F := fun z => sq H (Yf tau (Wa x') (Va x') z + ta lam x'))
        ((measurable_sq H).comp ((measurable_Yf tau _ _).add_const _)).aestronglyMeasurable
    rw [e1, Rbar_C hK hb H tau lam hd kap x, ← hx', hF]
    have e2 := Ra_near (hd := hd) (kap := kap) hH0 hn1 tau lam x'
    have e3 := abs_sub_le (Ra hd kap H tau lam x') (ta lam x')
      (((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) x')
    rw [abs_sub_comm (ta lam x')] at e3
    have e4 := mul_le_mul_of_nonneg_left e3 (Real.sqrt_nonneg ((K : ℝ) * b))
    rw [mul_add] at e4
    exact e4.trans (add_le_add e2 le_rfl)
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (mL.integrable_comp_of_integrable iF) (ae_of_all _ pt)).trans ?_
  refine (mp_int mL iF.aestronglyMeasurable).trans_le ?_
  rw [hF, integral_add i4 (i3.const_mul _), integral_const_mul, add_div]
  exact add_le_add h4 h3

end PolyPrice.Train
