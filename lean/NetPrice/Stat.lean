import NetPrice.Size
/-! # Lower bound for the true variance, upper bound for `D`, distance of the risk from the
target -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

section
variable {d K b : ℕ}

lemma map_flM_fg : (flM K b d).map (fun f => (f.1, f.2.1)) = fgM K b d := by
  have ms : Measurable fun f : Fl K b d => ((f.1, f.2.1), f.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have h : ((fgM K b d).prod (coins K b)).map Prod.fst = fgM K b d := measurePreserving_fst.map_eq
  rw [← flM_split, Measure.map_map measurable_fst ms] at h
  exact h

lemma measurable_fg : Measurable fun f : Fl K b d => (f.1, f.2.1) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

lemma abs_rk_le {om : ℝ} (hom : 0 < om) (a s : ℝ) (w : Fin d → ℝ) (t : ℝ) : |rk om a s w t| ≤ 1 / om := by
  unfold rk
  have h1 := abs_sl_le hom t
  have h2 : Real.exp (-(om ^ 2 * (a ^ 2 * dot w w + s ^ 2) / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := dot_self_nonneg w
    have : 0 ≤ om ^ 2 * (a ^ 2 * dot w w + s ^ 2) / 2 := by positivity
    linarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans (le_of_eq (mul_one _))

/-- The part of the centred loss that does not involve the signs. -/
noncomputable def Fp (om : ℝ) (pm : Pm) (h : Bool) (p : Pt K b) (q : Fg K b d) : ℝ :=
  sl om (uG pm h q p) - rk om pm.a pm.s (wG pm q p.1) (tG pm h q p.1)

lemma bm_Fp {om : ℝ} (hom : 0 < om) (pm : Pm) (h : Bool) (p : Pt K b) :
    BM (Fp om pm h p : Fg K b d → ℝ) := by
  have h1 : BM fun q : Fg K b d => sl om (uG pm h q p) :=
    ⟨(measurable_sl om).comp ((measurable_pi_apply p).comp (measurable_uG pm h)), 1 / om, fun q => abs_sl_le hom _⟩
  have mw := measurable_wG (b := b) (d := d) pm p.1
  have h2 : BM fun q : Fg K b d => rk om pm.a pm.s (wG pm q p.1) (tG pm h q p.1) := by
    refine ⟨?_, 1 / om, fun q => abs_rk_le hom _ _ _ _⟩
    unfold rk
    refine ((measurable_sl om).comp (measurable_tG pm h p.1)).mul (Real.measurable_exp.comp ?_)
    exact ((((measurable_dot₂ mw mw).const_mul _).add_const _).const_mul _ |>.div_const _).neg
  exact h1.sub h2

lemma J_smp {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) (p : Pt K b) :
    ((oneSpec om tau d K b).toCV (t + 1)).J (popn pm h d) (smp pm h f) p ∅
      = Fp om pm h p (f.1, f.2.1) + tau * Witness.sgn (f.2.2 p) := by
  unfold CVArray.J
  rw [loss_smp, risk_smp hom, uG_eq, wG_eq, tG_eq]
  unfold Fp; ring

lemma integral_sign_sq (y tau : ℝ) :
    ∫ v : Pt K b → Bool, (y + tau * ∑ p, Witness.sgn (v p)) ^ 2 ∂coins K b = y ^ 2 + tau ^ 2 * ((K : ℝ) * b) := by
  have h1 : BM fun v : Pt K b → Bool => ∑ p, Witness.sgn (v p) := BM.sum _ fun p _ => bm_sgn p
  have e : ∀ v : Pt K b → Bool, (y + tau * ∑ p, Witness.sgn (v p)) ^ 2
      = y ^ 2 + (2 * y * tau * ∑ p, Witness.sgn (v p) + tau ^ 2 * (∑ p, Witness.sgn (v p)) ^ 2) := fun v => by ring
  simp only [e]
  have i1 : Integrable (fun v : Pt K b → Bool => 2 * y * tau * ∑ p, Witness.sgn (v p)) (coins K b) :=
    h1.integrable.const_mul _
  have i2 : Integrable (fun v : Pt K b → Bool => tau ^ 2 * (∑ p, Witness.sgn (v p)) ^ 2) (coins K b) :=
    (h1.pow 2).integrable.const_mul _
  have i3 : Integrable (fun v : Pt K b → Bool => 2 * y * tau * ∑ p, Witness.sgn (v p) + tau ^ 2 * (∑ p, Witness.sgn (v p)) ^ 2)
      (coins K b) := i1.add i2
  rw [integral_add (integrable_const _) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_sgn_sum, integral_finsetSum _ fun p _ => (bm_sgn p).integrable]
  simp [integral_sgn]

theorem s2_ge (hK : 2 ≤ K) (hb : 1 ≤ b) {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) :
    tau ^ 2 ≤ ((oneSpec om tau d K b).toCV (t + 1)).s2 (popn pm h d) := by
  have hn := nr_pos hK hb
  have hb0 : b ≠ 0 := by omega
  generalize hA : (oneSpec om tau d K b).toCV (t + 1) = A
  have hJ : ∀ (f : Fl K b d) p, A.J (popn pm h d) (smp pm h f) p ∅
      = Fp om pm h p (f.1, f.2.1) + tau * Witness.sgn (f.2.2 p) := by
    intro f p; rw [← hA]; exact J_smp hom tau t pm h f p
  have mF : Measurable fun x : Pt K b → Zs d => ((∑ p, A.J (popn pm h d) x p ∅) / ((K : ℝ) * b)) ^ 2 :=
    ((Finset.measurable_fun_sum _ fun p _ => A.measurable_J (popn pm h d) p ∅).div_const _).pow_const 2
  have bY : BM fun q : Fg K b d => ∑ p : Pt K b, Fp om pm h p q := BM.sum _ fun p _ => bm_Fp hom pm h p
  have bS : BM fun v : Pt K b → Bool => ∑ p, Witness.sgn (v p) := BM.sum _ fun p _ => bm_sgn p
  have bG : BM fun q : Fg K b d × (Pt K b → Bool) =>
      (∑ p : Pt K b, Fp om pm h p q.1 + tau * ∑ p, Witness.sgn (q.2 p)) ^ 2 / ((K : ℝ) * b) ^ 2 :=
    (((bY.comp measurable_fst).add ((bS.comp measurable_snd).const_mul tau)).pow 2).div_const _
  have e1 : A.s2 (popn pm h d) = ((K : ℝ) * b) * ∫ q, (∑ p : Pt K b, Fp om pm h p q.1 + tau * ∑ p, Witness.sgn (q.2 p)) ^ 2
      / ((K : ℝ) * b) ^ 2 ∂(fgM K b d).prod (coins K b) := by
    unfold CVArray.s2
    simp only [A.Rhat_sub_Rbar (popn pm h d) hb0]
    rw [integral_smp pm h mF bG.1 fun f => ?_]
    simp only [hJ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [div_pow]
  rw [e1, integral_div, integral_prod _ ?_]
  · simp only [integral_sign_sq]
    have iY : Integrable (fun q : Fg K b d => (∑ p : Pt K b, Fp om pm h p q) ^ 2) (fgM K b d) := (bY.pow 2).integrable
    rw [integral_add iY (integrable_const _), integral_const, probReal_univ, one_smul]
    have h0 : 0 ≤ ∫ q : Fg K b d, (∑ p : Pt K b, Fp om pm h p q) ^ 2 ∂fgM K b d := integral_nonneg fun q => sq_nonneg _
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  · exact (((bY.comp measurable_fst).add ((bS.comp measurable_snd).const_mul tau)).pow 2).integrable

theorem Dn_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) {pm : Pm}
    (hN : Nrm pm K b d) (h : Bool) :
    ((oneSpec om tau d K b).toCV (t + 1)).Dn (popn pm h d)
      ≤ pm.a ^ 2 + pm.s ^ 2 + (pm.be h ^ 2 + pm.ga h ^ 2) / Lr K b + tau ^ 2 := by
  have hK0 : (0 : ℝ) < K := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  generalize hA : (oneSpec om tau d K b).toCV (t + 1) = A
  have hc : ∀ (f : Fl K b d) k, A.condVar (popn pm h d) (smp pm h f) k ∅
      ≤ pm.a ^ 2 * dot (wG pm (f.1, f.2.1) k) (wG pm (f.1, f.2.1) k) + pm.s ^ 2 + tG pm h (f.1, f.2.1) k ^ 2 + tau ^ 2 := by
    intro f k; rw [← hA]; exact condVar_smp_le hom tau t pm h f k
  have h1 : ∀ k, ∫ x, A.condVar (popn pm h d) x k ∅ ∂sampleLaw K b (popn pm h d)
      ≤ pm.a ^ 2 + pm.s ^ 2 + (pm.be h ^ 2 + pm.ga h ^ 2) / Lr K b + tau ^ 2 := by
    intro k
    obtain ⟨w1, w2⟩ := integral_wG_sq (d := d) hK hb hd hN k
    obtain ⟨t1, t2⟩ := integral_tG_sq (d := d) hK hb pm h k
    have mc : Measurable fun x => A.condVar (popn pm h d) x k ∅ := A.measurable_condVar _ k ∅
    rw [← map_smp, integral_map (measurable_smp pm h).aemeasurable mc.aestronglyMeasurable]
    have i1 : Integrable (fun q : Fg K b d => pm.a ^ 2 * dot (wG pm q k) (wG pm q k)) (fgM K b d) := w1.const_mul _
    have i2 : Integrable (fun q : Fg K b d => pm.a ^ 2 * dot (wG pm q k) (wG pm q k) + pm.s ^ 2) (fgM K b d) :=
      i1.add (integrable_const _)
    have i3 : Integrable (fun q : Fg K b d => pm.a ^ 2 * dot (wG pm q k) (wG pm q k) + pm.s ^ 2 + tG pm h q k ^ 2)
        (fgM K b d) := i2.add t1
    have i4 : Integrable (fun q : Fg K b d => pm.a ^ 2 * dot (wG pm q k) (wG pm q k) + pm.s ^ 2 + tG pm h q k ^ 2 + tau ^ 2)
        (fgM K b d) := i3.add (integrable_const _)
    have i5 : Integrable (fun f : Fl K b d => pm.a ^ 2 * dot (wG pm (f.1, f.2.1) k) (wG pm (f.1, f.2.1) k) + pm.s ^ 2
        + tG pm h (f.1, f.2.1) k ^ 2 + tau ^ 2) (flM K b d) := by
      have := i4
      rw [← map_flM_fg] at this
      exact (integrable_map_measure this.aestronglyMeasurable measurable_fg.aemeasurable).1 this
    have h0 : ∀ f : Fl K b d, 0 ≤ A.condVar (popn pm h d) (smp pm h f) k ∅ := fun f =>
      integral_nonneg fun ζ => sq_nonneg _
    have i6 : Integrable (fun f : Fl K b d => A.condVar (popn pm h d) (smp pm h f) k ∅) (flM K b d) :=
      i5.mono' (mc.comp (measurable_smp pm h)).aestronglyMeasurable (ae_of_all _ fun f => by
        rw [Real.norm_of_nonneg (h0 f)]; exact hc f k)
    refine (integral_mono i6 i5 fun f => hc f k).trans (le_of_eq ?_)
    have e1 := integral_map (μ := flM K b d) (φ := fun f : Fl K b d => (f.1, f.2.1)) measurable_fg.aemeasurable
      (f := fun q : Fg K b d => pm.a ^ 2 * dot (wG pm q k) (wG pm q k) + pm.s ^ 2 + tG pm h q k ^ 2 + tau ^ 2)
      (by rw [map_flM_fg]; exact i4.aestronglyMeasurable)
    rw [map_flM_fg] at e1
    refine e1.symm.trans ?_
    rw [integral_add i3 (integrable_const _), integral_add i2 t1, integral_add i1 (integrable_const _), integral_const_mul,
      w2, t2]
    simp
  unfold CVArray.Dn
  rw [div_le_iff₀ hK0]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma rk_sub_le {om a s : ℝ} (hom : 0 < om) (has : a ^ 2 + s ^ 2 = 1) (w : Fin d → ℝ) (t : ℝ) :
    |rk om a s w t - Real.exp (-(om ^ 2 / 2)) * t| ≤ om * t ^ 2 + om ^ 2 / 4 * (t ^ 2 + (dot w w - 1) ^ 2) := by
  have hw := dot_self_nonneg w
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(om ^ 2 * (a ^ 2 * dot w w + s ^ 2) / 2)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hx : 0 ≤ om ^ 2 * (a ^ 2 * dot w w + s ^ 2) / 2 := by positivity
  have hE1 : E ≤ 1 := by rw [hE, Real.exp_le_one_iff]; linarith
  have h1 : |E - Real.exp (-(om ^ 2 / 2))| ≤ om ^ 2 / 2 * |dot w w - 1| := by
    rw [hE]
    refine (abs_exp_neg_sub_le hx (by positivity)).trans ?_
    have e : om ^ 2 * (a ^ 2 * dot w w + s ^ 2) / 2 - om ^ 2 / 2 = om ^ 2 / 2 * (a ^ 2 * (dot w w - 1)) := by
      have : s ^ 2 = 1 - a ^ 2 := by linarith
      rw [this]; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ om ^ 2 / 2), abs_of_nonneg (sq_nonneg a)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ha) (by positivity)
  have h2 : |sl om t - t| ≤ om * t ^ 2 := by
    have : sl om t - t = (Real.sin (om * t) - om * t) / om := by unfold sl; field_simp
    rw [this, abs_div, abs_of_pos hom, div_le_iff₀ hom]
    refine (abs_sin_sub_le _).trans (le_of_eq ?_); ring
  have e : rk om a s w t - Real.exp (-(om ^ 2 / 2)) * t
      = (sl om t - t) * E + t * (E - Real.exp (-(om ^ 2 / 2))) := by unfold rk; rw [← hE]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE0]
  have h3 : |sl om t - t| * E ≤ om * t ^ 2 := (mul_le_of_le_one_right (abs_nonneg _) hE1).trans h2
  have h4 : |t| * |E - Real.exp (-(om ^ 2 / 2))| ≤ |t| * (om ^ 2 / 2 * |dot w w - 1|) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h5 : |t| * |dot w w - 1| ≤ (t ^ 2 + (dot w w - 1) ^ 2) / 2 := by
    rw [← sq_abs t, ← sq_abs (dot w w - 1)]; nlinarith [sq_nonneg (|t| - |dot w w - 1|)]
  have h6 : |t| * (om ^ 2 / 2 * |dot w w - 1|) ≤ om ^ 2 / 4 * (t ^ 2 + (dot w w - 1) ^ 2) := by
    have : 0 ≤ om ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 this]
  linarith

/-- The target on the sign-free coordinates. -/
noncomputable def RG (om : ℝ) (pm : Pm) (h : Bool) (q : Fg K b d) : ℝ :=
  (∑ k, rk om pm.a pm.s (wG pm q k) (tG pm h q k)) / K

lemma Rbar_smp {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) (f : Fl K b d) :
    ((oneSpec om tau d K b).toCV (t + 1)).Rbar (popn pm h d) (smp pm h f) = RG om pm h (f.1, f.2.1) := by
  unfold CVArray.Rbar RG
  simp only [risk_smp hom, wG_eq, tG_eq]

lemma measurable_RG {om : ℝ} (_hom : 0 < om) (pm : Pm) (h : Bool) : Measurable (RG om pm h : Fg K b d → ℝ) := by
  unfold RG rk
  refine (Finset.measurable_fun_sum _ fun k _ => ?_).div_const _
  have mw := measurable_wG (b := b) (d := d) pm k
  refine ((measurable_sl om).comp (measurable_tG pm h k)).mul (Real.measurable_exp.comp ?_)
  exact ((((measurable_dot₂ mw mw).const_mul _).add_const _).const_mul _ |>.div_const _).neg

theorem integral_RG_sub (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {om : ℝ} (hom : 0 < om) {pm : Pm}
    (has : pm.a ^ 2 + pm.s ^ 2 = 1) (hN : Nrm pm K b d) (h : Bool) :
    Integrable (fun q : Fg K b d => |RG om pm h q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm h q.2)|) (fgM K b d) ∧
    ∫ q : Fg K b d, |RG om pm h q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm h q.2)| ∂fgM K b d
      ≤ (om + om ^ 2 / 4) * ((pm.be h ^ 2 + pm.ga h ^ 2) / Lr K b) + om ^ 2 / 4 * (c4 / d) := by
  have hK0 : (0 : ℝ) < K := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  let B : Fin K → Fg K b d → ℝ := fun k q =>
    (om + om ^ 2 / 4) * tG pm h q k ^ 2 + om ^ 2 / 4 * (dot (wG pm q k) (wG pm q k) - 1) ^ 2
  have iB : ∀ k, Integrable (B k) (fgM K b d) ∧
      ∫ q, B k q ∂fgM K b d = (om + om ^ 2 / 4) * ((pm.be h ^ 2 + pm.ga h ^ 2) / Lr K b) + om ^ 2 / 4 * (c4 / d) := by
    intro k
    obtain ⟨w1, w2⟩ := integral_wG_dev (d := d) hK hb hd hN k
    obtain ⟨t1, t2⟩ := integral_tG_sq (d := d) hK hb pm h k
    refine ⟨(t1.const_mul _).add (w1.const_mul _), ?_⟩
    simp only [B]
    rw [integral_add (t1.const_mul _) (w1.const_mul _), integral_const_mul, integral_const_mul, w2, t2]
  have hpt : ∀ q : Fg K b d, |RG om pm h q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm h q.2)| ≤ (K : ℝ)⁻¹ * ∑ k, B k q := by
    intro q
    have e : RG om pm h q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm h q.2)
        = (K : ℝ)⁻¹ * ∑ k, (rk om pm.a pm.s (wG pm q k) (tG pm h q k) - Real.exp (-(om ^ 2 / 2)) * tG pm h q k) := by
      rw [← mean_tk hK hb, Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold RG tG; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
    refine (rk_sub_le hom has _ _).trans (le_of_eq ?_)
    simp only [B]; ring
  have iS : Integrable (fun q => (K : ℝ)⁻¹ * ∑ k, B k q) (fgM K b d) :=
    (integrable_finsetSum _ fun k _ => (iB k).1).const_mul _
  have mm : Measurable fun q : Fg K b d => |RG om pm h q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm h q.2)| := by
    have m1 : Measurable fun q : Fg K b d => mn (etaF pm h q.2) := by
      have : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
      exact this.comp ((measurable_etaF pm h).comp measurable_snd)
    exact ((measurable_RG hom pm h).sub (m1.const_mul _)).abs
  have iL : Integrable (fun q : Fg K b d => |RG om pm h q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm h q.2)|) (fgM K b d) :=
    iS.mono' mm.aestronglyMeasurable (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt q)
  refine ⟨iL, (integral_mono iL iS hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (iB k).1]
  simp only [(iB _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end
end NetPrice
