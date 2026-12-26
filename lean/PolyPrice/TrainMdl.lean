import PolyPrice.TrainMom
import PolyPrice.TrainAbs
/-! # The fold models satisfy the conditions of the abstract layer -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d K b : ℕ}

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

lemma mo_Yf (tau : ℝ) {W V : α → Fs m r d} {z : α → Zp m r d} (hW : ∀ i j, Mo μ fun a => W a i j)
    (hV : ∀ i j, Mo μ fun a => V a i j) (hA : ∀ i j, Mo μ fun a => (z a).1.1 i j)
    (hB : ∀ i j, Mo μ fun a => (z a).1.2.2 i j) (hg : ∀ h, Mo μ fun a => (z a).2.1 h) (hx : Mo μ fun a => (z a).2.2.1) :
    Mo μ fun a => Yf tau (W a) (V a) (z a) := by
  unfold Yf
  refine ((Mo.sum _ fun h => Mo.add ((hg h).mul (Mo.prod _ fun s => ?_)) (Mo.sum _ fun s => ?_)).cmul _).add (hx.cmul _)
  · exact Mo.dotm (hW (h, s)) (hA (h, s))
  · exact Mo.dotm (hV (h, s)) (hB (h, s))

end

variable {hd : Bool} {kap : ℝ}

lemma mo_zA (i : Sl m r) (j : Fin d) : Mo (popP hd kap m r d) fun z => z.1.1 i j := (mo_gs j).comp (mp_A hd kap i)
lemma mo_zB (i : Sl m r) (j : Fin d) : Mo (popP hd kap m r d) fun z => z.1.2.1 i j := (mo_gs j).comp (mp_B hd kap i)
lemma mo_zBe (i : Sl m r) (j : Fin d) : Mo (popP hd kap m r d) fun z => z.1.2.2 i j := (mo_gs j).comp (mp_Be hd kap i)
lemma mo_zg (h : Fin m) : Mo (popP hd kap m r d) fun z => z.2.1 h := (mo_gs h).comp (mp_g hd kap)
lemma mo_zx : Mo (popP hd kap m r d) fun z => z.2.2.1 := mo_gauss.comp (mp_xi hd kap)
lemma mo_zr (hk : kap ^ 2 ≤ 1) : Mo (popP hd kap m r d) fun z => z.2.2.2 := mo_gauss.comp (mp_rho hd hk)

lemma mo_Yf_z (tau : ℝ) (W V : Fs m r d) : Mo (popP hd kap m r d) (Yf tau W V) :=
  mo_Yf tau (fun _ _ => Mo.const _) (fun _ _ => Mo.const _) mo_zA mo_zBe mo_zg mo_zx

lemma mp_row (h : Fin m) : MeasurePreserving (fun (A : Fs m r d) s => A (h, s)) (FM m r d)
    (Measure.pi fun _ : Fin r => gs (Fin d)) :=
  (measurePreserving_eval (fun _ : Fin m => Measure.pi fun _ : Fin r => gs (Fin d)) h).comp
    (mp_curry (ι := Fin m) (κ := Fin r) (gs (Fin d)))

lemma mo_ch (W : Fs m r d) (h : Fin m) : Mo (FM m r d) fun A => ch W A h :=
  Mo.prod _ fun s => (mo_dot (W (h, s))).pi (h, s)

lemma int_ch (W : Fs m r d) (h : Fin m) (n : ℕ) :
    ∫ A, ch W A h ^ n ∂FM m r d = ∏ s, ∫ x, dot (W (h, s)) x ^ n ∂gs (Fin d) := by
  have m1 : Measurable fun A : Fin r → Fin d → ℝ => (∏ s, dot (W (h, s)) (A s)) ^ n :=
    (Finset.measurable_fun_prod _ fun s _ => (measurable_dot _).comp (measurable_pi_apply s)).pow_const n
  have h1 := mp_int (mp_row (m := m) (r := r) (d := d) h) m1.aestronglyMeasurable
  refine h1.trans ?_
  simp only [← Finset.prod_pow]
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (s : Fin r) x => dot (W (h, s)) x ^ n)

/-- Product of the slot lengths, `∏_s |W^{hs}|²`. -/
noncomputable def pl (W : Fs m r d) (h : Fin m) : ℝ := ∏ s, dot (W (h, s)) (W (h, s))

lemma pl_nonneg (W : Fs m r d) (h : Fin m) : 0 ≤ pl W h := Finset.prod_nonneg fun _ _ => dot_self_nonneg _

lemma int_ch_two (W : Fs m r d) (h : Fin m) : ∫ A, ch W A h ^ 2 ∂FM m r d = pl W h := by
  rw [int_ch]; exact Finset.prod_congr rfl fun s _ => integral_dot_sq _

lemma int_ch_four (W : Fs m r d) (h : Fin m) : ∫ A, ch W A h ^ 4 ∂FM m r d = m4 ^ r * pl W h ^ 2 := by
  rw [int_ch]
  simp only [integral_dot_four]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow, pl]

lemma mo_SA (tau : ℝ) (W V : Fs m r d) : Mo (FM m r d) (SA tau W V) := by
  unfold SA
  exact (Mo.const _).add (((Mo.sum _ fun h => (mo_ch W h).pow 2).cmul _).add (Mo.const _))

lemma mo_Yc (tau : ℝ) (W V : Fs m r d) : Mo ((FM m r d).prod (ncM m r d)) (Yc tau W V) := by
  have h1 : Mo ((FM m r d).prod (ncM m r d)) (Yc tau W V) := by
    unfold Yc ncM
    have g1 : ∀ h : Fin m, Mo ((gs (Fin m)).prod (gaussianReal 0 1)) fun q => q.1 h := fun h => (mo_gs h).fst
    have x1 : Mo ((gs (Fin m)).prod (gaussianReal 0 1)) fun q => q.2 := mo_gauss.snd
    have b1 : ∀ (u : Fin d → ℝ) (i : Sl m r), Mo (FM m r d) fun B => dot u (B i) := fun u i => (mo_dot u).pi i
    exact ((Mo.sum _ fun h => ((g1 h).snd.snd.mul (Mo.prod _ fun s => (b1 (W (h, s)) (h, s)).fst)).add
      (Mo.sum _ fun s => (b1 (V (h, s)) (h, s)).fst.snd)).cmul _).add (x1.snd.snd.cmul _)
  exact h1

lemma int_Yf_pow (tau : ℝ) (W V : Fs m r d) (n : ℕ) : ∫ z, Yf tau W V z ^ n ∂popP hd kap m r d
    = ∫ A, ∫ y : ℝ, y ^ n ∂gaussianReal 0 (Real.toNNReal (SA tau W V A)) ∂FM m r d := by
  have o := (mo_Yc tau W V).pow n
  have h1 := mp_int (mp_prj (m := m) (r := r) (d := d) hd kap) o.aes
  refine h1.trans ?_
  rw [integral_prod _ o.int]
  refine integral_congr_ae (ae_of_all _ fun A => ?_)
  have mA : Measurable fun q => Yc tau W V (A, q) := (measurable_Yc tau W V).comp (measurable_const.prodMk measurable_id)
  show ∫ q, Yc tau W V (A, q) ^ n ∂ncM m r d = ∫ y : ℝ, y ^ n ∂gaussianReal 0 (Real.toNNReal (SA tau W V A))
  rw [← law_Yc tau W V A, integral_map mA.aemeasurable (by fun_prop)]

lemma int_Yf_two (tau : ℝ) (W V : Fs m r d) : ∫ z, Yf tau W V z ^ 2 ∂popP hd kap m r d
    = an m r ^ 2 * (∑ h, pl W h + ∑ i, dot (V i) (V i)) + tau ^ 2 := by
  rw [int_Yf_pow]
  simp only [gauss_two, Real.coe_toNNReal _ (SA_nonneg _ _ _ _)]
  unfold SA
  have i1 : Integrable (fun A : Fs m r d => ∑ h, ch W A h ^ 2) (FM m r d) := (Mo.sum _ fun h => (mo_ch W h).pow 2).int
  have i2 : Integrable (fun A : Fs m r d => an m r ^ 2 * ∑ h, ch W A h ^ 2 + tau ^ 2) (FM m r d) :=
    (i1.const_mul _).add (integrable_const _)
  have j1 : ∫ A : Fs m r d, an m r ^ 2 * ∑ h, ch W A h ^ 2 ∂FM m r d = an m r ^ 2 * ∑ h, pl W h := by
    rw [integral_const_mul, integral_finsetSum _ fun h _ => ((mo_ch W h).pow 2).int]
    simp only [int_ch_two]
  rw [integral_add (integrable_const _) i2, integral_add (i1.const_mul _) (integrable_const _), j1]
  simp only [integral_const, probReal_univ, one_smul]
  ring

lemma an_sq_le_one (hm : 1 ≤ m) (r : ℕ) : an m r ^ 2 ≤ 1 := by
  rw [an_sq]
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (0 : ℝ) ≤ r := by positivity
  exact inv_le_one_of_one_le₀ (by nlinarith)

lemma int_Yf_four_le (hm : 1 ≤ m) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (W V : Fs m r d) : ∫ z, Yf tau W V z ^ 4 ∂popP hd kap m r d
    ≤ 3 * m4 * ((m : ℝ) * r * ∑ i, dot (V i) (V i) ^ 2 + m * m4 ^ r * ∑ h, pl W h ^ 2 + 1) := by
  have hm4 := one_le_m4
  have ha := an_sq_le_one hm r
  have ha0 := sq_nonneg (an m r)
  rw [int_Yf_pow]
  simp only [gauss_four, Real.coe_toNNReal _ (SA_nonneg _ _ _ _)]
  rw [integral_const_mul]
  have i3 : Integrable (fun A : Fs m r d => ∑ h, ch W A h ^ 4) (FM m r d) := (Mo.sum _ fun h => (mo_ch W h).pow 4).int
  have i4 : Integrable (fun A : Fs m r d => 3 * ((m : ℝ) * r * ∑ i, dot (V i) (V i) ^ 2 + m * ∑ h, ch W A h ^ 4 + 1)) (FM m r d) :=
    (((integrable_const _).add (i3.const_mul _)).add (integrable_const _)).const_mul _
  have hpt : ∀ A, SA tau W V A ^ 2 ≤ 3 * ((m : ℝ) * r * ∑ i, dot (V i) (V i) ^ 2 + m * ∑ h, ch W A h ^ 4 + 1) := by
    intro A
    have c1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Sl m r))) (f := fun i => dot (V i) (V i))
    have c2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m))) (f := fun h => ch W A h ^ 2)
    have e1 : ((univ : Finset (Sl m r)).card : ℝ) = (m : ℝ) * r := by simp
    have e2 : ((univ : Finset (Fin m)).card : ℝ) = m := by simp
    have e3 : ∀ h, (ch W A h ^ 2) ^ 2 = ch W A h ^ 4 := fun h => by ring
    rw [e1] at c1
    simp only [e2, e3] at c2
    unfold SA
    obtain ⟨p, hp⟩ : ∃ p, p = an m r ^ 2 := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = ∑ i, dot (V i) (V i) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = ∑ h, ch W A h ^ 2 := ⟨_, rfl⟩
    rw [← hp] at ha ha0
    rw [← hu] at c1
    rw [← hv] at c2
    rw [← hp, ← hu, ← hv]
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ ha0 ha
    have b1 : (p * u) ^ 2 ≤ u ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hp2
    have b2 : (p * v) ^ 2 ≤ v ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hp2
    have b3 : (tau ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) ht
    have b4 : (p * u + (p * v + tau ^ 2)) ^ 2 ≤ 3 * ((p * u) ^ 2 + (p * v) ^ 2 + (tau ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (p * u - p * v), sq_nonneg (p * u - tau ^ 2), sq_nonneg (p * v - tau ^ 2)]
    linarith
  have h1 := integral_mono ((mo_SA tau W V).pow 2).int i4 hpt
  have h2 : ∫ A : Fs m r d, 3 * ((m : ℝ) * r * ∑ i, dot (V i) (V i) ^ 2 + m * ∑ h, ch W A h ^ 4 + 1) ∂FM m r d
      = 3 * ((m : ℝ) * r * ∑ i, dot (V i) (V i) ^ 2 + m * m4 ^ r * ∑ h, pl W h ^ 2 + 1) := by
    have i5 : Integrable (fun A : Fs m r d => (m : ℝ) * r * ∑ i, dot (V i) (V i) ^ 2 + m * ∑ h, ch W A h ^ 4) (FM m r d) :=
      (integrable_const _).add (i3.const_mul _)
    have j1 : ∫ A : Fs m r d, (m : ℝ) * ∑ h, ch W A h ^ 4 ∂FM m r d = m * (m4 ^ r * ∑ h, pl W h ^ 2) := by
      rw [integral_const_mul, integral_finsetSum _ fun h _ => ((mo_ch W h).pow 4).int]
      simp only [int_ch_four]
      rw [← Finset.mul_sum]
    rw [integral_const_mul, integral_add i5 (integrable_const _), integral_add (integrable_const _) (i3.const_mul _), j1]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [h2] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq ?_)
  ring

/-- The parameter `w` of fold `k`. -/
noncomputable def Wx (k : Fin K) (x : Pt K b → Zp m r d) : Fs m r d := wS (Lr K b) (GDSpec.trainPts k ∅) x
/-- The parameter `v` of fold `k`. -/
noncomputable def Vx (k : Fin K) (x : Pt K b → Zp m r d) : Fs m r d := vS (Lr K b) (GDSpec.trainPts k ∅) x
/-- Score of the fold-`k` model at `ζ` before squashing and without `λ p_k`. -/
noncomputable def Yx (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) (ζ : Zp m r d) : ℝ := Yf tau (Wx k x) (Vx k x) ζ
/-- `λ p_k`. -/
noncomputable def tx (lam : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) : ℝ := lam * pS (Lr K b) (GDSpec.trainPts k ∅) x

lemma phi_x (hr : 1 ≤ r) (H tau lam : ℝ) {T : ℕ} (hT : stp r ≤ T) (x : Pt K b → Zp m r d) (k : Fin K) (ζ : Zp m r d) :
    ((specP H tau lam m r d K b).toCV T).φ x k ∅ ζ = sq H (Yx tau k x ζ + tx lam k x) := by
  have h0 : ((specP H tau lam m r d K b).toCV T).φ x k ∅ ζ
      = scoreP H tau lam ζ (rdP ζ ((specP H tau lam m r d K b).par x k ∅ T)) := rfl
  have hc : ((stp r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (stp_pos r).ne'
  rw [h0, par_eq hr H tau lam _ k ∅ hT, scoreP, poly_rdP lam hc]
  rfl

lemma bdd_x {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (T : ℕ) (x : Pt K b → Zp m r d) (k : Fin K) (B : Finset (Pt K b))
    (ζ : Zp m r d) : |((specP H tau lam m r d K b).toCV T).φ x k B ζ| ≤ H := abs_sq_le hH _

lemma measurable_Wx (k : Fin K) : Measurable (Wx k : (Pt K b → Zp m r d) → Fs m r d) := by
  unfold Wx wS
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => (Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply a)))))

lemma measurable_Vx (k : Fin K) : Measurable (Vx k : (Pt K b → Zp m r d) → Fs m r d) := by
  have mA : ∀ (a : Pt K b) (i : Sl m r), Measurable fun x : Pt K b → Zp m r d => (x a).1.1 i := fun a i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply a)))
  have mg : ∀ (a : Pt K b) (h : Fin m), Measurable fun x : Pt K b → Zp m r d => (x a).2.1 h := fun a h =>
    (measurable_pi_apply h).comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply a)))
  have mW : ∀ i, Measurable fun x : Pt K b → Zp m r d => wS (Lr K b) (GDSpec.trainPts k ∅) x i := fun i =>
    (measurable_pi_apply i).comp (measurable_Wx k)
  unfold Vx vS
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => (Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _
  exact ((mg a i.1).mul (Finset.measurable_fun_prod _ fun s' _ => measurable_dot₂ (mA a _) (mW _))).mul
    ((measurable_pi_apply j).comp (mA a i))

lemma measurable_Yx (tau : ℝ) (k : Fin K) : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => Yx tau k q.1 q.2 := by
  have mW : ∀ i, Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => Wx k q.1 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_Wx k).comp measurable_fst)
  have mV : ∀ i, Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => Vx k q.1 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_Vx k).comp measurable_fst)
  have mA : ∀ i, Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => q.2.1.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have mB : ∀ i, Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => q.2.1.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have mg : ∀ h, Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => q.2.2.1 h := fun h =>
    (measurable_pi_apply h).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have mx : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have m5 : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => ∑ h, (q.2.2.1 h * ∏ s, dot (Wx k q.1 (h, s)) (q.2.1.1 (h, s))
      + ∑ s, dot (Vx k q.1 (h, s)) (q.2.1.2.2 (h, s))) := Finset.measurable_fun_sum _ fun h _ =>
    ((mg h).mul (Finset.measurable_fun_prod _ fun s _ => measurable_dot₂ (mW _) (mA _))).add
      (Finset.measurable_fun_sum _ fun s _ => measurable_dot₂ (mV _) (mB _))
  exact (m5.const_mul _).add (mx.const_mul _)

lemma measurable_tx (lam : ℝ) (k : Fin K) : Measurable (tx lam k : (Pt K b → Zp m r d) → ℝ) := by
  unfold tx pS
  refine ((Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _).const_mul _
  exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply a)))

lemma not_mem_train {k : Fin K} {p : Pt K b} (hp : p.1 = k) {a : Pt K b} (ha : a ∈ GDSpec.trainPts k ∅) : a ≠ p := by
  rw [trainPts_empty] at ha
  exact fun h => (Finset.mem_filter.1 ha).2 (by rw [h]; exact hp)

lemma loc_Yx (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) (p : Pt K b) (ζ : Zp m r d) (hp : p.1 = k) :
    Yx tau k (Function.update x p ζ) = Yx tau k x := by
  have h1 : Wx k (Function.update x p ζ) = Wx k x := by
    funext i j
    unfold Wx wS
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [Function.update_of_ne (not_mem_train hp ha)]
  have h1' : wS (Lr K b) (GDSpec.trainPts k ∅) (Function.update x p ζ) = wS (Lr K b) (GDSpec.trainPts k ∅) x := h1
  have h2 : Vx k (Function.update x p ζ) = Vx k x := by
    funext i j
    unfold Vx vS
    rw [h1']
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [Function.update_of_ne (not_mem_train hp ha)]
  funext z
  unfold Yx
  rw [h1, h2]

end
end PolyPrice.Train
