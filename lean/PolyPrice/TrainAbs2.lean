import PolyPrice.TrainAbs
/-! # Error bounds for true variance, within-fold variance and mean risk -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}
variable {P : Measure Z} [IsProbabilityMeasure P] {Y : Fin K → (Pt K b → Z) → Z → ℝ} {t : Fin K → (Pt K b → Z) → ℝ}
  {C₄ ℓ D₀ H : ℝ} {A : CVArray Z K b}

namespace Mdl

omit [IsProbabilityMeasure P] in
lemma J_eq (x : Pt K b → Z) (p : Pt K b) : A.J P x p ∅ = Y p.1 x (x p) + Fe A P Y p.1 x (x p) := by
  unfold CVArray.J CVArray.loss Fe; ring

omit [IsProbabilityMeasure P] in
lemma C4_nonneg (h : Mdl P Y t C₄ ℓ D₀) (k : Fin K) : 0 ≤ C₄ :=
  (integral_nonneg fun q => by positivity).trans (h.Y4 k)

lemma U_L2 (h : Mdl P Y t C₄ ℓ D₀) : MemLp (fun x => ∑ p : Pt K b, Y p.1 x (x p)) 2 (sampleLaw K b P) := by
  have h1 := fun k => (fold_sum_sq (P := P) k (h.mY k) (h.oY k).two (h.loc k) (h.mean_zero k)).1
  exact memLp_finsetSum _ fun p _ => h1 p.1 p.2

variable (hφ : ∀ x k ζ, A.φ x k ∅ ζ = sq H (Y k x ζ + t k x)) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ H)
include hφ hM

lemma W_sq (h : Mdl P Y t C₄ ℓ D₀) (hH : 0 < H) :
    MemLp (fun x => ∑ p : Pt K b, Fe A P Y p.1 x (x p)) 2 (sampleLaw K b P) ∧
      ∫ x, (∑ p : Pt K b, Fe A P Y p.1 x (x p)) ^ 2 ∂sampleLaw K b P ≤ K * ((K : ℝ) * b) * (16 * C₄ / H ^ 2) := by
  have h1 := fun k => fold_sum_sq (P := P) k (h.measurable_Fe (A := A) k) (h.mo_Fe (A := A) hM k).two
    (h.loc_Fe (A := A) k) (h.mean_Fe (A := A) hM k)
  refine ⟨memLp_finsetSum _ fun p _ => (h1 p.1).1 p.2, ?_⟩
  have hS : ∀ k, MemLp (fun x => ∑ i : Fin b, Fe A P Y k x (x (k, i))) 2 (sampleLaw K b P) := fun k =>
    memLp_finsetSum _ fun i _ => (h1 k).1 i
  have i1 : Integrable (fun x => (K : ℝ) * ∑ k, (∑ i : Fin b, Fe A P Y k x (x (k, i))) ^ 2) (sampleLaw K b P) :=
    (integrable_finsetSum _ fun k _ => (hS k).integrable_sq).const_mul _
  have i0 : Integrable (fun x => (∑ p : Pt K b, Fe A P Y p.1 x (x p)) ^ 2) (sampleLaw K b P) :=
    (memLp_finsetSum _ fun p _ => (h1 p.1).1 p.2).integrable_sq
  have e : ∀ x : Pt K b → Z, (∑ p : Pt K b, Fe A P Y p.1 x (x p)) ^ 2
      ≤ (K : ℝ) * ∑ k, (∑ i : Fin b, Fe A P Y k x (x (k, i))) ^ 2 := by
    intro x
    rw [Fintype.sum_prod_type]
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => ∑ i : Fin b, Fe A P Y k x (x (k, i)))
    simpa using this
  refine (integral_mono i0 i1 e).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (hS k).integrable_sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∀ k, ∫ x, (∑ i : Fin b, Fe A P Y k x (x (k, i))) ^ 2 ∂sampleLaw K b P ≤ b * (16 * C₄ / H ^ 2) := fun k => by
    rw [(h1 k).2]
    exact mul_le_mul_of_nonneg_left (h.Fe_sq hφ hM hH k) (by positivity)
  refine (Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit hφ hM in
lemma two_div_le {c : ℝ} (hc : 0 ≤ c) (hH : 1 ≤ H) : (1 + H) * (c / H ^ 2) ≤ 2 * c / H := by
  have hH0 : 0 < H := by linarith
  have : 2 * c / H - (1 + H) * (c / H ^ 2) = c * (H - 1) / H ^ 2 := by field_simp; ring
  have h2 : 0 ≤ c * (H - 1) / H ^ 2 := div_nonneg (mul_nonneg hc (by linarith)) (by positivity)
  linarith

theorem s2_near (h : Mdl P Y t C₄ ℓ D₀) (hH : 1 ≤ H) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    |A.s2 P - (∫ x, (∑ p : Pt K b, Y p.1 x (x p)) ^ 2 ∂sampleLaw K b P) / ((K : ℝ) * b)|
      ≤ ((∫ x, (∑ p : Pt K b, Y p.1 x (x p)) ^ 2 ∂sampleLaw K b P) / ((K : ℝ) * b) + 32 * K * C₄) / H := by
  have hH0 : 0 < H := by linarith
  have hn := nr_pos hK hb
  have hC := h.C4_nonneg ⟨0, by omega⟩
  obtain ⟨w1, w2⟩ := h.W_sq hφ hM hH0
  have h1 := sq_near h.U_L2 w1 hH
  rw [A.s2_eq P (by omega) (by omega)]
  have e : ∀ x : Pt K b → Z, ∑ p, A.J P x p ∅ = ∑ p : Pt K b, Y p.1 x (x p) + ∑ p : Pt K b, Fe A P Y p.1 x (x p) :=
    fun x => by simp only [J_eq (A := A) (P := P) (Y := Y)]; rw [Finset.sum_add_distrib]
  simp only [e]
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h1.trans ?_
  have h2 : (1 + H) * ∫ x, (∑ p : Pt K b, Fe A P Y p.1 x (x p)) ^ 2 ∂sampleLaw K b P
      ≤ (1 + H) * (K * ((K : ℝ) * b) * (16 * C₄ / H ^ 2)) := mul_le_mul_of_nonneg_left w2 (by linarith)
  have h3 : (1 + H) * (K * ((K : ℝ) * b) * (16 * C₄ / H ^ 2)) = K * ((K : ℝ) * b) * ((1 + H) * (16 * C₄ / H ^ 2)) := by ring
  have h4 := mul_le_mul_of_nonneg_left (two_div_le (c := 16 * C₄) (by positivity) hH)
    (by positivity : (0 : ℝ) ≤ K * ((K : ℝ) * b))
  rw [h3] at h2
  refine (add_le_add le_rfl (h2.trans h4)).trans (le_of_eq ?_)
  field_simp
  ring

theorem Dn_near (h : Mdl P Y t C₄ ℓ D₀) (hH : 1 ≤ H) (hK : 2 ≤ K) :
    |A.Dn P - D₀| ≤ (D₀ + 32 * C₄) / H := by
  have hH0 : 0 < H := by linarith
  have hC := h.C4_nonneg ⟨0, by omega⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h1 : ∀ k, |∫ x, A.condVar P x k ∅ ∂sampleLaw K b P - D₀| ≤ (D₀ + 32 * C₄) / H := by
    intro k
    have oF := h.mo_Fe (A := A) hM k
    have e1 : ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P
        = ∫ q, (Y k q.1 q.2 + Fe A P Y k q.1 q.2) ^ 2 ∂((sampleLaw K b P).prod P) := by
      rw [integral_prod _ (((h.oY k).add oF).pow 2).int]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold CVArray.condVar
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      show (A.φ x k ∅ ζ - A.risk P x k ∅) ^ 2 = (Y k x ζ + Fe A P Y k x ζ) ^ 2
      unfold Fe; ring
    have h2 := sq_near (h.oY k).two oF.two hH
    rw [h.Y2 k] at h2
    rw [e1]
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (h.Fe_sq hφ hM hH0 k) (by linarith : (0 : ℝ) ≤ 1 + H)
    have h4 := two_div_le (c := 16 * C₄) (by positivity) hH
    refine (add_le_add le_rfl (h3.trans h4)).trans (le_of_eq ?_)
    ring
  have e2 : A.Dn P - D₀ = (∑ k : Fin K, (∫ x, A.condVar P x k ∅ ∂sampleLaw K b P - D₀)) / K := by
    unfold CVArray.Dn
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e2, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma risk_sub_le (h : Mdl P Y t C₄ ℓ D₀) (hH : 0 < H) (x : Pt K b → Z) (k : Fin K) :
    |A.risk P x k ∅ - t k x| ≤ 2 * |t k x| * (∫ ζ, Y k x ζ ^ 2 ∂P) / H ^ 2 + 2 * t k x ^ 2 / H := by
  have oG : ∀ c : ℝ, c = 1 ∨ c = -1 → Mo P fun ζ => psi H (c * Y k x ζ + t k x) := by
    intro c _
    have e : (fun ζ => psi H (c * Y k x ζ + t k x)) = fun ζ => sq H (c * Y k x ζ + t k x) - (c * Y k x ζ + t k x) := rfl
    have mc : Measurable fun ζ => c * Y k x ζ + t k x := ((h.mYx k x).const_mul c).add_const _
    rw [e]
    exact (BM.mo ⟨(measurable_sq H).comp mc, H, fun ζ => abs_sq_le hH _⟩).sub (((h.oYx k x).cmul c).add (Mo.const _))
  have g1 : Integrable (fun ζ => psi H (Y k x ζ + t k x)) P := by simpa using (oG 1 (Or.inl rfl)).int
  have g2 : Integrable (fun ζ => psi H (-Y k x ζ + t k x)) P := by simpa using (oG (-1) (Or.inr rfl)).int
  have mp : Measurable fun y : ℝ => psi H (y + t k x) := by
    have : Measurable (psi H) := (measurable_sq H).sub measurable_id
    exact this.comp (measurable_id.add_const _)
  have e1 := h.sym_int k x mp
  have e2 : A.risk P x k ∅ - t k x = (∫ ζ, (psi H (Y k x ζ + t k x) + psi H (-Y k x ζ + t k x)) ∂P) / 2 := by
    rw [integral_add g1 g2, e1, h.risk_eq hφ hM]; ring
  have i2 : Integrable (fun ζ => 4 * |t k x| / H ^ 2 * Y k x ζ ^ 2 + 4 * t k x ^ 2 / H) P :=
    (((h.oYx k x).pow 2).int.const_mul _).add (integrable_const _)
  rw [e2, abs_div, abs_two, div_le_iff₀ two_pos]
  refine abs_integral_le_integral_abs.trans ((integral_mono (g1.add g2).abs i2 fun ζ => ?_).trans (le_of_eq ?_))
  · show |psi H (Y k x ζ + t k x) + psi H (-Y k x ζ + t k x)| ≤ 4 * |t k x| / H ^ 2 * Y k x ζ ^ 2 + 4 * t k x ^ 2 / H
    refine (abs_psi_pair_le hH _ _).trans (le_of_eq ?_); ring
  · rw [integral_add (((h.oYx k x).pow 2).int.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]; ring

theorem Rbar_near (h : Mdl P Y t C₄ ℓ D₀) (hH : 1 ≤ H) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    Integrable (fun x => |A.Rbar P x - (∑ k, t k x) / K|) (sampleLaw K b P) ∧
      √((K : ℝ) * b) * ∫ x, |A.Rbar P x - (∑ k, t k x) / K| ∂sampleLaw K b P ≤ (3 * ℓ + C₄) / H := by
  have hH0 : 0 < H := by linarith
  have hC := h.C4_nonneg ⟨0, by omega⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn := nr_pos hK hb
  have hn1 : 1 ≤ (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = √((K : ℝ) * b) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = (K : ℝ) * b := by rw [hR]; exact Real.sq_sqrt hn.le
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_sqrt.2 hn1
  have hRn : R ≤ (K : ℝ) * b := by rw [← hR2]; nlinarith
  have hℓ : 0 ≤ ℓ := (mul_nonneg hn.le (integral_nonneg fun x => sq_nonneg _)).trans (h.t2 ⟨0, by omega⟩)
  let G : Fin K → (Pt K b → Z) → ℝ := fun k x =>
    (((K : ℝ) * b) * t k x ^ 2 + ∫ ζ, Y k x ζ ^ 4 ∂P) / H ^ 2 + 2 * (((K : ℝ) * b) * t k x ^ 2) / H
  have hpt : ∀ k x, R * |A.risk P x k ∅ - t k x| ≤ G k x := by
    intro k x
    have h1 := mul_le_mul_of_nonneg_left (h.risk_sub_le hφ hM hH0 x k) (by linarith : 0 ≤ R)
    have h2 : (∫ ζ, Y k x ζ ^ 2 ∂P) ^ 2 ≤ ∫ ζ, Y k x ζ ^ 4 ∂P := by
      have o2 : Mo P fun ζ => Y k x ζ ^ 2 := (h.oYx k x).pow 2
      have h3 := variance_nonneg (fun ζ => Y k x ζ ^ 2) P
      rw [variance_eq_sub o2.two] at h3
      have e : ∫ ζ, ((fun ζ => Y k x ζ ^ 2) ^ 2) ζ ∂P = ∫ ζ, Y k x ζ ^ 4 ∂P :=
        integral_congr_ae (ae_of_all _ fun ζ => by show (Y k x ζ ^ 2) ^ 2 = _; ring)
      rw [e] at h3
      linarith
    obtain ⟨q, hq⟩ : ∃ q, q = ∫ ζ, Y k x ζ ^ 2 ∂P := ⟨_, rfl⟩
    rw [← hq] at h1 h2
    have h4 : 2 * (R * |t k x| * q) ≤ ((K : ℝ) * b) * t k x ^ 2 + q ^ 2 := by
      have := sq_nonneg (R * |t k x| - q)
      have e : (R * |t k x|) ^ 2 = ((K : ℝ) * b) * t k x ^ 2 := by rw [mul_pow, hR2, sq_abs]
      nlinarith
    have h5 : R * t k x ^ 2 ≤ ((K : ℝ) * b) * t k x ^ 2 := mul_le_mul_of_nonneg_right hRn (sq_nonneg _)
    refine h1.trans ?_
    have e : R * (2 * |t k x| * q / H ^ 2 + 2 * t k x ^ 2 / H) = 2 * (R * |t k x| * q) / H ^ 2 + 2 * (R * t k x ^ 2) / H := by
      ring
    rw [e]
    simp only [G]
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (div_le_div_of_nonneg_right (by linarith) hH0.le)
  have iY : ∀ k, Integrable (fun x => ∫ ζ, Y k x ζ ^ 4 ∂P) (sampleLaw K b P) := fun k =>
    ((h.oY k).pow 4).int.integral_prod_left
  have it : ∀ k, Integrable (fun x => ((K : ℝ) * b) * t k x ^ 2) (sampleLaw K b P) := fun k =>
    ((h.ot k).pow 2).int.const_mul _
  have ia : ∀ k, Integrable (fun x => ((K : ℝ) * b) * t k x ^ 2 + ∫ ζ, Y k x ζ ^ 4 ∂P) (sampleLaw K b P) := fun k =>
    (it k).add (iY k)
  have iG : ∀ k, Integrable (G k) (sampleLaw K b P) := fun k =>
    ((ia k).div_const _).add (((it k).const_mul 2).div_const _)
  have hG : ∀ k, ∫ x, G k x ∂sampleLaw K b P ≤ (3 * ℓ + C₄) / H := by
    intro k
    have e : ∫ x, G k x ∂sampleLaw K b P = (((K : ℝ) * b) * ∫ x, t k x ^ 2 ∂sampleLaw K b P
        + ∫ q, Y k q.1 q.2 ^ 4 ∂((sampleLaw K b P).prod P)) / H ^ 2 + 2 * (((K : ℝ) * b) * ∫ x, t k x ^ 2 ∂sampleLaw K b P) / H := by
      simp only [G]
      rw [integral_add ((ia k).div_const _) (((it k).const_mul 2).div_const _), integral_div, integral_div,
        integral_add (it k) (iY k), integral_const_mul, integral_const_mul, integral_const_mul,
        integral_prod _ ((h.oY k).pow 4).int]
    rw [e]
    have h1 := h.t2 k
    have h2 := h.Y4 k
    have h3 : (((K : ℝ) * b) * ∫ x, t k x ^ 2 ∂sampleLaw K b P + ∫ q, Y k q.1 q.2 ^ 4 ∂((sampleLaw K b P).prod P)) / H ^ 2
        ≤ (ℓ + C₄) / H ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h4 : (ℓ + C₄) / H ^ 2 ≤ (ℓ + C₄) / H :=
      div_le_div_of_nonneg_left (by linarith) hH0 (by nlinarith)
    have h5 : 2 * (((K : ℝ) * b) * ∫ x, t k x ^ 2 ∂sampleLaw K b P) / H ≤ 2 * ℓ / H :=
      div_le_div_of_nonneg_right (by linarith) hH0.le
    have h6 : (3 * ℓ + C₄) / H = (ℓ + C₄) / H + 2 * ℓ / H := by ring
    rw [h6]; linarith
  have e3 : ∀ x, A.Rbar P x - (∑ k, t k x) / K = (∑ k, (A.risk P x k ∅ - t k x)) / K := fun x => by
    unfold CVArray.Rbar; rw [Finset.sum_sub_distrib, sub_div]
  have iS : Integrable (fun x => (∑ k, G k x) / K) (sampleLaw K b P) := (integrable_finsetSum _ fun k _ => iG k).div_const _
  have hpt2 : ∀ x, R * |A.Rbar P x - (∑ k, t k x) / K| ≤ (∑ k, G k x) / K := by
    intro x
    rw [e3, abs_div, abs_of_pos hK0, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpt k x
  have mm : Measurable fun x => |A.Rbar P x - (∑ k, t k x) / K| := by
    have m1 : Measurable fun x => A.Rbar P x := (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _
    have m2 : Measurable fun x => (∑ k, t k x) / (K : ℝ) := (Finset.measurable_fun_sum _ fun k _ => h.mt k).div_const _
    exact (m1.sub m2).abs
  have iL : Integrable (fun x => R * |A.Rbar P x - (∑ k, t k x) / K|) (sampleLaw K b P) :=
    iS.mono' (mm.const_mul R).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]; exact hpt2 x)
  have iL' : Integrable (fun x => |A.Rbar P x - (∑ k, t k x) / K|) (sampleLaw K b P) := by
    have := iL.const_mul R⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    show R⁻¹ * (R * _) = _
    rw [inv_mul_cancel_left₀ (by linarith : R ≠ 0)]
  refine ⟨iL', ?_⟩
  rw [← hR, ← integral_const_mul]
  refine (integral_mono iL iS hpt2).trans ?_
  rw [integral_div, integral_finsetSum _ fun k _ => iG k, div_le_iff₀ hK0]
  refine (Finset.sum_le_sum fun k _ => hG k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Mdl
end
end PolyPrice.Train
