import PolyPrice.VarG
import PolyPrice.LeafH
import PolyPrice.Fluc
/-! # The variance identity on the hard side -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

lemma vr_fs (hb : 1 ≤ b) (B : Pt K b → Fin d → ℝ) (k : Fin K) (j : Fin d) : √(b : ℝ) * fs B k j = ∑ i, B (k, i) j := by
  have hb' : (0 : ℝ) < √(b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hb)
  unfold fs
  rw [← mul_assoc, mul_inv_cancel₀ hb'.ne', one_mul]

/-- Fold-sum coordinates of the `h`-th group. -/
noncomputable def uh (x : Ft K b m r d × (Ft K b m r d × Ft K b m r d)) (h : Fin m) : GU K b d r :=
  (fun s => x.1 (h, s), fun s => fs (x.2.1 (h, s)))

lemma mp_uh (hb : 1 ≤ b) (h : Fin m) :
    MeasurePreserving (fun x : Ft K b m r d × (Ft K b m r d × Ft K b m r d) => uh x h) (vrF K b m r d) (gpU K b d r) := by
  have h1 : MeasurePreserving (Prod.fst : Ft K b m r d × Ft K b m r d → _) ((ftM K b m r d).prod (ftM K b m r d))
    (ftM K b m r d) := measurePreserving_fst
  have h2 : MeasurePreserving (fun (B : Ft K b m r d) σ => fs (B σ)) (ftM K b m r d)
      (Measure.pi fun _ : Sl m r => gaussCoord (Fin K) (Fin d)) :=
    measurePreserving_pi (fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)) (fun _ => gaussCoord (Fin K) (Fin d))
      fun _ => mp_fs hb
  have h3 := (MeasurePreserving.id (ftM K b m r d)).prod (h2.comp h1)
  exact (mp_gr2 (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Fin K) (Fin d)) h).comp h3

lemma vr_yy (hb : 1 ≤ b) (f : Fl K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) (a : Pt K b) :
    yy f h s k a = ys k (gU (uh f.1 h) a s) := by
  have e1 : wv (cw K b d) (f.1.2.1 (h, s)) k
      = fun j => cw K b d * ∑ l ∈ univ.filter (fun l : Fin K => l ≠ k), √(b : ℝ) * fs (f.1.2.1 (h, s)) l j := by
    funext j
    unfold wv
    rw [sum_off k fun a => f.1.2.1 (h, s) a j]
    simp only [vr_fs hb]
  unfold yy ys gU uB uh
  rw [e1, dot_smul_left, dot_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dot_smul_left, dot_comm]
  ring

/-- Coefficient of `g_a^h` without `a₀`: `Π_a + ∑_{k ≠ k(a)} Q_{a,k}`. -/
noncomputable def hW (ω : GU K b d r) (a : Pt K b) : ℝ :=
  gP ω a + ∑ k ∈ univ.filter (fun k : Fin K => k ≠ a.1), gQ ω a k

lemma vr_leaf1 (hb : 1 ≤ b) (f : Fl K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) :
    ∑ i, dot (vv f h s k) (f.1.2.1 (h, s) (k, i))
      = ∑ a : Pt K b, if a.1 ≠ k then f.2.1 h a
          * (gU (uh f.1 h) a s k * ∏ s' ∈ univ.erase s, ys k (gU (uh f.1 h) a s')) else 0 := by
  have e1 : ∑ i, dot (vv f h s k) (f.1.2.1 (h, s) (k, i)) = √(b : ℝ) * dot (vv f h s k) (fs (f.1.2.1 (h, s)) k) := by
    rw [← dot_sum_right, ← dot_smul_right]
    congr 1
    funext j
    exact (vr_fs hb _ _ _).symm
  have e2 : vv f h s k = fun j => cw K b d * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k),
      (f.2.1 h a * ∏ s' ∈ univ.erase s, yy f h s' k a) * f.1.1 (h, s) a j := rfl
  rw [e1, e2, dot_smul_left, dot_sum_left, ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dot_smul_left]
  simp only [vr_yy hb]
  have e3 : gU (uh f.1 h) a s k = cw K b d * √(b : ℝ) * dot (f.1.1 (h, s) a) (fs (f.1.2.1 (h, s)) k) := rfl
  rw [e3]; ring

lemma vr_leaf2 (hb : 1 ≤ b) (f : Fl K b m r d) (h : Fin m) :
    ∑ s, ∑ p : Pt K b, dot (vv f h s p.1) (f.1.2.1 (h, s) p)
      = ∑ a, f.2.1 h a * ∑ k ∈ univ.filter (fun k : Fin K => k ≠ a.1), gQ (uh f.1 h) a k := by
  have e1 : ∀ s : Fin r, ∑ p : Pt K b, dot (vv f h s p.1) (f.1.2.1 (h, s) p)
      = ∑ k, ∑ a : Pt K b, if a.1 ≠ k then f.2.1 h a
          * (gU (uh f.1 h) a s k * ∏ s' ∈ univ.erase s, ys k (gU (uh f.1 h) a s')) else 0 := by
    intro s
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => vr_leaf1 hb f h s k
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ k : Fin K, ∑ s : Fin r, ∑ a : Pt K b, (if a.1 ≠ k then f.2.1 h a
          * (gU (uh f.1 h) a s k * ∏ s' ∈ univ.erase s, ys k (gU (uh f.1 h) a s')) else 0)
      = ∑ a : Pt K b, if k ≠ a.1 then f.2.1 h a * gQ (uh f.1 h) a k else 0 := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hk : a.1 = k
    · simp [hk]
    · have hk' : k ≠ a.1 := fun e => hk e.symm
      simp only [ne_eq, hk, hk', not_false_eq_true, ite_true]
      rw [← Finset.mul_sum]; rfl
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]

lemma vr_sumH (hb : 1 ≤ b) (f : Fl K b m r d) :
    ∑ p, (ctr f p + leaf true f p) = ∑ h, ∑ a, ((√(((r : ℝ) + 1) * m))⁻¹ * hW (uh f.1 h) a) * f.2.1 h a := by
  have h1 : ∑ p, ctr f p = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ a, f.2.1 h a * gP (uh f.1 h) a := by
    unfold ctr
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [vr_yy hb]
    rfl
  have h2 : ∑ p, leaf true f p = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ a,
      f.2.1 h a * ∑ k ∈ univ.filter (fun k : Fin K => k ≠ a.1), gQ (uh f.1 h) a k := by
    unfold leaf
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm, ← vr_leaf2 hb]
    rfl
  rw [Finset.sum_add_distrib, h1, h2, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold hW; ring

lemma vr_W (hK : 2 ≤ K) (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) :
    Mo (gpU K b d r) (fun ω => hW ω a) ∧ ∫ ω, hW ω a ^ 2 ∂gpU K b d r = ((r : ℝ) + 1) * (1 + cr K r) := by
  have hP := mo_gP (r := r) hK hb hd a
  have hQ := fun k => mo_gQ (r := r) hK hb hd a k
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  set T := univ.filter (fun k : Fin K => k ≠ a.1) with hT
  have hcard : (T.card : ℝ) = (K : ℝ) - 1 := card_ne hK a.1
  refine ⟨hP.add (Mo.sum _ hQ), ?_⟩
  have e : ∀ ω : GU K b d r, hW ω a ^ 2
      = gP ω a ^ 2 + (2 * ∑ k ∈ T, gP ω a * gQ ω a k + ∑ k ∈ T, ∑ l ∈ T, gQ ω a k * gQ ω a l) := by
    intro ω
    unfold hW
    rw [← hT, ← Finset.mul_sum, ← Finset.sum_mul_sum]; ring
  simp only [e]
  have m1 : Mo (gpU K b d r) (fun ω => ∑ k ∈ T, gP ω a * gQ ω a k) := Mo.sum _ fun k => hP.mul (hQ k)
  have m2 : ∀ k, Mo (gpU K b d r) (fun ω => ∑ l ∈ T, gQ ω a k * gQ ω a l) := fun k => Mo.sum _ fun l => (hQ k).mul (hQ l)
  rw [integral_add (hP.pow 2).int ((m1.cmul 2).add (Mo.sum _ m2)).int, integral_add (m1.cmul 2).int (Mo.sum _ m2).int,
    integral_const_mul, E_PP hK hb hd, integral_finsetSum _ fun k _ => (hP.mul (hQ k)).int,
    integral_finsetSum _ fun k _ => (m2 k).int]
  have h1 : ∑ k ∈ T, ∫ ω, gP ω a * gQ ω a k ∂gpU K b d r = cr K r := by
    rw [Finset.sum_congr rfl fun k hk => E_PQ hK hb hd a (Finset.mem_filter.1 hk).2, Finset.sum_const, nsmul_eq_mul,
      hcard, ← mul_assoc, mul_inv_cancel₀ hK1, one_mul]
  set be : ℝ := r * (((r : ℝ) - 1) * ((((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2))) with hbe
  have h2 : ∀ k ∈ T, ∫ ω, ∑ l ∈ T, gQ ω a k * gQ ω a l ∂gpU K b d r
      = ((K : ℝ) - 1) * be + (r * ((K : ℝ) - 1)⁻¹ - be) := by
    intro k hk
    rw [integral_finsetSum _ fun l _ => ((hQ k).mul (hQ l)).int]
    have h3 : ∀ l ∈ T, ∫ ω, gQ ω a k * gQ ω a l ∂gpU K b d r
        = be + if k = l then (r * ((K : ℝ) - 1)⁻¹ - be) else 0 := by
      intro l _
      by_cases hkl : k = l
      · subst hkl; rw [E_QQ hK hb hd, ite_eq_left rfl]; ring
      · rw [E_QQ' hK hb hd a hkl, ite_eq_right hkl, add_zero]
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_ite_eq,
      ite_eq_left hk]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hcard]
  -- `(K-1)(K-2) r (r-1) q^{r-2}/(K-1)² = (r-1) c_r`
  have h4 : ((K : ℝ) - 1) * (((K : ℝ) - 2) * be) = ((r : ℝ) - 1) * cr K r := by
    rcases Nat.lt_or_ge r 2 with h5 | h5
    · have : r = 1 := by omega
      subst this; simp [hbe]
    · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
      rw [hbe]
      unfold cr qK
      simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, pow_succ]
      field_simp
  have h6 : ((K : ℝ) - 1) * (((K : ℝ) - 1) * be + (r * ((K : ℝ) - 1)⁻¹ - be))
      = ((K : ℝ) - 1) * (((K : ℝ) - 2) * be) + r := by field_simp; ring
  rw [h6, h4]; ring

theorem var_hard (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (tau : ℝ) :
    ∫ f, (∑ p, (ctr f p + leaf true f p) + tau * ∑ p, f.2.2.1 p) ^ 2 ∂flM K b m r d
      = ((K : ℝ) * b) * (1 + tau ^ 2 + cr K r) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : ∀ (h : Fin m) (a : Pt K b), Mo (vrF K b m r d) (fun x => (√(((r : ℝ) + 1) * m))⁻¹ * hW (uh x h) a) :=
    fun h a => ((vr_W hK hr hb hd a).1.comp (mp_uh hb h)).cmul _
  have h1 : ∀ (h : Fin m) (a : Pt K b), ∫ x, ((√(((r : ℝ) + 1) * m))⁻¹ * hW (uh x h) a) ^ 2 ∂vrF K b m r d
      = (((r : ℝ) + 1) * m)⁻¹ * (((r : ℝ) + 1) * (1 + cr K r)) := by
    intro h a
    simp only [mul_pow]
    have h2 : ∫ x, hW (uh x h) a ^ 2 ∂vrF K b m r d = ((r : ℝ) + 1) * (1 + cr K r) :=
      (mp_int (mp_uh hb h) ((vr_W hK hr hb hd a).1.pow 2).aes).trans (vr_W hK hr hb hd a).2
    rw [integral_const_mul, h2, sq, lf_a0]
  simp only [vr_sumH hb]
  rw [vr_G hM tau]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

end
end PolyPrice
