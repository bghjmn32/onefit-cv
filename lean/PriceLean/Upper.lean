import PriceLean.Cross
import PriceLean.Mu
import PriceLean.Sample
/-! # Two-sided bound for the cross-fold covariance of an arbitrary rule -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

lemma fwdDiff_zero_eq (G : ℕ → ℝ) (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] G 0 = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((-1) ^ j * G (k - j)) := by
  rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := by have := Finset.mem_range.1 hj; omega
  have e1 : k + 1 - 1 - j = k - j := by omega
  have e2 : k - (k - j) = j := by omega
  rw [e1, e2, Nat.choose_symm hj']
  simp [zsmul_eq_mul]; ring

theorem slope_le_mu {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (G : ℕ → ℝ)
    (hG : ∀ k ≤ (K - 1) * b, 0 ≤ (fwdDiff (1 : ℕ))^[k] G 0) :
    (((K - 1) * b : ℕ) : ℝ) * (G ((K - 2) * b + 1) - G ((K - 2) * b))
      ≤ mu K b * (G ((K - 1) * b) - G 0) := by
  set L := (K - 1) * b with hLdef
  set m := (K - 2) * b with hm
  have hL : m + b = L := m0_add hK b
  have ex : ∀ n, G n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (fwdDiff (1 : ℕ))^[k] G 0 := fun n => by
    have := shift_eq_sum_fwdDiff_iter 1 G n 0
    simpa [nsmul_eq_mul] using this
  have exL : ∀ n ≤ L, G n = ∑ k ∈ Finset.range (L + 1), (n.choose k : ℝ) * (fwdDiff (1 : ℕ))^[k] G 0 := fun n hn => by
    rw [ex n]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp
  have hmu := (mu_isGreatest hK hb).2
  rw [exL (m + 1) (by omega), exL m (by omega), exL L le_rfl, exL 0 (by omega), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkL : k ≤ L := by have := Finset.mem_range.1 hk; omega
  rw [← sub_mul, ← sub_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hG k hkL)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : ((m + 1).choose (j + 1) : ℝ) - m.choose (j + 1) = m.choose j := by
    rw [Nat.choose_succ_succ]; push_cast; ring
  rw [h1, Nat.choose_eq_zero_of_lt (show 0 < j + 1 by omega), Nat.cast_zero, sub_zero]
  have hw : wt K b (j + 1) ≤ mu K b := hmu ⟨j + 1, ⟨by omega, hkL⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  have hjM : j ≤ M := by omega
  have c := Nat.add_one_mul_choose_eq M j
  have c' : ((M : ℝ) + 1) * M.choose j = (M + 1).choose (j + 1) * ((j : ℝ) + 1) := by exact_mod_cast c
  have p1 : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hjM
  have e : wt K b (j + 1) = ((j : ℝ) + 1) * m.choose j / M.choose j := by
    unfold wt; rw [← hLdef, ← hm, hM]; simp
  rw [e, div_le_iff₀ p1] at hw
  rw [hM]; push_cast
  -- `(M+1)·C(m,j)·C(M,j) ≤ μ·C(M+1,j+1)·C(M,j)`
  refine le_of_mul_le_mul_right ?_ p1
  have hM1 : (0 : ℝ) ≤ (M + 1).choose (j + 1) := by positivity
  calc ((M : ℝ) + 1) * m.choose j * M.choose j = (((M : ℝ) + 1) * M.choose j) * m.choose j := by ring
    _ = (M + 1).choose (j + 1) * (((j : ℝ) + 1) * m.choose j) := by rw [c']; ring
    _ ≤ (M + 1).choose (j + 1) * (mu K b * M.choose j) := mul_le_mul_of_nonneg_left hw hM1
    _ = mu K b * (M + 1).choose (j + 1) * M.choose j := by ring

section Main
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma resid_eq_jk (x : Pt K b → Z) (p : Pt K b) : resid ℓ P x p = jk ℓ P p (outFold K b p.1) x := rfl

lemma memLp_foldRisk (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) (k : Fin K) :
    MemLp (fun x : Pt K b → Z => foldRisk ℓ P x k) 2 (sampleLaw K b P) := by
  refine (memLp_absRisk hℓ (k, ⟨0, hb⟩) (h2 _)).mono (measurable_foldRisk_gen hb hℓ k).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans (le_abs_self _)

lemma measurable_resid_gen (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (p : Pt K b) :
    Measurable fun x : Pt K b → Z => resid ℓ P x p :=
  ((measurable_pi_apply p).comp hℓ).sub (measurable_foldRisk_gen hb hℓ p.1)

lemma memLp_resid_gen (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) (p : Pt K b) :
    MemLp (fun x : Pt K b → Z => resid ℓ P x p) 2 (sampleLaw K b P) :=
  (h2 p).sub (memLp_foldRisk hb hℓ h2 p.1)

theorem sqInt_of_table (hK : 1 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    SqInt ℓ P ((K - 1) * b) := by
  let p₀ : Pt K b := (⟨0, hK⟩, ⟨0, hb⟩)
  obtain ⟨e, he1, he2⟩ := exists_std (notMem_outFold p₀) (card_outFold p₀.1)
  have key : ∀ x : Pt K b → Z, jk ℓ P none (stdA ((K - 1) * b)) (x ∘ e) = resid ℓ P x p₀ := fun x => by
    rw [jk_comp, he1, he2]; rfl
  have m : Measurable (jk ℓ P none (stdA ((K - 1) * b))) := by
    have e1 : jk ℓ P none (stdA ((K - 1) * b))
        = fun y => resid ℓ P (y ∘ Function.invFun e) p₀ := by
      funext y
      rw [← key, Function.comp_assoc, Function.invFun_comp e.injective, Function.comp_id]
    rw [e1]
    exact (measurable_resid_gen hb hℓ p₀).comp
      (Measurable.of_eval fun j => measurable_pi_apply (Function.invFun e j))
  refine ⟨m, ?_⟩
  have mp := mp_comp_inj P e.injective
  rw [← mp.map_eq, memLp_map_measure_iff m.aestronglyMeasurable mp.measurable.aemeasurable]
  have : jk ℓ P none (stdA ((K - 1) * b)) ∘ (fun x : Pt K b → Z => x ∘ e) = fun x => resid ℓ P x p₀ :=
    funext key
  rw [this]
  exact memLp_resid_gen hb hℓ h2 p₀

/-- `D⁰ = n⁻¹ ∑ E[(E[J_p | Z_p])²]`: given the test point, average over the training set first,
then square. -/
noncomputable def D0 (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : ℝ :=
  (∑ p : Pt K b, ∫ z, (∫ x, (ℓ (trainSet x p.1) z - foldRisk ℓ P x p.1) ∂sampleLaw K b P) ^ 2 ∂P)
    / ((K : ℝ) * b)

lemma D0_term (h : SqInt ℓ P ((K - 1) * b)) (k : Fin K) :
    ∫ z, (∫ x : Pt K b → Z, (ℓ (trainSet x k) z - foldRisk ℓ P x k) ∂sampleLaw K b P) ^ 2 ∂P
      = Gam ℓ P ((K - 1) * b) 0 := by
  classical
  let i2 : Pt K b ↪ Unit ⊕ Pt K b := ⟨Sum.inr, Sum.inr_injective⟩
  have n0 : (.inl () : Unit ⊕ Pt K b) ∉ (outFold K b k).map i2 := by simp [i2]
  have c0 : ((outFold K b k).map i2).card = (K - 1) * b := by rw [Finset.card_map, card_outFold]
  have t := two_copy (h.measurable n0 c0) (h.memLp n0 c0)
  simp only [jk_comp] at t
  have n1 : cp1 Unit (Pt K b) (.inl ()) ∉ ((outFold K b k).map i2).map (cp1 _ _) := fun hh =>
    n0 ((Finset.mem_map' _).1 hh)
  have n2 : cp1 Unit (Pt K b) (.inl ()) ∉ ((outFold K b k).map i2).map (cp2 _ _) := fun hh =>
    n0 ((Finset.mem_map' (cp2 Unit (Pt K b))).1 hh)
  have o := overlap_eq h (m := 0) n1 n2 (by rw [Finset.card_map, c0]) (by rw [Finset.card_map, c0]) (by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨c, hc, hac⟩ := Finset.mem_map.1 hj'
    obtain ⟨a', -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨c', -, rfl⟩ := Finset.mem_map.1 hc
    simp [cp1, cp2, i2] at hac)
  have o' := t.symm.trans o
  rw [← o', ← (measurePreserving_funUnique P Unit).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show (∫ x : Pt K b → Z, (ℓ (trainSet x k) (w default) - foldRisk ℓ P x k) ∂sampleLaw K b P) ^ 2 = _
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show ℓ (trainSet v k) (w default) - foldRisk ℓ P v k
    = ℓ (((outFold K b k).map i2).val.map (Sum.elim w v)) (w ())
      - ∫ z, ℓ (((outFold K b k).map i2).val.map (Sum.elim w v)) z ∂P
  rw [Finset.map_val, Multiset.map_map]; rfl

theorem D0_eq (hK : 1 ≤ K) (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) :
    D0 K b ℓ P = Gam ℓ P ((K - 1) * b) 0 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold D0
  simp only [D0_term h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- Expected product of the centred losses at two points. -/
noncomputable def Mpq (ℓ : Rule Z) (P : Measure Z) (p q : Pt K b) : ℝ :=
  ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P

lemma Mpq_self (h : SqInt ℓ P ((K - 1) * b)) (p : Pt K b) :
    Mpq ℓ P p p = Gam ℓ P ((K - 1) * b) ((K - 1) * b) :=
  overlap_eq h (notMem_outFold p) (notMem_outFold p) (card_outFold _) (card_outFold _)
    (by rw [Finset.inter_self, card_outFold])

lemma Mpq_same_fold (h : SqInt ℓ P ((K - 1) * b)) {p q : Pt K b} (hpq : p ≠ q) (hf : p.1 = q.1) :
    Mpq ℓ P p q = 0 :=
  h.zero (notMem_outFold p) (card_outFold _) (notMem_outFold q) (card_outFold _) hpq
    (by rw [← hf]; exact notMem_outFold p)

theorem Dn_eq_Gam (hK : 1 ≤ K) (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) :
    Dn K b ℓ P = Gam ℓ P ((K - 1) * b) ((K - 1) * b) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : ∀ p : Pt K b, ∫ x, resid ℓ P x p ^ 2 ∂sampleLaw K b P
      = Gam ℓ P ((K - 1) * b) ((K - 1) * b) := fun p => by
    rw [← Mpq_self h p]; unfold Mpq; simp only [sq]
  unfold Dn
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

theorem Cn_le_slope (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) :
    Cn K b ℓ P ≤ (((K - 1) * b : ℕ) : ℝ) * (Gam ℓ P ((K - 1) * b) ((K - 2) * b + 1)
      - Gam ℓ P ((K - 1) * b) ((K - 2) * b)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set g := Gam ℓ P ((K - 1) * b) ((K - 2) * b + 1) - Gam ℓ P ((K - 1) * b) ((K - 2) * b)
  unfold Cn
  rw [div_le_iff₀ (by positivity)]
  have e : ∀ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else
      ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P) ≤ (((K - 1) * b : ℕ) : ℝ) * g := fun p => by
    have e1 : ∀ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else
        ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P)
        ≤ if q ∈ outFold K b p.1 then g else 0 := fun q => by
      by_cases hf : p.1 = q.1
      · have : q ∉ outFold K b p.1 := fun t => mem_outFold.1 t hf.symm
        rw [ite_eq_left hf, ite_eq_right this]
      · have : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
        rw [ite_eq_right hf, ite_eq_left this]
        exact cross_le hb h hf
    refine (Finset.sum_le_sum fun q _ => e1 q).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun p _ => e p).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem sum_Mpq (hK : 1 ≤ K) (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) :
    ∑ p : Pt K b, ∑ q : Pt K b, Mpq ℓ P p q = ((K : ℝ) * b) * (Dn K b ℓ P + Cn K b ℓ P) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : ∀ p q : Pt K b, Mpq ℓ P p q = (if p = q then ∫ x, resid ℓ P x p ^ 2 ∂sampleLaw K b P else 0)
      + (if p.1 = q.1 then 0 else ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P) := fun p q => by
    by_cases hpq : p = q
    · subst hpq; simp [Mpq, sq]
    · by_cases hf : p.1 = q.1
      · rw [Mpq_same_fold h hpq hf]; simp [hpq, hf]
      · simp [hpq, hf, Mpq]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold Dn Cn
  field_simp

theorem mse_eq (hK : 1 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    ∫ x : Pt K b → Z, (Rhat (lossTable ℓ x) - Rbar ℓ P x) ^ 2 ∂sampleLaw K b P
      = (Dn K b ℓ P + Cn K b ℓ P) / ((K : ℝ) * b) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h := sqInt_of_table hK hb hℓ h2
  have r2 := fun p => memLp_resid_gen hb hℓ h2 p
  have hint : ∀ p q : Pt K b, Integrable (fun x => resid ℓ P x p * resid ℓ P x q) (sampleLaw K b P) :=
    fun p q => (r2 p).integrable_mul (r2 q)
  have e : ∀ x : Pt K b → Z, (Rhat (lossTable ℓ x) - Rbar ℓ P x) ^ 2
      = (∑ p, ∑ q, resid ℓ P x p * resid ℓ P x q) / ((K : ℝ) * b) ^ 2 := fun x => by
    rw [Rhat_sub_Rbar hK hb, div_pow, sq (∑ p, resid ℓ P x p), Finset.sum_mul_sum]
  simp only [e]
  rw [integral_div, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  have e1 : ∀ p : Pt K b, ∫ x, ∑ q, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P = ∑ q, Mpq ℓ P p q :=
    fun p => integral_finsetSum _ fun q _ => hint p q
  simp only [e1]
  rw [sum_Mpq hK hb h]
  field_simp

end Main

end PriceOfTable
