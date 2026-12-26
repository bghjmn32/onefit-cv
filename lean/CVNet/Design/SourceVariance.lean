import CVNet.Design.OneFold
/-! # Independent designs in different folds -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem dsg_srcMean_resample {h : ℕ} (hb : h ≤ b) (k : Fin K) (G : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => dsg_foldMean h fun s => G (Function.update a k s)) = srcMean h G := by
  have hP : (0 : ℝ) < (((univ : Finset (Fin b)).powersetCard h).card : ℝ) := by
    exact_mod_cast (dsg_fold_nonempty hb).card_pos
  have hsum : ∑ a ∈ srcs K b h, ∑ s ∈ (univ : Finset (Fin b)).powersetCard h, G (Function.update a k s)
      = ∑ a ∈ srcs K b h, ∑ _s ∈ (univ : Finset (Fin b)).powersetCard h, G a := by
    rw [← sum_product', ← sum_product']
    refine sum_nbij' (fun p => (Function.update p.1 k p.2, p.1 k)) (fun p => (Function.update p.1 k p.2, p.1 k))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, s⟩ hp
      obtain ⟨ha, hs⟩ := mem_product.1 hp
      refine mem_product.2 ⟨dsg_mem_srcs.2 fun l => ?_, ?_⟩
      · by_cases hl : l = k
        · subst hl; simpa using (mem_powersetCard.1 hs).2
        · simpa [hl] using dsg_mem_srcs.1 ha l
      · exact mem_powersetCard.2 ⟨subset_univ _, dsg_mem_srcs.1 ha k⟩
    · rintro ⟨a, s⟩ hp
      obtain ⟨ha, hs⟩ := mem_product.1 hp
      refine mem_product.2 ⟨dsg_mem_srcs.2 fun l => ?_, ?_⟩
      · by_cases hl : l = k
        · subst hl; simpa using (mem_powersetCard.1 hs).2
        · simpa [hl] using dsg_mem_srcs.1 ha l
      · exact mem_powersetCard.2 ⟨subset_univ _, dsg_mem_srcs.1 ha k⟩
    · rintro ⟨a, s⟩ _; simp
    · rintro ⟨a, s⟩ _; simp
    · rintro ⟨a, s⟩ _; rfl
  unfold srcMean dsg_foldMean dsg_avg
  rw [← Finset.sum_div, hsum]
  simp only [sum_const, nsmul_eq_mul]
  rw [← mul_sum, mul_div_cancel_left₀ _ hP.ne']

theorem dsg_srcMean_one {h : ℕ} (hb : h ≤ b) (k : Fin K) (F : Finset (Fin b) → ℝ) :
    srcMean h (fun a : Fin K → Finset (Fin b) => F (a k)) = dsg_foldMean h F := by
  rw [← dsg_srcMean_resample hb k]
  simp only [Function.update_self]
  exact dsg_srcMean_const hb _

theorem dsg_srcMean_two {h : ℕ} (hb : h ≤ b) {k l : Fin K} (hkl : k ≠ l) (F : Finset (Fin b) → Finset (Fin b) → ℝ) :
    srcMean h (fun a : Fin K → Finset (Fin b) => F (a k) (a l))
      = dsg_foldMean h (fun s => dsg_foldMean h (F s)) := by
  rw [← dsg_srcMean_resample hb l]
  simp only [Function.update_self, Function.update_of_ne hkl]
  exact dsg_srcMean_one hb k fun s => dsg_foldMean h (F s)

theorem dsg_pair_unbiased {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (u : Fin b → Fin b → ℝ) :
    dsg_foldMean h (fun s => dsg_foldMean h fun t => ((b : ℝ) / h) ^ 2 * ∑ i ∈ s, ∑ j ∈ t, u i j)
      = ∑ i, ∑ j, u i j := by
  have h1 : ∀ s : Finset (Fin b), dsg_foldMean h (fun t => ((b : ℝ) / h) ^ 2 * ∑ i ∈ s, ∑ j ∈ t, u i j)
      = (b : ℝ) / h * ∑ i ∈ s, ∑ j, u i j := by
    intro s
    have h2 := dsg_fold_unbiased hh hb fun j => ∑ i ∈ s, (b : ℝ) / h * u i j
    rw [sum_comm] at h2
    rw [mul_sum]
    simp only [← mul_sum] at h2 ⊢
    rw [← h2]
    congr 1; funext t
    rw [sum_comm, sq, mul_assoc, mul_sum]
  simp only [h1]
  exact dsg_fold_unbiased hh hb fun i => ∑ j, u i j

theorem dsg_pair_var {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (u : Fin b → Fin b → ℝ) :
    dsg_foldMean h (fun s => dsg_foldMean h fun t =>
        (((b : ℝ) / h) ^ 2 * (∑ i ∈ s, ∑ j ∈ t, u i j) - ∑ i, ∑ j, u i j) ^ 2)
      ≤ 4 * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, u i j ^ 2 := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (hh.trans hb)
  set c : ℝ := (b : ℝ) / h with hc
  have hc0 : 0 < c := by positivity
  have hin : ∀ s : Finset (Fin b), dsg_foldMean h (fun t =>
        (c ^ 2 * (∑ i ∈ s, ∑ j ∈ t, u i j) - ∑ i, ∑ j, u i j) ^ 2)
      ≤ 2 * c * ∑ j, (c * ∑ i ∈ s, u i j) ^ 2
        + 2 * (c * ∑ i ∈ s, (∑ j, u i j) - ∑ i, ∑ j, u i j) ^ 2 := by
    intro s
    have hv := dsg_fold_var hh hb fun j => c * ∑ i ∈ s, u i j
    rw [← hc] at hv
    have hpt : ∀ t : Finset (Fin b), t.card = h →
        (c ^ 2 * (∑ i ∈ s, ∑ j ∈ t, u i j) - ∑ i, ∑ j, u i j) ^ 2
          ≤ 2 * (c * ∑ j ∈ t, (c * ∑ i ∈ s, u i j) - ∑ j, c * ∑ i ∈ s, u i j) ^ 2
            + 2 * (c * ∑ i ∈ s, (∑ j, u i j) - ∑ i, ∑ j, u i j) ^ 2 := by
      intro t _
      have e1 : c * ∑ j ∈ t, (c * ∑ i ∈ s, u i j) = c ^ 2 * ∑ i ∈ s, ∑ j ∈ t, u i j := by
        rw [← mul_sum, sum_comm]; ring
      have e2 : ∑ j, c * ∑ i ∈ s, u i j = c * ∑ i ∈ s, ∑ j, u i j := by
        rw [← mul_sum, sum_comm]
      rw [e1, e2]
      nlinarith [sq_nonneg ((c ^ 2 * (∑ i ∈ s, ∑ j ∈ t, u i j) - c * ∑ i ∈ s, ∑ j, u i j)
        - (c * ∑ i ∈ s, (∑ j, u i j) - ∑ i, ∑ j, u i j))]
    refine (dsg_foldMean_mono hpt).trans ?_
    have hcst := dsg_foldMean_const hb (2 * (c * ∑ i ∈ s, (∑ j, u i j) - ∑ i, ∑ j, u i j) ^ 2)
    unfold dsg_foldMean at hv hcst ⊢
    rw [dsg_avg_add, dsg_avg_const_mul, hcst]
    linarith
  refine (dsg_foldMean_mono fun s _ => hin s).trans ?_
  have hA : ∀ j, dsg_foldMean h (fun s => (c * ∑ i ∈ s, u i j) ^ 2) ≤ (b : ℝ) * ∑ i, u i j ^ 2 :=
    fun j => dsg_fold_sq_le hh hb fun i => u i j
  have hB := dsg_fold_var hh hb fun i => ∑ j, u i j
  rw [← hc] at hB
  have hrow : ∑ i, (∑ j, u i j) ^ 2 ≤ (b : ℝ) * ∑ i, ∑ j, u i j ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin b))) (f := fun j => u i j)
  have hsplit : dsg_foldMean h (fun s => 2 * c * ∑ j, (c * ∑ i ∈ s, u i j) ^ 2
        + 2 * (c * ∑ i ∈ s, (∑ j, u i j) - ∑ i, ∑ j, u i j) ^ 2)
      = 2 * c * ∑ j, dsg_foldMean h (fun s => (c * ∑ i ∈ s, u i j) ^ 2)
        + 2 * dsg_foldMean h (fun s => (c * ∑ i ∈ s, (∑ j, u i j) - ∑ i, ∑ j, u i j) ^ 2) := by
    unfold dsg_foldMean
    rw [dsg_avg_add, dsg_avg_const_mul, dsg_avg_const_mul, dsg_avg_sum]
  rw [hsplit]
  have hA' : ∑ j, dsg_foldMean h (fun s => (c * ∑ i ∈ s, u i j) ^ 2) ≤ (b : ℝ) * ∑ i, ∑ j, u i j ^ 2 := by
    refine (sum_le_sum fun j _ => hA j).trans_eq ?_
    rw [← mul_sum, sum_comm]
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hrow hc0.le)
  have hA'' := mul_le_mul_of_nonneg_left hA' (by positivity : (0 : ℝ) ≤ 2 * c)
  have hfin : 2 * c * ((b : ℝ) * ∑ i, ∑ j, u i j ^ 2) + 2 * (c * ((b : ℝ) * ∑ i, ∑ j, u i j ^ 2))
      = 4 * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, u i j ^ 2 := by
    rw [hc]; ring
  linarith

theorem dsg_src_split (a : Fin K → Finset (Fin b)) (q : Pt K b → Pt K b → ℝ) :
    ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, (if i.1 = j.1 then 0 else q i j)
      = ∑ k, ∑ l, ∑ i ∈ a k, ∑ j ∈ a l, (if k = l then 0 else q (k, i) (l, j)) := by
  rw [dsg_sum_srcPts]
  refine sum_congr rfl fun k _ => ?_
  simp only [dsg_sum_srcPts]
  exact sum_comm

theorem dsg_full_split (q : Pt K b → Pt K b → ℝ) :
    ∑ i, ∑ j, (if i.1 = j.1 then 0 else q i j)
      = ∑ k, ∑ l, ∑ i, ∑ j, (if k = l then 0 else q (k, i) (l, j)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_prod_type]
  exact sum_comm

theorem dsg_src_var {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (q : Pt K b → Pt K b → ℝ) :
    srcMean h (fun a => (((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j)
        - ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j) ^ 2)
      ≤ 4 * K * K * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j ^ 2 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set c : ℝ := (b : ℝ) / h with hc
  let u : Fin K → Fin K → Fin b → Fin b → ℝ := fun k l i j => if k = l then 0 else q (k, i) (l, j)
  let Y : Fin K → Fin K → Finset (Fin b) → Finset (Fin b) → ℝ := fun k l s t =>
    c ^ 2 * (∑ i ∈ s, ∑ j ∈ t, u k l i j) - ∑ i, ∑ j, u k l i j
  have hY : ∀ k l, srcMean h (fun a : Fin K → Finset (Fin b) => Y k l (a k) (a l) ^ 2)
      ≤ 4 * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, u k l i j ^ 2 := by
    intro k l
    by_cases hkl : k = l
    · have h0 : ∀ s t, Y k l s t = 0 := by intro s t; simp [Y, u, hkl]
      have h1 : ∑ i, ∑ j, u k l i j ^ 2 = 0 := by simp [u, hkl]
      simp only [h0, h1, mul_zero]
      rw [dsg_srcMean_const hb]; norm_num
    · rw [dsg_srcMean_two hb hkl fun s t => Y k l s t ^ 2]
      exact dsg_pair_var hh hb (u k l)
  have hdec : ∀ a : Fin K → Finset (Fin b),
      c ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j)
        - (∑ i, ∑ j, if i.1 = j.1 then 0 else q i j) = ∑ k, ∑ l, Y k l (a k) (a l) := by
    intro a
    rw [dsg_src_split, dsg_full_split]
    simp only [Y, u, sum_sub_distrib, ← mul_sum]
  have hcs : ∀ a : Fin K → Finset (Fin b), (∑ k, ∑ l, Y k l (a k) (a l)) ^ 2
      ≤ (K : ℝ) * K * ∑ k, ∑ l, Y k l (a k) (a l) ^ 2 := by
    intro a
    have s1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => ∑ l, Y k l (a k) (a l))
    have s2 : ∀ k : Fin K, (∑ l, Y k l (a k) (a l)) ^ 2 ≤ (K : ℝ) * ∑ l, Y k l (a k) (a l) ^ 2 := fun k => by
      simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun l => Y k l (a k) (a l))
    rw [card_univ, Fintype.card_fin] at s1
    calc (∑ k, ∑ l, Y k l (a k) (a l)) ^ 2 ≤ (K : ℝ) * ∑ k, (∑ l, Y k l (a k) (a l)) ^ 2 := s1
      _ ≤ (K : ℝ) * ∑ k, (K : ℝ) * ∑ l, Y k l (a k) (a l) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => s2 k) hK
      _ = _ := by rw [← mul_sum, mul_assoc]
  calc srcMean h (fun a => (c ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j)
        - ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j) ^ 2)
      ≤ srcMean h (fun a => (K : ℝ) * K * ∑ k, ∑ l, Y k l (a k) (a l) ^ 2) :=
        dsg_srcMean_mono fun a _ => by rw [hdec a]; exact hcs a
    _ = (K : ℝ) * K * ∑ k, ∑ l, srcMean h (fun a => Y k l (a k) (a l) ^ 2) := by
        rw [dsg_srcMean_const_mul, dsg_srcMean_sum]
        congr 1
        exact sum_congr rfl fun k _ => dsg_srcMean_sum _ _ _
    _ ≤ (K : ℝ) * K * ∑ k, ∑ l, 4 * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, u k l i j ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun l _ => hY k l) (by positivity)
    _ = 4 * K * K * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j ^ 2 := by
        have hsq : ∑ i, ∑ j, (if i.1 = j.1 then 0 else q i j ^ 2) = ∑ k, ∑ l, ∑ i, ∑ j, u k l i j ^ 2 := by
          rw [dsg_full_split fun i j => q i j ^ 2]
          refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ =>
            sum_congr rfl fun j _ => ?_
          by_cases hkl : k = l <;> simp [u, hkl]
        rw [hsq]
        simp only [← mul_sum]
        ring

end CVNet
