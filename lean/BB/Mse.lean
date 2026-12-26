import BB.Conc
/-! # Concentration for single members: mean squared error -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- For fixed hidden coordinates `γ`, the average of `J_p J_q` over the identifiers, i.e. `E(J_p
J_q)` for the member `γ`. -/
noncomputable def Vv (π : HPar) (K b N : ℕ) (p q : Pt K b) (γ : Crd N → ℝ) : ℝ :=
  ∑ i, wI K b N i * ((resV π i p ⬝ᵥ γ) * (resV π i q ⬝ᵥ γ))

/-- Its ideal value: 1 for the same entry, 0 for two entries of the same fold, `a₁² μ_{K,b}/L`
for two entries of different folds. -/
noncomputable def hT (π : HPar) (K b : ℕ) (p q : Pt K b) : ℝ :=
  if p = q then 1 else if p.1 = q.1 then 0 else π.a1 ^ 2 * mu K b / (((K - 1) * b : ℕ) : ℝ)

/-- Explicit upper bound for the mean squared error. -/
noncomputable def kapN (π : HPar) (K b N : ℕ) (h : ℝ) : ℝ :=
  (errN π N + (4 * totA π + |h|) * dltN K b N) ^ 2
    + (2 * errN π N ^ 2 + 2 * (4 * totA π) ^ 2 * (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N))

lemma mul_le_sq_of_abs {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : x * y ≤ M ^ 2 := by
  have h0 := (abs_nonneg x).trans hx
  calc x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ M * M := mul_le_mul hx hy (abs_nonneg _) h0
    _ = M ^ 2 := by ring

section Mse
variable {K b N : ℕ} [NeZero N]

omit [NeZero N] in
lemma sum_swap4 (f : (Pt K b → Fin N) → (Pt K b → Fin N) → Pt K b → Pt K b → ℝ) :
    ∑ i, ∑ j, ∑ r, ∑ s, f i j r s = ∑ r, ∑ s, ∑ i, ∑ j, f i j r s := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]

omit [NeZero N] in
/-- Upper bound for the indicator of the event that one of two tuples of identifiers has a
collision or that the two tuples share a value. -/
noncomputable def badI (i j : Pt K b → Fin N) : ℝ :=
  open Classical in
  (if Function.Injective i then 0 else 1) + (if Function.Injective j then 0 else 1)
    + ∑ r, ∑ s, (if i r = j s then 1 else 0)

omit [NeZero N] in
lemma badI_nonneg (i j : Pt K b → Fin N) : 0 ≤ badI i j := by
  classical
  unfold badI
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num

omit [NeZero N] in
lemma one_le_badI {i j : Pt K b → Fin N}
    (hg : ¬ (Function.Injective i ∧ Function.Injective j ∧ ∀ r s, i r ≠ j s)) : 1 ≤ badI i j := by
  classical
  have s0 : (0 : ℝ) ≤ ∑ r, ∑ s, (if i r = j s then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num
  have u0 : ∀ i : Pt K b → Fin N, (0 : ℝ) ≤ if Function.Injective i then (0 : ℝ) else 1 :=
    fun i => by split_ifs <;> norm_num
  unfold badI
  by_cases hi : Function.Injective i
  · by_cases hj : Function.Injective j
    · have : ∃ r s, i r = j s := by
        by_contra hc
        push Not at hc
        exact hg ⟨hi, hj, hc⟩
      obtain ⟨r, s, hrs⟩ := this
      have h3 : (1 : ℝ) ≤ ∑ r, ∑ s, (if i r = j s then (1 : ℝ) else 0) := by
        have hin : ∀ r', (0 : ℝ) ≤ ∑ s, (if i r' = j s then (1 : ℝ) else 0) := fun r' =>
          Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num
        calc (1 : ℝ) = if i r = j s then (1 : ℝ) else 0 := by rw [ite_eq_left hrs]
          _ ≤ ∑ s, (if i r = j s then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun s => if i r = j s then (1 : ℝ) else 0)
              (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ s)
          _ ≤ _ := Finset.single_le_sum (f := fun r => ∑ s, if i r = j s then (1 : ℝ) else 0)
              (fun r _ => hin r) (Finset.mem_univ r)
      linarith [u0 i, u0 j]
    · rw [ite_eq_right hj]; linarith [u0 i, s0]
  · rw [ite_eq_right hi]; linarith [u0 j, s0]

lemma bad_sum : ∑ i, ∑ j, wI K b N i * wI K b N j * badI i j
      ≤ 2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N := by
  classical
  unfold badI
  have hs := wI_sum (K := K) (b := b) (N := N)
  have hd := wI_ninj (K := K) (b := b) (N := N)
  set w := wI K b N with hw
  have t1 : ∑ i, ∑ j, w i * w j * (if Function.Injective i then (0 : ℝ) else 1)
      = ∑ i, w i * (if Function.Injective i then 0 else 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, w i * w j * (if Function.Injective i then (0 : ℝ) else 1)
        = w j * (w i * (if Function.Injective i then 0 else 1)) := fun j => by ring
    simp only [this]
    rw [← Finset.sum_mul, hs, one_mul]
  have t2 : ∑ i, ∑ j, w i * w j * (if Function.Injective j then (0 : ℝ) else 1)
      = ∑ i, w i * (if Function.Injective i then 0 else 1) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hs, one_mul]
  have t3 : ∀ r s : Pt K b, ∑ i, ∑ j, w i * w j * (if i r = j s then (1 : ℝ) else 0) = (N : ℝ)⁻¹ := by
    intro r s
    rw [Finset.sum_comm]
    have : ∀ j : Pt K b → Fin N, ∑ i, w i * w j * (if i r = j s then (1 : ℝ) else 0)
        = w j * (N : ℝ)⁻¹ := fun j => by
      rw [← wI_eval (K := K) (b := b) r (j s), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [← Finset.sum_mul, hs, one_mul]
  have t4 : ∑ i, ∑ j, w i * w j * ∑ r, ∑ s, (if i r = j s then (1 : ℝ) else 0)
      = ((K : ℝ) * b) ^ 2 / N := by
    simp only [Finset.mul_sum]
    rw [sum_swap4]
    simp only [t3, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [t1, t2, t4]
  linarith

theorem mse_le {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    ∫ γ, (Vv π K b N p q γ - hT π K b p q) ^ 2 ∂stdG (Crd N) ≤ kapN π K b N (hT π K b p q) := by
  classical
  unfold Vv
  rw [avg_mse]
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  have hd := wI_ninj (K := K) (b := b) (N := N)
  have hbad := bad_sum (K := K) (b := b) (N := N)
  have he := errN_nonneg π N
  have hB : 0 ≤ 4 * totA π := by linarith [totA_nonneg π]
  have hrd := fun i j => resV_dot_le (N := N) (K := K) (b := b) π i j
  set w := wI K b N with hwd
  set h := hT π K b p q with hh
  set B := 4 * totA π with hBd
  set e := errN π N with hed
  have bias : |∑ i, w i * (resV π i p ⬝ᵥ resV π i q) - h| ≤ e + (B + |h|) * dltN K b N := by
    have e1 : ∑ i, w i * (resV π i p ⬝ᵥ resV π i q) - h
        = ∑ i, w i * (resV π i p ⬝ᵥ resV π i q - h) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hs, one_mul]
    have pt : ∀ i, |w i * (resV π i p ⬝ᵥ resV π i q - h)|
        ≤ w i * e + (B + |h|) * (w i * (if Function.Injective i then 0 else 1)) := by
      intro i
      rw [abs_mul, abs_of_nonneg (hw i)]
      by_cases hi : Function.Injective i
      · have h1 := res_res hu hi hi hK hb p q
        rw [jV_jV hi hK hb, hu] at h1
        rw [ite_eq_left hi, mul_zero, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left h1 (hw i)
      · rw [ite_eq_right hi, mul_one]
        have h1 : |resV π i p ⬝ᵥ resV π i q - h| ≤ B + |h| :=
          (abs_sub _ _).trans (by linarith [hrd i i p q])
        linarith [mul_le_mul_of_nonneg_left h1 (hw i), mul_nonneg (hw i) he]
    rw [e1]
    calc _ ≤ ∑ i, |w i * (resV π i p ⬝ᵥ resV π i q - h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (w i * e + (B + |h|) * (w i * (if Function.Injective i then 0 else 1))) :=
          Finset.sum_le_sum fun i _ => pt i
      _ = e + (B + |h|) * ∑ i, w i * (if Function.Injective i then 0 else 1) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, Finset.mul_sum]
      _ ≤ _ := by gcongr
  have bad0 := fun i j : Pt K b → Fin N => badI_nonneg i j
  have pt2 : ∀ i j : Pt K b → Fin N, (resV π i p ⬝ᵥ resV π j p) * (resV π i q ⬝ᵥ resV π j q)
      + (resV π i p ⬝ᵥ resV π j q) * (resV π i q ⬝ᵥ resV π j p) ≤ 2 * e ^ 2 + 2 * B ^ 2 * badI i j := by
    intro i j
    by_cases hg : Function.Injective i ∧ Function.Injective j ∧ ∀ r s, i r ≠ j s
    · obtain ⟨hi, hj, hdj⟩ := hg
      have c : ∀ r s, |resV π i r ⬝ᵥ resV π j s| ≤ e := fun r s => by
        have h1 := res_res hu hi hj hK hb r s
        rwa [jV_cross π hdj, sub_zero] at h1
      have h2 := mul_nonneg (by positivity : 0 ≤ 2 * B ^ 2) (bad0 i j)
      linarith [mul_le_sq_of_abs (c p p) (c q q), mul_le_sq_of_abs (c p q) (c q p)]
    · have h1 := one_le_badI hg
      have h2 : 2 * B ^ 2 * 1 ≤ 2 * B ^ 2 * badI i j :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [mul_le_sq_of_abs (hrd i j p p) (hrd i j q q),
        mul_le_sq_of_abs (hrd i j p q) (hrd i j q p), sq_nonneg e]
  have var : ∑ i, ∑ j, w i * w j * ((resV π i p ⬝ᵥ resV π j p) * (resV π i q ⬝ᵥ resV π j q)
      + (resV π i p ⬝ᵥ resV π j q) * (resV π i q ⬝ᵥ resV π j p))
      ≤ 2 * e ^ 2 + 2 * B ^ 2 * (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) := by
    calc _ ≤ ∑ i, ∑ j, w i * w j * (2 * e ^ 2 + 2 * B ^ 2 * badI i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (pt2 i j) (mul_nonneg (hw i) (hw j))
      _ = 2 * e ^ 2 + 2 * B ^ 2 * ∑ i, ∑ j, w i * w j * badI i j := by
          have h1 : ∀ i j, w i * w j * (2 * e ^ 2 + 2 * B ^ 2 * badI i j)
              = w i * (w j * (2 * e ^ 2)) + 2 * B ^ 2 * (w i * w j * badI i j) := fun i j => by ring
          simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := by gcongr
  have bias2 := sq_le_sq' (abs_le.1 bias).1 (abs_le.1 bias).2
  unfold kapN
  exact add_le_add bias2 var

omit [NeZero N] in
lemma kapN_tendsto (π : HPar) (K b : ℕ) (h : ℝ) :
    Tendsto (fun N : ℕ => kapN π K b N h) atTop (𝓝 0) := by
  have t1 : Tendsto (fun N : ℕ => totA π / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t2 : Tendsto (fun N : ℕ => √(totA π / N)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp t1
    rw [Real.sqrt_zero] at h1; exact h1
  have t3 : Tendsto (fun N : ℕ => errN π N) atTop (𝓝 0) := by
    simpa [errN] using (t2.const_mul 2).add t1
  have t4 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t5 : Tendsto (fun N : ℕ => ((K : ℝ) * b) ^ 2 / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have := ((t3.add (t4.const_mul (4 * totA π + |h|))).pow 2).add
    (((t3.pow 2).const_mul 2).add (((t4.const_mul 2).add t5).const_mul (2 * (4 * totA π) ^ 2)))
  simpa [kapN] using this

end Mse
end PriceOfTable.BB
