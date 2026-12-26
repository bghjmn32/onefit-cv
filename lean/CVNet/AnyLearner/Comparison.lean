import CVNet.AnyLearner.MeanSquare
/-! # Two comparisons, and the mean squared error of `V̂`

`D̂` is close to the average conditional variance of the fold models, and `Q(P_b d)` is close to
`Q(Δ)`, both in mean square at the rate `ℓ⁴ / n`. Together with the variances of `D̂` and `Q(P_b d)` this
gives the mean squared error of `V̂`, and also the fluctuations of the two theoretical quantities. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}

theorem integral_sq_sub_le_two (hf : BM f) (hg : BM g) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂μ ≤ 2 * ∫ x, (f x - g x) ^ 2 ∂μ + 2 * ∫ x, (g x - c) ^ 2 ∂μ := by
  have b1 := (hf.sub hg).pow 2
  have b2 := (hg.sub (BM.const c)).pow 2
  have h := integral_mono (μ := μ) ((hf.sub (BM.const c)).pow 2).integrable
    ((b1.const_mul 2).add (b2.const_mul 2)).integrable fun x => by
      show (f x - c) ^ 2 ≤ 2 * (f x - g x) ^ 2 + 2 * (g x - c) ^ 2
      nlinarith [sq_nonneg ((f x - g x) - (g x - c))]
  rwa [integral_add (b1.const_mul 2).integrable (b2.const_mul 2).integrable, integral_const_mul,
    integral_const_mul] at h

/-- The variance of `f` is controlled by the variance of `g` and by the distance of `f` and `g`. -/
theorem variance_le_of_close (hf : BM f) (hg : BM g) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ
      ≤ 2 * ∫ x, (g x - f x) ^ 2 ∂μ + 2 * ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ := by
  refine (integral_sq_sub_mean_le μ hf (∫ y, g y ∂μ)).trans ((integral_sq_sub_le_two hf hg _).trans ?_)
  have e : ∀ x, (f x - g x) ^ 2 = (g x - f x) ^ 2 := fun x => by ring
  simp only [e]; rfl

end

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)

/-- Average over the folds of the conditional variances. -/
noncomputable def Dstar (x : Pt K b → Z) : ℝ := (∑ k, A.condVar P x k ∅) / K

omit [IsProbabilityMeasure P] in
theorem rowAvg_same (x : Pt K b → Z) {p q : Pt K b} (h : p.1 = q.1) : A.rowAvg P x p q = 0 := by
  unfold rowAvg
  rw [Finset.sum_eq_zero fun u _ => A.Delta_same P x (p := (p.1, u)) (q := q) h, zero_div]

omit [IsProbabilityMeasure P] in
theorem Qform_center_sub (hb : 2 ≤ b) (x : Pt K b → Z) :
    Qform (center (A.delTable x)) - Qform (A.Delta P x)
      = (∑ s : Pt K b × Pt K b, A.rowAvg P x s.1 s.2 * A.rowAvg P x s.2 s.1
          - ∑ s : Pt K b × Pt K b, A.rowAvg P x s.1 s.2 * A.Delta P x s.2 s.1
          - ∑ s : Pt K b × Pt K b, A.rowAvg P x s.2 s.1 * A.Delta P x s.1 s.2) / ((K : ℝ) * b) := by
  unfold Qform
  rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [h, A.rowAvg_same P x h, A.rowAvg_same P x h.symm]
  · simp only [h, ite_false]
    rw [A.center_delTable P hb x p q, A.center_delTable P hb x q p]
    ring

include hM

theorem bm_Dstar : BM (A.Dstar P) := (BM.sum _ fun k _ => A.bm_condVar P hM k ∅).div_const _

theorem integral_Dstar : ∫ x, A.Dstar P x ∂sampleLaw K b P = A.Dn P := by
  unfold Dstar CVArray.Dn
  rw [integral_div, integral_finsetSum _ fun k _ => (A.bm_condVar P hM k ∅).integrable]

/-- Sample variance of one fold against the conditional variance, in mean square. -/
theorem integral_Dfold_sub_sq (_hM0 : 0 ≤ M) (hK : 2 ≤ K) (hb : 2 ≤ b) (k : Fin K) :
    ∫ x, (A.Dfold x k - A.condVar P x k ∅) ^ 2 ∂sampleLaw K b P ≤ 252 * K * M ^ 4 / ((K : ℝ) * b) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have bS1 : BM fun x => (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)) ^ 2 :=
    (BM.sum _ fun i _ => ((A.bm_J P hM (k, i) ∅).pow 2).sub (A.bm_condVar P hM k ∅)).pow 2
  have bS2 : BM fun x => (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 := (BM.sum _ fun i _ => A.bm_J P hM (k, i) ∅).pow 2
  have bcV := A.bm_condVar P hM k ∅
  have hcV : ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P ≤ M ^ 2 := by
    have h : ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P ≤ ∫ _x, M ^ 2 ∂sampleLaw K b P :=
      integral_mono bcV.integrable (BM.const _).integrable fun x => (A.condVar_le P hM x k ∅).2
    simpa using h
  have hpt : ∀ x, (A.Dfold x k - A.condVar P x k ∅) ^ 2
      ≤ (3 * (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)) ^ 2
          + 12 * M ^ 2 * (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 + 3 * M ^ 4) / ((b : ℝ) - 1) ^ 2 := by
    intro x
    rw [A.Dfold_sub P hb x k, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    obtain ⟨h0, h1⟩ := A.condVar_le P hM x k ∅
    set V := A.condVar P x k ∅
    set S := ∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - V)
    set W := (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 with hW
    have hW0 : 0 ≤ W := sq_nonneg _
    have hW1 : W ≤ 4 * M ^ 2 * b ^ 2 := by
      have h2 : |∑ i : Fin b, A.J P x (k, i) ∅| ≤ b * (2 * M) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _i : Fin b, 2 * M := Finset.sum_le_sum fun i _ => A.abs_J_le P hM x (k, i) ∅
          _ = _ := by simp
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      linarith [h3, (by ring : ((b : ℝ) * (2 * M)) ^ 2 = 4 * M ^ 2 * b ^ 2)]
    have hW2 : (W / b) ^ 2 ≤ 4 * M ^ 2 * W := by
      rw [div_pow, div_le_iff₀ (by positivity), sq W]
      calc W * W ≤ (4 * M ^ 2 * b ^ 2) * W := mul_le_mul_of_nonneg_right hW1 hW0
        _ = _ := by ring
    have hV2 : V ^ 2 ≤ M ^ 4 := by
      have := pow_le_pow_left₀ h0 h1 2
      linarith [this, (by ring : (M ^ 2) ^ 2 = M ^ 4)]
    nlinarith [sq_nonneg (S + W / b), sq_nonneg (S - V), sq_nonneg (W / b + V)]
  have h1 := integral_mono (μ := sampleLaw K b P) (((A.bm_Dfold hM k).sub bcV).pow 2).integrable
    ((((bS1.const_mul 3).add (bS2.const_mul (12 * M ^ 2))).add (BM.const (3 * M ^ 4))).div_const
      (((b : ℝ) - 1) ^ 2)).integrable hpt
  rw [integral_div, integral_add ((bS1.const_mul 3).add (bS2.const_mul _)).integrable (BM.const _).integrable,
    integral_add (bS1.const_mul 3).integrable (bS2.const_mul _).integrable, integral_const_mul,
    integral_const_mul, A.integral_foldSum_sq P hM k] at h1
  refine h1.trans ?_
  have h2 := A.integral_sq_sum_Jsq P hM k
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 3 * ∫ x, (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)) ^ 2 ∂sampleLaw K b P
      + 12 * M ^ 2 * (b * ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P) + 3 * M ^ 4 ≤ 63 * M ^ 4 * b := by
    have h4 : 12 * M ^ 2 * (b * ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P) ≤ 12 * M ^ 2 * (b * M ^ 2) := by gcongr
    have h5 : 3 * M ^ 4 ≤ 3 * M ^ 4 * b := le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith
  have h6 : (b : ℝ) ^ 2 ≤ 4 * ((b : ℝ) - 1) ^ 2 := by nlinarith
  calc _ ≤ 63 * M ^ 4 * b * ((K : ℝ) * b) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 63 * M ^ 4 * K * (b : ℝ) ^ 2 := by ring
    _ ≤ 63 * M ^ 4 * K * (4 * ((b : ℝ) - 1) ^ 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

theorem integral_Dhat_sub_Dstar_sq (hM0 : 0 ≤ M) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (A.Dhat x - A.Dstar P x) ^ 2 ∂sampleLaw K b P ≤ 252 * K * M ^ 4 / ((K : ℝ) * b) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have bt : ∀ k, BM fun x => A.Dfold x k - A.condVar P x k ∅ := fun k =>
    (A.bm_Dfold hM k).sub (A.bm_condVar P hM k ∅)
  have hx : ∀ x, (A.Dhat x - A.Dstar P x) ^ 2 = (∑ k, (A.Dfold x k - A.condVar P x k ∅)) ^ 2 / (K : ℝ) ^ 2 := by
    intro x
    rw [A.Dhat_eq, Dstar, ← sub_div, Finset.sum_sub_distrib, div_pow]
  simp only [hx]
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine (integral_sq_sum_le _ fun k _ => bt k).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    A.integral_Dfold_sub_sq P hM hM0 hK hb k) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end CVArray

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

theorem Delta_sq_pointwise (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) (p q : Pt K b) :
    A.Delta P x p q ^ 2 ≤ 4 * ℓ ^ 2 / ((K : ℝ) * b) + 16 * A₀ ^ 2 * slack P T.good x := by
  have hn := T.size_pos hK hb
  have h5 := slack_nonneg P (E := T.good) x
  by_cases h : p.1 = q.1
  · rw [A.Delta_same P x h, zero_pow two_ne_zero]; positivity
  · rw [A.Delta_diff P x h]; exact T.dJ_sq_pointwise hK hb x p q ∅ h (by simp)

theorem rowAvg_sq_pointwise (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) (p q : Pt K b) :
    A.rowAvg P x p q ^ 2 ≤ 4 * ℓ ^ 2 / ((K : ℝ) * b) + 16 * A₀ ^ 2 * slack P T.good x := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  set m := 4 * ℓ ^ 2 / ((K : ℝ) * b) + 16 * A₀ ^ 2 * slack P T.good x
  unfold CVArray.rowAvg
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [CVArray.card_ne]
  have h1 : ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), A.Delta P x (p.1, u) q ^ 2 ≤ ((b : ℝ) - 1) * m := by
    refine (Finset.sum_le_sum fun u _ => T.Delta_sq_pointwise hK hb x (p.1, u) q).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, CVArray.card_ne]
  calc _ ≤ ((b : ℝ) - 1) * (((b : ℝ) - 1) * m) := mul_le_mul_of_nonneg_left h1 hb1.le
    _ = _ := by ring

theorem integral_rowAvg_sq' (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) (p q : Pt K b) :
    ∫ x, A.rowAvg P x p q ^ 2 ∂sampleLaw K b P
      ≤ 2 * K * ((4 + 16 * A₀ ^ 2 * (1 + K) * Cω) * ℓ ^ 2) / ((K : ℝ) * b) ^ 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  set Λ : ℝ := (4 + 16 * A₀ ^ 2 * (1 + K) * Cω) * ℓ ^ 2 with hΛd
  have hΛ : 0 ≤ Λ := by positivity
  by_cases h : p.1 = q.1
  · simp only [A.rowAvg_same P _ h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  unfold CVArray.rowAvg
  simp only [div_pow]
  rw [integral_div, integral_sq_sum_orth _ fun u _ => A.bm_Delta P T.bdd (p.1, u) q]
  · have h1 : ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), ∫ x, A.Delta P x (p.1, u) q ^ 2 ∂sampleLaw K b P
        ≤ ((b : ℝ) - 1) * (Λ / ((K : ℝ) * b)) := by
      have h2 : ∀ u ∈ univ.filter (fun u : Fin b => u ≠ p.2),
          ∫ x, A.Delta P x (p.1, u) q ^ 2 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) := by
        intro u _
        have h' : ((p.1, u) : Pt K b).1 ≠ q.1 := h
        simp only [A.Delta_diff P _ h']
        exact T.integral_dJ_sq_le hK hb hC (p.1, u) q ∅ h (by simp)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, CVArray.card_ne]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ ((b : ℝ) - 1) * (Λ / ((K : ℝ) * b)) * ((K : ℝ) * b) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Λ * K * ((b : ℝ) - 1)) * b := by field_simp
      _ ≤ (Λ * K * ((b : ℝ) - 1)) * (2 * ((b : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · intro u _ v _ huv
    have h' : ((p.1, u) : Pt K b).1 ≠ q.1 := h
    have h'' : ((p.1, v) : Pt K b).1 ≠ q.1 := h
    simp only [A.Delta_diff P _ h', A.Delta_diff P _ h'']
    exact A.integral_dJ_mul_same P T.bdd (p := (p.1, u)) (p' := (p.1, v))
      (fun e => huv (congrArg Prod.snd e)) rfl q q

/-- `Q(P_b d)` against `Q(Δ)`, in mean square. -/
theorem integral_Qcenter_sub_sq (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) :
    ∫ x, (Qform (center (A.delTable x)) - Qform (A.Delta P x)) ^ 2 ∂sampleLaw K b P
      ≤ (72 * K * (4 + 16 * A₀ ^ 2 * (1 + K) * Cω)
          + 144 * A₀ ^ 2 * (4 + 16 * A₀ ^ 2 * (1 + K)) * ((1 + K) * Cω)) * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := four_le_size hK hb
  have hs1 := T.pow_mul_slack_le hK hb hC (j := 1) (by norm_num)
  have hs2 := T.pow_mul_slack_le hK hb hC (j := 2) (by norm_num)
  have hrow := T.integral_rowAvg_sq' hK hb hC
  have hcard : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt, Fintype.card_prod]
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  set Λ : ℝ := 4 + 16 * A₀ ^ 2 * (1 + K) * Cω with hΛd
  set μ := sampleLaw K b P with hμ
  let R : (Pt K b → Z) → ℝ := fun x => ∑ s : Pt K b × Pt K b, A.rowAvg P x s.1 s.2 ^ 2
  let S : (Pt K b → Z) → ℝ := fun x => 4 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * n ^ 2 * slack P T.good x
  have bs := bm_slack P T.measurable_good
  have bR : BM R := BM.sum _ fun s _ => (A.bm_rowAvg P T.bdd s.1 s.2).pow 2
  have bS : BM S := (BM.const _).add (bs.const_mul _)
  have hR0 : ∀ x, 0 ≤ R x := fun x => Finset.sum_nonneg fun s _ => sq_nonneg _
  have hS0 : ∀ x, 0 ≤ S x := fun x => by
    have := slack_nonneg P (E := T.good) x
    simp only [S]; positivity
  have hsum : ∀ (x : Pt K b → Z) (f : Pt K b × Pt K b → ℝ), (∀ s, f s ^ 2 ≤ 4 * ℓ ^ 2 / n
      + 16 * A₀ ^ 2 * slack P T.good x) → ∑ s, f s ^ 2 ≤ S x := by
    intro x f hf
    refine (Finset.sum_le_sum fun s _ => hf s).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, hcard]
    simp only [S]; field_simp
  have hpt : ∀ x, (Qform (center (A.delTable x)) - Qform (A.Delta P x)) ^ 2 ≤ 9 * (R x * S x) / n ^ 2 := by
    intro x
    rw [A.Qform_center_sub P hb x, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have swap : ∀ f : Pt K b × Pt K b → ℝ, ∑ s : Pt K b × Pt K b, f (s.2, s.1) = ∑ s, f s := fun f =>
      Equiv.sum_comp (Equiv.prodComm (Pt K b) (Pt K b)) f
    have hRS : R x ≤ S x := hsum x _ fun s => T.rowAvg_sq_pointwise hK hb x s.1 s.2
    have hDS : ∑ s : Pt K b × Pt K b, A.Delta P x s.1 s.2 ^ 2 ≤ S x :=
      hsum x _ fun s => T.Delta_sq_pointwise hK hb x s.1 s.2
    have hR' : ∑ s : Pt K b × Pt K b, A.rowAvg P x s.2 s.1 ^ 2 = R x :=
      swap fun s => A.rowAvg P x s.1 s.2 ^ 2
    have hD' : ∑ s : Pt K b × Pt K b, A.Delta P x s.2 s.1 ^ 2 ≤ S x :=
      (swap fun s => A.Delta P x s.1 s.2 ^ 2).le.trans hDS
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Pt K b × Pt K b))
      (fun s => A.rowAvg P x s.1 s.2) (fun s => A.rowAvg P x s.2 s.1)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Pt K b × Pt K b))
      (fun s => A.rowAvg P x s.1 s.2) (fun s => A.Delta P x s.2 s.1)
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Pt K b × Pt K b))
      (fun s => A.rowAvg P x s.2 s.1) (fun s => A.Delta P x s.1 s.2)
    rw [hR'] at h1 h3
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hRS (hR0 x))
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hD' (hR0 x))
    have h3' := h3.trans (mul_le_mul_of_nonneg_left hDS (hR0 x))
    set a := ∑ s : Pt K b × Pt K b, A.rowAvg P x s.1 s.2 * A.rowAvg P x s.2 s.1
    set c := ∑ s : Pt K b × Pt K b, A.rowAvg P x s.1 s.2 * A.Delta P x s.2 s.1
    set d := ∑ s : Pt K b × Pt K b, A.rowAvg P x s.2 s.1 * A.Delta P x s.1 s.2
    nlinarith [sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (c - d)]
  have hER : ∫ x, R x ∂μ ≤ 2 * K * (Λ * ℓ ^ 2) := by
    rw [integral_finsetSum _ fun s _ => ((A.bm_rowAvg P T.bdd s.1 s.2).pow 2).integrable]
    refine (Finset.sum_le_sum fun s _ => hrow s.1 s.2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, hcard]
    field_simp
  have hRs : ∀ x, R x * slack P T.good x ≤ (4 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * n ^ 2 * (1 + K)) * slack P T.good x := by
    intro x
    refine mul_le_mul_of_nonneg_right ?_ (slack_nonneg P x)
    have hRS : R x ≤ S x := hsum x _ fun s => T.rowAvg_sq_pointwise hK hb x s.1 s.2
    refine hRS.trans ?_
    have := slack_le P T.measurable_good x
    simp only [S]
    have h := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * A₀ ^ 2 * n ^ 2)
    linarith
  have hERs := integral_mono (μ := μ) (bR.mul bs).integrable (bs.const_mul _).integrable hRs
  rw [integral_const_mul] at hERs
  have h := integral_mono (μ := μ) (((A.bm_Qcenter T.bdd).sub (A.bm_QΔ P T.bdd)).pow 2).integrable
    (((bR.mul bS).const_mul 9).div_const (n ^ 2)).integrable hpt
  refine h.trans ?_
  have e1 : ∀ x, 9 * (R x * S x) / n ^ 2
      = 36 * ℓ ^ 2 / n * R x + 144 * A₀ ^ 2 * (R x * slack P T.good x) := by
    intro x; simp only [S]; field_simp; ring
  simp only [e1]
  rw [integral_add (bR.const_mul _).integrable ((bR.mul bs).const_mul _).integrable, integral_const_mul,
    integral_const_mul]
  have h1 : 36 * ℓ ^ 2 / n * ∫ x, R x ∂μ ≤ 36 * ℓ ^ 2 / n * (2 * K * (Λ * ℓ ^ 2)) :=
    mul_le_mul_of_nonneg_left hER (by positivity)
  have h2 : ∫ x, R x * slack P T.good x ∂μ
      ≤ (4 + 16 * A₀ ^ 2 * (1 + K)) * ((1 + K) * Cω) * (ℓ ^ 4 / n) := by
    refine hERs.trans ?_
    set σ := ∫ x, slack P T.good x ∂μ
    rw [pow_one] at hs1
    have h3 : 4 * ℓ ^ 2 * (n * σ) ≤ 4 * ℓ ^ 2 * ((1 + K) * Cω * (ℓ ^ 2 / n)) :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    have h4 : 16 * A₀ ^ 2 * (1 + K) * (n ^ 2 * σ) ≤ 16 * A₀ ^ 2 * (1 + K) * ((1 + K) * Cω * (ℓ ^ 4 / n)) := by
      refine mul_le_mul_of_nonneg_left (hs2.trans ?_) (by positivity)
      have : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ T.one_le (by norm_num)
      gcongr
    calc _ = 4 * ℓ ^ 2 * (n * σ) + 16 * A₀ ^ 2 * (1 + K) * (n ^ 2 * σ) := by ring
      _ ≤ _ := add_le_add h3 h4
      _ = _ := by ring
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 144 * A₀ ^ 2)
  refine (add_le_add h1 h5).trans (le_of_eq ?_)
  ring

end CVArray.DeletionTables

end CVNet
