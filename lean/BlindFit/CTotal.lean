import BlindFit.CMean
/-! # Block C, part 7: the cross-fold part of the variance, and the total -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit
namespace BlkC
variable {N K b : ℕ}

/-- The error of the contribution of one pair of points to the cross-fold part. -/
noncomputable def pairErr (ρ : ℝ) (G : Tab N) (p q : CVNet.Pt K b) : ℝ :=
  (avg b G p.1 q.1 (.inl p) (.inl q) - Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b)))
    - avg b G p.1 q.1 (.inl p) (.inr 1) - avg b G p.1 q.1 (.inr 0) (.inl q) + avg b G p.1 q.1 (.inr 0) (.inr 1)

/-- The number `cBar` as a sum over the pairs of points of different folds. -/
theorem cBar_eq (K b : ℕ) (ρ : ℝ) (hK : 1 ≤ K) (hb : 1 ≤ b) : cBar K b ρ
    = (∑ p : CVNet.Pt K b, ∑ q : CVNet.Pt K b, if p.1 = q.1 then 0 else
        Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b))) / ((K : ℝ) * b) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  unfold cBar
  generalize Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b)) = t
  have e : ∀ p : CVNet.Pt K b, (∑ q : CVNet.Pt K b, if p.1 = q.1 then 0 else t) = ((K : ℝ) - 1) * b * t := by
    intro p
    rw [← card_train (b := b) p.1, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1 = q.1
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

section
variable [NeZero N]

theorem bm_pairErr (ρ : ℝ) (p q : CVNet.Pt K b) : CVNet.BM fun G : Tab N => pairErr ρ G p q :=
  ((((bm_avg _ _ _ _).sub (CVNet.BM.const _)).sub (bm_avg _ _ _ _)).sub (bm_avg _ _ _ _)).add (bm_avg _ _ _ _)

variable {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (hK : 2 ≤ K) (hb : 1 ≤ b)
include h0 h1 hK hb

theorem pairErr_sq_le {p q : CVNet.Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ G, pairErr ρ G p q ^ 2 ∂tabLaw N ρ ≤ 16 * err N K b := by
  have hl : ∀ s r : CVNet.Pt K b, r.1 ≠ s.1 → (Sum.inl s : Ix K b) ≠ .inl r := fun s r hr e =>
    hr (congrArg Prod.fst (Sum.inl_injective e)).symm
  have hr : ∀ (i : Fin 2) (k : Fin K) (r : CVNet.Pt K b), r.1 ≠ k → (Sum.inr i : Ix K b) ≠ .inl r :=
    fun i k r _ => Sum.inr_ne_inl
  have a1 := avg_cross (N := N) h0 h1 hK hb hpq
  have a2 := avg_zero (N := N) h0 h1 hK hb (hl p) (hr 1 q.1) Sum.inl_ne_inr fun r s e => Sum.inr_ne_inl e.2
  have a3 := avg_zero (N := N) h0 h1 hK hb (hr 0 p.1) (hl q) Sum.inr_ne_inl fun r s e => Sum.inr_ne_inl e.1
  have a4 := avg_zero (N := N) h0 h1 hK hb (hr 0 p.1) (hr 1 q.1) (fun e => zero_ne_one (Sum.inr_injective e))
    fun r s e => Sum.inr_ne_inl e.1
  have b1 := (((bm_avg (N := N) p.1 q.1 (.inl p) (.inl q)).sub (CVNet.BM.const
    (Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b))))).pow 2).const_mul 4
  have b2 := ((bm_avg (N := N) p.1 q.1 (.inl p) (.inr 1)).pow 2).const_mul 4
  have b3 := ((bm_avg (N := N) p.1 q.1 (.inr 0) (.inl q)).pow 2).const_mul 4
  have b4 := ((bm_avg (N := N) (b := b) p.1 q.1 (.inr 0) (.inr 1)).pow 2).const_mul 4
  refine (integral_mono ((bm_pairErr ρ p q).pow 2).integrable (((b1.add b2).add b3).add b4).integrable
    fun G => ?_).trans ?_
  · dsimp only [pairErr]
    generalize avg b G p.1 q.1 (.inl p) (.inl q) - Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b)) = z₁
    generalize avg b G p.1 q.1 (.inl p) (.inr 1) = z₂
    generalize avg b G p.1 q.1 (.inr 0) (.inl q) = z₃
    generalize avg b G p.1 q.1 (.inr 0) (.inr 1) = z₄
    nlinarith [sq_nonneg (z₁ + z₂), sq_nonneg (z₁ + z₃), sq_nonneg (z₁ - z₄), sq_nonneg (z₂ - z₃),
      sq_nonneg (z₂ + z₄), sq_nonneg (z₃ + z₄)]
  · rw [integral_add ((b1.add b2).add b3).integrable b4.integrable, integral_add (b1.add b2).integrable b3.integrable,
      integral_add b1.integrable b2.integrable, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    linarith

/-- The cross-fold part of the variance is close to `cBar`. -/
theorem Cn_sq_le : ∫ G, ((look K b G).Cn (unifPt N) - cBar K b ρ) ^ 2 ∂tabLaw N ρ
    ≤ ((K : ℝ) * b) ^ 2 * (16 * err N K b) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have herr : 0 ≤ err N K b := by unfold err; positivity
  have bp : ∀ s : CVNet.Pt K b × CVNet.Pt K b, CVNet.BM fun G : Tab N =>
      if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2 := fun s =>
    CVNet.BM.ite _ (fun _ => bm_pairErr ρ s.1 s.2) fun _ => CVNet.BM.const 0
  have e : ∀ G : Tab N, ((look K b G).Cn (unifPt N) - cBar K b ρ) ^ 2
      = (∑ s : CVNet.Pt K b × CVNet.Pt K b, if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2) ^ 2
        / ((K : ℝ) * b) ^ 2 := by
    intro G
    have hs : (∑ s : CVNet.Pt K b × CVNet.Pt K b, if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2)
        = ∑ p : CVNet.Pt K b, ∑ q : CVNet.Pt K b, if p.1 = q.1 then 0 else pairErr ρ G p q :=
      Fintype.sum_prod_type (f := fun s : CVNet.Pt K b × CVNet.Pt K b =>
        if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2)
    rw [← div_pow, hs, Cn_eq, cBar_eq K b ρ (by omega) hb, ← sub_div]
    congr 2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1 = q.1
    · simp only [h, ite_true, sub_zero]
    · simp only [h, ite_false]; unfold pairErr; ring
  simp only [e]
  rw [integral_div]
  have h2 := CVNet.integral_sq_sum_le (μ := tabLaw N ρ) (univ : Finset (CVNet.Pt K b × CVNet.Pt K b))
    (f := fun s G => if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2) fun s _ => bp s
  have h3 : ∀ s : CVNet.Pt K b × CVNet.Pt K b,
      ∫ G, (if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2) ^ 2 ∂tabLaw N ρ ≤ 16 * err N K b := by
    intro s
    by_cases h : s.1.1 = s.2.1
    · simp only [h, ite_true]
      simpa using herr
    · simp only [h, ite_false]
      exact pairErr_sq_le h0 h1 hK hb h
  have hc : ((univ : Finset (CVNet.Pt K b × CVNet.Pt K b)).card : ℝ) = ((K : ℝ) * b) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  rw [div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  rw [hc]
  calc ((K : ℝ) * b) ^ 2 * ∑ s : CVNet.Pt K b × CVNet.Pt K b,
        ∫ G, (if s.1.1 = s.2.1 then 0 else pairErr ρ G s.1 s.2) ^ 2 ∂tabLaw N ρ
      ≤ ((K : ℝ) * b) ^ 2 * ∑ _s : CVNet.Pt K b × CVNet.Pt K b, 16 * err N K b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h3 s) (by positivity)
    _ = ((K : ℝ) * b) ^ 2 * (16 * err N K b) * ((K : ℝ) * b) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hc]; ring

omit [NeZero N] h0 h1 in
theorem err_le : err N K b ≤ 64 * ((K : ℝ) * b) ^ 2 / N := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (2 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  unfold err
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  nlinarith

/-- **The first part of the variance, with an explicit constant.** -/
theorem Dn_explicit : ∫ G, ((look K b G).Dn (unifPt N) - dBar K) ^ 2 ∂tabLaw N ρ ≤ 256 * ((K : ℝ) * b) ^ 2 / N := by
  refine (Dn_sq_le h0 h1 hK hb).trans ((mul_le_mul_of_nonneg_left (err_le hK hb) (by norm_num)).trans (le_of_eq ?_))
  ring

/-- **The cross-fold part of the variance, with an explicit constant.** -/
theorem Cn_explicit : ∫ G, ((look K b G).Cn (unifPt N) - cBar K b ρ) ^ 2 ∂tabLaw N ρ
    ≤ 1024 * ((K : ℝ) * b) ^ 4 / N := by
  refine (Cn_sq_le h0 h1 hK hb).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (err_le hK hb) (by norm_num)) (by positivity)).trans (le_of_eq ?_))
  ring

end
end BlkC

/-- **The two parts of the variance.** For most tables they are close to `dBar` and `cBar`. The constant is `1024`. -/
theorem blockMean : BlockMean := by
  intro K hK
  refine ⟨1024, by norm_num, fun b N ρ hb hN h0 h1 => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (1 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  have p2 : ((K : ℝ) * b) ^ 2 ≤ ((K : ℝ) * b) ^ 6 := pow_le_pow_right₀ hn (by norm_num)
  have p4 : ((K : ℝ) * b) ^ 4 ≤ ((K : ℝ) * b) ^ 6 := pow_le_pow_right₀ hn (by norm_num)
  have p0 : 0 ≤ ((K : ℝ) * b) ^ 2 := by positivity
  refine ⟨(BlkC.Dn_explicit h0 h1 hK hb).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)),
    (BlkC.Cn_explicit h0 h1 hK hb).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N))⟩

#print axioms BlkC.Dn_explicit
#print axioms BlkC.Cn_explicit
#print axioms blockMean

end BlindFit
