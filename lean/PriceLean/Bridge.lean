import PriceLean.BridgeRef
/-! # Empirical risk minimisation with a bridge penalty -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {κ : Type*} [Fintype κ] {K b : ℕ}

/-- Regularised empirical risk. -/
noncomputable def brObj (s : ℕ) (S : Multiset (ℝ × (Option κ → ℝ))) (w : Option κ → ℝ) : ℝ :=
  (S.map (affLoss w)).sum / Multiset.card S + w none ^ 2 / 2
    + ∑ j, ((s : ℝ) / (s + 1)) * |w (some j)| ^ (((s : ℝ) + 1) / s)

omit [Fintype κ] in
/-- The minimiser: `ŵ_none = -mean x_none`, `ŵ_j = (-mean x_j)^s`. -/
noncomputable def brFit (s : ℕ) (S : Multiset (ℝ × (Option κ → ℝ))) : Option κ → ℝ
  | none => ridgeFit S none
  | some j => ridgeFit S (some j) ^ s

/-- The learning rule: empirical risk minimisation with a bridge penalty on `S`, followed by the
same affine loss at the test point. -/
noncomputable def bridge (s : ℕ) (κ : Type*) [Fintype κ] : Rule (ℝ × (Option κ → ℝ)) :=
  fun S z => affLoss (brFit s S) z

lemma tangent_lt {n : ℕ} (hn : Even n) (h0 : n ≠ 0) {x y : ℝ} (hxy : x ≠ y) :
    x ^ n + n * x ^ (n - 1) * (y - x) < y ^ n := by
  have hc := hn.strictConvexOn_pow h0
  have hd := hasDerivAt_pow n x
  rcases lt_or_gt_of_ne hxy with h | h
  · have := hc.lt_slope_of_hasDerivAt (mem_univ x) (mem_univ y) h hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at this
    linarith
  · have := hc.slope_lt_of_hasDerivAt (mem_univ y) (mem_univ x) h hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at this
    nlinarith

lemma odd_surj {s : ℕ} (hs : Odd s) (w : ℝ) : ∃ v : ℝ, v ^ s = w := by
  have h0 : s ≠ 0 := hs.pos.ne'
  rcases le_total 0 w with h | h
  · exact ⟨w ^ ((s : ℝ)⁻¹), Real.rpow_inv_natCast_pow h h0⟩
  · refine ⟨-((-w) ^ ((s : ℝ)⁻¹)), ?_⟩
    rw [hs.neg_pow, Real.rpow_inv_natCast_pow (by linarith) h0, neg_neg]

lemma abs_rpow_bridge {s : ℕ} (hs : Odd s) (v : ℝ) : |v ^ s| ^ (((s : ℝ) + 1) / s) = v ^ (s + 1) := by
  have h0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  have he : Even (s + 1) := hs.add_one
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg v), mul_div_cancel₀ _ h0,
    show ((s : ℝ) + 1) = ((s + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, he.pow_abs]

lemma bridge_one {s : ℕ} (hs : Odd s) (m w : ℝ) :
    -m * m ^ s + ((s : ℝ) / (s + 1)) * |m ^ s| ^ (((s : ℝ) + 1) / s)
      ≤ -m * w + ((s : ℝ) / (s + 1)) * |w| ^ (((s : ℝ) + 1) / s) ∧
    (w ≠ m ^ s → -m * m ^ s + ((s : ℝ) / (s + 1)) * |m ^ s| ^ (((s : ℝ) + 1) / s)
      < -m * w + ((s : ℝ) / (s + 1)) * |w| ^ (((s : ℝ) + 1) / s)) := by
  obtain ⟨v, rfl⟩ := odd_surj hs w
  rw [abs_rpow_bridge hs, abs_rpow_bridge hs]
  have hp : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have key : v ≠ m → -m * m ^ s + ((s : ℝ) / (s + 1)) * m ^ (s + 1)
      < -m * v ^ s + ((s : ℝ) / (s + 1)) * v ^ (s + 1) := by
    intro h
    have t := tangent_lt hs.add_one (Nat.succ_ne_zero s) h
    simp only [Nat.add_sub_cancel] at t
    push_cast at t
    have e1 : -m * m ^ s + ((s : ℝ) / (s + 1)) * m ^ (s + 1) = -(m ^ (s + 1)) / (s + 1) := by
      field_simp; ring
    have e2 : -m * v ^ s + ((s : ℝ) / (s + 1)) * v ^ (s + 1)
        = (-((s : ℝ) + 1) * m * v ^ s + s * v ^ (s + 1)) / (s + 1) := by
      field_simp
    rw [e1, e2]
    refine div_lt_div_of_pos_right ?_ hp
    have : v ^ (s + 1) = v ^ s * v := pow_succ v s
    nlinarith
  refine ⟨?_, fun h => key fun h' => h (by rw [h'])⟩
  by_cases h : v = m
  · rw [h]
  · exact (key h).le

theorem brFit_lt {s : ℕ} (hs : Odd s) (S : Multiset (ℝ × (Option κ → ℝ))) {w : Option κ → ℝ}
    (hw : w ≠ brFit s S) : brObj s S (brFit s S) < brObj s S w := by
  have e : ∀ v : Option κ → ℝ, brObj s S v = (S.map Prod.fst).sum / Multiset.card S
      + (-(ridgeFit S none) * v none + v none ^ 2 / 2)
      + ∑ j, (-(ridgeFit S (some j)) * v (some j) + ((s : ℝ) / (s + 1)) * |v (some j)| ^ (((s : ℝ) + 1) / s)) := by
    intro v
    unfold brObj
    rw [sum_affLoss, Fintype.sum_option, Finset.sum_add_distrib, add_div, add_div, Finset.sum_div]
    have : ∀ i, (S.map fun z => z.2 i).sum * v i / (Multiset.card S : ℝ) = -(ridgeFit S i) * v i := fun i => by
      unfold ridgeFit; ring
    simp only [this]
    ring
  rw [e, e]
  have q : ∀ x : ℝ, -(ridgeFit S none) * brFit s S none + brFit s S none ^ 2 / 2
      = -(ridgeFit S none) * x + x ^ 2 / 2 - (x - ridgeFit S none) ^ 2 / 2 := fun x => by
    show -(ridgeFit S none) * ridgeFit S none + ridgeFit S none ^ 2 / 2 = _; ring
  have j1 : ∀ j ∈ Finset.univ, -(ridgeFit S (some j)) * brFit s S (some j)
        + ((s : ℝ) / (s + 1)) * |brFit s S (some j)| ^ (((s : ℝ) + 1) / s)
      ≤ -(ridgeFit S (some j)) * w (some j) + ((s : ℝ) / (s + 1)) * |w (some j)| ^ (((s : ℝ) + 1) / s) :=
    fun j _ => (bridge_one hs (ridgeFit S (some j)) (w (some j))).1
  rw [q (w none)]
  by_cases h0 : w none = ridgeFit S none
  · have : ∃ j, w (some j) ≠ brFit s S (some j) := by
      by_contra hc
      push Not at hc
      exact hw (funext fun o => by cases o with
        | none => exact h0
        | some j => exact hc j)
    obtain ⟨j, hj⟩ := this
    have := Finset.sum_lt_sum j1 ⟨j, Finset.mem_univ j, (bridge_one hs (ridgeFit S (some j)) (w (some j))).2 hj⟩
    have p := sq_nonneg (w none - ridgeFit S none)
    linarith
  · have := Finset.sum_le_sum j1
    have p : 0 < (w none - ridgeFit S none) ^ 2 := by
      have : w none - ridgeFit S none ≠ 0 := sub_ne_zero.2 h0
      positivity
    linarith

lemma brObj_one (S : Multiset (ℝ × (Option κ → ℝ))) (w : Option κ → ℝ) : brObj 1 S w = ridgeObj S w := by
  unfold brObj ridgeObj
  have h : ∀ x : ℝ, (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) * |x| ^ ((((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) = x ^ 2 / 2 := by
    intro x
    rw [show (((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_natCast, sq_abs]
    push_cast; ring
  simp only [h]
  rw [← Finset.sum_div, Fintype.sum_option]
  ring

lemma bridge_table (s : ℕ) (x : Pt K b → ℝ × (Option κ → ℝ)) (p : Pt K b) :
    lossTable (bridge s κ) x p = (x p).1
      + ((x p).2 none * -((∑ a ∈ outFold K b p.1, (x a).2 none) / (((K - 1) * b : ℕ) : ℝ))
        + ∑ j, (x p).2 (some j) * (-((∑ a ∈ outFold K b p.1, (x a).2 (some j)) / (((K - 1) * b : ℕ) : ℝ))) ^ s) := by
  unfold lossTable bridge affLoss
  rw [Fintype.sum_option]
  simp only [brFit, ridgeFit_trainSet]

lemma measurable_bridge_table (s : ℕ) : Measurable (lossTable (K := K) (b := b) (bridge s κ)) := by
  refine Measurable.of_eval fun p => ?_
  simp only [bridge_table]
  fun_prop

lemma bridge_foldRisk (s : ℕ) {P : Measure (ℝ × (Option κ → ℝ))} (hy : Integrable (fun z => z.1) P)
    (hx : ∀ i, Integrable (fun z => z.2 i) P) (x : Pt K b → ℝ × (Option κ → ℝ)) (k : Fin K) :
    foldRisk (bridge s κ) P x k = ym P
      + (xm P none * -((∑ a ∈ outFold K b k, (x a).2 none) / (((K - 1) * b : ℕ) : ℝ))
        + ∑ j, xm P (some j) * (-((∑ a ∈ outFold K b k, (x a).2 (some j)) / (((K - 1) * b : ℕ) : ℝ))) ^ s) := by
  unfold foldRisk bridge affLoss
  rw [integral_add hy (integrable_finsetSum _ fun i _ => (hx i).mul_const _),
    integral_finsetSum _ fun i _ => (hx i).mul_const _]
  simp only [integral_mul_const]
  rw [Fintype.sum_option]
  simp only [brFit, ridgeFit_trainSet]
  rfl

end PriceOfTable
