import PriceLean.TwoSteps.Corollaries
import Ladder.AnyResample
/-! # Two learners with one law of the loss table, for leave-one-out

A row is a pair `(a, s)` of independent fair signs. The loss `a + s ∏ s_j`, with the product over the training rows, is `a` plus the product of
all signs `s` of the sample. This product is a fair sign and independent of all `a`, like a seed. -/

open MeasureTheory ProbabilityTheory Finset
open TwoStepNetwork (signCoin signCoin_ae integral_signCoin)

namespace PriceOfTable

section Signs
variable {K : ℕ}

lemma signCoin_mul {c : ℝ} (hc : c = 1 ∨ c = -1) : signCoin.map (fun s => s * c) = signCoin := by
  have m : Measurable fun s : ℝ => s * c := measurable_id.mul_const c
  have d : ∀ x : ℝ, (Measure.dirac x).map (fun s => s * c) = Measure.dirac (x * c) := fun x => Measure.map_dirac' m x
  unfold signCoin
  rw [Measure.map_add _ _ m, Measure.map_smul, Measure.map_smul, d, d]
  rcases hc with rfl | rfl
  · norm_num
  · rw [add_comm]; norm_num
  · exact m.aemeasurable
  · exact m.aemeasurable

lemma signs_ae : ∀ᵐ s : Fin K → ℝ ∂Measure.pi fun _ => signCoin, ∀ j, s j = 1 ∨ s j = -1 :=
  ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin K => signCoin) j).quasiMeasurePreserving.ae signCoin_ae

lemma prod_sign (t : Finset (Fin K)) {s : Fin K → ℝ} (h : ∀ j, s j = 1 ∨ s j = -1) : ∏ j ∈ t, s j = 1 ∨ ∏ j ∈ t, s j = -1 := by
  refine Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) (fun x y hx hy => ?_) (Or.inl rfl) fun j _ => h j
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- The product of `K ≥ 1` independent fair signs is a fair sign. -/
theorem mp_prod_signs (hK : 1 ≤ K) :
    MeasurePreserving (fun s : Fin K → ℝ => ∏ j, s j) (Measure.pi fun _ => signCoin) signCoin := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => signCoin) 0
  have h2 := Measure.measurePreserving_swap (μ := signCoin) (ν := Measure.pi fun _ : Fin n => signCoin)
  have h3 : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => (p.1, p.2 * ∏ j, p.1 j)) ((Measure.pi fun _ => signCoin).prod signCoin)
      ((Measure.pi fun _ => signCoin).prod signCoin) :=
    (MeasurePreserving.id _).skew_product (g := fun (s : Fin n → ℝ) (r : ℝ) => r * ∏ j, s j) (by fun_prop) (by
      filter_upwards [signs_ae (K := n)] with s hs
      exact signCoin_mul (prod_sign _ hs))
  have h4 := measurePreserving_snd.comp (h3.comp (h2.comp h1))
  have e : (fun s : Fin (n + 1) → ℝ => ∏ j, s j) = Prod.snd ∘ (fun p : (Fin n → ℝ) × ℝ => (p.1, p.2 * ∏ j, p.1 j)) ∘ Prod.swap
      ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 := by
    funext s
    rw [Fin.prod_univ_succ]
    rfl
  rw [e]
  exact h4

/-- All `a` and the product of all `s` are independent fair signs. -/
theorem mp_signs (hK : 1 ≤ K) : MeasurePreserving (fun ω : (Fin K → ℝ × ℝ) × ℝ => ((fun k => (ω.1 k).1), ∏ j, (ω.1 j).2))
    ((Measure.pi fun _ => signCoin.prod signCoin).prod signCoin) ((Measure.pi fun _ => signCoin).prod signCoin) :=
  (((MeasurePreserving.id (Measure.pi fun _ : Fin K => signCoin)).prod (mp_prod_signs hK)).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin K) (fun _ => signCoin) fun _ => signCoin)).comp measurePreserving_fst

/-- All `a` and the seed are independent fair signs. -/
theorem mp_seed : MeasurePreserving (fun ω : (Fin K → ℝ × ℝ) × ℝ => ((fun k => (ω.1 k).1), ω.2))
    ((Measure.pi fun _ => signCoin.prod signCoin).prod signCoin) ((Measure.pi fun _ => signCoin).prod signCoin) :=
  (measurePreserving_fst.comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin K) (fun _ => signCoin) fun _ => signCoin)).prod
    (MeasurePreserving.id signCoin)

lemma memLp_sign (k : Fin K) : MemLp (fun w : (Fin K → ℝ) × ℝ => w.1 k) 2 ((Measure.pi fun _ => signCoin).prod signCoin) := by
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (signs_ae (K := K))] with w hw
  rcases hw k with h | h <;> rw [h] <;> norm_num

lemma memLp_last : MemLp (fun w : (Fin K → ℝ) × ℝ => w.2) 2 ((Measure.pi fun _ => signCoin).prod signCoin) := by
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae signCoin_ae] with w hw
  rcases hw with h | h <;> rw [h] <;> norm_num

lemma mean_sign (k : Fin K) : ∫ w : (Fin K → ℝ) × ℝ, w.1 k ∂(Measure.pi fun _ => signCoin).prod signCoin = 0 := by
  have := Ladder.mp_integral (f := fun x : ℝ => x) ((measurePreserving_eval (fun _ : Fin K => signCoin) k).comp
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin K => signCoin) (ν := signCoin))) (by fun_prop)
  refine this.trans ?_
  rw [integral_signCoin]; norm_num

lemma mean_last : ∫ w : (Fin K → ℝ) × ℝ, w.2 ∂(Measure.pi fun _ => signCoin).prod signCoin = 0 := by
  have := Ladder.mp_integral (f := fun x : ℝ => x)
    (measurePreserving_snd (μ := Measure.pi fun _ : Fin K => signCoin) (ν := signCoin)) (by fun_prop)
  refine this.trans ?_
  rw [integral_signCoin]; norm_num

/-- Distinct signs are uncorrelated. -/
lemma pair_plain (k l : Fin K) :
    ∫ w : (Fin K → ℝ) × ℝ, w.1 k * w.1 l ∂(Measure.pi fun _ => signCoin).prod signCoin = if k = l then 1 else 0 := by
  have h1 := Ladder.mp_integral (f := fun a : Fin K → ℝ => a k * a l)
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin K => signCoin) (ν := signCoin)) (by fun_prop)
  refine h1.trans ?_
  split_ifs with hkl
  · subst hkl
    have := Ladder.mp_integral (f := fun x : ℝ => x * x) (measurePreserving_eval (fun _ : Fin K => signCoin) k) (by fun_prop)
    refine this.trans ?_
    rw [integral_signCoin]; norm_num
  · have ind : iIndepFun (fun (i : Fin K) (a : Fin K → ℝ) => a i) (Measure.pi fun _ => signCoin) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    have h2 := (ind.indepFun hkl).integral_fun_mul_eq_mul_integral (measurable_pi_apply k).aestronglyMeasurable
      (measurable_pi_apply l).aestronglyMeasurable
    refine h2.trans ?_
    have h3 := Ladder.mp_integral (f := fun x : ℝ => x) (measurePreserving_eval (fun _ : Fin K => signCoin) k) (by fun_prop)
    have h4 : ∫ a : Fin K → ℝ, a k ∂(Measure.pi fun _ => signCoin) = 0 := h3.trans (by rw [integral_signCoin]; norm_num)
    rw [h4, zero_mul]

lemma pair_mixed (k : Fin K) : ∫ w : (Fin K → ℝ) × ℝ, w.1 k * w.2 ∂(Measure.pi fun _ => signCoin).prod signCoin = 0 := by
  rw [integral_prod_mul (fun a : Fin K → ℝ => a k) fun s : ℝ => s, integral_signCoin]; norm_num

lemma pair_last : ∫ w : (Fin K → ℝ) × ℝ, w.2 * w.2 ∂(Measure.pi fun _ => signCoin).prod signCoin = 1 := by
  have := Ladder.mp_integral (f := fun x : ℝ => x * x)
    (measurePreserving_snd (μ := Measure.pi fun _ : Fin K => signCoin) (ν := signCoin)) (by fun_prop)
  refine this.trans ?_
  rw [integral_signCoin]; norm_num

/-- With a common sign added, distinct entries have covariance one. -/
lemma pair_shifted (k l : Fin K) :
    ∫ w : (Fin K → ℝ) × ℝ, (w.1 k + w.2) * (w.1 l + w.2) ∂(Measure.pi fun _ => signCoin).prod signCoin = if k = l then 2 else 1 := by
  have i1 := Ladder.int_mul (memLp_sign k) (memLp_sign l)
  have i2 := Ladder.int_mul (memLp_sign k) (memLp_last (K := K))
  have i3 := Ladder.int_mul (memLp_sign l) (memLp_last (K := K))
  have i4 := Ladder.int_mul (memLp_last (K := K)) (memLp_last (K := K))
  have e : ∀ w : (Fin K → ℝ) × ℝ, (w.1 k + w.2) * (w.1 l + w.2) = (w.1 k * w.1 l + w.1 k * w.2) + (w.1 l * w.2 + w.2 * w.2) := fun w => by ring
  simp only [e]
  refine (integral_add (i1.add i2) (i3.add i4)).trans ?_
  refine (congrArg₂ (· + ·) (integral_add i1 i2) (integral_add i3 i4)).trans ?_
  rw [pair_plain, pair_mixed, pair_mixed, pair_last]
  split_ifs <;> norm_num

end Signs

/-- The variance of the mean of `K` centred variables from the covariances of the pairs. -/
theorem var_mean_of_pairs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} (hK : 1 ≤ K) {J : Fin K → Ω → ℝ}
    (h2 : ∀ k, MemLp (J k) 2 μ) (h0 : ∀ k, ∫ ω, J k ω ∂μ = 0) {α β : ℝ} (hJ : ∀ k l, ∫ ω, J k ω * J l ω ∂μ = if k = l then α else β) :
    K * Var[fun ω => (∑ k, J k ω) / K; μ] = α + (K - 1) * β := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have m2 : MemLp (fun ω => ∑ k, J k ω) 2 μ := memLp_finsetSum _ fun k _ => h2 k
  have z : ∫ ω, (∑ k, J k ω) / K ∂μ = 0 := by
    rw [integral_div, integral_finsetSum _ fun k _ => (h2 k).integrable one_le_two, Finset.sum_eq_zero fun k _ => h0 k, zero_div]
  have e1 : ∫ ω, (∑ k, J k ω) ^ 2 ∂μ = K * (α + (K - 1) * β) := by
    simp only [sq]
    rw [Ladder.integral_sum_mul_sum univ univ (fun k _ => h2 k) fun k _ => h2 k]
    have e2 : ∀ k l : Fin K, (if k = l then α else β) = β + if k = l then α - β else 0 := fun k l => by split_ifs <;> ring
    simp only [hJ, e2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [variance_of_integral_eq_zero (m2.aestronglyMeasurable.aemeasurable.div_const _) z]
  simp only [div_pow]
  rw [integral_div, e1]
  field_simp

end PriceOfTable
