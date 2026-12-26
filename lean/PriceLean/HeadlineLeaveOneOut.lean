import PriceLean.LeaveOneOut
/-! # Headline: for leave-one-out, one law of the loss table and every value of the omitted covariance

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace PriceOfTable

/-- **For leave-one-out the law of the loss table says nothing about the omitted covariance.** There are `K ≥ 2` rows, and every row is a fold.
A row is a vector `z` of five numbers. The learner has no randomness and is symmetric in its training rows: the loss at `z` is
`z 0 + ∑ w 1 + z 2 (∏ w 2) (z 3 + ∑ w 4)`, where the sums and the product are over the training rows `w`. `e x k` is the loss at the row `k` of the
model that is trained on the other rows, `risk P x k` the risk of this model and `J` the loss minus the risk. Let `c₀ > -1` and `D₀ > 0`. There
are laws `P c` of a row, one for every `c` between `c₀` and `K - 1`, with the following properties. The loss table has the same law `T` for all
`c`. Every `J k` has the second moment `D₀` for all `c`. The omitted covariance, the sum of the covariances of `J` over pairs of different rows
divided by `K`, is `c D₀`, and the true variance `K E(Rhat - Rbar)²` is `(1 + c) D₀`. So the true variance can be any number above `0` and up to
`K D₀`, its greatest possible value, and nothing that is computed from the loss table and independent randomness has another law.
In the library: `map_lin_eq_of_ip_eq`, `mp_loo`, `loo_params`. -/
theorem leave_one_out_same_table (K : ℕ) (hK : 2 ≤ K) (loss : Multiset (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hloss : ∀ S z, loss S z = z 0 + (S.map fun w => w 1).sum + z 2 * (S.map fun w => w 2).prod * (z 3 + (S.map fun w => w 4).sum))
    (e : (Fin K → Fin 5 → ℝ) → Fin K → ℝ) (he : ∀ x k, e x k = loss ((univ.filter fun j => j ≠ k).val.map x) (x k))
    (risk : Measure (Fin 5 → ℝ) → (Fin K → Fin 5 → ℝ) → Fin K → ℝ)
    (hrisk : ∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun j => j ≠ k).val.map x) z ∂P)
    (J : Measure (Fin 5 → ℝ) → (Fin K → Fin 5 → ℝ) → Fin K → ℝ) (hJ : ∀ P x k, J P x k = e x k - risk P x k)
    (c₀ D₀ : ℝ) (hc₀ : -1 < c₀) (hD₀ : 0 < D₀) :
    Measurable e ∧ ∃ (T : Measure (Fin K → ℝ)) (P : ℝ → Measure (Fin 5 → ℝ)), ∀ c, c₀ ≤ c → c ≤ K - 1 →
      IsProbabilityMeasure (P c) ∧ (Measure.pi fun _ => P c).map e = T ∧
      (∀ (x : Fin K → Fin 5 → ℝ) (k : Fin K), Integrable (fun z => loss ((univ.filter fun j => j ≠ k).val.map x) z) (P c)) ∧
      (∀ k, MemLp (fun x => e x k) 2 (Measure.pi fun _ => P c)) ∧ (∀ k, MemLp (fun x => J (P c) x k) 2 (Measure.pi fun _ => P c)) ∧
      (∀ k, ∫ x, J (P c) x k ^ 2 ∂(Measure.pi fun _ => P c) = D₀) ∧
      (∑ k, ∑ l with l ≠ k, ∫ x, J (P c) x k * J (P c) x l ∂(Measure.pi fun _ => P c)) / K = c * D₀ ∧
      K * ∫ x, ((∑ k, e x k) / K - (∑ k, risk (P c) x k) / K) ^ 2 ∂(Measure.pi fun _ => P c) = (1 + c) * D₀ := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨r, H⟩ := loo_params hK hc₀ hD₀
  choose! t p q h using H
  -- the losses, the risks and the centred losses, written out
  have L : ∀ (x : Fin K → Fin 5 → ℝ) (k : Fin K) (z : Fin 5 → ℝ), loss ((univ.filter fun j => j ≠ k).val.map x) z
      = z 0 + ∑ j with j ≠ k, x j 1 + z 2 * (∏ j with j ≠ k, x j 2) * (z 3 + ∑ j with j ≠ k, x j 4) := fun x k z => by
    rw [hloss, Multiset.map_map, Multiset.map_map, Multiset.map_map]; rfl
  have R : ∀ c x k, risk (looPop (t c) r (p c) (q c)) x k = ∑ j with j ≠ k, x j 1 := fun c x k => by
    rw [hrisk]; simp only [L]; exact (loo_new _ _ _ _ _ _ _).2
  have J' : ∀ c x k, J (looPop (t c) r (p c) (q c)) x k
      = x k 0 + x k 2 * (∏ j with j ≠ k, x j 2) * (x k 3 + ∑ j with j ≠ k, x j 4) := fun c x k => by
    rw [hJ, he, L, R]; ring
  have me : Measurable e := Measurable.of_eval fun k => by simp only [he, L]; fun_prop
  have mJ : ∀ c, Measurable (J (looPop (t c) r (p c) (q c))) := fun c => Measurable.of_eval fun k => by simp only [J']; fun_prop
  -- given the signs, both are linear forms in the normal numbers
  have sg : ∀ (s : Fin K → ℝ) (k : Fin K), s k * ∏ j with j ≠ k, s j = ∏ j, s j := fun s k => by
    rw [Finset.filter_ne' univ k, Finset.mul_prod_erase univ s (mem_univ k)]
  have Pe := fun c => mp_of_lin (t := t c) (r := r) (p := p c) (q := q c) (r' := r) me fun ω k => by
    rw [he, L, lin_looCoef, ← sg ω.2 k]; rfl
  have PJ := fun c => mp_of_lin (t := t c) (r := r) (p := p c) (q := q c) (r' := 0) (mJ c) fun ω k => by
    rw [J', lin_looCoef, ← sg ω.2 k]; simp only [zero_mul, sum_const_zero, add_zero]; rfl
  have G : ∀ c, c₀ ≤ c → c ≤ K - 1 → ∀ k l : Fin K, ip (looCoef (t c) r (p c) (q c) 1 k) (looCoef (t c) r (p c) (q c) 1 l)
      = if k = l then D₀ + (K - 1) * r ^ 2 else D₀ + (K - 2) * r ^ 2 := fun c h1 h2 k l => by
    obtain ⟨a1, a2, a3⟩ := h c h1 h2
    rw [ip_looCoef _ _ _ _ (Or.inl rfl)]
    split_ifs
    · linear_combination a1
    · linear_combination a2 + a3
  have pair : ∀ c, c₀ ≤ c → c ≤ K - 1 → ∀ k l, ∫ x, J (looPop (t c) r (p c) (q c)) x k * J (looPop (t c) r (p c) (q c)) x l
      ∂(Measure.pi fun _ => looPop (t c) r (p c) (q c)) = if k = l then D₀ else c / (K - 1) * D₀ := fun c h1 h2 k l => by
    obtain ⟨a1, a2, -⟩ := h c h1 h2
    refine (Ladder.mp_integral (f := fun y : Fin K → ℝ => y k * y l) (PJ c)
      ((measurable_pi_apply k).mul (measurable_pi_apply l)).aestronglyMeasurable).trans (((law_lin _).2.2 k l).trans ?_)
    rw [ip_looCoef _ _ _ _ (Or.inl rfl)]
    split_ifs
    · linear_combination a1
    · linear_combination a2
  refine ⟨me, (gaussCoord (Fin K) (Fin 2)).map fun γ k => lin (looCoef (t (K - 1)) r (p (K - 1)) (q (K - 1)) 1 k) γ,
    fun c => looPop (t c) r (p c) (q c), fun c h1 h2 => ?_⟩
  have sJ : ∀ k, MemLp (fun x => J (looPop (t c) r (p c) (q c)) x k) 2 (Measure.pi fun _ => looPop (t c) r (p c) (q c)) := fun k =>
    ((law_lin _).1 k).comp_measurePreserving (PJ c)
  refine ⟨inferInstance, ?_, fun x k => ?_, fun k => ((law_lin _).1 k).comp_measurePreserving (Pe c), sJ, fun k => ?_, ?_, ?_⟩
  · exact (Pe c).map_eq.trans (map_lin_eq_of_ip_eq _ _ fun k l => by rw [G c h1 h2, G (K - 1) (h1.trans h2) le_rfl])
  · simp only [L]; exact (loo_new _ _ _ _ _ _ _).1
  · simp only [sq]; rw [pair c h1 h2, ite_eq_left rfl]
  · have off : ∀ k : Fin K, ∑ l with l ≠ k, (if k = l then D₀ else c / (K - 1) * D₀) = c * D₀ := fun k => by
      have a : ∀ l ∈ univ.filter fun l => l ≠ k, (if k = l then D₀ else c / (K - 1) * D₀) = c / (K - 1) * D₀ := fun l hl =>
        ite_eq_right fun a : k = l => (Finset.mem_filter.1 hl).2 a.symm
      rw [Finset.sum_congr rfl a, Finset.sum_const, nsmul_eq_mul, Finset.filter_ne' univ k, Finset.card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
    simp only [pair c h1 h2, off, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have dev : ∀ x, (∑ k, e x k) / K - (∑ k, risk (looPop (t c) r (p c) (q c)) x k) / K
        = (∑ k, J (looPop (t c) r (p c) (q c)) x k) / K := fun x => by
      simp only [hJ]; rw [Finset.sum_sub_distrib, sub_div]
    have zJ : ∀ k, ∫ x, J (looPop (t c) r (p c) (q c)) x k ∂(Measure.pi fun _ => looPop (t c) r (p c) (q c)) = 0 := fun k =>
      (Ladder.mp_integral (f := fun y : Fin K → ℝ => y k) (PJ c) (measurable_pi_apply k).aestronglyMeasurable).trans ((law_lin _).2.1 k)
    have V := var_mean_of_pairs (by omega) (J := fun k x => J (looPop (t c) r (p c) (q c)) x k) sJ zJ (pair c h1 h2)
    have z : ∫ x, (∑ k, J (looPop (t c) r (p c) (q c)) x k) / K ∂(Measure.pi fun _ => looPop (t c) r (p c) (q c)) = 0 := by
      rw [integral_div, integral_finsetSum _ fun k _ => (sJ k).integrable one_le_two, Finset.sum_eq_zero fun k _ => zJ k, zero_div]
    rw [variance_of_integral_eq_zero (by fun_prop) z] at V
    simp only [dev]
    refine V.trans ?_
    field_simp

end PriceOfTable
