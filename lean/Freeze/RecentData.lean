import Freeze.Mix
import Freeze.VaryingTerms
import Freeze.Perturb
/-! # Models that depend on few data points

If the model of each fold is within `D₁ / n` of a model that depends on the points of a small preset set `S` only, then,
given the points of `S`, the held-out losses at the other points are independent. The statistic and the average of the
within-fold sample variances are then close to a studentized sum of independent terms. -/

open MeasureTheory ProbabilityTheory Finset CVNet Freeze.VaryingTerms

namespace Freeze
universe u

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- `h x k` approximates the model of fold `k`; it depends on the points of `S` only. -/
structure Recent (P : Measure Z) (F : Fitted Z K b) (S : Finset (Pt K b)) (h : (Pt K b → Z) → Fin K → Z → ℝ)
    (A₀ c₀ D₁ : ℝ) : Prop where
  nonneg : 0 ≤ A₀
  D_nonneg : 0 ≤ D₁
  bddF : ∀ x k ζ, |F.f x k ζ| ≤ A₀
  bddh : ∀ x k ζ, |h x k ζ| ≤ A₀
  meas : ∀ x k, Measurable (h x k)
  free : ∀ x x', (∀ p ∈ S, x p = x' p) → h x = h x'
  close : ∀ x k ζ, |F.f x k ζ - h x k ζ| ≤ D₁ / ((K : ℝ) * b)
  var : ∀ x k, c₀ ≤ ∫ ζ, (h x k ζ - ∫ ζ', h x k ζ' ∂P) ^ 2 ∂P

/-- The centred loss of the approximating model at the points outside `S`. -/
noncomputable def resid (P : Measure Z) (S : Finset (Pt K b)) (h : Fin K → Z → ℝ) (p : Pt K b) (ζ : Z) : ℝ :=
  if p ∈ S then 0 else h p.1 ζ - ∫ ζ', h p.1 ζ' ∂P

section
variable {P : Measure Z} [IsProbabilityMeasure P] {F : Fitted Z K b} {S : Finset (Pt K b)}
  {h : (Pt K b → Z) → Fin K → Z → ℝ} {A₀ c₀ D₁ : ℝ}

theorem abs_integral_le_bound {g : Z → ℝ} {M : ℝ} (hg : ∀ ζ, |g ζ| ≤ M) : |∫ ζ, g ζ ∂P| ≤ M := by
  have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := M) (f := g)
    (ae_of_all _ fun ζ => by rw [Real.norm_eq_abs]; exact hg ζ)
  simpa using h1

omit [IsProbabilityMeasure P] in
theorem Recent.bm (H : Recent P F S h A₀ c₀ D₁) (x : Pt K b → Z) (k : Fin K) : BM (h x k) := ⟨H.meas x k, A₀, H.bddh x k⟩

theorem Recent.resid_facts (H : Recent P F S h A₀ c₀ D₁) (x : Pt K b → Z) (p : Pt K b) :
    Measurable (resid P S (h x) p) ∧ (∀ ζ, |resid P S (h x) p ζ| ≤ 2 * A₀) ∧ ∫ ζ, resid P S (h x) p ζ ∂P = 0 := by
  by_cases hp : p ∈ S
  · have e : resid P S (h x) p = fun _ => 0 := by funext ζ; exact ite_eq_left hp
    rw [e]
    exact ⟨measurable_const, fun ζ => by simpa using H.nonneg, by simp⟩
  · have e : resid P S (h x) p = fun ζ => h x p.1 ζ - ∫ ζ', h x p.1 ζ' ∂P := by funext ζ; exact ite_eq_right hp
    rw [e]
    refine ⟨(H.meas x p.1).sub measurable_const, fun ζ => (abs_sub _ _).trans ?_, ?_⟩
    · linarith [H.bddh x p.1 ζ, abs_integral_le_bound (P := P) (H.bddh x p.1)]
    · rw [integral_sub (H.bm x p.1).integrable (integrable_const _)]; simp

theorem card_pt : ((Fintype.card (Pt K b) : ℕ) : ℝ) = (K : ℝ) * b := by
  simp [Pt, Fintype.card_prod]

/-- The statistic is close to the normalised sum of independent terms. -/
theorem Recent.abs_stat_sub_le (H : Recent P F S h A₀ c₀ D₁) (hn : 0 < (K : ℝ) * b) (x y : Pt K b → Z) :
    |F.stat P (mix S x y) - tot (resid P S (h x)) y| ≤ (2 * D₁ + 2 * A₀ * S.card) / √((K : ℝ) * b) := by
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.mul_self_sqrt hn.le
  have hK : (K : ℝ) ≠ 0 := fun h => by simp [h] at hn
  have hb : (b : ℝ) ≠ 0 := fun h => by simp [h] at hn
  set w := mix S x y with hw
  have hwx : h w = h x := H.free w x fun p hp => mix_mem x y hp
  have e1 : F.stat P w = (∑ p : Pt K b, (F.f w p.1 (w p) - ∫ ζ, F.f w p.1 ζ ∂P)) / √((K : ℝ) * b) := by
    have e2 : ∑ p : Pt K b, ∫ ζ, F.f w p.1 ζ ∂P = b * ∑ k : Fin K, ∫ ζ, F.f w k ζ ∂P := by
      rw [Fintype.sum_prod_type (γ := ℝ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    unfold Fitted.stat
    rw [Finset.sum_sub_distrib, e2, eq_div_iff hs.ne', mul_right_comm, hs2]
    field_simp
  unfold tot
  rw [e1, card_pt, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have h1 : ∀ p : Pt K b, |(F.f w p.1 (w p) - ∫ ζ, F.f w p.1 ζ ∂P) - resid P S (h x) p (y p)|
      ≤ 2 * (D₁ / ((K : ℝ) * b)) + (if p ∈ S then 2 * A₀ else 0) := by
    intro p
    have hD : 0 ≤ D₁ / ((K : ℝ) * b) := div_nonneg H.D_nonneg hn.le
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp]
      have e3 : resid P S (h x) p (y p) = 0 := ite_eq_left hp
      rw [e3, sub_zero]
      refine (abs_sub _ _).trans ?_
      linarith [H.bddF w p.1 (w p), abs_integral_le_bound (P := P) (H.bddF w p.1)]
    · rw [ite_eq_right hp, add_zero]
      have e3 : resid P S (h x) p (y p) = h w p.1 (w p) - ∫ ζ, h w p.1 ζ ∂P := by
        rw [hwx, show w p = y p from mix_not_mem x y hp]; exact ite_eq_right hp
      have bF : BM (F.f w p.1) := ⟨(F.meas p.1).comp (measurable_const.prodMk measurable_id), A₀, H.bddF w p.1⟩
      have e4 : (F.f w p.1 (w p) - ∫ ζ, F.f w p.1 ζ ∂P) - (h w p.1 (w p) - ∫ ζ, h w p.1 ζ ∂P)
          = (F.f w p.1 (w p) - h w p.1 (w p)) - ∫ ζ, (F.f w p.1 ζ - h w p.1 ζ) ∂P := by
        rw [integral_sub bF.integrable (H.bm w p.1).integrable]; ring
      rw [e3, e4]
      refine (abs_sub _ _).trans ?_
      linarith [H.close w p.1 (w p), abs_integral_le_bound (P := P) (H.close w p.1)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pt, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The average of the within-fold sample variances is close to the mean of the squares. -/
theorem Recent.abs_Dhat_sub_le (H : Recent P F S h A₀ c₀ D₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (x y : Pt K b → Z) {t : ℝ}
    (ht : ∀ k : Fin K, |∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))| ≤ t) :
    |F.Dhat (mix S x y) - msq (resid P S (h x)) y|
      ≤ (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5 * S.card)) / ((K : ℝ) * b) + 4 * K ^ 2 * t ^ 2 / ((K : ℝ) * b) ^ 2 := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hK0 : (0 : ℝ) < K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hb0 : (0 : ℝ) < b := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set w := mix S x y with hw
  have hwx : h w = h x := H.free w x fun p hp => mix_mem x y hp
  set J : Fin K → Finset (Fin b) := fun k => univ.filter fun i => (k, i) ∈ S with hJ
  have hJs : ∑ k, (((J k).card : ℕ) : ℝ) = S.card := by
    have h1 : ∑ k, (J k).card = S.card := by
      calc ∑ k, (J k).card = ∑ k : Fin K, ∑ i : Fin b, (if (k, i) ∈ S then 1 else 0) := by simp only [hJ, Finset.card_filter]
        _ = ∑ p : Pt K b, (if p ∈ S then 1 else 0) := (Fintype.sum_prod_type (fun p : Pt K b => if p ∈ S then 1 else 0)).symm
        _ = S.card := by rw [← Finset.card_filter]; simp
    exact_mod_cast h1
  set sv : (Fin b → ℝ) → ℝ := fun u => (∑ i, (u i - (∑ v, u v) / b) ^ 2) / ((b : ℝ) - 1) with hsv
  have h1 : ∀ k : Fin K, |sv (fun i => F.f w k (w (k, i))) - (∑ i, resid P S (h x) (k, i) (y (k, i)) ^ 2) / b|
      ≤ 16 * A₀ * (D₁ / ((K : ℝ) * b)) + ((2 * A₀) ^ 2 * (2 + 5 * (J k).card) / b + 4 * t ^ 2 / (b : ℝ) ^ 2) := by
    intro k
    have a1 : |sv (fun i => F.f w k (w (k, i))) - sv (fun i => h w k (w (k, i)))| ≤ 16 * A₀ * (D₁ / ((K : ℝ) * b)) :=
      abs_sampleVar_sub_le hb H.nonneg (div_nonneg H.D_nonneg hn.le) (fun i => H.bddF w k _) (fun i => H.bddh w k _)
        (fun i => H.close w k _)
    set μ := ∫ ζ, h x k ζ ∂P with hμ
    have a2 : sv (fun i => h w k (w (k, i))) = sv (fun i => h x k (w (k, i)) - μ) := by
      simp only [hsv, hwx]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have a3 := abs_sampleVar_sub_meanSq_le hb (J k) (g := fun i => h x k (w (k, i)) - μ)
      (f := fun i => resid P S (h x) (k, i) (y (k, i))) (A := 2 * A₀) (t := t)
      (fun i => (abs_sub _ _).trans (by linarith [H.bddh x k (w (k, i)), abs_integral_le_bound (P := P) (H.bddh x k)]))
      (fun i => by
        by_cases hi : (k, i) ∈ S
        · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]; exact ite_eq_left hi
        · rw [ite_eq_right (show i ∉ J k from fun hi' => hi (Finset.mem_filter.mp hi').2),
            show w (k, i) = y (k, i) from mix_not_mem x y hi]
          exact ite_eq_right hi) (ht k)
    have e : sv (fun i => F.f w k (w (k, i))) - (∑ i, resid P S (h x) (k, i) (y (k, i)) ^ 2) / b
        = (sv (fun i => F.f w k (w (k, i))) - sv (fun i => h w k (w (k, i))))
          + (sv (fun i => h x k (w (k, i)) - μ) - (∑ i, resid P S (h x) (k, i) (y (k, i)) ^ 2) / b) := by rw [a2]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add a1 a3)
  have e2 : F.Dhat w - msq (resid P S (h x)) y
      = (∑ k : Fin K, (sv (fun i => F.f w k (w (k, i))) - (∑ i, resid P S (h x) (k, i) (y (k, i)) ^ 2) / b)) / K := by
    unfold Fitted.Dhat msq
    rw [card_pt, Fintype.sum_prod_type (γ := ℝ), Finset.sum_sub_distrib, sub_div]
    congr 1
    rw [← Finset.sum_div, div_div, mul_comm (b : ℝ)]
  rw [e2, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_))
  have e3 : ∑ k : Fin K, (16 * A₀ * (D₁ / ((K : ℝ) * b)) + ((2 * A₀) ^ 2 * (2 + 5 * (J k).card) / b + 4 * t ^ 2 / (b : ℝ) ^ 2))
      = K * (16 * A₀ * (D₁ / ((K : ℝ) * b)) + 4 * t ^ 2 / (b : ℝ) ^ 2)
        + (2 * A₀) ^ 2 / b * (2 * K + 5 * ∑ k, (((J k).card : ℕ) : ℝ)) := by
    have e4 : ∀ k : Fin K, 16 * A₀ * (D₁ / ((K : ℝ) * b)) + ((2 * A₀) ^ 2 * (2 + 5 * (J k).card) / b + 4 * t ^ 2 / (b : ℝ) ^ 2)
        = (16 * A₀ * (D₁ / ((K : ℝ) * b)) + 4 * t ^ 2 / (b : ℝ) ^ 2 + (2 * A₀) ^ 2 / b * 2)
          + (2 * A₀) ^ 2 / b * 5 * (((J k).card : ℕ) : ℝ) := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => e4 k, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e3, hJs]
  field_simp
  ring

end

end Freeze
