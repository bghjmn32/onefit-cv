import CVNet.AnyLearner.Main
import CVNet.Unbounded.TruncationError
/-! # Contractive training steps with preset batches: the part of the variance between folds is `O(1 / n)`

`StepRule` is training with preset batches and a preset starting value: `step k t S x θ` is step `t` of fold `k`
from the parameters `θ` when the gradient terms of the examples in `S` are kept. Masking the examples of `M` means
that `batch k t \ M` is used instead of `batch k t`; the number of steps and the denominators do not change.

If every step maps a set `Θ₀` into itself and contracts distances by a factor `ϱ < 1`, and masking one example of a
batch moves that step by at most `a / |batch|`, the changes of the trained parameters caused by masking one training
example at a time sum to at most `a / (1 - ϱ)`, for every number of steps and every batch size. The sum over the
pairs of points in different folds that forms `C_n` is then at most a constant divided by `n`. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u v

/-- A table whose row `p` is dominated by weights `W p.1` with sum at most `S` has a small two-way product sum. -/
theorem abs_Qform_le_of_budget {K b : ℕ} (hn : 0 < (K : ℝ) * b) {T : Pt K b → Pt K b → ℝ} {W : Fin K → Pt K b → ℝ}
    {S : ℝ} (hW : ∀ k q, 0 ≤ W k q) (hS : ∀ k, ∑ q, W k q ≤ S)
    (hT : ∀ p q : Pt K b, p.1 ≠ q.1 → |T p q| ≤ W p.1 q) : |Qform T| ≤ K * S ^ 2 / ((K : ℝ) * b) := by
  unfold Qform
  rw [abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h1 : |∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else T p q * T q p|
      ≤ ∑ p : Pt K b, ∑ q : Pt K b, W p.1 q * W q.1 p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, abs_zero]; exact mul_nonneg (hW _ _) (hW _ _)
    · rw [ite_eq_right h, abs_mul]
      exact mul_le_mul (hT p q h) (hT q p (Ne.symm h)) (abs_nonneg _) (hW _ _)
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  have h2 : ∀ k : Fin K, ∑ i : Fin b, ∑ q : Pt K b, W k q * W q.1 (k, i) ≤ S ^ 2 := by
    intro k
    have hS0 : 0 ≤ S := (Finset.sum_nonneg fun q _ => hW k q).trans (hS k)
    rw [Finset.sum_comm]
    have h3 : ∀ q ∈ (univ : Finset (Pt K b)), ∑ i : Fin b, W k q * W q.1 (k, i) ≤ W k q * S := by
      intro q _
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hS q.1)) (hW k q)
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun l : Fin K => ∑ i : Fin b, W q.1 (l, i))
        (fun l _ => Finset.sum_nonneg fun i _ => hW _ _) (Finset.mem_univ k)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_mul, sq]
    exact mul_le_mul_of_nonneg_right (hS k) hS0
  refine (Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
  simp

/-- Centring inside the folds at most doubles the weights. -/
theorem abs_center_le_budget {K b : ℕ} (hb : 2 ≤ b) {T : Pt K b → Pt K b → ℝ} {W : Fin K → Pt K b → ℝ}
    (hT : ∀ p q : Pt K b, p.1 ≠ q.1 → |T p q| ≤ W p.1 q) (p q : Pt K b) (hpq : p.1 ≠ q.1) :
    |center T p q| ≤ 2 * W p.1 q := by
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have h1 : |∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), T (p.1, u) q| ≤ ((b : ℝ) - 1) * W p.1 q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (W p.1 q) fun u _ => hT (p.1, u) q hpq).trans
      (le_of_eq ?_))
    rw [nsmul_eq_mul, Finset.filter_ne' univ p.2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  unfold center
  have h2 : |(∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), T (p.1, u) q) / ((b : ℝ) - 1)| ≤ W p.1 q := by
    rw [abs_div, abs_of_pos hb1, div_le_iff₀ hb1]
    exact h1.trans (le_of_eq (mul_comm _ _))
  refine (abs_sub _ _).trans ?_
  have := hT p q hpq
  linarith

/-- Training with preset batches and a preset starting value, and a score. `step k t S x θ`: step `t` of fold `k`
from the parameters `θ` when the gradient terms of the examples in `S` are kept. -/
structure StepRule (Z : Type u) (Θ : Type v) [MeasurableSpace Z] [MeasurableSpace Θ] (K b : ℕ) where
  /-- starting value of each fold, preset -/
  init : Fin K → Θ
  /-- batches, preset -/
  batch : Fin K → ℕ → Finset (Pt K b)
  /-- fold `k` is trained on points outside fold `k` -/
  outside : ∀ k t, ∀ p ∈ batch k t, p.1 ≠ k
  step : Fin K → ℕ → Finset (Pt K b) → (Pt K b → Z) → Θ → Θ
  /-- a step reads the kept examples only -/
  reads : ∀ k t S x x', (∀ p ∈ S, x p = x' p) → step k t S x = step k t S x'
  meas_step : ∀ k t S, Measurable fun q : (Pt K b → Z) × Θ => step k t S q.1 q.2
  score : Θ → Z → ℝ
  meas_score : Measurable fun q : Θ × Z => score q.1 q.2

namespace StepRule
variable {Z : Type u} {Θ : Type v} [MeasurableSpace Z] [MeasurableSpace Θ] {K b : ℕ} (R : StepRule Z Θ K b)

/-- Parameters of fold `k` after `t` steps, with the examples of `M` masked. -/
def path (x : Pt K b → Z) (k : Fin K) (M : Finset (Pt K b)) : ℕ → Θ
  | 0 => R.init k
  | t + 1 => R.step k t (R.batch k t \ M) x (path x k M t)

theorem path_congr {k : Fin K} {M M' : Finset (Pt K b)} {x x' : Pt K b → Z}
    (hM : ∀ p : Pt K b, p.1 ≠ k → (p ∈ M ↔ p ∈ M')) (hx : ∀ p : Pt K b, p.1 ≠ k → p ∉ M → x p = x' p) (t : ℕ) :
    R.path x k M t = R.path x' k M' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : R.batch k t \ M = R.batch k t \ M' := by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hM p (R.outside k t p h1)).mpr h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hM p (R.outside k t p h1)).mp h)⟩
    show R.step k t (R.batch k t \ M) x (R.path x k M t) = R.step k t (R.batch k t \ M') x' (R.path x' k M' t)
    rw [ih, ← e, R.reads k t (R.batch k t \ M) x x' fun p hp => ?_]
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    exact hx p (R.outside k t p h1) h2

theorem measurable_path (k : Fin K) (M : Finset (Pt K b)) (t : ℕ) : Measurable fun x => R.path x k M t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (R.meas_step k t _).comp (measurable_id.prodMk ih)

/-- The `K`-fold procedure: scores of the parameters after `T` steps. Only deletions of at most one training point
enter the variance and its estimates; for larger sets the entry is set to zero. -/
noncomputable def toCV (T : ℕ) : CVArray Z K b where
  φ x k M ζ := if (M.filter fun p => p.1 ≠ k).card ≤ 1 then R.score (R.path x k M T) ζ else 0
  reads k M M' x x' hM hx := by
    have e : (M.filter fun p => p.1 ≠ k) = M'.filter fun p => p.1 ≠ k := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hM p h2).mp h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hM p h2).mpr h1, h2⟩
    funext ζ
    simp only [e, R.path_congr hM hx T]
  meas k M := by
    by_cases h : (M.filter fun p => p.1 ≠ k).card ≤ 1
    · simp only [h, ite_true]
      exact R.meas_score.comp (((R.measurable_path k M T).comp measurable_fst).prodMk measurable_snd)
    · simp only [h, ite_false]
      exact measurable_const

theorem toCV_phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) {M : Finset (Pt K b)} (hM : M.card ≤ 1) (ζ : Z) :
    (R.toCV T).φ x k M ζ = R.score (R.path x k M T) ζ := by
  show (if (M.filter fun p => p.1 ≠ k).card ≤ 1 then _ else _) = _
  rw [ite_eq_left ((Finset.card_filter_le _ _).trans hM)]

end StepRule

/-- The conditions on the steps: a set `Θ₀` that contains the starting values is mapped into itself, distances are
contracted by `ϱ`, also with one example masked; masking one example of a batch moves the step by at most
`a / |batch|`; on `Θ₀` the score is bounded by `A₀` and Lipschitz with constant `Λ`. -/
structure Contractive {Z : Type u} {Θ : Type v} [MeasurableSpace Z] [MeasurableSpace Θ] [PseudoMetricSpace Θ] {K b : ℕ}
    (R : StepRule Z Θ K b) (T : ℕ) (Θ₀ : Set Θ) (ϱ a Λ A₀ : ℝ) : Prop where
  rate_nonneg : 0 ≤ ϱ
  rate_lt : ϱ < 1
  a_nonneg : 0 ≤ a
  init_mem : ∀ k, R.init k ∈ Θ₀
  maps : ∀ k, ∀ t < T, ∀ x M, M.card ≤ 1 → ∀ θ ∈ Θ₀, R.step k t (R.batch k t \ M) x θ ∈ Θ₀
  contracts : ∀ k, ∀ t < T, ∀ x M, M.card ≤ 1 → ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀,
    dist (R.step k t (R.batch k t \ M) x θ) (R.step k t (R.batch k t \ M) x θ') ≤ ϱ * dist θ θ'
  mask : ∀ k, ∀ t < T, ∀ x, ∀ j ∈ R.batch k t, ∀ θ ∈ Θ₀,
    dist (R.step k t (R.batch k t) x θ) (R.step k t (R.batch k t \ {j}) x θ) ≤ a / (R.batch k t).card
  score_bdd : ∀ θ ∈ Θ₀, ∀ ζ, |R.score θ ζ| ≤ A₀
  Lam_nonneg : 0 ≤ Λ
  score_lip : ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, ∀ ζ, |R.score θ ζ - R.score θ' ζ| ≤ Λ * dist θ θ'

namespace Contractive
variable {Z : Type u} {Θ : Type v} [MeasurableSpace Z] [MeasurableSpace Θ] [PseudoMetricSpace Θ] {K b : ℕ}
  {R : StepRule Z Θ K b} {T : ℕ} {Θ₀ : Set Θ} {ϱ a Λ A₀ : ℝ} (H : Contractive R T Θ₀ ϱ a Λ A₀)
include H

theorem path_mem (x : Pt K b → Z) (k : Fin K) {M : Finset (Pt K b)} (hM : M.card ≤ 1) :
    ∀ t ≤ T, R.path x k M t ∈ Θ₀ := by
  intro t
  induction t with
  | zero => intro _; exact H.init_mem k
  | succ t ih => intro ht; exact H.maps k t (by omega) x M hM _ (ih (by omega))

/-- **The effects of masking one training example at a time sum to at most `a / (1 - ϱ)`**, for every number of
steps and every batch size. -/
theorem sum_dist_path_le (x : Pt K b → Z) (k : Fin K) :
    ∀ t ≤ T, ∑ j, dist (R.path x k ∅ t) (R.path x k {j} t) ≤ a / (1 - ϱ) := by
  have h1 : 0 < 1 - ϱ := by linarith [H.rate_lt]
  have h0 : 0 ≤ a / (1 - ϱ) := div_nonneg H.a_nonneg h1.le
  intro t
  induction t with
  | zero =>
    intro _
    simp only [StepRule.path, dist_self, Finset.sum_const_zero]
    exact h0
  | succ t ih =>
    intro ht
    have ht' : t < T := by omega
    have hrec : ∀ j ∈ (univ : Finset (Pt K b)), dist (R.path x k ∅ (t + 1)) (R.path x k {j} (t + 1))
        ≤ (if j ∈ R.batch k t then a / (R.batch k t).card else 0) + ϱ * dist (R.path x k ∅ t) (R.path x k {j} t) := by
      intro j _
      have m1 := H.path_mem x k (M := ∅) (by simp) t ht'.le
      have m2 := H.path_mem x k (M := {j}) (by simp) t ht'.le
      have e0 : R.path x k ∅ (t + 1) = R.step k t (R.batch k t) x (R.path x k ∅ t) := by
        show R.step k t (R.batch k t \ ∅) x _ = _
        rw [Finset.sdiff_empty]
      have e1 : R.path x k {j} (t + 1) = R.step k t (R.batch k t \ {j}) x (R.path x k {j} t) := rfl
      rw [e0, e1]
      refine (dist_triangle _ (R.step k t (R.batch k t \ {j}) x (R.path x k ∅ t)) _).trans (add_le_add ?_ ?_)
      · by_cases hj : j ∈ R.batch k t
        · rw [ite_eq_left hj]; exact H.mask k t ht' x j hj _ m1
        · rw [ite_eq_right hj, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hj, dist_self]
      · exact H.contracts k t ht' x {j} (by simp) _ m1 _ m2
    refine (Finset.sum_le_sum hrec).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ((univ.filter fun j => j ∈ R.batch k t).card : ℝ) * (a / (R.batch k t).card) ≤ a := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rcases (R.batch k t).eq_empty_or_nonempty with h3 | h3
      · rw [h3]; simpa using H.a_nonneg
      · have : ((R.batch k t).card : ℝ) ≠ 0 := by exact_mod_cast h3.card_pos.ne'
        exact le_of_eq (by field_simp)
    have h3 := mul_le_mul_of_nonneg_left (ih (by omega)) H.rate_nonneg
    have h4 : a + ϱ * (a / (1 - ϱ)) = a / (1 - ϱ) := by field_simp; ring
    linarith

/-- The losses of the `K`-fold procedure are bounded. -/
theorem abs_phi_le (hA : 0 ≤ A₀) (x : Pt K b → Z) (k : Fin K) (M : Finset (Pt K b)) (ζ : Z) :
    |(R.toCV T).φ x k M ζ| ≤ A₀ := by
  show |if (M.filter fun p => p.1 ≠ k).card ≤ 1 then R.score (R.path x k M T) ζ else 0| ≤ A₀
  by_cases h : (M.filter fun p => p.1 ≠ k).card ≤ 1
  · rw [ite_eq_left h]
    have e : R.path x k M T = R.path x k (M.filter fun p => p.1 ≠ k) T :=
      R.path_congr (fun p hp => by simp [hp]) (fun _ _ _ => rfl) T
    rw [e]
    exact H.score_bdd _ (H.path_mem x k h T le_rfl) ζ
  · rw [ite_eq_right h, abs_zero]; exact hA

/-- The weights that dominate the deletion table. -/
theorem abs_phi_sub_le (x : Pt K b → Z) (k : Fin K) (q : Pt K b) (ζ : Z) :
    |(R.toCV T).φ x k ∅ ζ - (R.toCV T).φ x k {q} ζ| ≤ Λ * dist (R.path x k ∅ T) (R.path x k {q} T) := by
  rw [R.toCV_phi T x k (by simp), R.toCV_phi T x k (by simp)]
  exact H.score_lip _ (H.path_mem x k (by simp) T le_rfl) _ (H.path_mem x k (by simp) T le_rfl) ζ

theorem budget (x : Pt K b → Z) (k : Fin K) :
    ∑ q, Λ * dist (R.path x k ∅ T) (R.path x k {q} T) ≤ Λ * a / (1 - ϱ) := by
  rw [← Finset.mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (H.sum_dist_path_le x k T le_rfl) H.Lam_nonneg

/-- `|Q(d)| ≤ K S² / n` with `S = Λ a / (1 - ϱ)`, for every sample. -/
theorem abs_Qform_delTable_le (hn : 0 < (K : ℝ) * b) (x : Pt K b → Z) :
    |Qform ((R.toCV T).delTable x)| ≤ K * (Λ * a / (1 - ϱ)) ^ 2 / ((K : ℝ) * b) := by
  refine abs_Qform_le_of_budget hn (W := fun k q => Λ * dist (R.path x k ∅ T) (R.path x k {q} T))
    (fun k q => mul_nonneg H.Lam_nonneg dist_nonneg) (H.budget x) fun p q hpq => ?_
  unfold CVArray.delTable
  rw [ite_eq_right hpq]
  exact H.abs_phi_sub_le x p.1 q (x p)

/-- `|Q(P_b d)| ≤ 4 K S² / n`, for every sample. -/
theorem abs_Qform_center_le (hn : 0 < (K : ℝ) * b) (hb : 2 ≤ b) (x : Pt K b → Z) :
    |Qform (center ((R.toCV T).delTable x))| ≤ 4 * K * (Λ * a / (1 - ϱ)) ^ 2 / ((K : ℝ) * b) := by
  have h := abs_Qform_le_of_budget hn (T := center ((R.toCV T).delTable x))
    (W := fun k q => 2 * (Λ * dist (R.path x k ∅ T) (R.path x k {q} T))) (S := 2 * (Λ * a / (1 - ϱ)))
    (fun k q => mul_nonneg zero_le_two (mul_nonneg H.Lam_nonneg dist_nonneg))
    (fun k => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (H.budget x k) zero_le_two)
    (abs_center_le_budget (T := (R.toCV T).delTable x)
      (W := fun k q => Λ * dist (R.path x k ∅ T) (R.path x k {q} T)) hb fun p q hpq => by
      unfold CVArray.delTable
      rw [ite_eq_right hpq]
      exact H.abs_phi_sub_le x p.1 q (x p))
  refine h.trans (le_of_eq ?_)
  ring

/-- **`C_n = O(1 / n)` for contractive steps**: `|C_n| ≤ 4 K (Λ a / (1 - ϱ))² / n`, for every number of steps. -/
theorem abs_Cn_le (P : Measure Z) [IsProbabilityMeasure P] (hn : 0 < (K : ℝ) * b) (hA : 0 ≤ A₀) :
    |(R.toCV T).Cn P| ≤ 4 * K * (Λ * a / (1 - ϱ)) ^ 2 / ((K : ℝ) * b) := by
  set A := R.toCV T with hAd
  have hbd := H.abs_phi_le hA
  have hx : ∀ x, |Qform (A.Delta P x)| ≤ 4 * K * (Λ * a / (1 - ϱ)) ^ 2 / ((K : ℝ) * b) := by
    intro x
    have h := abs_Qform_le_of_budget hn (T := A.Delta P x)
      (W := fun k q => 2 * (Λ * dist (R.path x k ∅ T) (R.path x k {q} T))) (S := 2 * (Λ * a / (1 - ϱ)))
      (fun k q => mul_nonneg zero_le_two (mul_nonneg H.Lam_nonneg dist_nonneg))
      (fun k => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (H.budget x k) zero_le_two) ?_
    · refine h.trans (le_of_eq ?_); ring
    · intro p q hpq
      unfold CVArray.Delta
      rw [ite_eq_right hpq]
      have h0 := integral_sub (μ := P) (A.bm_phi hbd x p.1 ∅).integrable (A.bm_phi hbd x p.1 {q}).integrable
      have e : A.dJ P x p q ∅ = (A.φ x p.1 ∅ (x p) - A.φ x p.1 {q} (x p))
          - ∫ ζ, (A.φ x p.1 ∅ ζ - A.φ x p.1 {q} ζ) ∂P := by
        rw [h0]
        show (A.loss x p ∅ - A.risk P x p.1 ∅) - (A.loss x p {q} - A.risk P x p.1 {q}) = _
        unfold CVArray.risk CVArray.loss; ring
      have h2 : |∫ ζ, (A.φ x p.1 ∅ ζ - A.φ x p.1 {q} ζ) ∂P| ≤ Λ * dist (R.path x p.1 ∅ T) (R.path x p.1 {q} T) := by
        have h3 := norm_integral_le_of_norm_le_const (μ := P)
          (C := Λ * dist (R.path x p.1 ∅ T) (R.path x p.1 {q} T))
          (f := fun ζ => A.φ x p.1 ∅ ζ - A.φ x p.1 {q} ζ)
          (ae_of_all _ fun ζ => by rw [Real.norm_eq_abs]; exact H.abs_phi_sub_le x p.1 q ζ)
        simpa using h3
      rw [e]
      refine (abs_sub _ _).trans ?_
      have h4 := H.abs_phi_sub_le x p.1 q (x p)
      linarith
  have h := norm_integral_le_of_norm_le_const (μ := sampleLaw K b P)
    (C := 4 * K * (Λ * a / (1 - ϱ)) ^ 2 / ((K : ℝ) * b)) (f := fun x => Qform (A.Delta P x))
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hx x)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

end Contractive

end Freeze
