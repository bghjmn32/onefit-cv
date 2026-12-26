import CVNet.Score.RiskDeterministic
import CVNet.Score.SampleLaw
/-! # Deterministic core of the grouped bound for the quadratic form -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

namespace Inst
variable (I : Inst.{u} κ)

theorem sum_fold_read_sq_le (x : I.Ω) (k : Fin κ.K) (ϑ : I.Θ) :
    ∑ i : Fin I.b, ‖I.S.read (x (k, i)) ϑ‖ ^ 2 ≤ I.X x ^ 2 * ‖ϑ‖ ^ 2 := by
  have h := I.sum_read_le x ϑ
  have h0 : 0 ≤ ∑ s, ‖I.S.read (x s) ϑ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ s, ‖I.S.read (x s) ϑ‖ ^ 2 ≤ (I.X x * ‖ϑ‖) ^ 2 :=
    (Real.sqrt_le_left (mul_nonneg (I.X_nonneg x) (norm_nonneg _))).1 h
  rw [mul_pow] at h1
  refine le_trans ?_ h1
  have h2 : ∑ i : Fin I.b, ‖I.S.read (x (k, i)) ϑ‖ ^ 2
      = ∑ s ∈ (univ : Finset (Fin I.b)).map ⟨fun i => ((k, i) : Pt κ.K I.b),
          fun a b h => by simpa using h⟩, ‖I.S.read (x s) ϑ‖ ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => sq_nonneg _

theorem sqrt_pair_read_le (x : I.Ω) (k : Fin κ.K) (v : Pt κ.K I.b → I.Θ) :
    √(∑ q : Fin I.b × Pt κ.K I.b, ‖I.S.read (x (k, q.1)) (v q.2)‖ ^ 2)
      ≤ I.X x * √(∑ j, ‖v j‖ ^ 2) := by
  have h : ∑ q : Fin I.b × Pt κ.K I.b, ‖I.S.read (x (k, q.1)) (v q.2)‖ ^ 2
      ≤ I.X x ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => I.sum_fold_read_sq_le x k (v j)
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (I.X_nonneg x)]

theorem card_fold_pt : ((univ : Finset (Fin I.b × Pt κ.K I.b)).card : ℝ) ≤ I.n * I.n := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have h1 : (Fintype.card (Pt κ.K I.b) : ℝ) = I.n := by rw [← Finset.card_univ, card_pt]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (b_le_n I) (zero_le_one.trans (one_le_n I))

theorem grpC_det (x : I.Ω) (k : Fin κ.K) {Q μ₁ μ₂ D M₂ Kr : ℝ} (hQ0 : 0 ≤ Q) (hμ₁0 : 0 ≤ μ₁)
    (hμ₂0 : 0 ≤ μ₂) (hD0 : 0 ≤ D)
    (hQ : ∀ i : Fin I.b, I.Qs x k ∅ (x (k, i)) ≤ Q)
    (hμ₁ : ∀ (i : Fin I.b) (r : Pt κ.K I.b), ‖I.q1 x k ∅ (x (k, i)) r‖ ≤ μ₁)
    (hμ₂ : ∀ (i : Fin I.b) (r j : Pt κ.K I.b), r ≠ j → ‖I.q2 x k ∅ (x (k, i)) r j‖ ≤ μ₂)
    (c : Pt κ.K I.b → ℝ)
    (hD : ∀ j, ‖∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) ∅‖ ≤ D * √(∑ r, c r ^ 2))
    (hM : √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) ∅‖ ^ 2)
      ≤ M₂ * √(∑ r, c r ^ 2))
    (hKr : √(∑ j, (∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) ∅) ^ 2)
      ≤ Kr * √(∑ r, c r ^ 2)) :
    √(∑ q : Fin I.b × Pt κ.K I.b,
        (∑ r ∈ univ.erase q.2, c r * I.cv.ddJ I.P x (k, q.1) r q.2 ∅) ^ 2)
      ≤ (Q * (I.X x * M₂) + Q * μ₁ * (I.X x * (√I.n * D))
          + I.n * (Q * (√I.n * ((2 * μ₁ + μ₂) * (μ₂ + μ₁ ^ 2)))) + √I.n * Kr) * √(∑ r, c r ^ 2) := by
  have hX := I.X_nonneg x
  have hn1 := one_le_n I
  have hn0 : 0 ≤ I.n := zero_le_one.trans hn1
  set s := √(∑ r, c r ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set R := (2 * μ₁ + μ₂) * (μ₂ + μ₁ ^ 2) with hR
  have hR0 : 0 ≤ R := by positivity
  set ε : Pt κ.K I.b → I.Θ := fun j => ∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) ∅ with hε
  set V : Pt κ.K I.b → I.Θ := fun j => ∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) ∅ with hV
  set ρ : Pt κ.K I.b → ℝ := fun j =>
    ∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) ∅ with hρ
  have h1 : ∀ q ∈ (univ : Finset (Fin I.b × Pt κ.K I.b)),
      |∑ r ∈ univ.erase q.2, c r * I.cv.ddJ I.P x (k, q.1) r q.2 ∅|
      ≤ ((Q * ‖I.S.read (x (k, q.1)) (ε q.2)‖ + Q * μ₁ * ‖I.S.read (x (k, q.1)) (V q.2)‖)
          + Q * (√I.n * s * R)) + |ρ q.2| := by
    rintro ⟨i, j⟩ -
    have e : ∑ r ∈ univ.erase j, c r * I.cv.ddJ I.P x (k, i) r j ∅
        = (∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k (x (k, i)))) ∅) - ρ j := by
      rw [hρ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [I.ddJ_eq]; ring
    show |∑ r ∈ univ.erase j, c r * I.cv.ddJ I.P x (k, i) r j ∅| ≤ _
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (I.ls_grp2' x k ∅ (x (k, i)) c j).trans ?_
    have hq0 := I.Qs_nonneg x k ∅ (x (k, i))
    have hs1 : ∑ r ∈ univ.erase j, |c r| ≤ √I.n * s :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j univ)
        fun r _ _ => abs_nonneg _).trans (sum_abs_le univ c (card_pt I).le)
    have h3 : ∑ r ∈ univ.erase j, |c r| *
          ((‖I.q1 x k ∅ (x (k, i)) r‖ + ‖I.q1 x k ∅ (x (k, i)) j‖ + ‖I.q2 x k ∅ (x (k, i)) r j‖)
            * (‖I.q2 x k ∅ (x (k, i)) r j‖ + ‖I.q1 x k ∅ (x (k, i)) r‖ * ‖I.q1 x k ∅ (x (k, i)) j‖))
        ≤ √I.n * s * R := by
      calc _ ≤ ∑ r ∈ univ.erase j, |c r| * R := Finset.sum_le_sum fun r hr => by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hrj := Finset.ne_of_mem_erase hr
            have a1 := hμ₁ i r; have a2 := hμ₁ i j; have a3 := hμ₂ i r j hrj
            refine mul_le_mul (by linarith) (add_le_add a3 ?_) (by positivity) (by positivity)
            rw [sq]; exact mul_le_mul a1 a2 (norm_nonneg _) hμ₁0
        _ = (∑ r ∈ univ.erase j, |c r|) * R := by rw [Finset.sum_mul]
        _ ≤ √I.n * s * R := mul_le_mul_of_nonneg_right hs1 hR0
    have h2 : ‖I.q1 x k ∅ (x (k, i)) j‖ * ‖I.S.read (x (k, i)) (V j)‖
        ≤ μ₁ * ‖I.S.read (x (k, i)) (V j)‖ :=
      mul_le_mul_of_nonneg_right (hμ₁ i j) (norm_nonneg _)
    calc _ ≤ Q * (‖I.S.read (x (k, i)) (ε j)‖ + μ₁ * ‖I.S.read (x (k, i)) (V j)‖ + √I.n * s * R) := by
          refine mul_le_mul (hQ i) (add_le_add (add_le_add le_rfl h2) h3) (by positivity) hQ0
      _ = _ := by ring
  refine (sqrt_sum_sq_mono univ h1).trans ?_
  have b1 : √(∑ q : Fin I.b × Pt κ.K I.b, (Q * ‖I.S.read (x (k, q.1)) (ε q.2)‖) ^ 2)
      ≤ Q * (I.X x * (M₂ * s)) := by
    rw [sqrt_sum_const_mul_sq univ hQ0]
    exact mul_le_mul_of_nonneg_left ((I.sqrt_pair_read_le x k ε).trans
      (mul_le_mul_of_nonneg_left hM hX)) hQ0
  have b2 : √(∑ q : Fin I.b × Pt κ.K I.b, (Q * μ₁ * ‖I.S.read (x (k, q.1)) (V q.2)‖) ^ 2)
      ≤ Q * μ₁ * (I.X x * (√I.n * (D * s))) := by
    rw [sqrt_sum_const_mul_sq univ (by positivity)]
    refine mul_le_mul_of_nonneg_left ((I.sqrt_pair_read_le x k V).trans
      (mul_le_mul_of_nonneg_left ?_ hX)) (by positivity)
    exact sqrt_sum_sq_le_card univ (fun j => ‖V j‖) (by positivity) (card_pt I).le fun j _ => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hD j
  have b3 : √(∑ _q : Fin I.b × Pt κ.K I.b, (Q * (√I.n * s * R)) ^ 2) ≤ I.n * (Q * (√I.n * s * R)) := by
    have h := sqrt_sum_sq_le_card (univ : Finset (Fin I.b × Pt κ.K I.b))
      (fun _ => Q * (√I.n * s * R)) (t := Q * (√I.n * s * R)) (by positivity) I.card_fold_pt
      fun q _ => by rw [abs_of_nonneg (by positivity)]
    rwa [Real.sqrt_mul_self hn0] at h
  have b4 : √(∑ q : Fin I.b × Pt κ.K I.b, |ρ q.2| ^ 2) ≤ √I.n * (Kr * s) := by
    have e : ∑ q : Fin I.b × Pt κ.K I.b, |ρ q.2| ^ 2 = (I.b : ℝ) * ∑ j, ρ j ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (b_le_n I)) hKr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (sqrt_sum_add_sq_le univ _ _).trans ?_
  refine (add_le_add ((sqrt_sum_add_sq_le univ _ _).trans
    (add_le_add ((sqrt_sum_add_sq_le univ _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_)
  ring

end Inst

end CVNet
