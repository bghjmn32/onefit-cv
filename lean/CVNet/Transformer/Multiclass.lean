import CVNet.Transformer.Smoothness
import CVNet.Transformer.TokenNetworks
/-! # Multiclass classification: softmax cross-entropy and Brier score -/

open Finset Function

namespace CVNet

section scalar
variable {C : ℕ}

/-- Softmax cross-entropy. -/
noncomputable def ceLoss (y : Fin C) (f : Fin C → ℝ) : ℝ := lse univ f - f y
/-- Multiclass Brier score. -/
noncomputable def brierC (y : Fin C) (f : Fin C → ℝ) : ℝ := ∑ a, (smax univ f a - if a = y then 1 else 0) ^ 2

theorem ceLoss_eq (y : Fin C) (f : Fin C → ℝ) : ceLoss y f = -Real.log (smax univ f y) := by
  have hS := tok_sum_exp_pos ⟨y, mem_univ y⟩ f
  unfold ceLoss lse smax
  rw [ite_eq_left (mem_univ y), Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  ring

theorem brierC_bdd (y : Fin C) (f : Fin C → ℝ) : |brierC y f| ≤ 2 := by
  have h0 : ∀ a, 0 ≤ smax univ f a := fun a => tok_smax_nonneg _ _ a
  have h1 : ∑ a, smax univ f a = 1 := tok_sum_smax ⟨y, mem_univ y⟩ f
  have h2 : ∀ a, smax univ f a ≤ 1 := fun a => by
    rw [← h1]; exact single_le_sum (f := fun a => smax univ f a) (fun a _ => h0 a) (mem_univ a)
  have h3 : ∀ a ∈ (univ : Finset (Fin C)), (smax univ f a - if a = y then 1 else 0) ^ 2 ≤ smax univ f a + if a = y then 1 else 0 := by
    intro a _
    have := h0 a
    have := h2 a
    split_ifs <;> nlinarith
  unfold brierC
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  refine (sum_le_sum h3).trans (le_of_eq ?_)
  rw [sum_add_distrib, h1, sum_ite_eq' univ y, ite_eq_left (mem_univ y)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tok_temperate_ceLoss (y : Fin C) {f : Fin C → E → ℝ} (hf : ∀ a, (f a).HasTemperateGrowth) :
    (fun e => ceLoss y fun a => f a e).HasTemperateGrowth := (tok_temperate_lse ⟨y, mem_univ y⟩ hf).fun_sub (hf y)

theorem tok_temperate_brierC (y : Fin C) {f : Fin C → E → ℝ} (hf : ∀ a, (f a).HasTemperateGrowth) :
    (fun e => brierC y fun a => f a e).HasTemperateGrowth :=
  HasTemperateGrowth.sum fun a _ => ((tok_temperate_smax univ hf a).fun_sub (HasTemperateGrowth.const _)).fun_pow 2

end scalar

section fam
variable {C : ℕ} {S : Type*} [Finite S] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem utemp_ce {out : S → Fin C → V × E → ℝ} (h : ∀ s a, (out s a).HasTemperateGrowth) {R : ℝ} (hR : 0 ≤ R) :
    UTemp fun (q : Metric.closedBall (0 : V) R × (S × Fin C)) (e : E) => ceLoss q.2.2 fun a => out q.2.1 a ((q.1 : V), e) :=
  UTemp.prod_finite (f := fun (w : Metric.closedBall (0 : V) R) (s : S × Fin C) (e : E) => ceLoss s.2 fun a => out s.1 a ((w : V), e))
    fun s => UTemp.frozen (G := fun p : V × E => ceLoss s.2 fun a => out s.1 a p) (tok_temperate_ceLoss s.2 (h s.1)) hR

theorem utemp_brierC {out : S → Fin C → V × E → ℝ} (h : ∀ s a, (out s a).HasTemperateGrowth) {R : ℝ} (hR : 0 ≤ R) :
    UTemp fun (q : Metric.closedBall (0 : V) R × (S × Fin C)) (e : E) => brierC q.2.2 fun a => out q.2.1 a ((q.1 : V), e) :=
  UTemp.prod_finite (f := fun (w : Metric.closedBall (0 : V) R) (s : S × Fin C) (e : E) => brierC s.2 fun a => out s.1 a ((w : V), e))
    fun s => UTemp.frozen (G := fun p : V × E => brierC s.2 fun a => out s.1 a p) (tok_temperate_brierC s.2 (h s.1)) hR
end fam

/-- A network with `C` classes trained on the cross-entropy and evaluated by the Brier score,
with part of the weights `w ∈ V` frozen inside a ball of radius `R`. -/
noncomputable def classNet {N C : ℕ} {μ ι S : Type} [Fintype μ] [Fintype ι] [Finite S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (out : S → Fin C → V × TRd N μ ι → ℝ) (h : ∀ s a, (out s a).HasTemperateGrowth) (R : ℝ) (hR : 0 ≤ R) :
    TokNet N μ ι (S × Fin C) (Metric.closedBall (0 : V) R) where
  loss := fun w s e => ceLoss s.2 fun a => out s.1 a ((w : V), e)
  score := fun w s e => brierC s.2 fun a => out s.1 a ((w : V), e)
  loss_temp := utemp_ce h hR
  score_temp := utemp_brierC h hR

end CVNet
