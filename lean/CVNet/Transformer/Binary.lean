import CVNet.Transformer.TokenNetworks
/-! # Binary classification: logistic loss and Brier score -/

open Function

namespace CVNet

section fam
variable {S : Type*} [Finite S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem utemp_plain {g : Bool → ℝ → ℝ} (hg : ∀ y, (g y).HasTemperateGrowth) {out : S → E → ℝ} (h : ∀ s, (out s).HasTemperateGrowth) :
    UTemp fun (q : Unit × (S × Bool)) (e : E) => g q.2.2 (out q.2.1 e) :=
  UTemp.prod_finite (f := fun (_ : Unit) (s : S × Bool) (e : E) => g s.2 (out s.1 e)) fun s =>
    UTemp.of_temperate ((hg s.2).comp (h s.1))

theorem utemp_frozen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Bool → ℝ → ℝ} (hg : ∀ y, (g y).HasTemperateGrowth)
    {out : S → V × E → ℝ} (h : ∀ s, (out s).HasTemperateGrowth) {R : ℝ} (hR : 0 ≤ R) :
    UTemp fun (q : Metric.closedBall (0 : V) R × (S × Bool)) (e : E) => g q.2.2 (out q.2.1 ((q.1 : V), e)) :=
  UTemp.prod_finite (f := fun (w : Metric.closedBall (0 : V) R) (s : S × Bool) (e : E) => g s.2 (out s.1 ((w : V), e))) fun s =>
    UTemp.frozen (G := fun p : V × E => g s.2 (out s.1 p)) ((hg s.2).comp (h s.1)) hR
end fam

section nets
variable {N : ℕ} {μ ι S : Type} [Fintype μ] [Fintype ι] [Finite S]

/-- A binary classification network with all parameters trained on the logistic loss and
evaluated by the Brier score. `out s e` is the output (log-odds) for the side information `s` and
the readings `e`. -/
noncomputable def plainNet (out : S → TRd N μ ι → ℝ) (h : ∀ s, (out s).HasTemperateGrowth) : TokNet N μ ι (S × Bool) Unit where
  loss := fun _ s e => logis s.2 (out s.1 e)
  score := fun _ s e => brier s.2 (out s.1 e)
  loss_temp := utemp_plain tg_temperate_logis h
  score_temp := utemp_plain tg_temperate_brier h

/-- Trained on the logistic loss and evaluated by the Brier score, with part of the weights `w ∈
V` frozen inside a ball of radius `R`; `out s (w, e)` is temperate jointly in `(w, e)`. -/
noncomputable def frozenNet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (out : S → V × TRd N μ ι → ℝ)
    (h : ∀ s, (out s).HasTemperateGrowth) (R : ℝ) (hR : 0 ≤ R) : TokNet N μ ι (S × Bool) (Metric.closedBall (0 : V) R) where
  loss := fun w s e => logis s.2 (out s.1 ((w : V), e))
  score := fun w s e => brier s.2 (out s.1 ((w : V), e))
  loss_temp := utemp_frozen tg_temperate_logis h hR
  score_temp := utemp_frozen tg_temperate_brier h hR

end nets

end CVNet
