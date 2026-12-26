import CVNet.Nondeg.TanhVariance
/-! # Predicted probabilities of a network with fixed parameters -/

open MeasureTheory Finset

namespace CVNet

attribute [local irreducible] netOut rdL brier

section
variable {d m H K b : ℕ}

theorem nd_bm_prob_fix (ϑ : Par d m H) : BM fun z : Smp d => prob1 (netOut (rdL d m H z.1 ϑ)) := by
  have h0 := (measurable_netScore d m H).comp (measurable_id.prodMk (measurable_rdL d m H ϑ))
  have h1 : Measurable fun ζ : Smp d => brier ζ.2 (netOut (rdL d m H ζ.1 ϑ)) := by
    simpa only [Function.comp_def, Function.uncurry, id] using h0
  have h2 : ∀ y : Bool, Measurable fun z : Smp d => brier y (netOut (rdL d m H z.1 ϑ)) := fun y =>
    h1.comp (measurable_fst.prodMk measurable_const)
  have h3 : (fun z : Smp d => prob1 (netOut (rdL d m H z.1 ϑ)))
      = fun z => (1 / 2 : ℝ) * (1 - (brier true (netOut (rdL d m H z.1 ϑ)) - brier false (netOut (rdL d m H z.1 ϑ)))) := by
    funext z; rw [nd_brier_true, nd_brier_false]; ring
  refine ⟨?_, 1, fun z => abs_le.mpr ⟨by linarith [nd_prob1_pos (netOut (rdL d m H z.1 ϑ))], nd_prob1_le_one _⟩⟩
  rw [h3]
  exact (measurable_const.sub ((h2 true).sub (h2 false))).const_mul _

/-- Predicted probability of the initial network. -/
noncomputable def initProb (q : HP d m H K b) (k : Fin K) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prob1 (netOut (rdL d m H ξ (q.init k)))

theorem nd_bm_initProb (q : HP d m H K b) (k : Fin K) : BM fun z : Smp d => initProb q k z.1 := nd_bm_prob_fix (q.init k)

end
end CVNet
