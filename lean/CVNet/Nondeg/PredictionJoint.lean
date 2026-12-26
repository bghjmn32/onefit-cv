import CVNet.Nondeg.SmallStepTraj
/-! # Joint measurability of predicted probabilities -/

open MeasureTheory Finset

namespace CVNet

section
variable {d m H K b : ℕ}

theorem nd_bm_prob1_joint (q : HP d m H K b) (T : ℕ) (k : Fin K) :
    BM fun p : (Pt K b → Smp d) × Smp d => prob1 (netOut (rdL d m H p.2.1 ((netSpec q).par p.1 k ∅ T))) := by
  have hφ : BM fun p : (Pt K b → Smp d) × Smp d => ((netSpec q).toCV T).φ p.1 k ∅ p.2 :=
    ⟨((netSpec q).toCV T).meas k ∅, 1, fun p => nd_net_bdd q T p.1 k ∅ p.2⟩
  have hy : ∀ y : Bool, BM fun p : (Pt K b → Smp d) × Smp d => ((netSpec q).toCV T).φ p.1 k ∅ (p.2.1, y) := fun y =>
    hφ.comp (φ := fun p : (Pt K b → Smp d) × Smp d => (p.1, (p.2.1, y)))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  have h : (fun p : (Pt K b → Smp d) × Smp d => prob1 (netOut (rdL d m H p.2.1 ((netSpec q).par p.1 k ∅ T))))
      = fun p => (1 / 2 : ℝ) * (1 - (((netSpec q).toCV T).φ p.1 k ∅ (p.2.1, true)
          - ((netSpec q).toCV T).φ p.1 k ∅ (p.2.1, false))) := by
    funext p
    show _ = (1 / 2 : ℝ) * (1 - (brier true (netOut (rdL d m H p.2.1 ((netSpec q).par p.1 k ∅ T)))
      - brier false (netOut (rdL d m H p.2.1 ((netSpec q).par p.1 k ∅ T)))))
    rw [nd_brier_true, nd_brier_false]; ring
  rw [h]
  exact ((BM.const 1).sub ((hy true).sub (hy false))).const_mul _

end

attribute [local irreducible] netOut rdL prob1 GDSpec.par in
theorem nd_bm_meanProb {d m H K b : ℕ} (q : HP d m H K b) (T : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P]
    (k : Fin K) : BM fun z : Smp d => meanProb q T P k z.1 := by
  have h := BM.integral_right ((nd_bm_prob1_joint q T k).comp measurable_swap) (sampleLaw K b P)
  simpa only [meanProb, Prod.fst_swap, Prod.snd_swap] using h

end CVNet
