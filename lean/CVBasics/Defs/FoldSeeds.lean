import CVBasics.Defs.CV

/-! # One seed per fold -/

open MeasureTheory Finset

namespace CVBasics

/-- A learner with one seed per fold: the fit of fold `t` reads the training rows and the seed
`𝒰₀` of this fold. -/
structure FoldSeedLearner (K b : ℕ) (𝒵 𝒰₀ H : Type*) where
  fit : Fin K → (Slot K b → 𝒵) → 𝒰₀ → H
  fitDel : Fin K → Slot K b → (Slot K b → 𝒵) → 𝒰₀ → H
  fit_reads : ∀ t u, ReadsOnly (trainSet t) (fun z => fit t z u)
  fitDel_reads : ∀ t j u, ReadsOnly (trainSet t \ {j}) (fun z => fitDel t j z u)
  fitDel_of_not_mem : ∀ t j z u, j ∉ trainSet t → fitDel t j z u = fit t z u

/-- A learner with one seed per fold as an instance of the core learner: the seed space is `Fin K
→ 𝒰₀`, and fold `t` reads only `u t`. -/
def Learner.ofFoldSeeds {K b : ℕ} {𝒵 𝒰₀ H : Type*} (A : FoldSeedLearner K b 𝒵 𝒰₀ H) :
    Learner K b 𝒵 (Fin K → 𝒰₀) H where
  fit t z u := A.fit t z (u t)
  fitDel t j z u := A.fitDel t j z (u t)
  fit_reads t u := A.fit_reads t (u t)
  fitDel_reads t j u := A.fitDel_reads t j (u t)
  fitDel_of_not_mem t j z u h := A.fitDel_of_not_mem t j z (u t) h

@[simp] lemma Learner.ofFoldSeeds_fit {K b : ℕ} {𝒵 𝒰₀ H : Type*} (A : FoldSeedLearner K b 𝒵 𝒰₀ H)
    (t : Fin K) (z : Slot K b → 𝒵) (u : Fin K → 𝒰₀) :
    (Learner.ofFoldSeeds A).fit t z u = A.fit t z (u t) := rfl

@[simp] lemma Learner.ofFoldSeeds_fitDel {K b : ℕ} {𝒵 𝒰₀ H : Type*} (A : FoldSeedLearner K b 𝒵 𝒰₀ H)
    (t : Fin K) (j : Slot K b) (z : Slot K b → 𝒵) (u : Fin K → 𝒰₀) :
    (Learner.ofFoldSeeds A).fitDel t j z u = A.fitDel t j z (u t) := rfl

/-- A cross-validation problem with one seed per fold: `ν₀ t` is the law of the seed of fold `t`. -/
structure FoldSeedProblem (K b : ℕ) (𝒵 𝒰₀ H : Type*) [MeasurableSpace 𝒵] [MeasurableSpace 𝒰₀] where
  μ : Measure 𝒵
  [isProb_μ : IsProbabilityMeasure μ]
  ν₀ : Fin K → Measure 𝒰₀
  [isProb_ν₀ : ∀ t, IsProbabilityMeasure (ν₀ t)]
  learner : FoldSeedLearner K b 𝒵 𝒰₀ H
  loss : H → 𝒵 → ℝ
  measurable_fit : ∀ t, Measurable
    (fun p : ((Slot K b → 𝒵) × 𝒰₀) × 𝒵 => loss (learner.fit t p.1.1 p.1.2) p.2)
  measurable_fitDel : ∀ t j, Measurable
    (fun p : ((Slot K b → 𝒵) × 𝒰₀) × 𝒵 => loss (learner.fitDel t j p.1.1 p.1.2) p.2)

attribute [instance] FoldSeedProblem.isProb_μ FoldSeedProblem.isProb_ν₀

namespace CVProblem
variable {K b : ℕ} {𝒵 𝒰₀ H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰₀]

/-- A problem with one seed per fold as an instance of the core problem: seeds `Fin K → 𝒰₀` with
law `⊗_t ν₀ t` (seeds of different folds are independent of each other and of the data), and fold
`t` reads only its own seed. -/
noncomputable def ofFoldSeeds (Q : FoldSeedProblem K b 𝒵 𝒰₀ H) : CVProblem K b 𝒵 (Fin K → 𝒰₀) H where
  μ := Q.μ
  ν := Measure.pi Q.ν₀
  learner := Learner.ofFoldSeeds Q.learner
  loss := Q.loss
  measurable_fit t := (Q.measurable_fit t).comp
    (f := fun p : ((Slot K b → 𝒵) × (Fin K → 𝒰₀)) × 𝒵 => ((p.1.1, p.1.2 t), p.2)) (by fun_prop)
  measurable_fitDel t j := (Q.measurable_fitDel t j).comp
    (f := fun p : ((Slot K b → 𝒵) × (Fin K → 𝒰₀)) × 𝒵 => ((p.1.1, p.1.2 t), p.2)) (by fun_prop)

variable (Q : FoldSeedProblem K b 𝒵 𝒰₀ H)

@[simp] lemma ofFoldSeeds_μ : (ofFoldSeeds Q).μ = Q.μ := rfl
@[simp] lemma ofFoldSeeds_ν : (ofFoldSeeds Q).ν = Measure.pi Q.ν₀ := rfl
@[simp] lemma ofFoldSeeds_loss : (ofFoldSeeds Q).loss = Q.loss := rfl
@[simp] lemma ofFoldSeeds_learner : (ofFoldSeeds Q).learner = Learner.ofFoldSeeds Q.learner := rfl

theorem law_ofFoldSeeds :
    (ofFoldSeeds Q).law = (Measure.pi fun _ : Slot K b => Q.μ).prod (Measure.pi Q.ν₀) := rfl

@[simp] lemma foldLoss_ofFoldSeeds (t : Fin K) (ω : Sample K b 𝒵 (Fin K → 𝒰₀)) (x : 𝒵) :
    (ofFoldSeeds Q).foldLoss t ω x = Q.loss (Q.learner.fit t ω.1 (ω.2 t)) x := rfl

@[simp] lemma foldLossDel_ofFoldSeeds (t : Fin K) (j : Slot K b) (ω : Sample K b 𝒵 (Fin K → 𝒰₀))
    (x : 𝒵) : (ofFoldSeeds Q).foldLossDel t j ω x = Q.loss (Q.learner.fitDel t j ω.1 (ω.2 t)) x := rfl

end CVProblem

end CVBasics
