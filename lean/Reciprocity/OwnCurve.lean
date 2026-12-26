import Reciprocity.OwnMean
import Reciprocity.Pull
/-! # The curve of two fits that share rows but not the fresh randomness

The covariance of the centred losses of two models that share `c` training rows and the seed `u`, and draw their own `w`, is the curve
of the averaged learner. The same holds for the mean loss given one training row. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Glue
variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {c r n : ℕ}

/-- Two independent lists of rows, one after the other. -/
lemma glueL (h : c + r = n) : ∃ Ψ : (Fin c → Z) × (Fin r → Z) → (Fin n → Z),
    MeasurePreserving Ψ ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)) (Measure.pi fun _ => P) ∧
    ∀ q, List.ofFn (Ψ q) = List.ofFn q.1 ++ List.ofFn q.2 := by
  subst h
  have h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin c ⊕ Fin r => P)
  have h2 := (PriceOfTable.mp_comp_inj P (finSumFinEquiv (m := c) (n := r)).symm.injective).comp h1
  refine ⟨_, h2, fun q => ?_⟩
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    show ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin c ⊕ Fin r => Z).symm q) (finSumFinEquiv.symm (Fin.castAdd r j)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  · rw [Fin.append_right]
    show ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin c ⊕ Fin r => Z).symm q) (finSumFinEquiv.symm (Fin.natAdd c j)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- A list of rows and one more row. -/
lemma glue_rowL : ∃ Ψ : (Fin c → Z) × Z → (Fin (c + 1) → Z),
    MeasurePreserving Ψ ((Measure.pi fun _ => P).prod P) (Measure.pi fun _ => P) ∧ ∀ q, List.ofFn (Ψ q) = List.ofFn q.1 ++ [q.2] := by
  obtain ⟨Ψ, h1, h2⟩ := glueL P (rfl : c + 1 = c + 1)
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin c => P)).prod
    ((measurePreserving_funUnique P (Fin 1)).symm (MeasurableEquiv.funUnique (Fin 1) Z))
  refine ⟨_, h1.comp h3, fun q => ?_⟩
  rw [Function.comp_apply, h2]
  rfl

end Glue

section Facts
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {n c r : ℕ}

/-- The seed, the new row and two lists of training rows, laid out as one training list. -/
lemma layout (P : Measure Z) (ν : Measure 𝒰) [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hr : c + r = n) :
    ∃ m : (𝒰 × Z × (Fin c → Z)) × (Fin r → Z) → (𝒰 × (Fin n → Z)) × Z,
      MeasurePreserving m ((ν.prod (P.prod (Measure.pi fun _ : Fin c => P))).prod (Measure.pi fun _ : Fin r => P))
        ((ν.prod (Measure.pi fun _ : Fin n => P)).prod P) ∧
      ∀ q, (m q).1.1 = q.1.1 ∧ List.ofFn (m q).1.2 = List.ofFn q.1.2.2 ++ List.ofFn q.2 ∧ (m q).2 = q.1.2.1 := by
  obtain ⟨Ψ, h1, h2⟩ := glueL P hr
  have mp := ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap.comp ((MeasurePreserving.id P).prod h1))).comp
    (mp_assoc3 ν P (Measure.pi fun _ : Fin c => P) (Measure.pi fun _ : Fin r => P))
  exact ⟨_, (Ladder.mp_assoc' ν (Measure.pi fun _ : Fin n => P) P).comp mp, fun q => ⟨rfl, h2 _, rfl⟩⟩

attribute [local irreducible] gl glL

/-- Averaging over a list of rows and the fresh seed is averaging the averaged learner over the rows. -/
theorem own_partial {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] (h : SqAtL T P (ν.prod κ) n)
    (hQ : IsMean T κ Q) {m : W × (Fin r → Z) → (𝒰 × (Fin n → Z)) × Z}
    (hm : MeasurePreserving m (μ.prod (Measure.pi fun _ : Fin r => P)) ((ν.prod (Measure.pi fun _ : Fin n => P)).prod P))
    {U : W → 𝒰} {L : W × (Fin r → Z) → List Z} {z : W → Z}
    (hS : ∀ q, (m q).1.1 = U q.1 ∧ List.ofFn (m q).1.2 = L q ∧ (m q).2 = z q.1) :
    MemLp (fun q : W × ((Fin r → Z) × 𝒲) => glL T P (U q.1, q.2.2) (L (q.1, q.2.1)) (z q.1)) 2
      (μ.prod ((Measure.pi fun _ : Fin r => P).prod κ)) ∧
    ∀ᵐ w ∂μ, ∫ y : (Fin r → Z) × 𝒲, glL T P (U w, y.2) (L (w, y.1)) (z w) ∂(Measure.pi fun _ : Fin r => P).prod κ
      = ∫ a, gl Q P (U w) (L (w, a) : Multiset Z) (z w) ∂Measure.pi fun _ : Fin r => P := by
  obtain ⟨g1, g2⟩ := glL_avg h hQ hm (U := fun q => U q.1) (L := L) (z := fun q => z q.1) hS
  have M : MemLp (fun q : W × ((Fin r → Z) × 𝒲) => glL T P (U q.1, q.2.2) (L (q.1, q.2.1)) (z q.1)) 2
      (μ.prod ((Measure.pi fun _ : Fin r => P).prod κ)) :=
    g1.comp_measurePreserving ((measurePreserving_prodAssoc μ (Measure.pi fun _ : Fin r => P) κ).symm MeasurableEquiv.prodAssoc)
  refine ⟨M, ?_⟩
  filter_upwards [(M.integrable one_le_two).prod_right_ae, Measure.ae_ae_of_ae_prod g2] with w h1 h2
  rw [integral_prod _ h1]
  refine integral_congr_ae ?_
  filter_upwards [h2] with a ha
  exact ha.2

/-- The covariance of two fits that share `c` rows and draw their own seeds is the curve of the averaged learner. -/
theorem own_cov (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) (hc : c ≤ n) :
    cov[fun q : 𝒰 × Z × (Fin c → Z) × ((Fin (n - c) → Z) × 𝒲) × ((Fin (n - c) → Z) × 𝒲) =>
          glL T P (q.1, q.2.2.2.1.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.1.1) q.2.1,
        fun q => glL T P (q.1, q.2.2.2.2.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.2.1) q.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))]
      = ov Q P ν n c := by
  let σ : Measure ((Fin (n - c) → Z) × 𝒲) := (Measure.pi fun _ => P).prod κ
  have e1 : ∫ q : 𝒰 × Z × (Fin c → Z) × ((Fin (n - c) → Z) × 𝒲) × ((Fin (n - c) → Z) × 𝒲),
      glL T P (q.1, q.2.2.2.1.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.1.1) q.2.1
        ∂ν.prod (P.prod ((Measure.pi fun _ => P).prod (σ.prod σ))) = 0 := by
    refine mean_zero_mid (F := fun q : 𝒰 × Z × (Fin c → Z) × ((Fin (n - c) → Z) × 𝒲) × ((Fin (n - c) → Z) × 𝒲) =>
      glL T P (q.1, q.2.2.2.1.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.1.1) q.2.1) fun u v => ?_
    show ∫ z, glL T P (u, v.2.1.2) (List.ofFn v.1 ++ List.ofFn v.2.1.1) z ∂P = 0
    exact glL_mean _ _
  have e2 : ∫ q : 𝒰 × Z × (Fin c → Z) × ((Fin (n - c) → Z) × 𝒲) × ((Fin (n - c) → Z) × 𝒲),
      glL T P (q.1, q.2.2.2.2.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.2.1) q.2.1
        ∂ν.prod (P.prod ((Measure.pi fun _ => P).prod (σ.prod σ))) = 0 := by
    refine mean_zero_mid (F := fun q : 𝒰 × Z × (Fin c → Z) × ((Fin (n - c) → Z) × 𝒲) × ((Fin (n - c) → Z) × 𝒲) =>
      glL T P (q.1, q.2.2.2.2.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.2.1) q.2.1) fun u v => ?_
    show ∫ z, glL T P (u, v.2.2.2) (List.ofFn v.1 ++ List.ofFn v.2.2.1) z ∂P = 0
    exact glL_mean _ _
  obtain ⟨m, m1, m2⟩ := layout P ν (Nat.add_sub_cancel' hc)
  obtain ⟨M, A⟩ := own_partial h hQ m1 (U := fun w => w.1) (L := fun q => List.ofFn q.1.2.2 ++ List.ofFn q.2) (z := fun w => w.2.1) m2
  obtain ⟨i, t⟩ := two_copies M M
  have mp := mp_assoc3 ν P (Measure.pi fun _ : Fin c => P) (σ.prod σ)
  have mp' := ((MeasurePreserving.id ν).prod ((measurePreserving_prodAssoc P (Measure.pi fun _ : Fin c => P) (σ.prod σ)).symm
    MeasurableEquiv.prodAssoc))
  have mp'' := ((measurePreserving_prodAssoc ν (P.prod (Measure.pi fun _ : Fin c => P)) (σ.prod σ)).symm
    MeasurableEquiv.prodAssoc).comp mp'
  have i' : Integrable (fun q : 𝒰 × Z × (Fin c → Z) × ((Fin (n - c) → Z) × 𝒲) × ((Fin (n - c) → Z) × 𝒲) =>
      glL T P (q.1, q.2.2.2.1.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.1.1) q.2.1
        * glL T P (q.1, q.2.2.2.2.2) (List.ofFn q.2.2.1 ++ List.ofFn q.2.2.2.2.1) q.2.1)
      (ν.prod (P.prod ((Measure.pi fun _ => P).prod (σ.prod σ)))) := mp''.integrable_comp_of_integrable i
  unfold covariance
  simp only [show (Measure.pi fun _ : Fin (n - c) => P).prod κ = σ from rfl, e1, e2, sub_zero]
  rw [← Ladder.mp_integral mp i'.aestronglyMeasurable, (ov_eq_sq (h.mean hQ) hc).2]
  refine t.trans (integral_congr_ae ?_)
  filter_upwards [A] with w hw
  have r : ∀ a : Fin (n - c) → Z, ((List.ofFn w.2.2 ++ List.ofFn a : List Z) : Multiset Z) = rows w.2.2 + rows a := fun a => by
    rw [rows_ofFn, rows_ofFn, Multiset.coe_add]
  simp only [r] at hw
  rw [hw, sq]

/-- The mean loss given one training row, averaged also over the fresh seed, is `pull₀` of the averaged learner. -/
theorem own_pull (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) (hc : c + 1 ≤ n) :
    ∀ᵐ q : (𝒰 × (Fin c → Z)) × (Z × Z) ∂pairLaw P ν c,
      ∫ y : (Fin (n - (c + 1)) → Z) × 𝒲, glL T P (q.1.1, y.2) (List.ofFn q.1.2 ++ [q.2.2] ++ List.ofFn y.1) q.2.1
        ∂(Measure.pi fun _ => P).prod κ = pull₀ Q P n c q.1.1 q.1.2 q.2.1 q.2.2 := by
  obtain ⟨Ψ, p1, p2⟩ := glue_rowL P (c := c)
  obtain ⟨m, m1, m2⟩ := layout P ν (Nat.add_sub_cancel' hc)
  have mp := m1.comp ((mp_attach (ν := ν) p1).prod (MeasurePreserving.id (Measure.pi fun _ : Fin (n - (c + 1)) => P)))
  have A := (own_partial h hQ mp (U := fun w => w.1.1) (L := fun q => List.ofFn q.1.1.2 ++ [q.1.2.2] ++ List.ofFn q.2)
    (z := fun w => w.2.1) fun q => by
      obtain ⟨k1, k2, k3⟩ := m2 ((q.1.1.1, (q.1.2.1, Ψ (q.1.1.2, q.1.2.2))), q.2)
      refine ⟨k1, k2.trans ?_, k3⟩
      show List.ofFn (Ψ (q.1.1.2, q.1.2.2)) ++ List.ofFn q.2 = _
      rw [p2]).2
  filter_upwards [A] with q hq
  have r : ∀ a : Fin (n - (c + 1)) → Z, ((List.ofFn q.1.2 ++ [q.2.2] ++ List.ofFn a : List Z) : Multiset Z)
      = rows q.1.2 + {q.2.2} + rows a := fun a => by
    rw [rows_ofFn, rows_ofFn, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_singleton]
  simp only [r] at hq
  exact hq

end Facts

end Reciprocity
