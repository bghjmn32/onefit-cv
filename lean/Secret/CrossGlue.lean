import Secret.CrossExp
import Secret.MomentIds
/-! # The off-diagonal terms: from covariances to the average over the hidden constants

`Yk_eq`: the block error is a linear form in the hidden normals. `lint_gm`: averages over the mean and two samples
are averages over the two Gaussian matrices. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret

section Lin
variable {K b d : ℕ}

/-- Coefficients of `Y_k` as a function of the normals behind the mean and the centred sample. -/
noncomputable def Cv (hard : Bool) (e0 : ℝ) (κ : ℕ) (k : Fin K) (v : Fin d → ℝ) (ξ : Pt K b → Raw d) : Hid K d → ℝ :=
  cV hard e0 κ (shift v ξ) k (xib ξ k) (dot (xib ξ k) (meanOf v))

theorem Yk_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hard : Bool) (e0 : ℝ) (κ : ℕ) (y : Hid K d → ℝ) (v : Fin d → ℝ) (ξ : Pt K b → Raw d) (k : Fin K) :
    Yk hard e0 κ (y, v) ξ k = dot (Cv hard e0 κ k v ξ) y := by
  have h1 : Yk hard e0 κ (y, v) ξ k = ∑ j, xib ξ k j * dot (cV hard e0 κ (shift v ξ) k (Pi.single j 1) (meanOf v j)) y := by
    show ∑ j, xib ξ k j * wvec hard e0 κ (y, v) (shift v ξ) k j = _
    exact Finset.sum_congr rfl fun j _ => by rw [wvec_eq hK hb]
  have h2 : Cv hard e0 κ k v ξ = fun i => ∑ j, xib ξ k j * cV hard e0 κ (shift v ξ) k (Pi.single j 1) (meanOf v j) i :=
    funext fun i => (cV_coord hard e0 κ (shift v ξ) k (xib ξ k) (meanOf v) i).symm
  rw [h1, h2, NetPrice.dot_sum_left univ fun j i => xib ξ k j * cV hard e0 κ (shift v ξ) k (Pi.single j 1) (meanOf v j) i]
  exact Finset.sum_congr rfl fun j _ => (NetPrice.dot_smul_left _ _ _).symm

theorem measurable_Cv (hard : Bool) (e0 : ℝ) (κ : ℕ) (k : Fin K) :
    Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => Cv hard e0 κ k q.1 q.2 := by
  have mx : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => shift q.1 q.2 := measurable_shift
  have ma : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => avec (shift q.1 q.2) k := (measurable_avec k).comp mx
  have mp : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => xib q.2 k := (measurable_xib k).comp measurable_snd
  have mu : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => dot (xib q.2 k) (meanOf q.1) := measurable_dot₂ mp (measurable_meanOf.comp measurable_fst)
  have ea : ∀ j, Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => avec (shift q.1 q.2) k j := fun j => (measurable_pi_apply j).comp ma
  have ep : ∀ j, Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => xib q.2 k j := fun j => (measurable_pi_apply j).comp mp
  have em : ∀ j, Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => mk (shift q.1 q.2) k (xib q.2 k) j := fun j => by
    unfold mk
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun t _ => ?_) _
    exact (measurable_dot₂ (measurable_fst.comp ((measurable_pi_apply t).comp mx)) mp).mul
      ((measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply t).comp mx)))
  refine Measurable.of_eval fun i => ?_
  unfold Cv cV
  refine Measurable.const_mul ?_ _
  rcases i with ⟨l, I⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | i
  · simp only [Sum.elim_inl, cT]
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun s _ => ?_) _
    split_ifs
    · unfold ten; exact Finset.measurable_fun_prod _ fun m _ => measurable_slot ma mp s m _
    · exact measurable_const
  · simp only [Sum.elim_inl, Sum.elim_inr, cR]; exact ((ep i).mul (ea i')).const_mul _
  · simp only [Sum.elim_inl, Sum.elim_inr, cR]; exact ((em i).mul (ea i')).const_mul _
  · simp only [Sum.elim_inr, cR]; exact (mu.mul (ea i)).const_mul _

end Lin

attribute [local irreducible] Cv

section Fix
variable {K : ℕ}

/-- Averages over the mean and two samples, read on the two Gaussian matrices. -/
theorem lint_gm {b d : ℕ} {G : (Fin d → ℝ) × ((Pt K b → Raw d) × (Pt K b → Raw d)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v, ∫⁻ q, G (v, q) ∂(sampleLaw K b (pop (0 : Fin d → ℝ))).prod (sampleLaw K b (pop 0)) ∂gs (Fin d)
      = ∫⁻ z, G (vz z, (sz false z, sz true z)) ∂gmN K b d := by
  have i0 : IsProbabilityMeasure (sampleLaw K b (pop (0 : Fin d → ℝ))) := by unfold sampleLaw; infer_instance
  rw [← lintegral_prod _ hG.aemeasurable, ← gm_law, lintegral_map hG (by fun_prop)]

theorem Cz_eq (p : Prm K) (hard : Bool) (s : Bool) (k : Fin K) (z : GmX K p.b p.d) : Cz hard p s k z = Cv hard p.e0 p.κ k (vz z) (sz s z) := by
  unfold Cz Cv xz; rfl

/-- For almost every mean, the squared length of the coefficients is square integrable. -/
theorem ae_fin (p : Prm K) (hard : Bool) (k : Fin K) (h : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false k z) (Cz hard p false k z) ^ 2) ∂gmN K p.b p.d ≠ ∞) :
    ∀ᵐ v ∂gs (Fin p.d), ∫⁻ ξ, ENNReal.ofReal (dot (Cv hard p.e0 p.κ k v ξ) (Cv hard p.e0 p.κ k v ξ) ^ 2) ∂sampleLaw K p.b (pop 0) ≠ ∞ := by
  have i0 : IsProbabilityMeasure (sampleLaw K p.b (pop (0 : Fin p.d → ℝ))) := by unfold sampleLaw; infer_instance
  have mC := measurable_Cv (K := K) (b := p.b) (d := p.d) hard p.e0 p.κ k
  have m1 : Measurable fun q : (Fin p.d → ℝ) × (Pt K p.b → Raw p.d) => ENNReal.ofReal (dot (Cv hard p.e0 p.κ k q.1 q.2) (Cv hard p.e0 p.κ k q.1 q.2) ^ 2) :=
    ((measurable_dot₂ mC mC).pow_const 2).ennreal_ofReal
  have m2 : Measurable fun q : (Fin p.d → ℝ) × ((Pt K p.b → Raw p.d) × (Pt K p.b → Raw p.d)) => (q.1, q.2.1) := by fun_prop
  have h1 := lint_gm (K := K) (m1.comp m2)
  have h2 : ∀ v : Fin p.d → ℝ, ∫⁻ q, ENNReal.ofReal (dot (Cv hard p.e0 p.κ k v q.1) (Cv hard p.e0 p.κ k v q.1) ^ 2)
      ∂(sampleLaw K p.b (pop (0 : Fin p.d → ℝ))).prod (sampleLaw K p.b (pop 0))
      = ∫⁻ ξ, ENNReal.ofReal (dot (Cv hard p.e0 p.κ k v ξ) (Cv hard p.e0 p.κ k v ξ) ^ 2) ∂sampleLaw K p.b (pop 0) := fun v =>
    (measurePreserving_fst (μ := sampleLaw K p.b (pop (0 : Fin p.d → ℝ))) (ν := sampleLaw K p.b (pop (0 : Fin p.d → ℝ)))).lintegral_comp
      (m1.comp (measurable_const.prodMk measurable_id))
  simp only [Function.comp_def, h2] at h1
  simp only [Cz_eq] at h
  refine (ae_lt_top m1.lintegral_prod_right' ?_).mono fun v hv => hv.ne
  exact h1.trans_ne h

end Fix

end Secret
