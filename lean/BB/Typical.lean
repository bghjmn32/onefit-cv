import BB.Ideal
import PriceLean.Class
/-! # Typical members: distribution of the error and `D̂` -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Ideal
variable {N K b : ℕ} {π : HPar}

lemma Rhat_j (π : HPar) (i : Pt K b → Fin N) (γ : Crd N → ℝ) :
    Rhat (fun p => jV π i p ⬝ᵥ γ) = (-idV π i) ⬝ᵥ γ := by
  unfold Rhat idV
  simp only [neg_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul]
  ring

lemma idv_ne (hK : 2 ≤ K) (hb : 1 ≤ b) (π : HPar) : idv π K b ≠ 0 := by
  have hμ := mu_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hv0 : 0 < (1 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b) := by positivity
  unfold idv; simpa using hv0

lemma ideal_Rhat (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    (idealLaw π K b).map Rhat = gaussianReal 0 (idv π K b) := by
  unfold idealLaw
  rw [Measure.map_map measurable_Rhat (measurable_jdot π _)]
  have e : (Rhat ∘ fun (γ : Crd (K * b) → ℝ) p => jV π (finProdFinEquiv : Pt K b → Fin (K * b)) p ⬝ᵥ γ)
      = fun γ => (-idV π (finProdFinEquiv : Pt K b → Fin (K * b))) ⬝ᵥ γ := by
    funext γ; exact Rhat_j π _ γ
  rw [e, map_dot, neg_dotProduct, dotProduct_neg, neg_neg, idV_idV finProdFinEquiv.injective hK hb, hu]
  rfl

lemma q_mean (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (t : ℝ) :
    qS π {T : Pt K b → ℝ | Rhat T ≤ t * √(idv π K b : ℝ)} = Phi t := by
  rw [← gauss_Iic_scale (idv_ne hK hb π) t, ← ideal_Rhat hu hK hb,
    map_measureReal_apply measurable_Rhat measurableSet_Iic]
  rfl

lemma ideal_fold (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (k : Fin K) :
    (idealLaw π K b).map (fun (T : Pt K b → ℝ) (i : Fin b) => T (k, i))
      = Measure.pi fun _ : Fin b => gaussianReal 0 1 := by
  unfold idealLaw
  rw [Measure.map_map (by fun_prop) (measurable_jdot π _)]
  have h := map_dot_eq_of_gram (fun i : Fin b => jV π (finProdFinEquiv : Pt K b → Fin (K * b)) (k, i))
    (fun i : Fin b => (Pi.single i 1 : Fin b → ℝ)) fun s t => by
      rw [jV_jV finProdFinEquiv.injective hK hb, hu]
      by_cases hst : s = t
      · subst hst; simp
      · have h1 : ((k, s) : Pt K b) ≠ (k, t) := fun h => hst (Prod.mk.inj h).2
        have h2 : (Pi.single s 1 : Fin b → ℝ) ⬝ᵥ Pi.single t 1 = 0 := by
          simp [hst]
        rw [ite_eq_right h1, ite_eq_left rfl, h2]
  refine h.trans ?_
  have e : (fun (γ : Fin b → ℝ) t => (Pi.single t 1 : Fin b → ℝ) ⬝ᵥ γ) = id := by funext γ t; simp
  rw [e, Measure.map_id]
  rfl

lemma q_dhat (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (s : ℝ) :
    qS π {T : Pt K b → ℝ | s < |Dhat T - 1|} ≤ K * chiTail b s := by
  have each : ∀ k : Fin K, (idealLaw π K b).real {T : Pt K b → ℝ | s < |sVar (fun i => T (k, i)) - 1|}
      = chiTail b s := fun k => by
    unfold chiTail
    rw [← ideal_fold hu hK hb k, map_measureReal_apply (by fun_prop) (measurableSet_sVar_tail s 1)]
    rfl
  unfold qS
  refine (measureReal_mono (Dhat_tail_subset (by omega) 1 s)).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma Dhat_add_fold (hb : 1 ≤ b) (J : Pt K b → ℝ) (r : Fin K → ℝ) :
    Dhat (fun p => J p + r p.1) = Dhat J := by
  have h := Dhat_shift hb J fun _ => 0
  simp only [add_zero] at h
  rw [Dhat_shift hb J r]; exact h.symm

lemma Dhat_tab (hb : 1 ≤ b) (θ : ℝ) {i : Pt K b → Fin N} (hi : Function.Injective i) (γ : Crd N → ℝ) :
    Dhat (tab θ (lam K θ π γ) i) = Dhat fun p => jV π i p ⬝ᵥ γ := by
  rw [tab_lam hi, ← Dhat_add_fold hb (fun p => jV π i p ⬝ᵥ γ) fun k => θ + etaV π (page i k) ⬝ᵥ γ]
  congr 1
  funext p
  rw [tV_eq, add_dotProduct]; ring

end Ideal

section Typ
variable {N K b : ℕ} [NeZero N]

lemma phi_prob {π : HPar} (hK : 2 ≤ K) (hb : 1 ≤ b) {u t : ℝ} (hu0 : 0 < u) (ht : 0 < t) :
    (stdG (Crd N)) {γ | t ≤ ∑ i, wI K b N i * phiI π u i γ} ≤ ENNReal.ofReal (totA π / N / u ^ 2 / t) := by
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  have h0 : ∀ γ, 0 ≤ ∑ i, wI K b N i * phiI π u i γ := fun γ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (phiI_mem π u i γ).1
  have iZ : Integrable (fun γ => ∑ i, wI K b N i * phiI π u i γ) (stdG (Crd N)) := by
    refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
    exact Integrable.of_bound (measurable_phiI π u i).aestronglyMeasurable 1
      (ae_of_all _ fun γ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phiI_mem π u i γ).1]; exact (phiI_mem π u i γ).2)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ht, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) iZ _).trans (phi_mean hK hb hu0)

lemma freq_err {π : HPar} (hK : 2 ≤ K) (hb : 1 ≤ b) (θ x : ℝ) {u : ℝ} (γ : Crd N → ℝ) :
    (idxLaw K b N).real {i | Rhat (tab θ (lam K θ π γ) i) - tgt θ (lam K θ π γ) i ≤ x}
      ≤ ∑ i, wI K b N i * indS π {T | Rhat T ≤ x + u} i γ + ∑ i, wI K b N i * phiI π u i γ + dltN K b N ∧
    ∑ i, wI K b N i * indS π {T | Rhat T ≤ x - u} i γ - ∑ i, wI K b N i * phiI π u i γ
      ≤ (idxLaw K b N).real {i | Rhat (tab θ (lam K θ π γ) i) - tgt θ (lam K θ π γ) i ≤ x} := by
  classical
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hd := wI_ninj (K := K) (b := b) (N := N)
  have key : ∀ i : Pt K b → Fin N, Function.Injective i →
      Rhat (tab θ (lam K θ π γ) i) - tgt θ (lam K θ π γ) i
        = Rhat (fun p => jV π i p ⬝ᵥ γ) - dltV π i ⬝ᵥ γ := fun i hi => by
    have h := tgt_sub_Rhat (π := π) hK hb θ hi γ
    rw [Rhat_j, neg_dotProduct]; linarith
  set A : Set (Pt K b → Fin N) := {i | Rhat (tab θ (lam K θ π γ) i) - tgt θ (lam K θ π γ) i ≤ x} with hA
  rw [← wI_ind A]
  constructor
  · have : ∑ i, wI K b N i * indS π {T | Rhat T ≤ x + u} i γ + ∑ i, wI K b N i * phiI π u i γ
        + ∑ i, wI K b N i * (if Function.Injective i then 0 else 1)
        ≤ ∑ i, wI K b N i * indS π {T | Rhat T ≤ x + u} i γ + ∑ i, wI K b N i * phiI π u i γ
          + dltN K b N := by gcongr
    refine le_trans ?_ this
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have h1 := indS_mem π {T | Rhat T ≤ x + u} i γ
    have h2 := phiI_mem π u i γ
    by_cases hi : Function.Injective i
    · rw [ite_eq_left hi, add_zero]
      by_cases h : Rhat (tab θ (lam K θ π γ) i) - tgt θ (lam K θ π γ) i ≤ x
      · rw [ite_eq_left (show i ∈ A from h)]
        by_cases h3 : u < |dltV π i ⬝ᵥ γ|
        · have : phiI π u i γ = 1 := by unfold phiI; rw [ite_eq_left ⟨hi, h3⟩]
          linarith [h1.1]
        · have h4 : (fun p => jV π i p ⬝ᵥ γ) ∈ {T : Pt K b → ℝ | Rhat T ≤ x + u} := by
            show Rhat (fun p => jV π i p ⬝ᵥ γ) ≤ x + u
            rw [key i hi] at h
            linarith [(abs_le.1 (not_lt.1 h3)).2]
          have : indS π {T | Rhat T ≤ x + u} i γ = 1 := by unfold indS; rw [ite_eq_left ⟨hi, h4⟩]
          linarith [h2.1]
      · rw [ite_eq_right (show i ∉ A from h)]; linarith [h1.1, h2.1]
    · rw [ite_eq_right hi]
      have : (if i ∈ A then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      linarith [h1.1, h2.1]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have h1 := indS_mem π {T | Rhat T ≤ x - u} i γ
    have h2 := phiI_mem π u i γ
    by_cases h : Rhat (tab θ (lam K θ π γ) i) - tgt θ (lam K θ π γ) i ≤ x
    · rw [ite_eq_left (show i ∈ A from h)]; linarith [h1.2, h2.1]
    · rw [ite_eq_right (show i ∉ A from h)]
      by_cases hi : Function.Injective i
      · by_cases h3 : u < |dltV π i ⬝ᵥ γ|
        · have : phiI π u i γ = 1 := by unfold phiI; rw [ite_eq_left ⟨hi, h3⟩]
          linarith [h1.2]
        · have h4 : (fun p => jV π i p ⬝ᵥ γ) ∉ {T : Pt K b → ℝ | Rhat T ≤ x - u} := fun h4 => by
            have h5 : Rhat (fun p => jV π i p ⬝ᵥ γ) ≤ x - u := h4
            refine h ?_
            rw [key i hi]
            linarith [(abs_le.1 (not_lt.1 h3)).1]
          have : indS π {T | Rhat T ≤ x - u} i γ = 0 := by unfold indS; rw [ite_eq_right fun hc => h4 hc.2]
          linarith [h2.1]
      · have : indS π {T | Rhat T ≤ x - u} i γ = 0 := by unfold indS; rw [ite_eq_right fun hc => hi hc.1]
        linarith [h2.1]

lemma freq_dhat {π : HPar} (hb : 1 ≤ b) (θ s : ℝ) (γ : Crd N → ℝ) :
    (idxLaw K b N).real {i | s < |Dhat (tab θ (lam K θ π γ) i) - 1|}
      ≤ ∑ i, wI K b N i * indS π {T | s < |Dhat T - 1|} i γ + dltN K b N := by
  classical
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hd := wI_ninj (K := K) (b := b) (N := N)
  set A : Set (Pt K b → Fin N) := {i | s < |Dhat (tab θ (lam K θ π γ) i) - 1|} with hA
  rw [← wI_ind A]
  refine le_trans ?_ (add_le_add_right hd _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have h1 := indS_mem π {T | s < |Dhat T - 1|} i γ
  by_cases hi : Function.Injective i
  · rw [ite_eq_left hi, add_zero]
    by_cases h : s < |Dhat (tab θ (lam K θ π γ) i) - 1|
    · rw [ite_eq_left (show i ∈ A from h)]
      rw [Dhat_tab hb θ hi γ] at h
      have : indS π {T | s < |Dhat T - 1|} i γ = 1 := by unfold indS; rw [ite_eq_left ⟨hi, h⟩]
      exact this.ge
    · rw [ite_eq_right (show i ∉ A from h)]; exact h1.1
  · rw [ite_eq_right hi]
    have : (if i ∈ A then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith [h1.1]

end Typ
end PriceOfTable.BB
