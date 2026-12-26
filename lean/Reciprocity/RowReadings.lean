import Reciprocity.RowFolds
/-! # What the error bar reads when the randomness is attached to rows

The sample variance of the held-out losses of a fold is unbiased for the second moment of the centred loss of its model, and the sample
variance of the differences of two models for the mean squared difference of their centred losses. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Read
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b n n' : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {loss loss' : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ} {R : ℕ → ℝ} {S S' B : Finset (Pt K b)}

lemma unseen_cl (h : RowFit loss P ν n) (hS : S.card = n) (hB : ∀ p ∈ B, p ∉ S) : Unseen P ν B (cl loss P S) where
  meas := (h.l2 hS).meas
  sq := (h.l2 hS).sq
  mean := Filter.Eventually.of_forall fun w => cl_mean S w.1 w.2
  free p hp x y w := (cl_ignores h.loc S).update (by simp [hB p hp]) x y w

/-- For almost every sample and seed the centred loss is integrable over a fresh row. -/
lemma cl_ae (h : RowFit loss P ν n) (hS : S.card = n) :
    ∀ᵐ w : (Pt K b → Z) × 𝒰 ∂(dataLaw K b P).prod ν, Integrable (fun z => cl loss P S (w.1, (w.2, z))) P :=
  ((measurePreserving_prodAssoc (dataLaw K b P) ν P).integrable_comp_of_integrable ((h.l2 hS).sq.integrable one_le_two)).prod_right_ae

lemma unseen_cl_sub (h : RowFit loss P ν n) (h' : RowFit loss' P ν n') (hS : S.card = n) (hS' : S'.card = n') (hB : ∀ p ∈ B, p ∉ S)
    (hB' : ∀ p ∈ B, p ∉ S') : Unseen P ν B fun w => cl loss P S w - cl loss' P S' w where
  meas := (h.l2 hS).meas.sub (h'.l2 hS').meas
  sq := (h.l2 hS).sq.sub (h'.l2 hS').sq
  mean := by
    filter_upwards [cl_ae h hS, cl_ae h' hS'] with w h1 h2
    rw [integral_sub h1 h2, cl_mean, cl_mean, sub_zero]
  free p hp x y w := by
    show cl loss P S _ - cl loss' P S' _ = cl loss P S _ - cl loss' P S' _
    rw [(cl_ignores h.loc S).update (by simp [hB p hp]) x y w, (cl_ignores h'.loc S').update (by simp [hB' p hp]) x y w]

/-- The sample variance of the held-out losses of one model. -/
theorem row_read (h : RowFit loss P ν n) (hS : S.card = n) (hB2 : 2 ≤ B.card) (hB : ∀ p ∈ B, p ∉ S) :
    Integrable (fun w : (Pt K b → Z) × 𝒰 => svar B fun p => loss w.2 S w.1 (w.1 p)) ((dataLaw K b P).prod ν) ∧
    ∫ w : (Pt K b → Z) × 𝒰, svar B (fun p => loss w.2 S w.1 (w.1 p)) ∂(dataLaw K b P).prod ν
      = ∫ q, cl loss P S q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) :=
  (unseen_cl h hS hB).reading hB2 (d := fun p w => loss w.2 S w.1 (w.1 p)) (s := fun w => ∫ ζ, loss w.2 S w.1 ζ ∂P) fun p _ w => by
    show _ = (loss w.2 S w.1 (w.1 p) - ∫ ζ, loss w.2 S w.1 ζ ∂P) + _
    ring

/-- The sample variance of the differences of the held-out losses of two models. -/
theorem row_read_two (h : RowFit loss P ν n) (h' : RowFit loss' P ν n') (hS : S.card = n) (hS' : S'.card = n') (hB2 : 2 ≤ B.card)
    (hB : ∀ p ∈ B, p ∉ S) (hB' : ∀ p ∈ B, p ∉ S') :
    Integrable (fun w : (Pt K b → Z) × 𝒰 => svar B fun p => loss w.2 S w.1 (w.1 p) - loss' w.2 S' w.1 (w.1 p)) ((dataLaw K b P).prod ν) ∧
    ∫ w : (Pt K b → Z) × 𝒰, svar B (fun p => loss w.2 S w.1 (w.1 p) - loss' w.2 S' w.1 (w.1 p)) ∂(dataLaw K b P).prod ν
      = ∫ q, (cl loss P S q - cl loss' P S' q) ^ 2 ∂(dataLaw K b P).prod (ν.prod P) :=
  (unseen_cl_sub h h' hS hS' hB hB').reading hB2 (d := fun p w => loss w.2 S w.1 (w.1 p) - loss' w.2 S' w.1 (w.1 p))
    (s := fun w => ∫ ζ, loss w.2 S w.1 ζ ∂P - ∫ ζ, loss' w.2 S' w.1 ζ ∂P) fun p _ w => by
      show _ = (loss w.2 S w.1 (w.1 p) - ∫ ζ, loss w.2 S w.1 ζ ∂P) - (loss' w.2 S' w.1 (w.1 p) - ∫ ζ, loss' w.2 S' w.1 ζ ∂P) + _
      ring

/-- The average within-fold sample variance is unbiased for the within part. -/
theorem row_dhat (h : RowFit loss P ν ((K - 1) * b)) (hb : 2 ≤ b) :
    Integrable (fun w : (Pt K b → Z) × 𝒰 => (∑ k, svar (foldRows b k) fun p => loss w.2 (outFold K b k) w.1 (w.1 p)) / K)
      ((dataLaw K b P).prod ν) ∧
    ∫ w : (Pt K b → Z) × 𝒰, (∑ k, svar (foldRows b k) fun p => loss w.2 (outFold K b k) w.1 (w.1 p)) / K ∂(dataLaw K b P).prod ν
      = (∑ k, ∫ q, cl loss P (outFold K b k) q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K := by
  have r := fun k : Fin K => row_read (B := foldRows b k) h (card_outFold k) (by rw [card_foldRows]; exact hb) fun p hp => foldRows_out hp
  refine ⟨(integrable_finsetSum _ fun k _ => (r k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (r k).1, Finset.sum_congr rfl fun k _ => (r k).2]

/-- The covariances of the pairs of held-out losses in different folds, summed and divided by the number of rows. -/
noncomputable def rowCross (loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) : ℝ :=
  (∑ p : Pt K b, ∑ q : Pt K b with q.1 ≠ p.1,
    ∫ w, diag p (cl loss P (outFold K b p.1)) w * diag q (cl loss P (outFold K b q.1)) w ∂(dataLaw K b P).prod ν) / (K * b)

/-- The cross part is at most `L` increments of the curve. -/
theorem rowCross_le (h : RowFit loss P ν ((K - 1) * b)) (hR : IsCurve loss P ν ((K - 1) * b) R) (hK : 1 ≤ K) (hb : 1 ≤ b) :
    |rowCross loss P ν| ≤ ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) := by
  have hn : (0 : ℝ) < K * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  unfold rowCross
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ p : Pt K b, ∑ q : Pt K b with q.1 ≠ p.1,
        ∫ w, diag p (cl loss P (outFold K b p.1)) w * diag q (cl loss P (outFold K b q.1)) w ∂(dataLaw K b P).prod ν|
      ≤ ∑ p : Pt K b, ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
        refine (Finset.sum_le_sum fun q hq => fold_pair h hR (Finset.mem_filter.1 hq).2).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, show (univ.filter fun q : Pt K b => q.1 ≠ p.1).card = (K - 1) * b from card_outFold p.1]
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast; ring

/-- The variance of cross-validation. -/
theorem row_cv₀ (h : RowFit loss P ν ((K - 1) * b)) (hK : 1 ≤ K) (hb : 1 ≤ b) :
    Var[fun w : (Pt K b → Z) × 𝒰 => √((K : ℝ) * b) * ((∑ p : Pt K b, loss w.2 (outFold K b p.1) w.1 (w.1 p)) / (K * b)
        - (∑ k, ∫ ζ, loss w.2 (outFold K b k) w.1 ζ ∂P) / K); (dataLaw K b P).prod ν]
      = (∑ k, ∫ q, cl loss P (outFold K b k) q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K + rowCross loss P ν ∧
    AEMeasurable (fun w : (Pt K b → Z) × 𝒰 => √((K : ℝ) * b) * ((∑ p : Pt K b, loss w.2 (outFold K b p.1) w.1 (w.1 p)) / (K * b)
        - (∑ k, ∫ ζ, loss w.2 (outFold K b k) w.1 ζ ∂P) / K)) ((dataLaw K b P).prod ν) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have u := fun k : Fin K => unseen_cl (B := foldRows b k) h (card_outFold k) fun p hp => foldRows_out hp
  have mem : ∀ p : Pt K b, p ∈ foldRows b p.1 := fun p => Finset.mem_map.2 ⟨p.2, Finset.mem_univ _, rfl⟩
  have v := var_split (μ := (dataLaw K b P).prod ν) hK hb (J := fun p => atRow (cl loss P (outFold K b p.1)) p)
    (fun p => ((u p.1).atRow_sq (mem p)).1) (fun p => (u p.1).mean_zero (mem p))
    (D := fun k => ∫ q, cl loss P (outFold K b k) q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) (fun p => ((u p.1).atRow_sq (mem p)).2)
    fun p q hpq hne => by
      have mq : q ∈ foldRows b p.1 := hpq ▸ mem q
      have := (u p.1).orth (mem p) mq hne.symm
      rw [hpq]; exact this
  have dev : ∀ w : (Pt K b → Z) × 𝒰, (∑ p : Pt K b, loss w.2 (outFold K b p.1) w.1 (w.1 p)) / (K * b)
      - (∑ k, ∫ ζ, loss w.2 (outFold K b k) w.1 ζ ∂P) / K = (∑ p : Pt K b, atRow (cl loss P (outFold K b p.1)) p w) / (K * b) := fun w => by
    have e : ∑ p : Pt K b, atRow (cl loss P (outFold K b p.1)) p w
        = ∑ p : Pt K b, loss w.2 (outFold K b p.1) w.1 (w.1 p) - b * ∑ k, ∫ ζ, loss w.2 (outFold K b k) w.1 ζ ∂P := by
      unfold atRow cl
      rw [Finset.sum_sub_distrib, Fintype.sum_prod_type (f := fun p : Pt K b => ∫ ζ, loss w.2 (outFold K b p.1) w.1 ζ ∂P)]
      simp [Finset.mul_sum]
    rw [e]; field_simp
  have m : AEMeasurable (fun w : (Pt K b → Z) × 𝒰 => √((K : ℝ) * b) *
      ((∑ p : Pt K b, atRow (cl loss P (outFold K b p.1)) p w) / (K * b))) ((dataLaw K b P).prod ν) := by
    refine (((Finset.measurable_fun_sum _ fun p _ => ?_).div_const _).const_mul _).aemeasurable
    exact Ladder.measurable_diag p (h.l2 (card_outFold p.1)).meas
  have e : (fun w : (Pt K b → Z) × 𝒰 => √((K : ℝ) * b) * ((∑ p : Pt K b, loss w.2 (outFold K b p.1) w.1 (w.1 p)) / (K * b)
        - (∑ k, ∫ ζ, loss w.2 (outFold K b k) w.1 ζ ∂P) / K))
      = fun w => √((K : ℝ) * b) * ((∑ p : Pt K b, atRow (cl loss P (outFold K b p.1)) p w) / (K * b)) := funext fun w => by rw [← dev w]
  rw [e]
  exact ⟨v, m⟩

/-- The variance of cross-validation, when a further independent choice is part of the probability space. -/
theorem row_cv {𝒱 : Type*} [MeasurableSpace 𝒱] {ρ : Measure 𝒱} [IsProbabilityMeasure ρ] (h : RowFit loss P ν ((K - 1) * b)) (hK : 1 ≤ K)
    (hb : 1 ≤ b) :
    Var[fun ω : (Pt K b → Z) × (𝒰 × 𝒱) => √((K : ℝ) * b) * ((∑ p : Pt K b, loss ω.2.1 (outFold K b p.1) ω.1 (ω.1 p)) / (K * b)
        - (∑ k, ∫ ζ, loss ω.2.1 (outFold K b k) ω.1 ζ ∂P) / K); (dataLaw K b P).prod (ν.prod ρ)]
      = (∑ k, ∫ q, cl loss P (outFold K b k) q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K + rowCross loss P ν :=
  (mp_forget.variance_fun_comp (row_cv₀ h hK hb).2).trans (row_cv₀ h hK hb).1

end Read

end Reciprocity
