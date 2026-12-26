import Reciprocity.RowReadings
import Reciprocity.RowShares
/-! # Headline: the omitted covariance when the randomness is attached to rows

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Cov
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {F H : (Pt K b → Z) × (𝒰 × Z) → ℝ}

lemma l2_mean (h : L2 P (ν.prod P) F) (m : ∀ x u, ∫ z, F (x, (u, z)) ∂P = 0) : ∫ q, F q ∂(dataLaw K b P).prod (ν.prod P) = 0 := by
  have a := measurePreserving_prodAssoc (dataLaw K b P) ν P
  have i := h.sq.integrable one_le_two
  rw [← Ladder.mp_integral a i.aestronglyMeasurable]
  exact (integral_prod _ (a.integrable_comp_of_integrable i)).trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => m w.1 w.2))

lemma cov_two (h : L2 P (ν.prod P) F) (h' : L2 P (ν.prod P) H) (m : ∀ x u, ∫ z, F (x, (u, z)) ∂P = 0)
    (m' : ∀ x u, ∫ z, H (x, (u, z)) ∂P = 0) :
    cov[F, H; (dataLaw K b P).prod (ν.prod P)] = ∫ q, F q * H q ∂(dataLaw K b P).prod (ν.prod P) := by
  unfold covariance
  simp only [l2_mean h m, l2_mean h' m', sub_zero]

/-- Two copies of a model that share the randomness and the data in the rows `B`, with independent data in all other rows. -/
theorem cov_keep (h : L2 P (ν.prod P) F) (m : ∀ x u, ∫ z, F (x, (u, z)) ∂P = 0) (B : Finset (Pt K b)) :
    cov[fun ω : (Pt K b → Z) × ((Pt K b → Z) × (𝒰 × Z)) => F (ω.1, ω.2.2),
        fun ω => F (fun p => if p ∈ B then ω.1 p else ω.2.1 p, ω.2.2); (dataLaw K b P).prod ((dataLaw K b P).prod (ν.prod P))]
      = avg2 P (ν.prod P) (univ \ B) F := by
  have e : ∀ x y : Pt K b → Z, (fun p => if p ∈ B then x p else y p) = put (univ \ B) x y := fun x y => by
    funext p; by_cases hp : p ∈ B <;> simp [put, hp]
  simp only [e]
  have p1 : MeasurePreserving (fun ω : (Pt K b → Z) × ((Pt K b → Z) × (𝒰 × Z)) => (ω.1, ω.2.2))
      ((dataLaw K b P).prod ((dataLaw K b P).prod (ν.prod P))) ((dataLaw K b P).prod (ν.prod P)) :=
    (MeasurePreserving.id _).prod measurePreserving_snd
  have p2 : MeasurePreserving (fun ω : (Pt K b → Z) × ((Pt K b → Z) × (𝒰 × Z)) => (put (univ \ B) ω.1 ω.2.1, ω.2.2))
      ((dataLaw K b P).prod ((dataLaw K b P).prod (ν.prod P))) ((dataLaw K b P).prod (ν.prod P)) :=
    ((Ladder.mp_put P (univ \ B)).prod (MeasurePreserving.id (ν.prod P))).comp (Ladder.mp_assoc' _ _ _)
  have i := h.sq.integrable one_le_two
  have m1 : ∫ ω : (Pt K b → Z) × ((Pt K b → Z) × (𝒰 × Z)), F (ω.1, ω.2.2) ∂(dataLaw K b P).prod ((dataLaw K b P).prod (ν.prod P)) = 0 :=
    (Ladder.mp_integral p1 i.aestronglyMeasurable).trans (l2_mean h m)
  have m2 : ∫ ω : (Pt K b → Z) × ((Pt K b → Z) × (𝒰 × Z)), F (put (univ \ B) ω.1 ω.2.1, ω.2.2)
      ∂(dataLaw K b P).prod ((dataLaw K b P).prod (ν.prod P)) = 0 :=
    (Ladder.mp_integral p2 i.aestronglyMeasurable).trans (l2_mean h m)
  unfold covariance
  simp only [m1, m2, sub_zero]
  have c := (Ladder.mp_assoc (dataLaw K b P) (dataLaw K b P) (ν.prod P)).comp
    (Ladder.mp_right_comm (dataLaw K b P) (ν.prod P) (dataLaw K b P))
  have I := Ladder.int_mul (h.sq.comp_measurePreserving p1) (h.sq.comp_measurePreserving p2)
  have J : Integrable (fun q : ((Pt K b → Z) × (𝒰 × Z)) × (Pt K b → Z) => F q.1 * F (put (univ \ B) q.1.1 q.2, q.1.2))
      (((dataLaw K b P).prod (ν.prod P)).prod (dataLaw K b P)) := c.integrable_comp_of_integrable I
  refine (Ladder.mp_integral c I.aestronglyMeasurable).symm.trans ((integral_prod _ J).trans ?_)
  have k : ∀ q : (Pt K b → Z) × (𝒰 × Z), ∫ y, F q * F (put (univ \ B) q.1 y, q.2) ∂dataLaw K b P = F q * avgOver P (univ \ B) F q :=
    fun q => integral_const_mul _ _
  simp only [k]
  rw [avg_adj h (h.avg _) (ignores_avg _ _)]
  unfold avg2
  simp only [sq]

end Cov

/-- **The omitted covariance when the randomness is attached to rows.** `loss u S x z` is the loss at the row `z` of the model that is
trained on the rows `S` of the sample `x` with the randomness `u`; it reads the sample only in `S` (`hloc`). The randomness `u` is shared
by all fits and may refer to the rows by name or by their place in the training list: bootstrap lists, orders of presentation, a fixed
random state. Given `u` the model need not be symmetric in its rows. The one symmetry that is assumed is `hsym`: a renaming of the rows
can be undone by a change of `u` that preserves its law. `g`, `J`, `Rhat`, `Rbar`, `D` and `C` are as in `slope_times_reciprocity`; the
means run over `u` as well. There is a curve `R` such that `R c` is the covariance, at one new row, of the centred losses of two copies
of a model that share the randomness and the data of `c` of their `L = (K - 1) b` training rows. Two models trained on different sets of
rows that share `c` of them have at most this covariance. The increments of `R` do not decrease, `R L = D`, the variance of
cross-validation is `D + C`, and `|C|` is at most the slope `L (R (m+1) - R m)` at `m = (K - 2) b`. With `a r = r (m)_{r-1} / (L-1)_{r-1}`,
for every `c ≤ L` and every function `A` that is concave on `[0,1]` and lies above the points `((c.choose r) / (L.choose r), a r)`, the
slope is at most `A (R c / D) D`. If `A` is largest at `s`, the slope is also at most `A (max x s) D` for every `x ≤ R c / D`, so that a
correlation measured with two models on different sets of rows may be used. No stability is assumed. In the library: `exists_curve`,
`cov_keep`, `mul_le_shared`, `rowCross_le`, `IsCurve.envelope`, `IsCurve.envelope_flat`. -/
theorem omitted_covariance_le_envelope_row_randomness {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K b L m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (loss : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (hloc : ∀ u S x y z, (∀ p ∈ S, x p = y p) → loss u S x z = loss u S y z)
    (hsym : ∀ (σ : Equiv.Perm (Fin K × Fin b)) (S : Finset (Fin K × Fin b)), S.card = L → ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u x z, loss (φ u) (S.map σ.toEmbedding) x z = loss u S (x ∘ σ) z)
    (hmeas : ∀ S, S.card = L → Measurable fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2)
    (hsq : ∀ S, S.card = L → MemLp (fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2) 2
      ((Measure.pi fun _ => P).prod (ν.prod P)))
    (g : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ) (hg : ∀ u S x z, g u S x z = loss u S x z - ∫ ζ, loss u S x ζ ∂P)
    (J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ) (hJ : ∀ x u p, J (x, u) p = g u (univ.filter fun q => q.1 ≠ p.1) x (x p))
    (Rhat Rbar : (Fin K × Fin b → Z) × 𝒰 → ℝ)
    (hRhat : ∀ x u, Rhat (x, u) = (∑ p, loss u (univ.filter fun q => q.1 ≠ p.1) x (x p)) / (K * b))
    (hRbar : ∀ x u, Rbar (x, u) = (∑ k, ∫ ζ, loss u (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) x ζ ∂P) / K)
    (D C : ℝ) (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (a : ℕ → ℝ) (ha : ∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) :
    ∃ R : ℕ → ℝ,
      (∀ S B : Finset (Fin K × Fin b), S.card = L → B ⊆ S →
        cov[fun ω : (Fin K × Fin b → Z) × (Fin K × Fin b → Z) × 𝒰 × Z => g ω.2.2.1 S ω.1 ω.2.2.2,
          fun ω => g ω.2.2.1 S (fun p => if p ∈ B then ω.1 p else ω.2.1 p) ω.2.2.2;
          (Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (ν.prod P))] = R B.card) ∧
      (∀ S S' : Finset (Fin K × Fin b), S.card = L → S'.card = L →
        cov[fun ω : (Fin K × Fin b → Z) × 𝒰 × Z => g ω.2.1 S ω.1 ω.2.2, fun ω => g ω.2.1 S' ω.1 ω.2.2;
          (Measure.pi fun _ => P).prod (ν.prod P)] ≤ R (S ∩ S').card) ∧
      (∀ c c', c ≤ c' → c' + 1 ≤ L → R (c + 1) - R c ≤ R (c' + 1) - R c') ∧ R L = D ∧
      Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] = D + C ∧
      |C| ≤ L * (R (m + 1) - R m) ∧
      ∀ c ≤ L, ∀ A : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A → (∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r)) →
        L * (R (m + 1) - R m) ≤ A (R c / D) * D ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (∀ t ∈ Set.Icc (0 : ℝ) 1, A t ≤ A s) → ∀ x ≤ R c / D, L * (R (m + 1) - R m) ≤ A (max x s) * D := by
  subst hL hm
  have h : RowFit loss P ν ((K - 1) * b) := ⟨hloc, hmeas, hsq⟩
  obtain ⟨R, hR⟩ : ∃ R, IsCurve loss P ν ((K - 1) * b) R := exists_curve h hsym
  have hK1 : 1 ≤ K := by omega
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have hLn : (K - 1) * b ≤ K * b := Nat.mul_le_mul_right b (Nat.sub_le K 1)
  have hn : ((K : ℝ) * b) ≠ 0 := by
    have : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have eg : ∀ S x u z, g u S x z = cl loss P S (x, (u, z)) := fun S x u z => hg u S x z
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at hJ hRhat hRbar
  have eJ : ∀ p ω, J ω p = diag p (cl loss P (outFold K b p.1)) ω := fun p ω => (hJ ω.1 ω.2 p).trans (eg _ _ _ _)
  have sJ : ∀ p : Fin K × Fin b, ∫ ω, J ω p ^ 2 ∂(dataLaw K b P).prod ν = R ((K - 1) * b) := fun p => by
    simp only [eJ]
    have hp : p ∈ (univ \ outFold K b p.1 : Finset (Fin K × Fin b)) := by simp [mem_outFold]
    rw [Ladder.integral_diag_sq P ν ((cl_ignores hloc _).free hp) (h.l2 (card_outFold p.1)).meas, hR.full h (card_outFold p.1)]
  have eD : R ((K - 1) * b) = D := by
    rw [hD]
    show _ = (∑ p, ∫ ω, J ω p ^ 2 ∂(dataLaw K b P).prod ν) / (K * b)
    rw [Finset.sum_congr rfl fun p _ => sJ p, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; field_simp
  have eC : C = rowCross loss P ν := by
    rw [hC]; simp only [eJ]; rfl
  refine ⟨R, fun S B hS hB => ?_, fun S S' hS hS' => ?_, fun c c' hcc hc => hR.step h hLn hcc hc, eD, ?_, ?_, ?_⟩
  · simp only [eg]
    exact (cov_keep (h.l2 hS) (cl_mean S) B).trans (hR S B hS hB)
  · simp only [eg]
    refine (cov_two (h.l2 hS) (h.l2 hS') (cl_mean S) (cl_mean S')).trans_le ?_
    have x := mul_le_shared (h.l2 hS) (h.l2 hS') (cl_ignores hloc S) (cl_ignores hloc S')
    rw [hR S _ hS Finset.inter_subset_left, hR S' _ hS' Finset.inter_subset_right] at x
    linarith
  · have e : (fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω)) = fun w : (Fin K × Fin b → Z) × 𝒰 => √((K : ℝ) * b)
        * ((∑ p : Fin K × Fin b, loss w.2 (outFold K b p.1) w.1 (w.1 p)) / (K * b)
          - (∑ k, ∫ ζ, loss w.2 (outFold K b k) w.1 ζ ∂P) / K) := by
      funext w
      rw [show Rhat w = _ from hRhat w.1 w.2, show Rbar w = _ from hRbar w.1 w.2]
    rw [e]
    refine (row_cv₀ h hK1 hb).1.trans ?_
    rw [Finset.sum_congr rfl fun k _ => hR.full h (card_outFold k), Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ← eD, eC]
    field_simp
  · rw [eC]; exact rowCross_le h hR hK1 hb
  · intro c hc A hA hA1
    rw [← eD]
    have w : ∀ r ≤ (K - 1) * b, ordWt ((K - 1) * b) ((K - 2) * b) r ≤ A ((c.choose r : ℝ) / ((K - 1) * b).choose r) := fun r hr =>
      (ha r).symm.trans_le (hA1 r hr)
    exact ⟨hR.envelope h hLn hc (by omega) hA w, fun s hs hs1 x hx => hR.envelope_flat h hLn hc (by omega) hA w hs hs1 hx⟩

end Reciprocity
