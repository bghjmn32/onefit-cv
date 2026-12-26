import Reciprocity.SurplusSplit
import Reciprocity.SurplusTotal
/-! # Headline: how much too long the error bar with one more fit is on average

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold)

namespace Reciprocity

open Surplus

attribute [local irreducible] gl glL

/-- **The centred loss splits into parts that involve exactly `j` training rows each.** `loss (u, w) l z` is the loss at the row `z` of
the model trained on the list of rows `l`; the seed `u` is shared by all fits, `w` is drawn afresh for each fit, and the loss averaged over
`w` does not depend on the order of the training rows. `J` is the loss minus the risk of the same model. `M u l z` is the mean of `J` at `z`
when the training rows `l` are given and the other `L - |l|` rows and `w` are averaged out. `H j u t z`, the alternating sum of `M` over the
subsets of the `j` rows `t`, is the part of `J` that involves exactly these rows and not `w`. For `j ≤ L` it has mean zero over each of its
rows and over the scored row. The mean of `J` over `w` is the sum of these parts over all sets `A` of training rows. The second moment
of `J` is `τsq`, the mean variance over `w`, plus the sum over `j` of `C(L, j)` times the second moment `σsq j` of one part. -/
theorem row_components {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (θ : Measure 𝒲) [IsProbabilityMeasure θ] (L : ℕ)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂θ = ∫ w, loss (u, w) l' z ∂θ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod θ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (J : 𝒰 × 𝒲 → List Z → Z → ℝ) (hJ : ∀ s l z, J s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (M : 𝒰 → List Z → Z → ℝ)
    (hM : ∀ u l z, M u l z
      = ∫ q : (Fin (L - l.length) → Z) × 𝒲, J (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ)
    (H : (j : ℕ) → 𝒰 → (Fin j → Z) → Z → ℝ)
    (hH : ∀ j u t z, H j u t z = ∑ A : Finset (Fin j), (-1) ^ (j - A.card) * M u (A.sort.map t) z)
    (σsq : ℕ → ℝ) (τsq : ℝ)
    (hσ : ∀ j, σsq j = ∫ q : 𝒰 × (Fin j → Z) × Z, H j q.1 q.2.1 q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P))
    (hτ : τsq = ∫ q : 𝒰 × (Fin L → Z) × Z, Var[fun w => J (q.1, w) (List.ofFn q.2.1) q.2.2; θ] ∂ν.prod ((Measure.pi fun _ => P).prod P)) :
    (∀ j ≤ L, ∀ i : Fin j, ∀ᵐ q : 𝒰 × (Fin j → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      ∫ y, H j q.1 (Function.update q.2.1 i y) q.2.2 ∂P = 0) ∧
    (∀ j ≤ L, ∀ᵐ q : 𝒰 × (Fin j → Z) ∂ν.prod (Measure.pi fun _ => P), ∫ z, H j q.1 q.2 z ∂P = 0) ∧
    (∀ᵐ q : 𝒰 × (Fin L → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      ∫ w, J (q.1, w) (List.ofFn q.2.1) q.2.2 ∂θ = ∑ A : Finset (Fin L), H A.card q.1 (q.2.1 ∘ A.orderEmbOfFin rfl) q.2.2) ∧
    ∫ q : (𝒰 × 𝒲) × (Fin L → Z) × Z, J q.1 (List.ofFn q.2.1) q.2.2 ^ 2 ∂(ν.prod θ).prod ((Measure.pi fun _ => P).prod P)
      = τsq + ∑ j ∈ range (L + 1), (L.choose j : ℝ) * σsq j := by
  have hs : SqAtL loss P (ν.prod θ) L := ⟨hmeas, hsq⟩
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  obtain rfl : J = glL loss P := by funext u S z; rw [hJ, glL_eq]
  have q := hs.mean hQ
  have hH' := fun j (hj : j ≤ L) => part_given hs hQ hM hH hj
  refine ⟨fun j hj i => ?_, fun j hj => ?_, ?_, ?_⟩
  · have mp : MeasurePreserving (fun w : (𝒰 × (Fin j → Z) × Z) × Z => (w.1.1, (Function.update w.1.2.1 i w.2, w.1.2.2)))
        ((ν.prod ((Measure.pi fun _ => P).prod P)).prod P) (ν.prod ((Measure.pi fun _ => P).prod P)) :=
      ((MeasurePreserving.id ν).prod (((PriceOfTable.update_mp' P i).prod (MeasurePreserving.id P)).comp
        (Ladder.mp_right_comm (Measure.pi fun _ : Fin j => P) P P))).comp (Ladder.mp_assoc ν ((Measure.pi fun _ : Fin j => P).prod P) P)
    filter_upwards [Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae (hH' j hj)), part_mean_row q hj i] with w h1 h2
    exact (integral_congr_ae h1).trans h2
  · filter_upwards [Measure.ae_ae_of_ae_prod ((Ladder.mp_assoc ν (Measure.pi fun _ : Fin j => P) P).quasiMeasurePreserving.ae (hH' j hj)),
      part_mean_scored q hj] with w h1 h2
    exact (integral_congr_ae h1).trans h2
  · have a : ∀ A : Finset (Fin L), ∀ᵐ w : 𝒰 × (Fin L → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
        H A.card w.1 (w.2.1 ∘ A.orderEmbOfFin rfl) w.2.2 = part Q P L A.card w.1 (w.2.1 ∘ A.orderEmbOfFin rfl) w.2.2 := fun A => by
      have hA := Finset.card_le_univ A
      rw [Fintype.card_fin] at hA
      exact ((MeasurePreserving.id ν).prod ((PriceOfTable.mp_comp_inj P (A.orderEmbOfFin rfl).injective).prod
        (MeasurePreserving.id P))).quasiMeasurePreserving.ae (hH' A.card hA)
    filter_upwards [(glL_avg hs hQ (Ladder.mp_assoc' ν (Measure.pi fun _ : Fin L => P) P) (U := fun w => w.1)
      (L := fun w => List.ofFn w.2.1) (z := fun w => w.2.2) fun w => ⟨rfl, rfl, rfl⟩).2, ae_all_iff.2 a] with w h1 h2
    rw [h1.2, Finset.sum_congr rfl fun A _ => h2 A, parts_sum, rows_ofFn]
  · have e : ∀ j ∈ range (L + 1), (L.choose j : ℝ) * σsq j = (L.choose j : ℝ) * (fwdDiff (1 : ℕ))^[j] (ov Q P ν L) 0 := fun j hj => by
      have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [hσ, ← part_second q hj']
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hH' j hj'] with w hw
      rw [hw]
    rw [hτ, own_var hs hQ, Finset.sum_congr rfl e, ← newton (ov Q P ν L) (Nat.lt_succ_self L), sub_add_cancel]
    rfl

/-- **What the error bar with one more fit reads in excess, exactly.** The setting is that of `swap_never_short_own_seeds`: `K`-fold
cross-validation of a learner that is symmetric in its training rows on average over its fresh randomness, and one more model trained on the
rows outside a new held-out set `N v` that takes `b / K` rows from every old fold. The seed `u` is shared by all fits and `w` is drawn afresh
for each fit; if `𝒰` has one point, the fits have independent seeds, and if `𝒲` has one point, there is no fresh randomness. The parts
`H j` of the centred loss are those of `row_components`. `σsq j` is the second moment of the part that involves exactly `j` training rows,
`κ j` is its mean product with itself after one of these rows and the scored row have changed places, and `τsq` is the mean variance over
the fresh randomness. Then the mean of the reading `Dhat + K Ghat` exceeds the variance of `√n (Rhat - Rbar)` by the sum of three terms.
None of them is negative: `|κ j| ≤ σsq j`, `c 1 = 0`, and `c j > 0` for `2 ≤ j ≤ L`. Two old models share `L - b` training rows; the new
model and an old one share `L - b + b / K`. The excess is zero exactly if the fresh randomness does not matter, no part involves more
than one training row, and the part with one training row is unchanged when this row and the scored row change places. -/
theorem swap_surplus {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (θ : Measure 𝒲) [IsProbabilityMeasure θ]
    (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂θ = ∫ w, loss (u, w) l' z ∂θ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod θ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (J : 𝒰 × 𝒲 → List Z → Z → ℝ) (hJ : ∀ s l z, J s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (M : 𝒰 → List Z → Z → ℝ)
    (hM : ∀ u l z, M u l z
      = ∫ q : (Fin (L - l.length) → Z) × 𝒲, J (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ)
    (H : (j : ℕ) → 𝒰 → (Fin j → Z) → Z → ℝ)
    (hH : ∀ j u t z, H j u t z = ∑ A : Finset (Fin j), (-1) ^ (j - A.card) * M u (A.sort.map t) z)
    (σsq κ : ℕ → ℝ) (τsq : ℝ)
    (hσ : ∀ j, σsq j = ∫ q : 𝒰 × (Fin j → Z) × Z, H j q.1 q.2.1 q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P))
    (hκ : ∀ i, κ (i + 1) = ∫ q : 𝒰 × (Fin i → Z) × (Z × Z),
        H (i + 1) q.1 (Fin.snoc q.2.1 q.2.2.1) q.2.2.2 * H (i + 1) q.1 (Fin.snoc q.2.1 q.2.2.2) q.2.2.1
          ∂ν.prod ((Measure.pi fun _ => P).prod (P.prod P)))
    (hτ : τsq = ∫ q : 𝒰 × (Fin L → Z) × Z, Var[fun w => J (q.1, w) (List.ofFn q.2.1) q.2.2; θ] ∂ν.prod ((Measure.pi fun _ => P).prod P))
    (c : ℕ → ℝ) (hc : ∀ j, c j = K * ((L.choose j : ℝ) - (L - b + b / K).choose j) - L * (L - b).choose (j - 1))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱))
    (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ))
    (e e' : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u w w' v p, e (x, (u, w, w'), v) p = loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (he' : ∀ x u w w' v p, e' (x, (u, w, w'), v) p = loss (u, w') ((ord (univ \ N v)).map x) (x p))
    (Rhat Rbar Dhat Ghat : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u w w' v, Rbar (x, (u, w, w'), v)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hGhat : ∀ x s v, Ghat (x, s, v) = (∑ k, (∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) p
        - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) / 2) / K) :
    Integrable (fun ω => Dhat ω + K * Ghat ω) μ ∧
    ∫ ω, (Dhat ω + K * Ghat ω) ∂μ - Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ]
      = K * τsq + L * ∑ j ∈ Icc 1 L, ((L - b).choose (j - 1) : ℝ) * (σsq j - κ j) + ∑ j ∈ Icc 2 L, c j * σsq j ∧
    0 ≤ τsq ∧ (∀ j ∈ Icc 1 L, |κ j| ≤ σsq j) ∧ c 1 = 0 ∧ (∀ j ∈ Icc 2 L, 0 < c j) ∧
    (∫ ω, (Dhat ω + K * Ghat ω) ∂μ = Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ↔
      τsq = 0 ∧ (∀ j ∈ Icc 2 L, σsq j = 0) ∧ κ 1 = σsq 1) := by
  subst hμ
  have hs : SqAtL loss P (ν.prod θ) L := ⟨hmeas, hsq⟩
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  obtain rfl : J = glL loss P := by funext u S z; rw [hJ, glL_eq]
  have q := hs.mean hQ
  -- the numbers of rows
  have hβ : K * (b / K) = b := Nat.mul_div_cancel' hKb
  have hK1 : 1 ≤ K := by omega
  have hb2 : 2 ≤ b := hb.trans (Nat.div_le_self b K)
  have hlt : b / K < b := Nat.div_lt_self (by omega) (by omega)
  have hbL : b ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left b (by omega)
  have hLh : L = K * (b - b / K) := by rw [hL, Nat.mul_sub, hβ, Nat.sub_mul, one_mul]
  have hhL : L - (b - b / K) = L - b + b / K := by omega
  have hLb : (K - 2) * b = L - b := by have := PriceOfTable.m0_add hK b; rw [← hL] at this; omega
  -- the parts are differences of the two curves
  have hH' := fun j (hj : j ≤ L) => part_given hs hQ hM hH hj
  have s1 : ∀ j ≤ L, σsq j = (fwdDiff (1 : ℕ))^[j] (ov Q P ν L) 0 := fun j hj => by
    rw [hσ, ← part_second q hj]
    refine integral_congr_ae ?_
    filter_upwards [hH' j hj] with w hw
    rw [hw]
  have k1 : ∀ i, i + 1 ≤ L → κ (i + 1) = (fwdDiff (1 : ℕ))^[i] (recip Q P ν L) 0 := fun i hi => by
    rw [hκ, ← part_swap q hi]
    refine integral_congr_ae ?_
    filter_upwards [(mp_put_last (i := i) P ν).quasiMeasurePreserving.ae (hH' (i + 1) hi),
      ((mp_put_last (i := i) P ν).comp (mp_flip_rows P ν)).quasiMeasurePreserving.ae (hH' (i + 1) hi)] with w hw hw'
    exact congrArg₂ (· * ·) hw hw'
  have s0 : ∀ j, 0 ≤ σsq j := fun j => by rw [hσ]; exact integral_nonneg fun w => sq_nonneg _
  have k2 : ∀ j ∈ Icc 1 L, |κ j| ≤ σsq j := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hκ, hσ]
    exact swap_le ((memLp_congr_ae (hH' (i + 1) h2)).2 (part_sq q h2))
  have t0 : 0 ≤ τsq := by rw [hτ]; exact integral_nonneg fun w => variance_nonneg _ _
  have t1 : τsq = ownD loss P (ν.prod θ) L - ov Q P ν L L := hτ.trans (own_var hs hQ)
  -- the weights
  obtain ⟨w1, w2⟩ := weight_pos (K := K) (h := b - b / K) (m := L - b) hLh (by omega) (by omega) (by omega)
  rw [hhL] at w1 w2
  have c1 : c 1 = 0 := by rw [hc]; exact w1
  have c2 : ∀ j ∈ Icc 2 L, 0 < c j := fun j hj => by rw [hc]; exact w2 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  -- the mean of the reading
  have hh0 : (0 : ℝ) < ((b - b / K : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - b / K by omega)
  have hLhR : (L : ℝ) = K * ((b - b / K : ℕ) : ℝ) := by exact_mod_cast hLh
  have eS : ∀ S : ℝ, K * (S / 2 / K) = K * ((b - b / K : ℕ) : ℝ) / (2 * ((b - b / K : ℕ) : ℝ)) * (S / K) := fun S => by field_simp
  obtain ⟨r1, r2, r3, -⟩ := swap_never_short_own_seeds P ν θ ρ K b L (b - b / K) hK hKb hb hL rfl loss hsym hmeas hsq (glL loss P) hJ
    (ownD loss P (ν.prod θ) L) rfl _ (fun _ => rfl) ord hord N hNm hN _ rfl e e' he he' Rhat Rbar Dhat (fun ω => K * Ghat ω) hRhat hRbar
    hDhat fun x s v => by
      rw [hGhat, hLhR, ← Finset.sum_div]
      exact eS _
  have eR := own_cov hs hQ (c := L - (b - b / K)) (Nat.sub_le _ _)
  -- the variance
  have hs' : SqAtL loss P (ν.prod θ) ((K - 1) * b) := hL ▸ hs
  have hl : ∀ k : Fin K, (ord (outFold K b k) : Multiset (Fin K × Fin b)) = (outFold K b k).val := fun k => hord _
  have e1 : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [e1] at he hRbar
  have he1 : ∀ ω p, e ω p = foldFit loss p.1 ω.2.1 ((ord (outFold K b p.1)).map ω.1) (ω.1 p) :=
    fun ω p => he ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
  have hRb : ∀ ω, Rbar ω = (∑ k, ∫ ζ, foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) ζ ∂P) / K :=
    fun ω => hRbar ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2
  have v : Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ)]
      = ownD loss P (ν.prod θ) L + L * recip Q P ν L (L - b) := by
    simp only [hRhat, hRb, he1]
    rw [← hLb]
    have := own_cv_var_forget (ρ := ρ) hs' hQ hK1 (by omega) hl
    rw [← hL] at this
    exact this
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ)) := by
    have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) (ω.1 p)) / K :=
      fun ω => by rw [hDhat]; simp only [svar_foldRows, he1]
    exact ((mp_forget (ρ := ρ)).integrable_comp_of_integrable (own_dhat_mean hs' hK1 hb2 hl).1).congr
      (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have G1 : Integrable (fun ω => K * Ghat ω) ((Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ)) :=
    (r1.sub D1).congr (Filter.Eventually.of_forall fun ω => add_sub_cancel_left (Dhat ω) (K * Ghat ω))
  have K0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have key : ∫ ω, (Dhat ω + K * Ghat ω) ∂(Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ)
      - Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ)]
      = K * τsq + L * ∑ j ∈ Icc 1 L, ((L - b).choose (j - 1) : ℝ) * (σsq j - κ j) + ∑ j ∈ Icc 2 L, c j * σsq j := by
    have t := surplus_sum (K := K) (L := L) (m := L - b) (m' := L - b + b / K) (by omega) (by omega) s1 k1 hc c1
    have hq : (L : ℝ) / ((b - b / K : ℕ) : ℝ) = K := by rw [hLhR]; field_simp
    rw [integral_add D1 G1, r2, r3, v, hq, eR, hhL, add_assoc, ← t, t1]
    ring
  refine ⟨r1, key, t0, k2, c1, c2, ?_⟩
  rw [← sub_eq_zero, key]
  exact surplus_zero K0 (by omega) t0 s0 k2 c2

end Reciprocity
