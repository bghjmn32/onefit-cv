import Reciprocity.CoupledSeed
/-! # Pairs of fits that depend on each other in any way

Two fits with the same curve, whose seeds may be dependent. The covariance of two held-out losses at rows that lie in each other's training
sets is at most one increment of the curve, and the mean squared difference of the two centred losses at a new row is at least twice the drop
of the curve down to the number of shared rows. `coupled_curve` states these facts for any finite set of rows. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)

namespace Reciprocity

section Pairs
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b n : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {loss loss' : Ω → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ} {R : ℕ → ℝ} {S S' : Finset (Pt K b)}

/-- Held-out losses of two fits, at rows that lie in each other's training sets. -/
theorem two_fit_pair (h : RowFit loss P ν n) (h' : RowFit loss' P ν n) (hR : IsCurve loss P ν n R) (hR' : IsCurve loss' P ν n R)
    (hS : S.card = n) (hS' : S'.card = n) {i j : Pt K b} (hi : i ∉ S) (hj : j ∉ S') (hi' : i ∈ S') (hj' : j ∈ S) :
    |∫ w, diag i (cl loss P S) w * diag j (cl loss' P S') w ∂(dataLaw K b P).prod ν| ≤ R ((S ∩ S').card + 1) - R (S ∩ S').card := by
  have x := cross_le (h.l2 hS) (h'.l2 hS') (cl_ignores h.loc _) (cl_ignores h'.loc _) hi hj hi' hj' (cl_mean _) (cl_mean _)
  rw [hR _ _ hS (Finset.insert_subset hj' Finset.inter_subset_left), hR _ _ hS Finset.inter_subset_left,
    hR' _ _ hS' (Finset.insert_subset hi' Finset.inter_subset_right), hR' _ _ hS' Finset.inter_subset_right,
    Finset.card_insert_of_notMem fun h => hj (Finset.mem_inter.1 h).2, Finset.card_insert_of_notMem fun h => hi (Finset.mem_inter.1 h).1] at x
  linarith

/-- The mean squared difference of two fits at a new row. -/
theorem two_fit_gap (h : RowFit loss P ν n) (h' : RowFit loss' P ν n) (hR : IsCurve loss P ν n R) (hR' : IsCurve loss' P ν n R)
    (hS : S.card = n) (hS' : S'.card = n) :
    2 * (R n - R (S ∩ S').card) ≤ ∫ q, (cl loss P S q - cl loss' P S' q) ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
  have a := h.l2 hS
  have a' := h'.l2 hS'
  have x := mul_le_shared a a' (cl_ignores h.loc S) (cl_ignores h'.loc S')
  rw [hR S _ hS Finset.inter_subset_left, hR' S' _ hS' Finset.inter_subset_right] at x
  have e : ∀ q, (cl loss P S q - cl loss' P S' q) ^ 2 = cl loss P S q ^ 2 + cl loss' P S' q ^ 2 + (-2) * (cl loss P S q * cl loss' P S' q) :=
    fun q => by ring
  simp only [e]
  rw [Ladder.integral_comb3 a.sq.integrable_sq a'.sq.integrable_sq ((a.mul a').const_mul _), integral_const_mul, hR.full h hS, hR'.full h' hS']
  linarith

end Pairs

section Rows
variable {Z Ω ι ϑ : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {m : ℕ} {P : Measure Z} {ν : Measure Ω}
  {fit : ϑ → Ω → (Fin m → Z) → Z → ℝ} {ord : Finset ι → Fin m → ι}

/-- What the fits have in common: `R c` is the second moment of the mean centred loss given `c` of the training rows. -/
structure SharedCurve (fit : ϑ → Ω → (Fin m → Z) → Z → ℝ) (ord : Finset ι → Fin m → ι) (P : Measure Z) (ν : Measure Ω) (R : ℕ → ℝ) :
    Prop where
  full : ∀ t S, S.card = m → ∫ q, cen (fit t) P (ord S) q ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) = R m
  pair : ∀ t t' S S', S.card = m → S'.card = m → ∀ i j, i ∉ S → j ∉ S' → i ∈ S' → j ∈ S →
    |∫ w, atRow (cen (fit t) P (ord S)) i w * atRow (cen (fit t') P (ord S')) j w ∂(Measure.pi fun _ : ι => P).prod ν|
      ≤ R ((S ∩ S').card + 1) - R (S ∩ S').card
  gap : ∀ t t' S S', S.card = m → S'.card = m → 2 * (R m - R (S ∩ S').card)
    ≤ ∫ q, (cen (fit t) P (ord S) q - cen (fit t') P (ord S') q) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P)
  chord : ∀ c a k, c ≤ a → a + k ≤ m → k * (R (c + 1) - R c) ≤ R (a + k) - R a

/-- **The curve of several fits with the same law, for any finite set of rows.** -/
theorem coupled_curve [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [Nonempty ϑ] (hf : ∀ t, MapL2 (fit t) P ν)
    (law : ∀ t t', SameLaw (fit t) (fit t') ν) (hord : ∀ S, S.card = m → univ.image (ord S) = S) (hm : m ≤ Fintype.card ι) :
    ∃ R : ℕ → ℝ, SharedCurve fit ord P ν R := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι := ⟨_, rfl⟩
  have e : ι ≃ Pt 1 n := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨ord₁, ho₁⟩ : ∃ ord₁ : Finset (Pt 1 n) → Fin m → Pt 1 n, ∀ T, ord₁ T = e ∘ ord (T.map e.symm.toEmbedding) := ⟨_, fun _ => rfl⟩
  have back : ∀ S : Finset ι, ord₁ (S.map e.toEmbedding) = e ∘ ord S := fun S => by
    rw [ho₁, show (S.map e.toEmbedding).map e.symm.toEmbedding = S by ext p; simp]
  have hord₁ : ∀ T, T.card = m → univ.image (ord₁ T) = T := fun T hT => by
    rw [ho₁, ← Finset.image_image, hord _ (by rw [Finset.card_map, hT])]
    ext p
    simp only [Finset.mem_image, Finset.mem_map_equiv, Equiv.symm_symm]
    exact ⟨fun ⟨a, h, h'⟩ => h' ▸ h, fun h => ⟨e.symm p, by rwa [Equiv.apply_symm_apply], Equiv.apply_symm_apply _ _⟩⟩
  obtain ⟨R, hR⟩ := exists_common_curve hf law hord₁
  have rf := fun t => (hf t).rowFit hord₁
  have c : ∀ S : Finset ι, S.card = m → (S.map e.toEmbedding).card = m := fun S hS => by rw [Finset.card_map, hS]
  have ci : ∀ S S' : Finset ι, (S.map e.toEmbedding ∩ S'.map e.toEmbedding).card = (S ∩ S').card := fun S S' => by
    rw [← Finset.map_inter, Finset.card_map]
  have me : ∀ (S : Finset ι) (i : ι), e i ∈ S.map e.toEmbedding ↔ i ∈ S := fun S i => by simp
  have p : MeasurePreserving (fun x : Pt 1 n → Z => x ∘ e) (dataLaw 1 n P) (Measure.pi fun _ : ι => P) :=
    PriceOfTable.mp_comp_inj P e.injective
  have p₁ := p.prod (MeasurePreserving.id (ν.prod P))
  have p₂ := p.prod (MeasurePreserving.id ν)
  have cl_e : ∀ t (S : Finset ι), S.card = m → ∀ x r, cen (fit t) P (ord S) (x ∘ e, r) = cl (placed ord₁ (fit t)) P (S.map e.toEmbedding) (x, r) :=
    fun t S hS x r => by rw [cl_placed (c S hS), back]; rfl
  have l : ∀ t (S : Finset ι), S.card = m → Measurable (cen (fit t) P (ord S)) := fun t S hS =>
    ((hf t).cen (ord_inj hS (hord S hS)) (P := P) (ν := ν)).1
  have la : ∀ t (S : Finset ι), S.card = m → ∀ i, Measurable (atRow (cen (fit t) P (ord S)) i) := fun t S hS i =>
    (l t S hS).comp (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  refine ⟨R, fun t S hS => ?_, fun t t' S S' hS hS' i j hi hj hi' hj' => ?_, fun t t' S S' hS hS' => ?_, fun c' a k hca hak => ?_⟩
  · rw [← Ladder.mp_integral p₁ ((l t S hS).pow_const 2).aestronglyMeasurable, ← (hR t).full (rf t) (c S hS)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => congrArg (· ^ 2) (cl_e t S hS q.1 q.2))
  · have x := two_fit_pair (rf t) (rf t') (hR t) (hR t') (c S hS) (c S' hS') (i := e i) (j := e j) (by rwa [me]) (by rwa [me]) (by rwa [me])
      (by rwa [me])
    rw [ci] at x
    have y := Ladder.mp_integral p₂ (f := fun w => atRow (cen (fit t) P (ord S)) i w * atRow (cen (fit t') P (ord S')) j w)
      ((la t S hS i).mul (la t' S' hS' j)).aestronglyMeasurable
    refine le_trans (le_of_eq (congrArg abs (y.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))))) x
    exact congrArg₂ (· * ·) (cl_e t S hS q.1 (q.2, q.1 (e i))) (cl_e t' S' hS' q.1 (q.2, q.1 (e j)))
  · have x := two_fit_gap (rf t) (rf t') (hR t) (hR t') (c S hS) (c S' hS')
    rw [ci] at x
    have y := Ladder.mp_integral p₁ (f := fun q => (cen (fit t) P (ord S) q - cen (fit t') P (ord S') q) ^ 2)
      (((l t S hS).sub (l t' S' hS')).pow_const 2).aestronglyMeasurable
    refine le_trans x (le_of_eq (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) y))
    exact (congrArg (· ^ 2) (congrArg₂ (· - ·) (cl_e t S hS q.1 q.2) (cl_e t' S' hS' q.1 q.2))).symm
  · obtain ⟨t⟩ := (inferInstance : Nonempty ϑ)
    exact (hR t).chord (rf t) (by omega) hca k hak

end Rows

end Reciprocity
