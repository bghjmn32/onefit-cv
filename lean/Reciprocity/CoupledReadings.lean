import Reciprocity.CoupledCurve
/-! # What is read from fits that depend on each other in any way

For a fixed design: the mean square of the deviation of the cross-validation average, the within-fold sample variance, and the reading of
one more fit on the rows that an old fold shares with the new held-out set, also if there is a single such row. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Unseen
variable {Z Ω ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {m : ℕ} {P : Measure Z}
  [IsProbabilityMeasure P] {ν : Measure Ω} [IsProbabilityMeasure ν] {f g : Ω → (Fin m → Z) → Z → ℝ} {o o' : Fin m → ι} {B : Finset ι} {p : ι}

omit [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι] in
lemma comp_upd (hp : ∀ j, o j ≠ p) (x : ι → Z) (y : Z) : Function.update x p y ∘ o = x ∘ o :=
  funext fun j => Function.update_of_ne (hp j) _ _

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Fintype ι] in
lemma cen_upd (hp : ∀ j, o j ≠ p) (x : ι → Z) (y : Z) (w : Ω × Z) : cen f P o (Function.update x p y, w) = cen f P o (x, w) := by
  show f w.1 (Function.update x p y ∘ o) w.2 - ∫ ζ, f w.1 (Function.update x p y ∘ o) ζ ∂P = _
  rw [comp_upd hp]; rfl

omit [DecidableEq ι] in
/-- For almost every sample and seed the centred loss is integrable over a new row. -/
lemma MapL2.cen_ae (h : MapL2 f P ν) (ho : Function.Injective o) :
    ∀ᵐ w : (ι → Z) × Ω ∂(Measure.pi fun _ : ι => P).prod ν, Integrable (fun z => Reciprocity.cen f P o (w.1, (w.2, z))) P :=
  ((measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P).integrable_comp_of_integrable ((h.cen ho).2.integrable one_le_two)).prod_right_ae

lemma unseen_cen (h : MapL2 f P ν) (ho : Function.Injective o) (hB : ∀ p ∈ B, ∀ j, o j ≠ p) : Unseen P ν B (cen f P o) where
  meas := (h.cen ho).1
  sq := (h.cen ho).2
  mean := Filter.Eventually.of_forall fun w => cen_mean w.1 w.2
  free p hp x y w := cen_upd (hB p hp) x y w

lemma unseen_cen_sub (h : MapL2 f P ν) (h' : MapL2 g P ν) (ho : Function.Injective o) (ho' : Function.Injective o')
    (hB : ∀ p ∈ B, ∀ j, o j ≠ p) (hB' : ∀ p ∈ B, ∀ j, o' j ≠ p) : Unseen P ν B fun w => cen f P o w - cen g P o' w where
  meas := (h.cen ho).1.sub (h'.cen ho').1
  sq := (h.cen ho).2.sub (h'.cen ho').2
  mean := by
    filter_upwards [h.cen_ae ho, h'.cen_ae ho'] with w h1 h2
    rw [integral_sub h1 h2, cen_mean, cen_mean, sub_zero]
  free p hp x y w := by
    show cen f P o _ - cen g P o' _ = cen f P o _ - cen g P o' _
    rw [cen_upd (hB p hp), cen_upd (hB' p hp)]

/-- A centred loss at an unseen row is orthogonal to every function that does not depend on this row. -/
lemma Unseen.orth_free {F : (ι → Z) × (Ω × Z) → ℝ} (hF : Unseen P ν B F) (hp : p ∈ B) {H : (ι → Z) × Ω → ℝ}
    (hH : MemLp H 2 ((Measure.pi fun _ : ι => P).prod ν)) (free : ∀ x y u, H (Function.update x p y, u) = H (x, u)) :
    ∫ w, atRow F p w * H w ∂(Measure.pi fun _ : ι => P).prod ν = 0 := by
  have I := Ladder.int_mul (hF.atRow_sq hp).1 hH
  have e : ∀ w : (ι → Z) × (Ω × Z), atRow F p (Function.update w.1 p w.2.2, w.2.1) * H (Function.update w.1 p w.2.2, w.2.1)
      = F w * H (w.1, w.2.1) := fun w => by rw [hF.self hp, free]
  have I' : Integrable (fun w : (ι → Z) × (Ω × Z) => F w * H (w.1, w.2.1)) ((Measure.pi fun _ : ι => P).prod (ν.prod P)) :=
    ((mp_upd (P := P) (ν := ν) p).integrable_comp_of_integrable I).congr (Filter.Eventually.of_forall e)
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P
  have x := Ladder.mp_integral (mp_upd (P := P) (ν := ν) p) I.aestronglyMeasurable
  simp only [e] at x
  rw [← x, ← Ladder.mp_integral a I'.aestronglyMeasurable]
  refine (integral_prod _ (a.integrable_comp_of_integrable I')).trans (integral_eq_zero_of_ae ?_)
  filter_upwards [hF.mean] with w hw
  show ∫ z, F (w.1, (w.2, z)) * H w ∂P = 0
  rw [integral_mul_const, hw, zero_mul]

/-- The sample variance of the held-out losses of one fit. -/
theorem one_fit_read (h : MapL2 f P ν) (ho : Function.Injective o) (hB2 : 2 ≤ B.card) (hB : ∀ p ∈ B, ∀ j, o j ≠ p) :
    Integrable (fun w : (ι → Z) × Ω => svar B fun p => f w.2 (w.1 ∘ o) (w.1 p)) ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w : (ι → Z) × Ω, svar B (fun p => f w.2 (w.1 ∘ o) (w.1 p)) ∂(Measure.pi fun _ : ι => P).prod ν
      = ∫ q, cen f P o q ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) :=
  (unseen_cen h ho hB).reading hB2 (d := fun p w => f w.2 (w.1 ∘ o) (w.1 p)) (s := fun w => ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P) fun p _ w => by
    show _ = (f w.2 (w.1 ∘ o) (w.1 p) - ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P) + _
    ring

/-- The sample variance of the differences of the held-out losses of two fits. -/
theorem two_fit_read (h : MapL2 f P ν) (h' : MapL2 g P ν) (ho : Function.Injective o) (ho' : Function.Injective o') (hB2 : 2 ≤ B.card)
    (hB : ∀ p ∈ B, ∀ j, o j ≠ p) (hB' : ∀ p ∈ B, ∀ j, o' j ≠ p) :
    Integrable (fun w : (ι → Z) × Ω => svar B fun p => f w.2 (w.1 ∘ o) (w.1 p) - g w.2 (w.1 ∘ o') (w.1 p)) ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w : (ι → Z) × Ω, svar B (fun p => f w.2 (w.1 ∘ o) (w.1 p) - g w.2 (w.1 ∘ o') (w.1 p)) ∂(Measure.pi fun _ : ι => P).prod ν
      = ∫ q, (cen f P o q - cen g P o' q) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) :=
  (unseen_cen_sub h h' ho ho' hB hB').reading hB2 (d := fun p w => f w.2 (w.1 ∘ o) (w.1 p) - g w.2 (w.1 ∘ o') (w.1 p))
    (s := fun w => ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P) fun p _ w => by
      show _ = (f w.2 (w.1 ∘ o) (w.1 p) - ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P) - (g w.2 (w.1 ∘ o') (w.1 p) - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P) + _
      ring

/-- **A single row.** The square of the difference of two held-out losses at one row that neither fit has seen. -/
theorem one_row_read (h : MapL2 f P ν) (h' : MapL2 g P ν) (ho : Function.Injective o) (ho' : Function.Injective o')
    (hp : ∀ j, o j ≠ p) (hp' : ∀ j, o' j ≠ p) :
    Integrable (fun w : (ι → Z) × Ω => (f w.2 (w.1 ∘ o) (w.1 p) - g w.2 (w.1 ∘ o') (w.1 p)) ^ 2) ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ q, (cen f P o q - cen g P o' q) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (ν.prod P)
      ≤ ∫ w : (ι → Z) × Ω, (f w.2 (w.1 ∘ o) (w.1 p) - g w.2 (w.1 ∘ o') (w.1 p)) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν := by
  have U := unseen_cen_sub (B := {p}) h h' ho ho' (fun q hq => by rwa [Finset.mem_singleton.1 hq]) fun q hq => by rwa [Finset.mem_singleton.1 hq]
  have hpp := Finset.mem_singleton_self p
  obtain ⟨u1, u2⟩ := U.atRow_sq hpp
  have s : MemLp (fun w : (ι → Z) × Ω => ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P) 2 ((Measure.pi fun _ : ι => P).prod ν) :=
    (h.risk ho).2.sub (h'.risk ho').2
  have z := U.orth_free hpp s fun x y u => by simp only [comp_upd hp, comp_upd hp']
  have e : ∀ w : (ι → Z) × Ω, (f w.2 (w.1 ∘ o) (w.1 p) - g w.2 (w.1 ∘ o') (w.1 p)) ^ 2
      = atRow (fun w => cen f P o w - cen g P o' w) p w ^ 2 + (∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P) ^ 2
        + 2 * (atRow (fun w => cen f P o w - cen g P o' w) p w * (∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P)) := fun w => by
    show _ = ((f w.2 (w.1 ∘ o) (w.1 p) - ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P) - (g w.2 (w.1 ∘ o') (w.1 p) - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P)) ^ 2 + _
      + 2 * (((f w.2 (w.1 ∘ o) (w.1 p) - ∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P) - (g w.2 (w.1 ∘ o') (w.1 p) - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P)) * _)
    ring
  have i := (Ladder.int_mul u1 s).const_mul 2
  simp only [e]
  refine ⟨(u1.integrable_sq.add s.integrable_sq).add i, ?_⟩
  rw [Ladder.integral_comb3 u1.integrable_sq s.integrable_sq i, integral_const_mul, z, u2]
  have := integral_nonneg (μ := (Measure.pi fun _ : ι => P).prod ν) fun w : (ι → Z) × Ω =>
    sq_nonneg (∫ ζ, f w.2 (w.1 ∘ o) ζ ∂P - ∫ ζ, g w.2 (w.1 ∘ o') ζ ∂P)
  linarith

end Unseen

section Design
variable {Z Ω ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {K b r m : ℕ} {P : Measure Z}
  [IsProbabilityMeasure P] {ν : Measure Ω} [IsProbabilityMeasure ν] {fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ}
  {ord : Finset ι → Fin m → ι} {R : ℕ → ℝ} {I : Fin K → Finset ι} {N S S' : Finset ι}

/-- The held-out loss of the `t`-th fit at the row `p`, when `S` is held out. -/
def outLoss (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ) (ord : Finset ι → Fin m → ι) (t : Option (Fin K)) (S : Finset ι) (p : ι)
    (w : (ι → Z) × Ω) : ℝ := fit t w.2 (w.1 ∘ ord (univ \ S)) (w.1 p)

/-- Half the sample variance over `B`, or half the square if `B` is a single row. -/
noncomputable def cellRead (B : Finset ι) (d : ι → ℝ) : ℝ := if B.card = 1 then (∑ p ∈ B, d p ^ 2) / 2 else svar B d / 2

/-- The deviation of the cross-validation average from the mean true risk of the old models. -/
noncomputable def devOf (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ) (ord : Finset ι → Fin m → ι) (P : Measure Z) (b : ℕ)
    (I : Fin K → Finset ι) (w : (ι → Z) × Ω) : ℝ :=
  (∑ k, ∑ p ∈ I k, outLoss fit ord (some k) (I k) p w) / (K * b) - (∑ k, ∫ ζ, fit (some k) w.2 (w.1 ∘ ord (univ \ I k)) ζ ∂P) / K

/-- The average within-fold sample variance. -/
noncomputable def dhatOf (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ) (ord : Finset ι → Fin m → ι) (I : Fin K → Finset ι)
    (w : (ι → Z) × Ω) : ℝ := (∑ k, svar (I k) fun p => outLoss fit ord (some k) (I k) p w) / K

/-- The weighted reading of the new fit. -/
noncomputable def shatOf (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ) (ord : Finset ι → Fin m → ι) (I : Fin K → Finset ι) (N : Finset ι)
    (c : Fin K → ℝ) (w : (ι → Z) × Ω) : ℝ :=
  ∑ k, c k * cellRead (I k ∩ N) fun p => outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w

omit [MeasurableSpace Z] [MeasurableSpace Ω] in
lemma card_train (hK : 2 ≤ K) (hι : Fintype.card ι = K * b + r) (hm : m = (K - 1) * b + r) (hS : S.card = b) : (univ \ S).card = m := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hι, hS, hm, Nat.add_sub_cancel, Nat.succ_mul]
  omega

omit [MeasurableSpace Z] [MeasurableSpace Ω] in
/-- Two training sets share `(K - 2) b + r` rows and the rows that both hold out. -/
lemma card_train_inter (hK : 2 ≤ K) (hι : Fintype.card ι = K * b + r) (hS : S.card = b) (hS' : S'.card = b) :
    ((univ \ S) ∩ (univ \ S')).card = (K - 2) * b + r + (S ∩ S').card := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have e : (univ \ S) ∩ (univ \ S') = univ \ (S ∪ S') := by ext p; simp [not_or]
  have h1 := Finset.card_union_add_card_inter S S'
  have h2 := Finset.card_le_univ (S ∪ S')
  have h3 := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := S'))
  rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hι, Nat.add_sub_cancel]
  rw [hι] at h2
  have h4 : (k + 2) * b = k * b + 2 * b := by ring
  rw [h4] at h2 ⊢
  omega

/-- What all statements about a fixed design assume. -/
structure Design (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ) (ord : Finset ι → Fin m → ι) (P : Measure Z) (ν : Measure Ω) (b r : ℕ)
    (I : Fin K → Finset ι) (R : ℕ → ℝ) : Prop where
  hK : 2 ≤ K
  hb : 2 ≤ b
  hι : Fintype.card ι = K * b + r
  hm : m = (K - 1) * b + r
  hf : ∀ t, MapL2 (fit t) P ν
  hord : ∀ S, S.card = m → univ.image (ord S) = S
  hI : ∀ k, (I k).card = b
  hId : ∀ k l, k ≠ l → Disjoint (I k) (I l)
  hR : SharedCurve fit ord P ν R

namespace Design
variable (h : Design fit ord P ν b r I R)
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma inj (hS : S.card = b) : Function.Injective (ord (univ \ S)) :=
  ord_inj (card_train h.hK h.hι h.hm hS) (h.hord _ (card_train h.hK h.hι h.hm hS))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma out (hS : S.card = b) : ∀ p ∈ S, ∀ j, ord (univ \ S) j ≠ p := fun p hp j e =>
  (Finset.mem_sdiff.1 (e ▸ ord_mem (h.hord _ (card_train h.hK h.hι h.hm hS)) j : p ∈ univ \ S)).2 hp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- One increment of the curve at the number of rows that two old models share. -/
lemma pair_le {k l : Fin K} (hkl : k ≠ l) {p q : ι} (hp : p ∈ I k) (hq : q ∈ I l) :
    |∫ w, atRow (cen (fit (some k)) P (ord (univ \ I k))) p w * atRow (cen (fit (some l)) P (ord (univ \ I l))) q w
      ∂(Measure.pi fun _ : ι => P).prod ν| ≤ R ((K - 2) * b + r + 1) - R ((K - 2) * b + r) := by
  have c := card_train_inter h.hK h.hι (h.hI k) (h.hI l)
  rw [Finset.disjoint_iff_inter_eq_empty.1 (h.hId k l hkl), Finset.card_empty, add_zero] at c
  have x := h.hR.pair (some k) (some l) (univ \ I k) (univ \ I l) (card_train h.hK h.hι h.hm (h.hI k)) (card_train h.hK h.hι h.hm (h.hI l)) p q
    (by simp [hp]) (by simp [hq]) (by simpa using fun hp' => Finset.disjoint_left.1 (h.hId k l hkl) hp hp')
    (by simpa using fun hq' => Finset.disjoint_left.1 (h.hId k l hkl) hq' hq)
  rwa [c] at x

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma step_nonneg : 0 ≤ R ((K - 2) * b + r + 1) - R ((K - 2) * b + r) := by
  have hK := h.hK
  have hb := h.hb
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < (I ⟨0, by omega⟩).card by rw [h.hI]; omega)
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (I ⟨1, by omega⟩).card by rw [h.hI]; omega)
  exact (abs_nonneg _).trans (h.pair_le (by simp) hp hq)

/-- The within-fold sample variance. -/
theorem dhat : Integrable (dhatOf fit ord I) ((Measure.pi fun _ : ι => P).prod ν) ∧
    ∫ w, dhatOf fit ord I w ∂(Measure.pi fun _ : ι => P).prod ν = R m := by
  unfold dhatOf
  have hK0 : (K : ℝ) ≠ 0 := by have := h.hK; exact_mod_cast (show K ≠ 0 by omega)
  have x := fun k => one_fit_read (h.hf (some k)) (h.inj (h.hI k)) (B := I k) (by rw [h.hI]; exact h.hb) (h.out (h.hI k))
  have y := fun k => (x k).2.trans (h.hR.full (some k) _ (card_train h.hK h.hι h.hm (h.hI k)))
  refine ⟨(integrable_finsetSum _ fun k _ => (x k).1).div_const _, ?_⟩
  rw [integral_div]
  refine (congrArg (· / (K : ℝ)) ((integral_finsetSum _ fun k _ => (x k).1).trans (Finset.sum_congr rfl fun k _ => y k))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  field_simp

/-- The reading of the new fit on the rows that an old fold shares with the new held-out set. -/
theorem cell (hN : N.card = b) (k : Fin K) (hk : 1 ≤ (I k ∩ N).card) :
    Integrable (fun w => cellRead (I k ∩ N) fun p => outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w)
      ((Measure.pi fun _ : ι => P).prod ν) ∧
    ((b : ℝ) - (I k ∩ N).card) * (R ((K - 2) * b + r + 1) - R ((K - 2) * b + r))
      ≤ ∫ w, cellRead (I k ∩ N) (fun p => outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w)
        ∂(Measure.pi fun _ : ι => P).prod ν := by
  have ab : (I k ∩ N).card ≤ b := (Finset.card_le_card Finset.inter_subset_left).trans (h.hI k).le
  have mm : (K - 2) * b + r + (I k ∩ N).card + (b - (I k ∩ N).card) = m := by
    rw [h.hm, ← PriceOfTable.m0_add h.hK b]; omega
  have g := h.hR.gap (some k) none (univ \ I k) (univ \ N) (card_train h.hK h.hι h.hm (h.hI k)) (card_train h.hK h.hι h.hm hN)
  rw [card_train_inter h.hK h.hι (h.hI k) hN] at g
  have c := h.hR.chord ((K - 2) * b + r) ((K - 2) * b + r + (I k ∩ N).card) (b - (I k ∩ N).card) (by omega) (by omega)
  rw [mm, Nat.cast_sub ab] at c
  have o : ∀ p ∈ I k ∩ N, ∀ j, ord (univ \ I k) j ≠ p := fun p hp => h.out (h.hI k) p (Finset.mem_inter.1 hp).1
  have o' : ∀ p ∈ I k ∩ N, ∀ j, ord (univ \ N) j ≠ p := fun p hp => h.out hN p (Finset.mem_inter.1 hp).2
  by_cases h1 : (I k ∩ N).card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have mp : p ∈ I k ∩ N := by rw [hp]; exact Finset.mem_singleton_self p
    obtain ⟨x1, x2⟩ := one_row_read (h.hf (some k)) (h.hf none) (h.inj (h.hI k)) (h.inj hN) (o p mp) (o' p mp)
    have e : ∀ w, cellRead (I k ∩ N) (fun p => outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w)
        = (outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w) ^ 2 / 2 := fun w => by
      unfold cellRead; rw [ite_eq_left h1, hp, Finset.sum_singleton]
    simp only [e]
    refine ⟨x1.div_const _, ?_⟩
    rw [integral_div]
    have := g.trans x2
    show _ ≤ (∫ w : (ι → Z) × Ω, (fit (some k) w.2 (w.1 ∘ ord (univ \ I k)) (w.1 p) - fit none w.2 (w.1 ∘ ord (univ \ N)) (w.1 p)) ^ 2
      ∂(Measure.pi fun _ : ι => P).prod ν) / 2
    linarith
  · obtain ⟨x1, x2⟩ := two_fit_read (B := I k ∩ N) (h.hf (some k)) (h.hf none) (h.inj (h.hI k)) (h.inj hN) (by omega) o o'
    have e : ∀ w, cellRead (I k ∩ N) (fun p => outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w)
        = svar (I k ∩ N) (fun p => outLoss fit ord (some k) (I k) p w - outLoss fit ord none N p w) / 2 := fun w => ite_eq_right h1
    simp only [e]
    refine ⟨x1.div_const _, ?_⟩
    rw [integral_div]
    have := g.trans x2.symm.le
    show _ ≤ (∫ w : (ι → Z) × Ω, svar (I k ∩ N) (fun p => fit (some k) w.2 (w.1 ∘ ord (univ \ I k)) (w.1 p)
      - fit none w.2 (w.1 ∘ ord (univ \ N)) (w.1 p)) ∂(Measure.pi fun _ : ι => P).prod ν) / 2
    linarith

/-- **The deviation of the cross-validation average from the mean risk of the old models.** -/
theorem dev : Integrable (fun w => devOf fit ord P b I w ^ 2) ((Measure.pi fun _ : ι => P).prod ν) ∧
    K * b * ∫ w, devOf fit ord P b I w ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν
      ≤ R m + ((K : ℝ) * b - b) * (R ((K - 2) * b + r + 1) - R ((K - 2) * b + r)) := by
  have hK0 : (0 : ℝ) < K := by have := h.hK; exact_mod_cast (show 0 < K by omega)
  have hb0 : (0 : ℝ) < b := by have := h.hb; exact_mod_cast (show 0 < b by omega)
  obtain ⟨J, hJ⟩ : ∃ J : Fin K → ι → (ι → Z) × Ω → ℝ, ∀ k p, J k p = atRow (cen (fit (some k)) P (ord (univ \ I k))) p := ⟨_, fun _ _ => rfl⟩
  have U := fun k => unseen_cen (B := I k) (h.hf (some k)) (h.inj (h.hI k)) (h.out (h.hI k))
  have j2 : ∀ k, ∀ p ∈ I k, MemLp (J k p) 2 ((Measure.pi fun _ : ι => P).prod ν) := fun k p hp => by rw [hJ]; exact ((U k).atRow_sq hp).1
  have j3 : ∀ k, MemLp (fun w => ∑ p ∈ I k, J k p w) 2 ((Measure.pi fun _ : ι => P).prod ν) := fun k => memLp_finsetSum _ fun p hp => j2 k p hp
  have j4 : MemLp (fun w => ∑ k, ∑ p ∈ I k, J k p w) 2 ((Measure.pi fun _ : ι => P).prod ν) := memLp_finsetSum _ fun k _ => j3 k
  have d : ∀ w, devOf fit ord P b I w = (∑ k, ∑ p ∈ I k, J k p w) / (K * b) := fun w => by
    have e : ∀ k, ∑ p ∈ I k, J k p w = ∑ p ∈ I k, outLoss fit ord (some k) (I k) p w - b * ∫ ζ, fit (some k) w.2 (w.1 ∘ ord (univ \ I k)) ζ ∂P :=
      fun k => by
        simp only [hJ]
        show ∑ p ∈ I k, (outLoss fit ord (some k) (I k) p w - ∫ ζ, fit (some k) w.2 (w.1 ∘ ord (univ \ I k)) ζ ∂P) = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h.hI]
    unfold devOf
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  -- the pairs of losses
  have c : ∀ k l, ∫ w, (∑ p ∈ I k, J k p w) * (∑ q ∈ I l, J l q w) ∂(Measure.pi fun _ : ι => P).prod ν
      ≤ b * b * (R ((K - 2) * b + r + 1) - R ((K - 2) * b + r))
        + if k = l then b * R m - b * b * (R ((K - 2) * b + r + 1) - R ((K - 2) * b + r)) else 0 := fun k l => by
    rw [Ladder.integral_sum_mul_sum (I k) (I l) (j2 k) (j2 l)]
    by_cases hkl : k = l
    · subst hkl
      have s : ∀ p ∈ I k, ∑ q ∈ I k, ∫ w, J k p w * J k q w ∂(Measure.pi fun _ : ι => P).prod ν = R m := fun p hp => by
        rw [Finset.sum_eq_single_of_mem p hp fun q hq hne => by simp only [hJ]; exact (U k).orth hp hq hne.symm, hJ]
        simp only [← sq]
        exact ((U k).atRow_sq hp).2.trans (h.hR.full (some k) _ (card_train h.hK h.hι h.hm (h.hI k)))
      rw [Finset.sum_congr rfl s, Finset.sum_const, nsmul_eq_mul, h.hI, ite_eq_left rfl]
      linarith
    · rw [ite_eq_right hkl, add_zero]
      calc ∑ p ∈ I k, ∑ q ∈ I l, ∫ w, J k p w * J l q w ∂(Measure.pi fun _ : ι => P).prod ν
          ≤ ∑ p ∈ I k, ∑ q ∈ I l, (R ((K - 2) * b + r + 1) - R ((K - 2) * b + r)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => by simp only [hJ]; exact (le_abs_self _).trans (h.pair_le hkl hp hq)
        _ = _ := by rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h.hI, h.hI]; ring
  have t : ∫ w, (∑ k, ∑ p ∈ I k, J k p w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν
      ≤ K * b * (R m + ((K : ℝ) * b - b) * (R ((K - 2) * b + r + 1) - R ((K - 2) * b + r))) := by
    simp only [sq]
    rw [Ladder.integral_sum_mul_sum univ univ (fun k _ => j3 k) fun k _ => j3 k]
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => c k l).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
    ring
  simp only [d, div_pow]
  refine ⟨j4.integrable_sq.div_const _, ?_⟩
  rw [integral_div]
  calc (K : ℝ) * b * ((∫ w, (∑ k, ∑ p ∈ I k, J k p w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν) / (K * b) ^ 2)
      = (∫ w, (∑ k, ∑ p ∈ I k, J k p w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν) / (K * b) := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ (mul_pos hK0 hb0)]; linarith

/-- **A fixed design.** -/
theorem never_short (hN : N.card = b) {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, (I k ∩ N).card = 0 → w k = 0)
    (hw : (K : ℝ) * b - b ≤ ∑ k, w k * ((b : ℝ) - (I k ∩ N).card)) :
    Integrable (fun q => dhatOf fit ord I q + shatOf fit ord I N w q) ((Measure.pi fun _ : ι => P).prod ν) ∧
    K * b * ∫ q, devOf fit ord P b I q ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν
      ≤ ∫ q, (dhatOf fit ord I q + shatOf fit ord I N w q) ∂(Measure.pi fun _ : ι => P).prod ν := by
  obtain ⟨d1, d2⟩ := h.dhat
  have i : ∀ k, Integrable (fun q => w k * cellRead (I k ∩ N) fun p => outLoss fit ord (some k) (I k) p q - outLoss fit ord none N p q)
      ((Measure.pi fun _ : ι => P).prod ν) := fun k => by
    by_cases hk : (I k ∩ N).card = 0
    · simp only [hw1 k hk, zero_mul]; exact integrable_zero _ _ _
    · exact (h.cell hN k (by omega)).1.const_mul _
  have s : Integrable (shatOf fit ord I N w) ((Measure.pi fun _ : ι => P).prod ν) := integrable_finsetSum univ fun k _ => i k
  refine ⟨d1.add s, h.dev.2.trans ?_⟩
  rw [integral_add d1 s, d2]
  unfold shatOf
  rw [integral_finsetSum _ fun k _ => i k]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hw h.step_nonneg).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul, mul_assoc]
  by_cases hk : (I k ∩ N).card = 0
  · rw [hw1 k hk, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h.cell hN k (by omega)).2 (hw0 k)

end Design

end Design

end Reciprocity
