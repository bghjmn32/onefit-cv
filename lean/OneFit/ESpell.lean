import EchoFit.Spell
import OneFit.AFinal
import OneFit.ERate
/-! # One more fit, every definition written out

The learner is a function from the multiset of its training points to a loss function. All quantities are written in terms of
the losses of its models, the data and the random numbers; nothing has to be looked up. The first theorem below only prepares
the two that follow it: it has the same hypotheses and both conclusions. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs Exact ranged capped emb pick cross equalPairs_of_train s2_le_mul)
open EchoFit.BlkD (ofTrain filter_empty_eq interval_iff)

namespace OneFit

universe u

namespace BlkE
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {train : Multiset Z → Z → ℝ}
  {hm : ∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2}

theorem ofTrain_empty (x : Fin K × Fin b → Z) (k : Fin K) (ζ : Z) :
    (ofTrain K b train hm).φ x k ∅ ζ = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ := by
  show train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ (∅ : Finset (Fin K × Fin b))).val.map x) ζ = _
  rw [filter_empty_eq]

/-- The model of fold `q` without the points `D` of fold `k`. -/
theorem ofTrain_map (x : Fin K × Fin b → Z) (k q : Fin K) (D : Finset (Fin b)) (ζ : Z) :
    (ofTrain K b train hm).φ x q (D.map (emb k)) ζ
      = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D)).val.map x) ζ := by
  show train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ q ∧ p ∉ D.map (emb k)).val.map x) ζ = _
  have e : (univ.filter fun p : Fin K × Fin b => p.1 ≠ q ∧ p ∉ D.map (emb k))
      = univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D) := by
    refine Finset.filter_congr fun p _ => and_congr_right fun _ => not_congr ?_
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨rfl, hj⟩
    · rintro ⟨h1, h2⟩; exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
  rw [e]

/-- **The algorithm in the two notations.** `g` are the held-out losses of fold `k`. -/
theorem Cone_spelled {s A₀ π : ℝ} {h : ℕ} {k q : Fin K} {g : (Fin K × Fin b → Z) → Fin b → ℝ}
    {p : (Fin K × Fin b → Z) → Fin b → ℝ} {D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b)}
    {f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ} {Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ}
    (hg : ∀ x i, g x i = (ofTrain K b train hm).loss x (k, i) ∅) (hπ : π = (h : ℝ) / ((1 + s) * b))
    (hp : ∀ x i, p x i = π * (1 + s * g x i / A₀)) (hD : ∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i)
    (hf : ∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ)
    (hĈ : ∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, g y.1 i) / b
      - (∑ i ∈ D y, (f y (y.1 (k, i)) - g y.1 i) / p y.1 i) / b)) (y : (Fin K × Fin b → Z) × (Fin b → ℝ)) :
    Cone (ofTrain K b train hm) s A₀ h k q y.1 y.2 = Ĉ y := by
  set A := ofTrain K b train hm with hA
  have a1 : incls A s A₀ h k y.1 = p y.1 := funext fun i => by
    unfold incls incl slope base
    rw [hp, hg, hπ]; ring
  have a2 : pick (incls A s A₀ h k y.1) y.2 = D y := by rw [a1, hD]; rfl
  have a3 : ∀ j, cross A y.1 q k (D y) j = f y (y.1 (q, j)) := fun j => by
    rw [hf, ← ofTrain_map (hm := hm)]; rfl
  have a4 : ∀ i, back A y.1 q k (D y) i = f y (y.1 (k, i)) := fun i => by
    rw [hf, ← ofTrain_map (hm := hm)]; rfl
  have a5 : ∀ i, incl s A₀ b h (g y.1 i) = p y.1 i := fun i => by rw [hg]; exact congrFun a1 i
  show reading s A₀ K h (fun i => A.loss y.1 (k, i) ∅) (cross A y.1 q k (pick (incls A s A₀ h k y.1) y.2))
    (back A y.1 q k (pick (incls A s A₀ h k y.1) y.2)) (pick (incls A s A₀ h k y.1) y.2) = _
  rw [a2, hĈ]
  unfold reading
  simp only [a3, a4, a5, ← hg]
  have a6 : ((K : ℝ) - 1) / slope s A₀ b h = ((K : ℝ) - 1) * A₀ / (s * π) := by
    unfold slope base; rw [hπ, div_div_eq_mul_div]
  rw [a6]

/-- The hypotheses on the learner in the two notations. -/
def tablesOfSpelled {P : Measure Z} [IsProbabilityMeasure P] {A₀ c₁ Cω ℓ : ℝ} {m : ℕ}
    {e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ} {good : Set (Fin K × Fin b → Z)}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2) (hbdd : ∀ S ζ, |train S ζ| ≤ A₀)
    (he : ∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i))
    (hg1 : MeasurableSet good) (hg2 : (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8)
    (hg3 : ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ m →
      (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
      ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
          ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
        ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
            (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
              (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
          ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2)
    (hv : c₁ ≤ (ofTrain K b train hm).s2 P) : DeletionTablesUpTo (ofTrain K b train hm) P A₀ c₁ Cω ℓ m :=
  have e1 : ∀ x i B, (ofTrain K b train hm).loss x i B = e x B i := fun x i B => (he x B i).symm
  { good := good
    measurable_good := hg1
    bdd := fun _ _ _ ζ => hbdd _ ζ
    prob := hg2
    entry := fun x hx p j B hpj hB => by rw [e1, e1]; exact (hg3 x hx B hB).1 p j hpj
    first := fun x hx k B hB a => by simp only [e1]; exact ((hg3 x hx B hB).2 k a).1
    second := fun x hx k B hB a => by simp only [e1]; exact ((hg3 x hx B hB).2 k a).2
    one_le := hℓ1
    log_le := hℓ2
    nondeg := hv }

end BlkE

/-- Both conclusions at once; see `one_more_fit_spelled` and `one_more_fit_clipped_spelled` for the comments. -/
theorem spelled_all_of (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) (H : PairMean.{u} K s A₀ Cω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, W x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ)
      (p : (Fin K × Fin b → Z) → Fin b → ℝ) (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b))
      (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ) (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * e x ∅ (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, e y.1 ∅ (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - e y.1 ∅ (k, i)) / p y.1 i) / b)) →
      (Integrable (fun y => Ĉ y - (v - V₀)) μ ∧ ∫ y, |Ĉ y - (v - V₀)| ∂μ ≤ C * ρ) ∧
      (∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + Ĉ y) ∨ ∀ y, V y = min (max (W y.1 + Ĉ y) 0) (κ₀ * W y.1)) →
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ) ∧
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ y, V y = W y.1 + min (max (Ĉ y) 0) (κ * W y.1)) →
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ≤ μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))}) ∧
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        Integrable (fun y => V y - max v V₀) μ ∧ ∫ y, |V y - max v V₀| ∂μ ≤ C * ρ := by
  obtain ⟨C, hC0, hC⟩ := one_more_fit_of.{u} hK H c₀ κ₀ hc₀ ((Nat.cast_nonneg K).trans hκ₀)
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z _ P _ train hmeas hbdd e R m T W v V₀ good he hR hm hT hW hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ π p D f Ĉ hμ hπ hp hD hf hĈ
  have hn := BlkE.mul_pos_of hK hb
  let A : CVNet.CVArray Z K b := ofTrain K b train hmeas
  have e0 : ∀ x k ζ, A.φ x k ∅ ζ = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ := BlkE.ofTrain_empty
  have e1 : ∀ x i B, A.loss x i B = e x B i := fun x i B => (he x B i).symm
  have e2 : ∀ x k, A.risk P x k ∅ = R x k := fun x k => by
    rw [hR]
    show ∫ ζ, A.φ x k ∅ ζ ∂P = _
    simp only [e0]
  have e3 : ∀ x, A.Rhat x = m x := fun x => by rw [hm]; simp only [CVNet.CVArray.Rhat, e1]
  have e4 : ∀ x, A.Rbar P x = T x := fun x => by rw [hT]; simp only [CVNet.CVArray.Rbar, e2]
  have e5 : ∀ x, A.Dhat x = W x := fun x => by rw [hW]; simp only [CVNet.CVArray.Dhat, e1]
  have e6 : A.s2 P = v := by rw [hv]; simp only [CVNet.CVArray.s2, e3, e4, CVNet.sampleLaw]
  have e9 : A.Dn P = V₀ := by rw [hV₀]; simp only [CVNet.CVArray.Dn, CVNet.CVArray.condVar, e0, e2, CVNet.sampleLaw]
  have bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀ := fun x k B ζ => hbdd _ ζ
  have hTab : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) :=
    BlkE.tablesOfSpelled hℓ1 hℓ2 hbdd he hg1 hg2 hg3 (by show c₀ ≤ A.s2 P; rw [e6]; exact hv0)
  have hE : EqualPairs A P := equalPairs_of_train A P train e0
  have hs2 : A.Cn P = v - V₀ := by
    rw [← e6, ← e9, (CVNet.s2_decomp hK (by omega) P A bdd).1]; ring
  have RD := hC Z P b h A ℓ hb hTab hh1 hh2 hE k q hkq
  have e7 : ∀ y : (Fin K × Fin b → Z) × (Fin b → ℝ), Cone A s A₀ h k q y.1 y.2 = Ĉ y :=
    BlkE.Cone_spelled (g := fun x i => e x ∅ (k, i)) (fun x i => (e1 x (k, i) ∅).symm) hπ hp hD hf hĈ
  have e8 : (CVNet.sampleLaw K b P).prod (dice b) = μ := hμ.symm
  have e10 : rate K b h ℓ = ρ := hρ.symm
  -- the interval in the two notations
  have ex : ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ, Exact A P (dice b) V C ρ (ℓ ^ 4 / √((K : ℝ) * b)) →
      (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
        |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)| ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
      Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ := by
    intro V HV
    obtain ⟨g1, g2, g3⟩ := HV
    simp only [e3, e4, e6, e8] at g1 g2 g3
    refine ⟨fun z α hz0 hz => ?_, g2, g3⟩
    have g4 := g1 z α ⟨hz0, hz⟩
    simp only [interval_iff hn] at g4
    exact g4
  rw [e10] at RD
  refine ⟨⟨?_, ?_⟩, fun V hV => ex V ?_, fun κ V hκ hV => ?_⟩
  · have g := RD.integrable
    simp only [e7, e8, hs2] at g; exact g
  · have g := RD.mean
    simp only [e7, e8, hs2] at g; exact g
  · rcases hV with hV | hV
    · have g := RD.plain
      simp only [e5, e7, ← hV] at g; exact g
    · have g := RD.range κ₀ ((Nat.cast_nonneg K).trans hκ₀) le_rfl (s2_le_mul hK (by omega) A P bdd hκ₀)
      simp only [e5, e7, ranged, ← hV] at g; exact g
  · have hμκ : PriceOfTable.mu K b = κ := by rw [hκ]; exact PriceOfTable.mu_eq_count hK (by omega)
    have k0 : 0 ≤ κ := by rw [← hμκ]; exact (PriceOfTable.mu_pos hK (by omega)).le
    have k1 : κ ≤ κ₀ := by rw [← hμκ]; linarith [NetPrice.mu_le hK (by omega : 1 ≤ b)]
    have k2 : A.Cn P ≤ κ * A.Dn P := by rw [← hμκ]; exact NetPrice.Cn_le_mu_mul A P bdd e0 hK (by omega)
    refine ⟨fun z α hz0 hz => ?_, fun h0 => (ex V ?_).1, ?_, ?_⟩
    · have g := RD.safe κ k0 k1 k2 z α ⟨hz0, hz⟩
      simp only [e3, e4, e5, e7, e8, capped, ← hV, interval_iff hn] at g; exact g
    · have g := RD.exact κ k0 k1 k2 (by rw [hs2]; linarith)
      simp only [e5, e7, capped, ← hV] at g; exact g
    · have g := RD.safe_integrable κ k0 k1 k2
      simp only [e5, e6, e7, e8, e9, capped, ← hV] at g; exact g
    · have g := RD.safe_mean κ k0 k1 k2
      simp only [e5, e6, e7, e8, e9, capped, ← hV] at g; exact g

/-- **One more fit is enough, every definition written out.** `K` folds with `b` points each, `n = K b`. The learner may be any
rule that does not look at the order of its training points. `K` models have been trained and their held-out losses are known;
`W x` is the average of the sample variances of the held-out losses inside the folds. One more model `f` is trained: the model of
fold `q` without a random list `D` of about `h` points of fold `k`, where points with a large held-out loss are more likely to be on
the list. The number `Ĉ` read from it estimates the part of the variance that `W` misses, with a mean error of at most `C ρ`, where
`ρ = n h^{-3/2} + ℓ³ h / n`; for `h` of the order `n^{4/5}` this is of the order `ℓ³ n^{-1/5}`. With the variance estimate
`V = W + Ĉ`, or with this sum restricted to the range from `0` to `κ₀ W` for a constant `κ₀ ≥ K`, the interval `m x ± z √(V / n)`
covers the average risk of the `K` models with the nominal probability, up to the stated error, and `V` is close to the true
variance `v = n E (m - T)²` in mean. The number `A₀` is a known bound for the losses, and `0 < s < 1` is a tuning constant. -/
theorem one_more_fit_spelled (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, W x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the additional fit, for two different folds `k` and `q`. One outcome `y` consists of the data and a uniform number for each
    -- point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ)
      (p : (Fin K × Fin b → Z) → Fin b → ℝ) (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b))
      (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ) (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * e x ∅ (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the only additional training run: the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, e y.1 ∅ (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - e y.1 ∅ (k, i)) / p y.1 i) / b)) →
      -- the reading estimates the part of the true variance that the within-fold part `V₀` misses
      (Integrable (fun y => Ĉ y - (v - V₀)) μ ∧ ∫ y, |Ĉ y - (v - V₀)| ∂μ ≤ C * ρ) ∧
      -- two estimates of `v`: the sum `W + Ĉ`, and this sum restricted to the range from `0` to `κ₀ W`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + Ĉ y) ∨ ∀ y, V y = min (max (W y.1 + Ĉ y) 0) (κ₀ * W y.1)) →
        -- coverage of the interval `m x ± z √(V / n)`, where `z` is the normal quantile; the root of a negative number is `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close to the true variance in mean
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ := by
  obtain ⟨C, hC0, hC⟩ := spelled_all_of.{u} K hK s A₀ c₀ Cω κ₀ hc₀ hκ₀ (pairMean hK hs0 hs1 hA Cω)
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z _ P _ train hmeas hbdd e R m T W v V₀ good he hR hm hT hW hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ π p D f Ĉ hμ hπ hp hD hf hĈ
  have g := hC b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z P train hmeas hbdd e R m T W v V₀ good he hR hm hT hW hv hv0 hV₀ hg1 hg2 hg3 k q
    hkq μ π p D f Ĉ hμ hπ hp hD hf hĈ
  exact ⟨g.1, g.2.1⟩

/-- **The variance estimate with a floor and a cap, every definition written out.** The setting is that of
`one_more_fit_spelled`. The variance estimate is `V = W + min (max Ĉ 0) (κ W)`, where `κ` is an explicit ratio of binomial
coefficients. The interval `m x ± z √(V / n)` covers at least with the nominal probability, up to the stated error, and exactly
with this probability if the missing part of the variance is not negative. In mean, `V` is close to the larger one of the true
variance `v` and its within-fold part `V₀`. -/
theorem one_more_fit_clipped_spelled (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, W x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the additional fit, for two different folds `k` and `q`. One outcome `y` consists of the data and a uniform number for each
    -- point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ)
      (p : (Fin K × Fin b → Z) → Fin b → ℝ) (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b))
      (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ) (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * e x ∅ (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the only additional training run: the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, e y.1 ∅ (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - e y.1 ∅ (k, i)) / p y.1 i) / b)) →
      -- the constant `κ` is the largest possible ratio of the missing part `v - V₀` to the within-fold part `V₀`
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ y, V y = W y.1 + min (max (Ĉ y) 0) (κ * W y.1)) →
        -- the coverage of the interval `m x ± z √(V / n)` is at least nominal, up to the stated error
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ≤ μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))}) ∧
        -- if the missing part is not negative, the coverage is nominal up to the same error
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close in mean to the larger one of the true variance and its within-fold part
        Integrable (fun y => V y - max v V₀) μ ∧ ∫ y, |V y - max v V₀| ∂μ ≤ C * ρ := by
  obtain ⟨C, hC0, hC⟩ := spelled_all_of.{u} K hK s A₀ c₀ Cω K hc₀ le_rfl (pairMean hK hs0 hs1 hA Cω)
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z _ P _ train hmeas hbdd e R m T W v V₀ good he hR hm hT hW hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ π p D f Ĉ hμ hπ hp hD hf hĈ
  have g := hC b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z P train hmeas hbdd e R m T W v V₀ good he hR hm hT hW hv hv0 hV₀ hg1 hg2 hg3 k q
    hkq μ π p D f Ĉ hμ hπ hp hD hf hĈ
  exact g.2.2

end OneFit
