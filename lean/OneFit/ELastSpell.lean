import OneFit.ESpell
import OneFit.ELastLimit
/-! # Only `K` training runs in total, every definition written out

The learner is a function from the multiset of its training points to a loss function. `K - 1` models are trained as usual, one for
each fold different from `q`. The ordinary model of fold `q` is not trained; no statement below mentions it as a quantity that is
computed. The `K`-th training run gives the model of fold `q` without a random list of points of fold `k`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs FoldSymmetric ranged capped equalPairs_of_train Cn_eq_pairTarget)
open EchoFit.BlkD (ofTrain interval_iff relabel integral_relabel)

namespace OneFit

universe u

namespace BlkE

section Symmetric
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A learner that maps the multiset of its training points to a loss function treats all folds alike. -/
theorem foldSymmetric_of_train (train : Multiset Z → Z → ℝ)
    (hA : ∀ (x : CVNet.Pt K b → Z) (k : Fin K) (ζ : Z),
      A.φ x k ∅ ζ = train ((univ.filter fun p : CVNet.Pt K b => p.1 ≠ k).val.map x) ζ) : FoldSymmetric A := by
  intro σ x k ζ
  rw [hA, hA]
  congr 1
  have h : (univ.filter fun p : CVNet.Pt K b => p.1 ≠ σ k)
      = (univ.filter fun p : CVNet.Pt K b => p.1 ≠ k).map (relabel b σ).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact not_congr (Equiv.symm_apply_eq σ).symm
  rw [h, Finset.map_val, Multiset.map_map]
  rfl

/-- The within-fold variances of all folds then have the same mean. -/
theorem integral_condVar_eq (hA : FoldSymmetric A) (m m' : Fin K) :
    ∫ x, A.condVar P x m ∅ ∂CVNet.sampleLaw K b P = ∫ x, A.condVar P x m' ∅ ∂CVNet.sampleLaw K b P := by
  have h := integral_relabel P (Equiv.swap m m') fun x => A.condVar P x m ∅
  have e : ∀ x : CVNet.Pt K b → Z, A.condVar P (fun p => x (Equiv.swap m m' p.1, p.2)) m ∅ = A.condVar P x m' ∅ := fun x => by
    unfold CVNet.CVArray.condVar CVNet.CVArray.risk
    simp only [hA (Equiv.swap m m') x m, Equiv.swap_apply_left]
  simp only [e] at h
  exact h.symm

variable {q : Fin K} {M : ℝ}

omit [IsProbabilityMeasure P] in
theorem DnOff_eq (hK : 2 ≤ K)
    (hV : ∀ m, ∫ x, A.condVar P x m ∅ ∂CVNet.sampleLaw K b P = ∫ x, A.condVar P x q ∅ ∂CVNet.sampleLaw K b P) :
    DnOff A P q = A.Dn P := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  unfold DnOff CVNet.CVArray.Dn
  simp only [hV, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  field_simp

/-- **The missing term of the scored folds** is `(K - 2) / (K - 1)` times that of the full `K`-fold run. -/
theorem missingOff_eq (hK : 2 ≤ K) (hb : 0 < b) (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hE : EqualPairs A P)
    {k : Fin K} (hkq : k ≠ q) : s2Off A P q - DnOff A P q = ((K : ℝ) - 2) / ((K : ℝ) - 1) * A.Cn P := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have h3 := (CVNet.s2_decomp hK (by omega) P (drop A q) (drop_bdd hM0 hM)).1
  rw [drop_s2 hK hb, drop_Dn hK P, drop_Cn hK hb P hM0 hM hE hkq, ← Cn_eq_pairTarget hK hb A P hM hE hkq] at h3
  field_simp at h3 ⊢
  linarith

end Symmetric

theorem capped_scale' {c : ℝ} (hc : 0 ≤ c) (κ D C : ℝ) : capped (c * κ) D (c * C) = D + c * min (max C 0) (κ * D) := by
  unfold capped
  rw [mul_min_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_zero, mul_assoc]

end BlkE

/-- Both conclusions at once; see `last_fit_spelled` and `last_fit_clipped_spelled` for the comments. -/
theorem last_all_of (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) (H : PairMean.{u} K s A₀ Cω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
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
    ∀ (k q : Fin K), k ≠ q → ∀ (g : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ),
      (∀ x i, i.1 ≠ q → g x i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1).val.map x) (x i)) →
      (∀ x a, a ≠ q → R x a = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ ∂P) →
      (∀ x, m x = (∑ a ∈ univ.erase q, ∑ i : Fin b, g x (a, i)) / (((K : ℝ) - 1) * b)) →
      (∀ x, T x = (∑ a ∈ univ.erase q, R x a) / ((K : ℝ) - 1)) →
      (∀ x, W x = (∑ a ∈ univ.erase q, (∑ i : Fin b, (g x (a, i) - (∑ j : Fin b, g x (a, j)) / b) ^ 2) / ((b : ℝ) - 1))
        / ((K : ℝ) - 1)) →
      (v = ((K : ℝ) - 1) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ a ∈ univ.erase q, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ - R x a) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) - 1)) →
    ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ) (p : (Fin K × Fin b → Z) → Fin b → ℝ)
      (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b)) (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ)
      (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * g x (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, g y.1 (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - g y.1 (k, i)) / p y.1 i) / b)) →
      (∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) ∨
          ∀ y, V y = min (max (W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) 0) (κ₀ * W y.1)) →
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ) ∧
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ y, V y = W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * min (max (Ĉ y) 0) (κ * W y.1)) →
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b)))
            ≤ μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))}) ∧
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        Integrable (fun y => V y - max v V₀) μ ∧ ∫ y, |V y - max v V₀| ∂μ ≤ C * ρ := by
  have hκ0 : 0 ≤ κ₀ := (Nat.cast_nonneg K).trans hκ₀
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ (0 ≤ A₀ → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (b h : ℕ) (A : CVNet.CVArray Z K b) (c₁ ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) →
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b))) := by
    by_cases hA : 0 ≤ A₀
    · obtain ⟨C, hC0, hC⟩ := last_fit_of.{u} hK hA H c₀ κ₀ hc₀ hκ0
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hA⟩
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z _ P _ train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W v V₀ hg hR hm hT hW hv hv0
    hV₀ μ π p D f Ĉ hμ hπ hp hD hf hĈ
  have hn' : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < b))
  let A : CVNet.CVArray Z K b := ofTrain K b train hmeas
  have hA0 : 0 ≤ A₀ := by
    obtain ⟨ζ⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hbdd 0 ζ)
  have e0 : ∀ x k ζ, A.φ x k ∅ ζ = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ := BlkE.ofTrain_empty
  have e1 : ∀ x (i : Fin K × Fin b), i.1 ≠ q → A.loss x i ∅ = g x i := fun x i hi => by rw [hg x i hi]; exact e0 x i.1 (x i)
  have e2 : ∀ x a, a ≠ q → A.risk P x a ∅ = R x a := fun x a ha => by
    rw [hR x a ha]
    show ∫ ζ, A.φ x a ∅ ζ ∂P = _
    simp only [e0]
  have e3 : ∀ x, RhatOff A q x = m x := fun x => by
    rw [hm, RhatOff]
    congr 1
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun i _ => e1 x (a, i) (Finset.ne_of_mem_erase ha)
  have e4 : ∀ x, RbarOff A P q x = T x := fun x => by
    rw [hT, RbarOff]
    congr 1
    exact Finset.sum_congr rfl fun a ha => e2 x a (Finset.ne_of_mem_erase ha)
  have e5 : ∀ x, DhatOff A q x = W x := fun x => by
    rw [hW, DhatOff]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have e : ∀ i, A.loss x (a, i) ∅ = g x (a, i) := fun i => e1 x (a, i) (Finset.ne_of_mem_erase ha)
    simp only [e]
  have e6 : s2Off A P q = v := by rw [hv]; simp only [s2Off, e3, e4, CVNet.sampleLaw]
  have e9 : DnOff A P q = V₀ := by
    rw [hV₀, DnOff]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [CVNet.CVArray.condVar, e0, e2 _ a (Finset.ne_of_mem_erase ha), CVNet.sampleLaw]
  have bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀ := fun x k B ζ => hbdd _ ζ
  have hTab : DeletionTablesUpTo A P A₀ (A.s2 P) Cω ℓ (2 * h) := BlkE.tablesOfSpelled hℓ1 hℓ2 hbdd he hg1 hg2 hg3 le_rfl
  have hE : EqualPairs A P := equalPairs_of_train A P train e0
  have RD := hC hA0 Z P b h A (A.s2 P) ℓ hb hTab hh1 hh2 hE k q hkq (by rw [e6]; exact hv0)
  have e7 : ∀ y : (Fin K × Fin b → Z) × (Fin b → ℝ), ConeOff A s A₀ h k q y.1 y.2 = ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y :=
    fun y => by
      unfold ConeOff
      rw [BlkE.Cone_spelled (g := fun x i => g x (k, i)) (fun x i => (e1 x (k, i) hkq).symm) hπ hp hD hf hĈ y]
  have e8 : (CVNet.sampleLaw K b P).prod (dice b) = μ := hμ.symm
  have e10 : rate K b h ℓ = ρ := hρ.symm
  have ex : ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ, ExactOff A P q (dice b) V C ρ (ℓ ^ 4 / √((K : ℝ) * b)) →
      (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
        |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
          ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
      Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ := by
    intro V HV
    obtain ⟨g1, g2, g3⟩ := HV
    simp only [e3, e4, e6, e8] at g1 g2 g3
    refine ⟨fun z α hz0 hz => ?_, g2, g3⟩
    have g4 := g1 z α ⟨hz0, hz⟩
    simp only [interval_iff hn'] at g4
    exact g4
  rw [e10] at RD
  refine ⟨fun V hV => ex V ?_, fun κ V hκ hV => ?_⟩
  · rcases hV with hV | hV
    · have g := RD.plain
      simp only [e5, e7, ← hV] at g; exact g
    · have g := RD.range κ₀ hκ0 le_rfl ((s2Off_le hK (by omega) hA0 bdd).2.2 κ₀ hκ₀)
      simp only [e5, e7, ranged, ← hV] at g; exact g
  · have hμκ : PriceOfTable.mu K b = κ := by rw [hκ]; exact PriceOfTable.mu_eq_count hK (by omega)
    set c : ℝ := ((K : ℝ) - 2) / ((K : ℝ) - 1) with hc
    have c0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have c1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
    have k0 : 0 ≤ κ := by rw [← hμκ]; exact (PriceOfTable.mu_pos hK (by omega)).le
    have k1 : κ ≤ κ₀ := by rw [← hμκ]; linarith [NetPrice.mu_le hK (by omega : 1 ≤ b)]
    have k2 : A.Cn P ≤ κ * A.Dn P := by rw [← hμκ]; exact NetPrice.Cn_le_mu_mul A P bdd e0 hK (by omega)
    have k3 : 0 ≤ c * κ := mul_nonneg c0 k0
    have k4 : c * κ ≤ κ₀ := (mul_le_of_le_one_left k0 c1).trans k1
    have k5 : s2Off A P q - DnOff A P q ≤ c * κ * DnOff A P q := by
      rw [BlkE.missingOff_eq hK (by omega) hA0 bdd hE hkq, BlkE.DnOff_eq hK fun m =>
        BlkE.integral_condVar_eq (BlkE.foldSymmetric_of_train train e0) m q, mul_assoc]
      exact mul_le_mul_of_nonneg_left k2 c0
    have eV : ∀ y : (Fin K × Fin b → Z) × (Fin b → ℝ),
        capped (c * κ) (DhatOff A q y.1) (ConeOff A s A₀ h k q y.1 y.2) = V y := fun y => by
      rw [e5, e7, BlkE.capped_scale' c0, hV]
    refine ⟨fun z α hz0 hz => ?_, fun h0 => (ex V ?_).1, ?_, ?_⟩
    · have g := RD.safe (c * κ) k3 k4 k5 z α ⟨hz0, hz⟩
      simp only [eV, e3, e4, e8, interval_iff hn'] at g; exact g
    · have g := RD.exact (c * κ) k3 k4 k5 (by rw [e6, e9]; exact h0)
      simp only [eV] at g; exact g
    · have g := RD.safe_integrable (c * κ) k3 k4 k5
      simp only [eV, e6, e8, e9] at g; exact g
    · have g := RD.safe_mean (c * κ) k3 k4 k5
      simp only [eV, e6, e8, e9] at g; exact g

/-- **`K` training runs in total are enough, every definition written out.** `K` folds with `b` points each, `n = K b`. The learner
may be any rule that does not look at the order of its training points. For every fold `a ≠ q` the ordinary model is trained and
scored on fold `a`; these are `K - 1` training runs, and their average held-out loss is the estimate `m`. The `K`-th and last
training run gives the model `f` of fold `q` without a random list `D` of about `h` points of fold `k`, where points with a large
held-out loss are more likely to be on the list. The ordinary model of fold `q` is not trained, and the points of fold `q` do not
enter `m`; they are used only to read the missing part of the variance from `f`. With the variance estimate
`V = W + (K-2)/(K-1) Ĉ`, or with this sum restricted to the range from `0` to `κ₀ W` for a constant `κ₀ ≥ K`, the interval
`m x ± z √(V / ((K - 1) b))` covers the average risk `T` of the `K - 1` ordinary models with the nominal probability, up to the
stated error, and `V` is close to the true variance `v = (K - 1) b E (m - T)²` in mean. The number `A₀` is a known bound for the
losses, and `0 < s < 1` is a tuning constant. -/
theorem last_fit_spelled (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc₀ : 0 < c₀)
    (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    -- `e x B i`: loss at the held-out point `i` of a model trained on the other folds without the points `B`. This table is used
    -- to state the assumption on the learner; only the models listed further below are trained
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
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
    -- the first `K - 1` training runs: one ordinary model for every fold `a ≠ q`. `g x i` is its loss at the held-out point `i`, and
    -- `R x a` is its risk at a new point. Nothing is said about `g` and `R` for the fold `q`: its ordinary model is not trained
    ∀ (k q : Fin K), k ≠ q → ∀ (g : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ),
      (∀ x i, i.1 ≠ q → g x i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1).val.map x) (x i)) →
      (∀ x a, a ≠ q → R x a = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ ∂P) →
      -- the estimate, the target and the average within-fold sample variance, over the `K - 1` folds different from `q`
      (∀ x, m x = (∑ a ∈ univ.erase q, ∑ i : Fin b, g x (a, i)) / (((K : ℝ) - 1) * b)) →
      (∀ x, T x = (∑ a ∈ univ.erase q, R x a) / ((K : ℝ) - 1)) →
      (∀ x, W x = (∑ a ∈ univ.erase q, (∑ i : Fin b, (g x (a, i) - (∑ j : Fin b, g x (a, j)) / b) ^ 2) / ((b : ℝ) - 1))
        / ((K : ℝ) - 1)) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = ((K : ℝ) - 1) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ a ∈ univ.erase q, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ - R x a) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) - 1)) →
    -- the last training run. One outcome `y` consists of the data and a uniform number for each point of fold `k`; all are
    -- independent
    ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ) (p : (Fin K × Fin b → Z) → Fin b → ℝ)
      (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b)) (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ)
      (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * g x (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, g y.1 (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - g y.1 (k, i)) / p y.1 i) / b)) →
      -- two estimates of `v`: the sum `W + (K-2)/(K-1) Ĉ`, and this sum restricted to the range from `0` to `κ₀ W`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) ∨
          ∀ y, V y = min (max (W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) 0) (κ₀ * W y.1)) →
        -- coverage of the interval `m x ± z √(V / ((K - 1) b))`, where `z` is the normal quantile; the root of a negative number is
        -- `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close to the true variance in mean
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ := by
  obtain ⟨C, hC0, hC⟩ := last_all_of.{u} K hK s A₀ c₀ Cω κ₀ hc₀ hκ₀ (pairMean hK hs0 hs1 hA Cω)
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z _ P _ train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W v V₀ hg hR hm hT hW hv hv0
    hV₀ μ π p D f Ĉ hμ hπ hp hD hf hĈ
  exact (hC b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z P train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W v V₀ hg hR hm hT hW hv hv0
    hV₀ μ π p D f Ĉ hμ hπ hp hD hf hĈ).1

/-- **`K` training runs in total, with a floor and a cap for the missing part, every definition written out.** The setting is that
of `last_fit_spelled`. The variance estimate is `V = W + (K-2)/(K-1) min (max Ĉ 0) (κ W)`, where `κ` is an explicit ratio of
binomial coefficients. The interval covers at least with the nominal probability, up to the stated error, and exactly with this
probability if the missing part of the variance is not negative. In mean, `V` is close to the larger one of the true variance `v`
and its within-fold part `V₀`. -/
theorem last_fit_clipped_spelled (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    -- `e x B i`: loss at the held-out point `i` of a model trained on the other folds without the points `B`. This table is used
    -- to state the assumption on the learner; only the models listed further below are trained
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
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
    -- the first `K - 1` training runs: one ordinary model for every fold `a ≠ q`. `g x i` is its loss at the held-out point `i`, and
    -- `R x a` is its risk at a new point. Nothing is said about `g` and `R` for the fold `q`: its ordinary model is not trained
    ∀ (k q : Fin K), k ≠ q → ∀ (g : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ),
      (∀ x i, i.1 ≠ q → g x i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1).val.map x) (x i)) →
      (∀ x a, a ≠ q → R x a = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ ∂P) →
      -- the estimate, the target and the average within-fold sample variance, over the `K - 1` folds different from `q`
      (∀ x, m x = (∑ a ∈ univ.erase q, ∑ i : Fin b, g x (a, i)) / (((K : ℝ) - 1) * b)) →
      (∀ x, T x = (∑ a ∈ univ.erase q, R x a) / ((K : ℝ) - 1)) →
      (∀ x, W x = (∑ a ∈ univ.erase q, (∑ i : Fin b, (g x (a, i) - (∑ j : Fin b, g x (a, j)) / b) ^ 2) / ((b : ℝ) - 1))
        / ((K : ℝ) - 1)) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = ((K : ℝ) - 1) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ a ∈ univ.erase q, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ - R x a) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) - 1)) →
    -- the last training run. One outcome `y` consists of the data and a uniform number for each point of fold `k`; all are
    -- independent
    ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ) (p : (Fin K × Fin b → Z) → Fin b → ℝ)
      (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b)) (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ)
      (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * g x (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, g y.1 (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - g y.1 (k, i)) / p y.1 i) / b)) →
      -- `(K-2)/(K-1) κ` is the largest possible ratio of the missing part `v - V₀` to the within-fold part `V₀`
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ y, V y = W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * min (max (Ĉ y) 0) (κ * W y.1)) →
        -- the coverage of the interval `m x ± z √(V / ((K - 1) b))` is at least nominal, up to the stated error
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b)))
            ≤ μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))}) ∧
        -- if the missing part is not negative, the coverage is nominal up to the same error
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close in mean to the larger one of the true variance and its within-fold part
        Integrable (fun y => V y - max v V₀) μ ∧ ∫ y, |V y - max v V₀| ∂μ ≤ C * ρ := by
  obtain ⟨C, hC0, hC⟩ := last_all_of.{u} K hK s A₀ c₀ Cω K hc₀ le_rfl (pairMean hK hs0 hs1 hA Cω)
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z _ P _ train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W v V₀ hg hR hm hT hW hv hv0
    hV₀ μ π p D f Ĉ hμ hπ hp hD hf hĈ
  exact (hC b h ℓ ρ hb hℓ1 hℓ2 hh1 hh2 hρ Z P train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W v V₀ hg hR hm hT hW hv hv0
    hV₀ μ π p D f Ĉ hμ hπ hp hD hf hĈ).2

end OneFit
