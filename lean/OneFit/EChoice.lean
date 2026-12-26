import OneFit.EFinal
/-! # The pair of folds may be chosen after looking at the results

In the preceding theorems the pair of folds `(k, q)` is fixed in advance. Here it is a function of everything that is known after
the `K`-fold run, and even of the random numbers. The error of the reading is then at most the sum of the errors over all pairs, so
only the constant changes. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs MeanClose Reads pairTarget Cn_eq_pairTarget)

namespace OneFit

universe u

namespace BlkE

/-- If finitely many estimates of the same number are close in mean, so is an estimate that picks one of them after looking at the
data and at the random numbers. -/
theorem meanClose_choice {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure Y} [IsProbabilityMeasure Q]
    {F : ι → X × Y → ℝ} {c B : ℝ} (S : Finset ι) (mF : ∀ r, Measurable (F r)) (H : ∀ r ∈ S, MeanClose μ Q (F r) c B)
    {g : X × Y → ι} (mg : Measurable g) (hg : ∀ y, g y ∈ S) :
    Measurable (fun y => F (g y) y) ∧ MeanClose μ Q (fun y => F (g y) y) c (S.card * B) := by
  have m1 : Measurable fun y => F (g y) y := by
    have e : (fun y => F (g y) y) = fun y => ∑ r, if g y = r then F r y else 0 := funext fun y => by
      rw [Finset.sum_ite_eq univ (g y) fun r => F r y, ite_eq_left (Finset.mem_univ _)]
    rw [e]
    exact Finset.measurable_sum _ fun r _ => Measurable.ite (mg (measurableSet_singleton r)) (mF r) measurable_const
  have b1 : CVNet.BM fun y => ∑ r ∈ S, |F r y - c| := CVNet.BM.sum S fun r hr => (H r hr).bm
  have h1 : ∀ y, |F (g y) y - c| ≤ ∑ r ∈ S, |F r y - c| := fun y =>
    Finset.single_le_sum (f := fun r => |F r y - c|) (fun r _ => abs_nonneg _) (hg y)
  have b2 : CVNet.BM fun y => |F (g y) y - c| := by
    obtain ⟨M, hM⟩ := b1.2
    exact ⟨(m1.sub_const c).abs, M, fun y => by rw [abs_abs]; exact (h1 y).trans ((le_abs_self _).trans (hM y))⟩
  refine ⟨m1, b2, (integral_mono b2.integrable b1.integrable h1).trans ?_⟩
  rw [integral_finsetSum S fun r hr => (H r hr).bm.integrable]
  calc ∑ r ∈ S, ∫ y, |F r y - c| ∂μ.prod Q ≤ ∑ _r ∈ S, B := Finset.sum_le_sum fun r hr => (H r hr).mean
    _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

end BlkE

/-- **One more fit for a pair of folds chosen after looking.** The pair `g y` may depend on all data, on all losses of the `K`-fold
run and on the random numbers. The guarantee is that of `one_more_fit`, with a constant that is at most `K²` times larger in the
mean error. -/
theorem one_more_fit_chosen_later {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ g : (CVNet.Pt K b → Z) × (Fin b → ℝ) → Fin K × Fin K, Measurable g → (∀ y, (g y).1 ≠ (g y).2) →
        Reads A P (dice b) (fun y => Cone A s A₀ h (g y).1 (g y).2 y.1 y.2) κ₀ C (rate K b h ℓ)
          (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C₂, hC20, hC₂⟩ := pairMean.{u} hK hs0 hs1 hA Cω
  let S : Finset (Fin K × Fin K) := univ.filter fun r => r.1 ≠ r.2
  obtain ⟨C, hC0, hC⟩ := reads_of_close.{u} hK A₀ c₀ Cω κ₀ (S.card * C₂) hc (by positivity) hκ
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 hE g mg hg => ?_⟩
  obtain ⟨m1, m2⟩ := BlkE.meanClose_choice (F := fun (r : Fin K × Fin K) y => Cone A s A₀ h r.1 r.2 y.1 y.2) (c := A.Cn P)
    (B := C₂ * rate K b h ℓ) S (fun r => measurable_Cone A s A₀ h r.1 r.2) (fun r hr => by
      have hr' := (Finset.mem_filter.mp hr).2
      rw [Cn_eq_pairTarget hK (by omega) A P T.bdd hE hr']
      exact hC₂ Z P b h A c₀ ℓ hb T h1 h2 r.1 r.2 hr') mg fun y => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg y⟩
  refine hC Z P b h A ℓ hb T h1 _ _ _ m1 ?_
  rw [mul_assoc]; exact m2

/-- **`K` training runs in total, with the fold `k` chosen after looking.** The fold `q` whose ordinary model is not trained is
fixed. The fold `k` that loses points in the last training run may depend on all data and on all losses of the `K - 1` models that
have been trained before. -/
theorem last_fit_chosen_later {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ q : Fin K, c₀ ≤ s2Off A P q →
      ∀ g : (CVNet.Pt K b → Z) × (Fin b → ℝ) → Fin K, Measurable g → (∀ y, g y ≠ q) →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h (g y) q y.1 y.2) κ₀ C (rate K b h ℓ)
          (ℓ ^ 4 / √((K : ℝ) * b)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨C₂, hC20, hC₂⟩ := pairMean.{u} hK hs0 hs1 hA Cω
  obtain ⟨C, hC0, hC⟩ := reads_of_close.{u} hK A₀ (c₀ / 2) Cω κ₀ (Fintype.card (Fin K) * C₂) (by positivity) (by positivity) hκ
  refine ⟨2 * C, by positivity, fun Z _ P _ b h A c₁ ℓ hb T h1 h2 hE q hv g mg hg => ?_⟩
  have hb0 : 0 < b := by omega
  have hn := BlkE.mul_pos_of hK hb
  have hs : c₀ / 2 ≤ (drop A q).s2 P := by
    rw [drop_s2 hK hb0]
    have h3 : 1 / 2 ≤ ((K : ℝ) - 1) / K := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    calc c₀ / 2 = 1 / 2 * c₀ := by ring
      _ ≤ _ := mul_le_mul h3 hv hc.le (by linarith)
  have hη : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by have := T.one_le; positivity
  have h0 := BlkE.size_pos hn h1
  have hB : 0 ≤ C₂ * rate K b h ℓ :=
    mul_nonneg hC20 (BlkE.rate_pos (by omega) hb0 h0 (by linarith [T.one_le])).le
  have hS : ((univ.erase q).card : ℝ) ≤ Fintype.card (Fin K) := by exact_mod_cast Finset.card_le_univ _
  obtain ⟨m1, m2⟩ := BlkE.meanClose_choice (F := fun (k : Fin K) y => ((K : ℝ) - 2) / K * Cone A s A₀ h k q y.1 y.2)
    (c := (drop A q).Cn P) (B := C₂ * rate K b h ℓ) (univ.erase q)
    (fun k => (measurable_Cone A s A₀ h k q).const_mul _) (fun k hk => by
      have hkq := Finset.ne_of_mem_erase hk
      rw [drop_Cn hK hb0 P hA.le T.bdd hE hkq]
      exact BlkE.meanClose_scale (div_nonneg (by linarith) (by linarith)) (by rw [div_le_one (by linarith)]; linarith)
        (hC₂ Z P b h A c₁ ℓ hb T h1 h2 k q hkq)) mg fun y => Finset.mem_erase.mpr ⟨hg y, Finset.mem_univ _⟩
  refine ReadsOff.of_drop hK hb0 hC0 hη (drop_bdd hA.le T.bdd)
    (Ĉ' := fun y => ((K : ℝ) - 2) / K * Cone A s A₀ h (g y) q y.1 y.2) (fun y => ?_) ?_
  · show _ = ((K : ℝ) - 1) / K * (((K : ℝ) - 2) / ((K : ℝ) - 1) * Cone A s A₀ h (g y) q y.1 y.2)
    have h4 : (K : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · refine hC Z P b h (drop A q) ℓ hb (dropTables T hA.le q hs) h1 _ _ _ m1 (m2.mono ?_)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hS hB

end OneFit
