import OneFit.AFinal
import OneFit.ELast
import OneFit.FTwo
import OneFit.FManyFinal
import OneFit.FManyRatio
/-! # One fit after a look, for concrete learners: the interface

`OneFitWorks` collects the conclusions for one learner:
* `one`: a complete `K`-fold run and one more fit, when all pairs of folds contribute equally;
* `last`: `K` fits in total, the last one without the selected group, for learners that treat all folds alike;
* `two`: two fits in total give the ratio of the two parts of the variance, for learners that treat all folds alike;
* `all`: a complete `K`-fold run and one more fit for each pair of folds, for every learner;
* `many`: a complete `K`-fold run and `m` more fits, each with its own random group for the same pair of folds, when all pairs contribute equally;
* `ratioMany`: `m + 1` fits in total give the ratio of the two parts of the variance, for learners that treat all folds alike.

`oneFit_of_tables` gives `OneFitWorks` for every learner whose deletion tables stay bounded. The number `M` used by the algorithm may be any
bound for the losses. The group size ranges over `√n ≤ h ≤ b / 4`. `OneFitWorks.coverage` states the error of the coverage for
`h = ⌈n^{4/5}⌉`, `OneFitWorks.ratio` the error of the ratio, `OneFitWorks.coverage_many` the error of the coverage with `n^{1/4}` more fits,
`OneFitWorks.ratio_many` the error of the ratio with `n^{1/4}` more fits. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs FoldSymmetric Exact Safe Reads foldPairs pairTarget Cn_eq_pairTarget)

namespace OneFit
universe u

namespace BlkF
section Enlarge
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {Y : Type} [MeasurableSpace Y] {A : CVNet.CVArray Z K b} {P : Measure Z}
  {Q : Measure Y} {C C' ρ η κ₀ : ℝ} {q : Fin K}

theorem err_enlarge (h : C ≤ C') (hη : 0 ≤ η) : C * √ρ + C * η ≤ C' * √ρ + C' * η :=
  add_le_add (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_right h hη)

theorem exact_enlarge {w : (CVNet.Pt K b → Z) × Y → ℝ} (h : C ≤ C') (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (H : Exact A P Q w C ρ η) :
    Exact A P Q w C' ρ η :=
  ⟨fun z α hz => (H.cover z α hz).trans (err_enlarge h hη), H.integrable, H.mean.trans (mul_le_mul_of_nonneg_right h hρ)⟩

theorem safe_enlarge {w : (CVNet.Pt K b → Z) × Y → ℝ} (h : C ≤ C') (hη : 0 ≤ η) (H : Safe A P Q w C ρ η) :
    Safe A P Q w C' ρ η := fun z α hz => (sub_le_sub_left (err_enlarge h hη) _).trans (H z α hz)

/-- The guarantee holds with every larger constant. -/
theorem reads_enlarge {Ĉ : (CVNet.Pt K b → Z) × Y → ℝ} (h : C ≤ C') (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (H : Reads A P Q Ĉ κ₀ C ρ η) :
    Reads A P Q Ĉ κ₀ C' ρ η where
  integrable := H.integrable
  mean := H.mean.trans (mul_le_mul_of_nonneg_right h hρ)
  plain := exact_enlarge h hρ hη H.plain
  range := fun κ h0 h1 h2 => exact_enlarge h hρ hη (H.range κ h0 h1 h2)
  safe := fun κ h0 h1 h2 => safe_enlarge h hη (H.safe κ h0 h1 h2)
  safe_integrable := H.safe_integrable
  safe_mean := fun κ h0 h1 h2 => (H.safe_mean κ h0 h1 h2).trans (mul_le_mul_of_nonneg_right h hρ)
  exact := fun κ h0 h1 h2 h3 => exact_enlarge h hρ hη (H.exact κ h0 h1 h2 h3)

theorem exactOff_enlarge {w : (CVNet.Pt K b → Z) × Y → ℝ} (h : C ≤ C') (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (H : ExactOff A P q Q w C ρ η) :
    ExactOff A P q Q w C' ρ η :=
  ⟨fun z α hz => (H.cover z α hz).trans (err_enlarge h hη), H.integrable, H.mean.trans (mul_le_mul_of_nonneg_right h hρ)⟩

/-- The guarantee for the folds other than `q` holds with every larger constant. -/
theorem readsOff_enlarge {Ĉ : (CVNet.Pt K b → Z) × Y → ℝ} (h : C ≤ C') (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (H : ReadsOff A P q Q Ĉ κ₀ C ρ η) :
    ReadsOff A P q Q Ĉ κ₀ C' ρ η where
  plain := exactOff_enlarge h hρ hη H.plain
  range := fun κ h0 h1 h2 => exactOff_enlarge h hρ hη (H.range κ h0 h1 h2)
  safe := fun κ h0 h1 h2 z α hz => (sub_le_sub_left (err_enlarge h hη) _).trans (H.safe κ h0 h1 h2 z α hz)
  safe_integrable := H.safe_integrable
  safe_mean := fun κ h0 h1 h2 => (H.safe_mean κ h0 h1 h2).trans (mul_le_mul_of_nonneg_right h hρ)
  exact := fun κ h0 h1 h2 h3 => exactOff_enlarge h hρ hη (H.exact κ h0 h1 h2 h3)

end Enlarge

section Facts
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {M c₀ : ℝ}

/-- A bound for the losses is positive when the variance is. -/
theorem bound_pos (hc : 0 < c₀) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hs : c₀ ≤ A.s2 P) : 0 < M := by
  by_contra h
  have h0 : ∀ x k B ζ, A.φ x k B ζ = 0 := fun x k B ζ => abs_nonpos_iff.mp ((hM x k B ζ).trans (not_lt.mp h))
  have h1 : A.s2 P = 0 := by
    unfold CVNet.CVArray.s2 CVNet.CVArray.Rhat CVNet.CVArray.Rbar CVNet.CVArray.risk CVNet.CVArray.loss
    simp [h0]
  linarith

/-- **The variance for the folds other than `q` is bounded below** when all folds are treated alike: it is a weighted average of the
variance of the full run and of its within-fold part. -/
theorem s2Off_ge [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 1 ≤ b) (hc : 0 < c₀) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
    (hE : EqualPairs A P) (hF : EqualFolds A P) (hs : c₀ ≤ A.s2 P) (q : Fin K) : c₀ / K ≤ s2Off A P q := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hM0 := (bound_pos hc hM hs).le
  obtain ⟨k, hkq⟩ : ∃ k : Fin K, k ≠ q := by
    have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.mpr hK
    exact exists_ne q
  obtain ⟨h1, -⟩ := CVNet.s2_decomp hK hb P (drop A q) (drop_bdd hM0 hM)
  obtain ⟨h2, -⟩ := CVNet.s2_decomp hK hb P A hM
  obtain ⟨h3, -⟩ := part_facts hK hb hM hs
  rw [drop_s2 hK (by omega), drop_Dn hK, drop_Cn hK (by omega) P hM0 hM hE hkq, ← Cn_eq_pairTarget hK (by omega) A P hM hE hkq] at h1
  have h4 : DnOff A P q = A.Dn P := by
    unfold DnOff CVNet.CVArray.Dn
    rw [Finset.sum_congr rfl fun m _ => hF m q, Finset.sum_congr rfl fun m _ => hF m q, Finset.sum_const, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp
  rw [h4] at h1
  have h5 : ((K : ℝ) - 1) * s2Off A P q = A.Dn P + ((K : ℝ) - 2) * A.s2 P := by
    rw [h2]
    field_simp at h1
    linarith
  have h6 : ((K : ℝ) - 2) * (c₀ / K) ≤ ((K : ℝ) - 2) * A.s2 P :=
    mul_le_mul_of_nonneg_left ((div_le_self hc.le (by linarith)).trans hs) (by linarith)
  have h7 : ((K : ℝ) - 1) * (c₀ / K) ≤ ((K : ℝ) - 1) * s2Off A P q := by rw [h5]; linarith
  exact le_of_mul_le_mul_left h7 hK1

/-- Tables stay bounded when the bound for the losses is replaced by another one. -/
def rebound {A₀ Cω ℓ : ℝ} {m : ℕ} (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) :
    DeletionTablesUpTo A P M c₀ Cω ℓ m := { T with bdd := hM }

end Facts

/-- The error of the coverage for the group size `⌈n^{4/5}⌉`. -/
theorem err_at_size {K b : ℕ} (hn : 1 ≤ (K : ℝ) * b) {ℓ C : ℝ} (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) :
    C * √(rate K b (size K b) ℓ) + C * (ℓ ^ 4 / √((K : ℝ) * b)) ≤ 3 * C * ℓ ^ 4 / ((K : ℝ) * b) ^ (1 / 10 : ℝ) := by
  obtain ⟨g1, -⟩ := rate_size_le hn hℓ
  have hr : 1 ≤ ((K : ℝ) * b) ^ (1 / 10 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have e1 : ((K : ℝ) * b) ^ (1 / 5 : ℝ) = (((K : ℝ) * b) ^ (1 / 10 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have e2 : √((K : ℝ) * b) = (((K : ℝ) * b) ^ (1 / 10 : ℝ)) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [e1] at g1
  rw [e2]
  generalize ((K : ℝ) * b) ^ (1 / 10 : ℝ) = r at hr g1 ⊢
  have hr0 : 0 < r := by linarith
  have h1 : √(rate K b (size K b) ℓ) ≤ 2 * ℓ ^ 4 / r := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, g1.trans ?_⟩
    rw [div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h3 : ℓ ^ 3 ≤ ℓ ^ 8 := pow_le_pow_right₀ hℓ (by norm_num)
    have h4 : 0 ≤ ℓ ^ 8 := by positivity
    calc 3 * ℓ ^ 3 ≤ 4 * ℓ ^ 8 := by linarith
      _ = (2 * ℓ ^ 4) ^ 2 := by ring
  have h2 : ℓ ^ 4 / r ^ 5 ≤ ℓ ^ 4 / r :=
    div_le_div_of_nonneg_left (by positivity) hr0 (le_self_pow₀ hr (by norm_num))
  calc _ ≤ C * (2 * ℓ ^ 4 / r) + C * (ℓ ^ 4 / r) := add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hC)
    _ = _ := by ring

end BlkF

open BlkF

/-- The two notations for the within-fold part from the folds other than `q` agree. -/
theorem withinOff_eq {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b) (q : Fin K) (x : CVNet.Pt K b → Z) :
    withinOff A q x = DhatOff A q x := rfl

/-- **What one fit after a look delivers** for the learner `A`. The algorithm knows a bound `M` for the losses, a slope parameter `s` between `0`
and `1` and a group size `h`; the tables are bounded by `ℓ`. `Reads` and `ReadsOff` are the guarantees for the intervals with variance
`D̂ + Ĉ₁` and with its versions with floor and cap; the mean error of the variance estimate is `C (n h^{-3/2} + ℓ³ h / n)`.
* `one`: after the complete `K`-fold run one pair of folds is read with one more fit; all pairs contribute equally;
* `last`: the model of fold `q` is trained only once, without the selected group of fold `k`, so `K` models are trained in total; the interval
  is for the average risk of the other `K - 1` models; the learner treats all folds alike;
* `two`: the model of fold `k` and the model of fold `q` without the selected group give the ratio of the two parts of the variance of the
  `K`-fold run; only these two models are trained;
* `all`: each of the `K (K - 1) / 2` pairs of folds is read with one more fit, for every learner;
* `many`: one pair of folds is read with `m` more fits, each with its own random group; the noise falls like `m^{-1/2}`;
* `ratioMany`: the model of fold `k` and `m` models of fold `q`, each without its own random group, give the ratio of the two parts of the variance of
  the `K`-fold run; only these `m + 1` models are trained. -/
structure OneFitWorks {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b) (P : Measure Z) (s M : ℝ) (h : ℕ)
    (κ₀ C ℓ : ℝ) : Prop where
  one : EqualPairs A P → ∀ k q : Fin K, k ≠ q →
    Reads A P (dice b) (fun y => Cone A s M h k q y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b))
  last : FoldSymmetric A → ∀ k q : Fin K, k ≠ q →
    ReadsOff A P q (dice b) (fun y => ConeOff A s M h k q y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b))
  two : FoldSymmetric A → ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
    ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s M h k q y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
      ≤ C * rate K b h ℓ * (1 + 1 / t)
  all : Reads A P (diceRounds (foldPairs K) b) (fun y => ConeAvg A s M h (fun r : foldPairs K => r.1) y.1 y.2) κ₀ C (rate K b h ℓ)
    (ℓ ^ 4 / √((K : ℝ) * b))
  many : EqualPairs A P → ∀ k q : Fin K, k ≠ q → ∀ m : ℕ, 0 < m →
    Reads A P (diceRounds (Fin m) b) (fun y => ConeAvg A s M h (fun _ : Fin m => (k, q)) y.1 y.2) κ₀ C (rateRounds K b h m ℓ)
      (ℓ ^ 4 / √((K : ℝ) * b))
  ratioMany : FoldSymmetric A → ∀ k q : Fin K, k ≠ q → ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t →
    ((CVNet.sampleLaw K b P).prod (diceRounds (Fin m) b)).real
        {y | t < |ConeAvg A s M h (fun _ : Fin m => (k, q)) y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
      ≤ C * rateRounds K b h m ℓ * (1 + 1 / t)

/-- **Bounded deletion tables give the guarantees**, with a constant that depends only on the number of folds, the slope parameter, the
known bound `M` for the losses, the lower bound `c₀` for the variance, the constant `Cω` of the exceptional event and the range `κ₀` of
the caps. The group size may be any `h` with `√n ≤ h ≤ b / 4`. -/
theorem oneFit_of_tables {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (M : ℝ) {c₀ : ℝ} (Cω : ℝ) {κ₀ : ℝ} (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (A₀ ℓ : ℝ), 2 ≤ b →
      Nonempty (DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) → (∀ x k B ζ, |A.φ x k B ζ| ≤ M) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
        OneFitWorks A P s M h κ₀ C ℓ := by
  by_cases hM0 : 0 < M
  swap
  · exact ⟨0, le_rfl, fun Z _ P _ b h A A₀ ℓ _ ⟨T⟩ hM _ _ => absurd (bound_pos hc hM T.nondeg) hM0⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have H := pairMean.{u} hK hs0 hs1 hM0 Cω
  obtain ⟨C₁, e1, H₁⟩ := one_more_fit_of hK H c₀ κ₀ hc hκ
  obtain ⟨C₂, e2, H₂⟩ := last_fit_of hK hM0.le H (c₀ / K) κ₀ (div_pos hc hK0) hκ
  obtain ⟨C₃, e3, H₃⟩ := all_pairs_of hK H c₀ κ₀ hc hκ
  obtain ⟨C₄, e4, H₄⟩ := two_fits_read_ratio.{u} hK hs0 hs1 hM0 hc Cω
  obtain ⟨C₅, e5, H₅⟩ := many_fits.{u} hK hs0 hs1 hM0 Cω c₀ κ₀ hc hκ
  obtain ⟨C₆, e6, H₆⟩ := many_fits_read_ratio.{u} hK hs0 hs1 hM0 hc Cω
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆, by positivity, fun Z _ P _ b h A A₀ ℓ hb ⟨T⟩ hM h1 h2 => ?_⟩
  have T' := rebound T hM
  have hℓ := T.one_le
  have hρ : 0 ≤ rate K b h ℓ := by unfold rate; positivity
  have hη : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by positivity
  have hρm : ∀ m : ℕ, 0 ≤ rateRounds K b h m ℓ := fun m => by unfold rateRounds; positivity
  refine ⟨fun hE k q hkq => reads_enlarge (by linarith) hρ hη (H₁ Z P b h A ℓ hb T' h1 h2 hE k q hkq), fun hS k q hkq => ?_,
    fun hS k q hkq t ht => (H₄ Z P b h A ℓ hb T' (EchoFit.equalPairs_of_foldSymmetric A P hS) (equalFolds_of_foldSymmetric A P hS)
      h1 h2 k q hkq t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρ) (by positivity)),
    reads_enlarge (by linarith) hρ hη (H₃ Z P b h A ℓ hb T' h1 h2),
    fun hE k q hkq m hm => reads_enlarge (by linarith) (hρm m) hη (H₅ Z P b h A ℓ hb T' h1 h2 hE k q hkq m hm),
    fun hS k q hkq m hm t ht => (H₆ Z P b h A ℓ hb T' (EchoFit.equalPairs_of_foldSymmetric A P hS) (equalFolds_of_foldSymmetric A P hS)
      h1 h2 k q hkq m hm t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hρm m)) (by positivity))⟩
  have hE := EchoFit.equalPairs_of_foldSymmetric A P hS
  exact readsOff_enlarge (by linarith) hρ hη (H₂ Z P b h A c₀ ℓ hb T' h1 h2 hE k q hkq
    (s2Off_ge hK (by omega) hc hM hE (equalFolds_of_foldSymmetric A P hS) T.nondeg q))

/-- **Coverage with a group of `⌈n^{4/5}⌉` points.** With `Λ = log (e n)` and tables bounded by `D √Λ` the coverage of the interval
differs from the nominal level by at most `3 C D⁴ Λ² n^{-1/10}`. First statement: the interval for the average risk of the `K` models, from the
`K`-fold run and one more fit. Second statement: the interval for the average risk of the `K - 1` models of the folds other than `q`, from
`K` fits in total. -/
theorem OneFitWorks.coverage {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {s M κ₀ C D : ℝ}
    (H : OneFitWorks A P s M (size K b) κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) (hK : 0 < K) (hb : 0 < b) (hC : 0 ≤ C)
    (hD : 1 ≤ D) {k q : Fin K} (hkq : k ≠ q) {z α : ℝ} (hz : CVNet.IsTwoSided z α) :
    (EqualPairs A P → |((CVNet.sampleLaw K b P).prod (dice b)).real {y | |√((K : ℝ) * b) * (A.Rhat y.1 - A.Rbar P y.1)|
          ≤ z * √(A.Dhat y.1 + Cone A s M (size K b) k q y.1 y.2)} - (1 - α)|
        ≤ 3 * C * D ^ 4 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 / ((K : ℝ) * b) ^ (1 / 10 : ℝ)) ∧
    (FoldSymmetric A → |((CVNet.sampleLaw K b P).prod (dice b)).real {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)|
          ≤ z * √(DhatOff A q y.1 + ConeOff A s M (size K b) k q y.1 y.2)} - (1 - α)|
        ≤ 3 * C * D ^ 4 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 / ((K : ℝ) * b) ^ (1 / 10 : ℝ)) := by
  have hn : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos hK hb
  have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE hK hb
  have hℓ : 1 ≤ D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := one_le_mul_of_one_le_of_one_le hD (Real.one_le_sqrt.mpr hΛ)
  have e : (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 = D ^ 4 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 := by
    rw [mul_pow, show √(Real.log (Real.exp 1 * ((K : ℝ) * b))) ^ 4 = (√(Real.log (Real.exp 1 * ((K : ℝ) * b))) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith)]
  have h1 := err_at_size hn hℓ hC
  rw [show 3 * C * D ^ 4 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 = 3 * C * (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 by
    rw [e]; ring]
  exact ⟨fun hE => ((H.one hE k q hkq).plain.cover z α hz).trans h1, fun hS => ((H.last hS k q hkq).plain.cover z α hz).trans h1⟩

/-- **The ratio from two fits with a group of `⌈n^{4/5}⌉` points.** With `Λ = log (e n)` and tables bounded by `D √Λ` the ratio is missed by
more than `t` with probability at most `3 C D³ Λ^{3/2} n^{-1/5} (1 + 1/t)`. -/
theorem OneFitWorks.ratio {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {s M κ₀ C D : ℝ}
    (H : OneFitWorks A P s M (size K b) κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) (hK : 0 < K) (hb : 0 < b) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hS : FoldSymmetric A) {k q : Fin K} (hkq : k ≠ q) {t : ℝ} (ht : 0 < t) :
    ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s M (size K b) k q y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
      ≤ 3 * C * D ^ 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) := by
  have hn : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos hK hb
  have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE hK hb
  have hℓ : 1 ≤ D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := one_le_mul_of_one_le_of_one_le hD (Real.one_le_sqrt.mpr hΛ)
  obtain ⟨g1, -⟩ := rate_size_le hn hℓ
  rw [cube_eq (by linarith)] at g1
  refine (H.two hS k q hkq t ht).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left g1 hC).trans (le_of_eq ?_)) (by positivity))
  ring

/-- **Coverage with `n^{1/4}` more fits and groups of `n^{3/4}` to `2 n^{3/4}` points.** With tables bounded by `ℓ` the coverage of the interval for the
average risk of the `K` models differs from the nominal level by at most `3 C ℓ⁴ n^{-1/8}`; with one more fit the exponent is `1/10`. -/
theorem OneFitWorks.coverage_many {Z : Type u} [MeasurableSpace Z] {K b h m : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {s M κ₀ C ℓ : ℝ}
    (H : OneFitWorks A P s M h κ₀ C ℓ) (hE : EqualPairs A P) (hK : 0 < K) (hb : 0 < b) (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ) (hm : 0 < m)
    (h1 : ((K : ℝ) * b) ^ (3 / 4 : ℝ) ≤ h) (h2 : (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (3 / 4 : ℝ)) (h3 : ((K : ℝ) * b) ^ (1 / 4 : ℝ) ≤ m)
    {k q : Fin K} (hkq : k ≠ q) {z α : ℝ} (hz : CVNet.IsTwoSided z α) :
    |((CVNet.sampleLaw K b P).prod (diceRounds (Fin m) b)).real {y | |√((K : ℝ) * b) * (A.Rhat y.1 - A.Rbar P y.1)|
          ≤ z * √(A.Dhat y.1 + ConeAvg A s M h (fun _ : Fin m => (k, q)) y.1 y.2)} - (1 - α)|
        ≤ 3 * C * ℓ ^ 4 / ((K : ℝ) * b) ^ (1 / 8 : ℝ) := by
  have hn : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos hK hb
  have g1 := rateRounds_le hn hℓ h1 h2 h3
  refine ((H.many hE k q hkq m hm).plain.cover z α hz).trans ?_
  have hr : 1 ≤ ((K : ℝ) * b) ^ (1 / 8 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have e1 : ((K : ℝ) * b) ^ (1 / 4 : ℝ) = (((K : ℝ) * b) ^ (1 / 8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have e2 : √((K : ℝ) * b) = (((K : ℝ) * b) ^ (1 / 8 : ℝ)) ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [e1] at g1
  rw [e2]
  generalize ((K : ℝ) * b) ^ (1 / 8 : ℝ) = r at hr g1 ⊢
  have hr0 : 0 < r := by linarith
  have x1 : √(rateRounds K b h m ℓ) ≤ 2 * ℓ ^ 4 / r := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, g1.trans ?_⟩
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h5 : ℓ ^ 3 ≤ ℓ ^ 8 := pow_le_pow_right₀ hℓ (by norm_num)
    calc 4 * ℓ ^ 3 ≤ 4 * ℓ ^ 8 := by linarith
      _ = (2 * ℓ ^ 4) ^ 2 := by ring
  have x2 : ℓ ^ 4 / r ^ 4 ≤ ℓ ^ 4 / r := div_le_div_of_nonneg_left (by positivity) hr0 (le_self_pow₀ hr (by norm_num))
  calc _ ≤ C * (2 * ℓ ^ 4 / r) + C * (ℓ ^ 4 / r) := add_le_add (mul_le_mul_of_nonneg_left x1 hC) (mul_le_mul_of_nonneg_left x2 hC)
    _ = _ := by ring

/-- **The ratio from `m + 1` fits with `m ≥ n^{1/4}` and groups of `n^{3/4}` to `2 n^{3/4}` points.** With tables bounded by `ℓ` the ratio is missed by
more than `t` with probability at most `4 C ℓ³ n^{-1/4} (1 + 1/t)`; with two fits in total the exponent is `1/5`. -/
theorem OneFitWorks.ratio_many {Z : Type u} [MeasurableSpace Z] {K b h m : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {s M κ₀ C ℓ : ℝ}
    (H : OneFitWorks A P s M h κ₀ C ℓ) (hS : FoldSymmetric A) (hK : 0 < K) (hb : 0 < b) (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ) (hm : 0 < m)
    (h1 : ((K : ℝ) * b) ^ (3 / 4 : ℝ) ≤ h) (h2 : (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (3 / 4 : ℝ)) (h3 : ((K : ℝ) * b) ^ (1 / 4 : ℝ) ≤ m)
    {k q : Fin K} (hkq : k ≠ q) {t : ℝ} (ht : 0 < t) :
    ((CVNet.sampleLaw K b P).prod (diceRounds (Fin m) b)).real
        {y | t < |ConeAvg A s M h (fun _ : Fin m => (k, q)) y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
      ≤ 4 * C * ℓ ^ 3 / ((K : ℝ) * b) ^ (1 / 4 : ℝ) * (1 + 1 / t) := by
  have hn : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos hK hb
  have g1 := rateRounds_le hn hℓ h1 h2 h3
  refine (H.ratioMany hS k q hkq m hm t ht).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left g1 hC).trans (le_of_eq ?_))
    (by positivity))
  ring

end OneFit
