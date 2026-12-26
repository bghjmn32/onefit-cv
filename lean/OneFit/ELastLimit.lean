import OneFit.ELimit
/-! # Only `K` training runs in total, in the limit

The conclusions of the limit theorems for the `K - 1` folds that are scored. For learners that treat all folds alike, the lower
bound for the variance of these folds follows from the lower bound for the variance of the full `K`-fold run. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open EchoFit (DeletionTablesUpTo EqualPairs ranged Cn_eq_pairTarget)

namespace OneFit

universe u

section Defs
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {Y : Type} [MeasurableSpace Y]

/-- The interval for the folds other than `q` with variance estimate `w` has coverage within `ε` of nominal. In mean, the ratio of
the estimated to the true variance is within `ε` of one, and so is the ratio of the width to that of the interval with the true
variance. -/
structure WithinOff (A : CVNet.CVArray Z K b) (P : Measure Z) (q : Fin K) (Q : Measure Y) (w : (CVNet.Pt K b → Z) × Y → ℝ)
    (ε : ℝ) : Prop where
  cover : ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod Q).real
      {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)| ≤ z * √(w y)} - (1 - α)| ≤ ε
  integrable_ratio : Integrable (fun y => w y / s2Off A P q - 1) ((CVNet.sampleLaw K b P).prod Q)
  ratio : ∫ y, |w y / s2Off A P q - 1| ∂(CVNet.sampleLaw K b P).prod Q ≤ ε
  integrable_width : Integrable (fun y => √(w y) / √(s2Off A P q) - 1) ((CVNet.sampleLaw K b P).prod Q)
  width : ∫ y, |√(w y) / √(s2Off A P q) - 1| ∂(CVNet.sampleLaw K b P).prod Q ≤ ε

end Defs

section Facts
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {q : Fin K}
  {M : ℝ}

/-- For every learner the true variance of the scored folds is at most `K` times its within-fold part. -/
theorem s2Off_le (hK : 2 ≤ K) (hb : 0 < b) (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) :
    0 ≤ s2Off A P q ∧ 0 ≤ DnOff A P q ∧ ∀ κ : ℝ, (K : ℝ) ≤ κ → s2Off A P q ≤ κ * DnOff A P q := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have ha : 0 < ((K : ℝ) - 1) / K := div_pos (by linarith) (by linarith)
  have h1 := (CVNet.s2_decomp hK (by omega) P (drop A q) (drop_bdd hM0 hM)).2
  rw [drop_s2 hK hb, drop_Dn hK P] at h1
  have h2 : s2Off A P q ≤ K * DnOff A P q := le_of_mul_le_mul_left (h1.trans (le_of_eq (by ring))) ha
  have h3 : 0 ≤ s2Off A P q :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg b)) (integral_nonneg fun x => sq_nonneg _)
  have h4 : 0 ≤ DnOff A P q := div_nonneg (Finset.sum_nonneg fun m _ => integral_nonneg fun x => (A.condVar_le P hM x m ∅).1)
    (by linarith)
  exact ⟨h3, h4, fun κ hκ => h2.trans (mul_le_mul_of_nonneg_right hκ h4)⟩

/-- **The true variance of the folds other than `q`**, exactly: `(K - 1) v' = (K - 2) v + D`, where `v` is the true variance of the
full `K`-fold run and `D` its within-fold part, if the pairs of folds contribute equally and the within-fold variances of the folds
have the same mean. -/
theorem s2Off_eq (hK : 2 ≤ K) (hb : 0 < b) (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hE : EqualPairs A P)
    (hV : ∀ m, ∫ x, A.condVar P x m ∅ ∂CVNet.sampleLaw K b P = ∫ x, A.condVar P x q ∅ ∂CVNet.sampleLaw K b P) :
    ((K : ℝ) - 1) * s2Off A P q = ((K : ℝ) - 2) * A.s2 P + A.Dn P := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨k, hkq⟩ : ∃ k : Fin K, k ≠ q := by
    by_contra h
    push Not at h
    have h1 := (h ⟨0, by omega⟩).trans (h ⟨1, by omega⟩).symm
    simp at h1
  have h1 := (CVNet.s2_decomp hK (by omega) P A hM).1
  have h3 := (CVNet.s2_decomp hK (by omega) P (drop A q) (drop_bdd hM0 hM)).1
  have h4 : DnOff A P q = A.Dn P := by
    unfold DnOff CVNet.CVArray.Dn
    simp only [hV, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp
  rw [drop_s2 hK hb, drop_Dn hK P, h4, drop_Cn hK hb P hM0 hM hE hkq, ← Cn_eq_pairTarget hK hb A P hM hE hkq] at h3
  have h5 : A.Cn P = A.s2 P - A.Dn P := by linarith
  rw [h5] at h3
  field_simp at h3
  linarith

/-- **The lower bound for the variance.** Under the same conditions the true variance of the folds other than `q` is at least
`(K - 1) / K` times the true variance of the full `K`-fold run, hence at least one half of it. -/
theorem s2Off_ge_s2 (hK : 2 ≤ K) (hb : 0 < b) (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hE : EqualPairs A P)
    (hV : ∀ m, ∫ x, A.condVar P x m ∅ ∂CVNet.sampleLaw K b P = ∫ x, A.condVar P x q ∅ ∂CVNet.sampleLaw K b P) :
    ((K : ℝ) - 1) / K * A.s2 P ≤ s2Off A P q ∧ A.s2 P / 2 ≤ s2Off A P q := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h6 := s2Off_eq hK hb hM0 hM hE hV
  have h0 : 0 ≤ A.s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h7 : ((K : ℝ) - 1) / K * A.s2 P ≤ s2Off A P q := by
    have h8 : ((K : ℝ) - 1) * (((K : ℝ) - 1) / K * A.s2 P) ≤ ((K : ℝ) - 1) * s2Off A P q := by
      have h9 : A.s2 P / K ≤ A.Dn P := by
        rw [div_le_iff₀ (by linarith)]; linarith [(CVNet.s2_decomp hK (by omega) P A hM).2]
      have h10 : ((K : ℝ) - 1) * (((K : ℝ) - 1) / K * A.s2 P) = ((K : ℝ) - 2) * A.s2 P + A.s2 P / K := by field_simp; ring
      rw [h6, h10]; linarith
    exact le_of_mul_le_mul_left h8 (by linarith)
  refine ⟨h7, le_trans ?_ h7⟩
  have h8 : 1 / 2 ≤ ((K : ℝ) - 1) / K := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  calc A.s2 P / 2 = 1 / 2 * A.s2 P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h8 h0

variable {Y : Type} [MeasurableSpace Y] {Q : Measure Y}

omit [IsProbabilityMeasure P] in
/-- An exact interval with small errors. -/
theorem ExactOff.within {w : (CVNet.Pt K b → Z) × Y → ℝ} {C ρ η c₀ ε : ℝ} (H : ExactOff A P q Q w C ρ η) (hc₀ : 0 < c₀)
    (hs : c₀ ≤ s2Off A P q) (h1 : C * √ρ + C * η ≤ ε) (h2 : C * ρ / c₀ ≤ ε) : WithinOff A P q Q w ε := by
  obtain ⟨⟨i1, m1⟩, i2, m2⟩ := BlkE.ratio_facts hc₀ hs H.integrable H.mean h2
  exact ⟨fun z α hz => (H.cover z α hz).trans h1, i1, m1, i2, m2⟩

end Facts

/-- **`K` training runs in total, uniformly over learners and data laws.** For every tolerance `ε` there is a number `δ > 0` such
that `n h^{-3/2} + ℓ³ h / n ≤ δ` and `ℓ⁴ n^{-1/2} ≤ δ` are enough for coverage within `ε` of nominal and for the ratios of the
variances and of the widths to be within `ε` of one in mean. -/
theorem last_fit_uniform_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hA : 0 ≤ A₀) (H : PairMean.{u} K s A₀ Cω) (κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → EqualPairs A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      rate K b h ℓ ≤ δ → ℓ ^ 4 / √((K : ℝ) * b) ≤ δ → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        WithinOff A P q (dice b) (fun y => DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2) ε ∧
        WithinOff A P q (dice b) (fun y => ranged κ₀ (DhatOff A q y.1) (ConeOff A s A₀ h k q y.1 y.2)) ε := by
  have hκ0 : 0 ≤ κ₀ := (Nat.cast_nonneg K).trans hκ₀
  obtain ⟨C, hC0, hC⟩ := last_fit_of.{u} hK hA H c₀ κ₀ hc₀ hκ0
  obtain ⟨δ, hδ, G⟩ := BlkE.exists_small hC0 hc₀ hε
  refine ⟨δ, hδ, fun Z _ P _ b h A c₁ ℓ hb T hE h1 h2 h3 h4 k q hkq hv => ?_⟩
  obtain ⟨e1, e2⟩ := G _ _ h3 h4
  have R := hC Z P b h A c₁ ℓ hb T h1 h2 hE k q hkq hv
  exact ⟨R.plain.within hc₀ hv e1 e2,
    (R.range κ₀ hκ0 le_rfl ((s2Off_le hK (by omega) hA T.bdd).2.2 κ₀ hκ₀)).within hc₀ hv e1 e2⟩

/-- **`K` training runs in total, in the limit, for a sequence of problems.** If `n h^{-3/2} + ℓ³ h / n` and `ℓ⁴ n^{-1/2}` tend to
zero, the coverage tends to `1 - α`, and the ratio of the estimated to the true variance and the ratio of the width to that of the
interval with the true variance tend to one in mean, hence in probability. -/
theorem last_fit_limit_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hA : 0 ≤ A₀) (H : PairMean.{u} K s A₀ Cω) (κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) (b h : ℕ → ℕ) (ℓ c₁ : ℕ → ℝ) (hb : ∀ m, 2 ≤ b m)
    (h1 : ∀ m, √((K : ℝ) * b m) ≤ h m) (h2 : ∀ m, 4 * h m ≤ b m)
    (hρ : Tendsto (fun m => rate K (b m) (h m) (ℓ m)) atTop (𝓝 0))
    (hη : Tendsto (fun m => ℓ m ^ 4 / √((K : ℝ) * b m)) atTop (𝓝 0))
    (Z : ℕ → Type u) [∀ m, MeasurableSpace (Z m)] (P : ∀ m, Measure (Z m)) [∀ m, IsProbabilityMeasure (P m)]
    (A : ∀ m, CVNet.CVArray (Z m) K (b m)) (T : ∀ m, DeletionTablesUpTo (A m) (P m) A₀ (c₁ m) Cω (ℓ m) (2 * h m))
    (hE : ∀ m, EqualPairs (A m) (P m)) {k q : Fin K} (hkq : k ≠ q) (hv : ∀ m, c₀ ≤ s2Off (A m) (P m) q) :
    (∀ z α : ℝ, CVNet.IsTwoSided z α → Tendsto (fun m => ((CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))).real
        {y | |√(((K : ℝ) - 1) * b m) * (RhatOff (A m) q y.1 - RbarOff (A m) (P m) q y.1)|
          ≤ z * √(ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2))}) atTop (𝓝 (1 - α))) ∧
    Tendsto (fun m => ∫ y, |ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2) / s2Off (A m) (P m) q - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ y, |√(ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2))
          / √(s2Off (A m) (P m) q) - 1| ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, WithinOff (A m) (P m) q (dice (b m))
      (fun y => ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2)) ε := by
    intro ε hε
    obtain ⟨δ, hδ, G⟩ := last_fit_uniform_of hK hA H κ₀ hκ₀ hc₀ hε
    filter_upwards [hρ.eventually (ge_mem_nhds hδ), hη.eventually (ge_mem_nhds hδ)] with m e1 e2
    exact (G (Z m) (P m) (b m) (h m) (A m) (c₁ m) (ℓ m) (hb m) (T m) (hE m) (h1 m) (h2 m) e1 e2 k q hkq (hv m)).2
  refine ⟨fun z α hz => ?_, BlkE.tendsto_zero_of (fun m => integral_nonneg fun y => abs_nonneg _) fun ε hε =>
      (key ε hε).mono fun m g => g.ratio, BlkE.tendsto_zero_of (fun m => integral_nonneg fun y => abs_nonneg _) fun ε hε =>
      (key ε hε).mono fun m g => g.width⟩
  refine tendsto_iff_dist_tendsto_zero.mpr (BlkE.tendsto_zero_of (fun m => dist_nonneg) fun ε hε => ?_)
  exact (key ε hε).mono fun m g => by rw [Real.dist_eq]; exact g.cover z α hz

/-- **`K` training runs in total, many data points.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from
which on the conclusions hold for every group size between `n^{4/5}` and `2 n^{4/5}`, uniformly over learners and data laws. -/
theorem last_fit_limit_uniform_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hA : 0 ≤ A₀) (H : PairMean.{u} K s A₀ Cω) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (h : ℕ) (c₁ : ℝ), ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
      DeletionTablesUpTo A P A₀ c₁ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * h) → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        WithinOff A P q (dice b) (fun y => DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2) ε ∧
        WithinOff A P q (dice b) (fun y => ranged κ₀ (DhatOff A q y.1) (ConeOff A s A₀ h k q y.1 y.2)) ε := by
  obtain ⟨δ, hδ, G⟩ := last_fit_uniform_of.{u} hK hA H κ₀ hκ₀ hc₀ hε
  obtain ⟨b₀, hb₀⟩ := BlkE.eventually_sizes (K := K) (by omega) κ hδ
  refine ⟨b₀, fun b hb Z _ P _ A h c₁ h1 h2 T hE k q hkq hv => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hb₀ b hb h h1 h2
  exact G Z P b h A c₁ _ g1 T hE g2 g3 (g4 T.one_le).1 (g4 T.one_le).2 k q hkq hv

/-- **`K` training runs in total, with the group size `h = ⌈n^{4/5}⌉`.** -/
theorem last_fit_ceil_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hA : 0 ≤ A₀) (H : PairMean.{u} K s A₀ Cω) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (c₁ : ℝ),
      DeletionTablesUpTo A P A₀ c₁ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊) →
      EqualPairs A P → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        WithinOff A P q (dice b)
          (fun y => DhatOff A q y.1 + ConeOff A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2) ε ∧
        WithinOff A P q (dice b)
          (fun y => ranged κ₀ (DhatOff A q y.1) (ConeOff A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2)) ε := by
  obtain ⟨b₀, G⟩ := last_fit_limit_uniform_of.{u} hK hA H κ κ₀ hκ₀ hc₀ hε
  refine ⟨max b₀ 1, fun b hb Z _ P _ A c₁ T hE k q hkq hv => ?_⟩
  obtain ⟨h1, h2⟩ := BlkE.ceil_mem' (K := K) (b := b) (by omega) ((le_max_right _ _).trans hb)
  exact G b ((le_max_left _ _).trans hb) Z P A _ c₁ h1 h2 T hE k q hkq hv

end OneFit
