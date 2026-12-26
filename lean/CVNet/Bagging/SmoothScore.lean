import CVNet.Bagging.Forest
import CVNet.Bagging.KeptMean
/-! # Smooth scores: the energy of the averaged table is bounded

For a score with a first-order expansion on the range of the trees, the seed average of the deletion table of a forest is, up to `O(1/B)` in every entry, the table of the infinite
forest, whose rows have bounded square sum because the avoidance indicators of the training points are weakly dependent. So the averaged table has energy at most
`C (1 + n / B²)`, for every rule for growing a tree and every data law (`tableEnergy_le`), and the bias of `V̂` is at most `h_b` times this (`abs_forest_bias_le`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- First-order expansion of a score on the cube `[lo, hi]^ι`, uniform in the test point: Lipschitz constant and slopes `G₁`, quadratic remainder `G₂`. -/
structure SmoothScore {Z : Type u} {ι : Type v} [Fintype ι] (score : Z → (ι → ℝ) → ℝ) (lo hi G₁ G₂ : ℝ) : Prop where
  lip : ∀ z (u v : ι → ℝ), (∀ a, u a ∈ Set.Icc lo hi) → (∀ a, v a ∈ Set.Icc lo hi) → |score z u - score z v| ≤ G₁ * ∑ a, |u a - v a|
  expand : ∀ z (v : ι → ℝ), (∀ a, v a ∈ Set.Icc lo hi) → ∃ g : ι → ℝ, (∀ a, |g a| ≤ G₁) ∧
    ∀ u : ι → ℝ, (∀ a, u a ∈ Set.Icc lo hi) → |score z u - score z v - ∑ a, g a * (u a - v a)| ≤ G₂ * ∑ a, (u a - v a) ^ 2

theorem mem_Icc_iff_near {lo hi t : ℝ} : t ∈ Set.Icc lo hi ↔ |t - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

namespace BaggedLearner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲] {ι : Type v} (T : BaggedLearner Z K b 𝒲 ι) {B : ℕ}

/-- The drawing scheme: a tree of fold `k` avoids every training point with probability `p₁ > 0` and every pair of training points with probability `p₂ ≤ p₁²`. -/
structure AvoidLaw (ν : Fin K → Measure 𝒲) (p₁ p₂ : ℝ) : Prop where
  one : ∀ k (j : Pt K b), j.1 ≠ k → (ν k).real {w | j ∉ T.bag k w} = p₁
  two : ∀ k (i j : Pt K b), i.1 ≠ k → j.1 ≠ k → i ≠ j → (ν k).real {w | i ∉ T.bag k w ∧ j ∉ T.bag k w} = p₂
  pos : 0 < p₁
  neg : p₂ ≤ p₁ ^ 2

/-- Trees and the fixed prediction of the empty forest take values in `[lo, hi]`. -/
structure Range (lo hi : ℝ) : Prop where
  grow : ∀ k w x ζ a, T.grow k w x ζ a ∈ Set.Icc lo hi
  noTree : ∀ ζ a, T.noTree ζ a ∈ Set.Icc lo hi

theorem avoid_zero_or_one (k : Fin K) (D : Finset (Pt K b)) (w : 𝒲) : T.avoid k D w = 0 ∨ T.avoid k D w = 1 := by
  unfold avoid; split_ifs <;> simp

theorem avoid_empty (k : Fin K) (w : 𝒲) : T.avoid k ∅ w = 1 := by simp [avoid]

theorem bm_avoid (k : Fin K) (D : Finset (Pt K b)) : BM (T.avoid k D) := bm_keep (T.measurable_avoid k D) (T.avoid_zero_or_one k D)

theorem measurable_grow (k : Fin K) (x : Pt K b → Z) (ζ : Z) (a : ι) : Measurable fun w => T.grow k w x ζ a :=
  (measurable_pi_apply a).comp ((T.meas_grow k).comp (g := fun q : 𝒲 × ((Pt K b → Z) × Z) => T.grow k q.1 q.2.1 q.2.2)
    (f := fun w : 𝒲 => (w, (x, ζ))) (measurable_id.prodMk measurable_const))

section Law
variable {T} {ν : Fin K → Measure 𝒲} [∀ k, IsProbabilityMeasure (ν k)] {p₁ p₂ : ℝ} (h : T.AvoidLaw ν p₁ p₂)
include h

omit [∀ k, IsProbabilityMeasure (ν k)] in
theorem AvoidLaw.integral_one {k : Fin K} {j : Pt K b} (hj : j.1 ≠ k) : ∫ w, T.avoid k {j} w ∂ν k = p₁ := by
  have e : ∀ w, T.avoid k {j} w = Set.indicator {w | j ∉ T.bag k w} (fun _ => (1 : ℝ)) w := fun w => by
    unfold avoid
    by_cases hw : j ∈ T.bag k w <;> simp [hw]
  have hm : MeasurableSet {w | j ∉ T.bag k w} := (T.meas_bag k j).compl
  simp only [e]
  rw [integral_indicator_const _ hm, h.one k j hj, smul_eq_mul, mul_one]

omit [∀ k, IsProbabilityMeasure (ν k)] in
theorem AvoidLaw.integral_two {k : Fin K} {i j : Pt K b} (hi : i.1 ≠ k) (hj : j.1 ≠ k) (hij : i ≠ j) : ∫ w, T.avoid k {i} w * T.avoid k {j} w ∂ν k = p₂ := by
  have e : ∀ w, T.avoid k {i} w * T.avoid k {j} w = Set.indicator {w | i ∉ T.bag k w ∧ j ∉ T.bag k w} (fun _ => (1 : ℝ)) w := fun w => by
    unfold avoid
    by_cases h1 : i ∈ T.bag k w <;> by_cases h2 : j ∈ T.bag k w <;> simp [h1, h2]
  have hm : MeasurableSet {w | i ∉ T.bag k w ∧ j ∉ T.bag k w} := (T.meas_bag k i).compl.inter (T.meas_bag k j).compl
  simp only [e]
  rw [integral_indicator_const _ hm, h.two k i j hi hj hij, smul_eq_mul, mul_one]

omit [∀ k, IsProbabilityMeasure (ν k)] in
theorem AvoidLaw.integral_sq {k : Fin K} {j : Pt K b} (hj : j.1 ≠ k) : ∫ w, T.avoid k {j} w * T.avoid k {j} w ∂ν k = p₁ := by
  rw [← h.integral_one hj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by rcases T.avoid_zero_or_one k {j} w with h | h <;> simp [h])

theorem AvoidLaw.le_one (hK : 2 ≤ K) (hb : 1 ≤ b) : p₁ ≤ 1 := by
  rw [← h.one ⟨0, by omega⟩ (⟨1, by omega⟩, ⟨0, by omega⟩) (by simp)]
  exact measureReal_le_one

end Law

/-- The infinite forest without `D`: the expected output of a tree given that its bag avoids `D`. -/
noncomputable def infVote (ν : Fin K → Measure 𝒲) (k : Fin K) (x : Pt K b → Z) (D : Finset (Pt K b)) (ζ : Z) : ι → ℝ := fun a =>
  (∫ w, T.avoid k D w * T.grow k w x ζ a ∂ν k) / ∫ w, T.avoid k D w ∂ν k

section Bounds
variable {T} {lo hi : ℝ} (hT : T.Range lo hi) (ν : Fin K → Measure 𝒲) [∀ k, IsProbabilityMeasure (ν k)]
include hT

theorem Range.near (k : Fin K) (w : 𝒲) (x : Pt K b → Z) (ζ : Z) (a : ι) : |T.grow k w x ζ a - (lo + hi) / 2| ≤ (hi - lo) / 2 := mem_Icc_iff_near.1 (hT.grow k w x ζ a)

theorem Range.bm_grow (k : Fin K) (x : Pt K b → Z) (ζ : Z) (a : ι) : BM fun w => T.grow k w x ζ a :=
  bm_of_near (T.measurable_grow k x ζ a) fun w => hT.near k w x ζ a

theorem Range.infVote_mem {k : Fin K} {D : Finset (Pt K b)} (hp : 0 < ∫ w, T.avoid k D w ∂ν k) (x : Pt K b → Z) (ζ : Z) (a : ι) :
    T.infVote ν k x D ζ a ∈ Set.Icc lo hi :=
  mem_Icc_iff_near.2 (abs_condMean_sub_le (ν k) (T.measurable_avoid k D) (T.avoid_zero_or_one k D) (T.measurable_grow k x ζ a) (fun w => hT.near k w x ζ a) hp)

theorem Range.vote_mem (k : Fin K) (s : Fin B → 𝒲) (x : Pt K b → Z) (D : Finset (Pt K b)) (ζ : Z) (a : ι) : T.vote k s x D ζ a ∈ Set.Icc lo hi := by
  unfold vote
  by_cases h : (T.kept k s D).card = 0
  · rw [ite_eq_left h]; exact hT.noTree ζ a
  · rw [ite_eq_right h]
    have hpos : (0 : ℝ) < (T.kept k s D).card := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor
    · calc lo * (T.kept k s D).card = ∑ _t ∈ T.kept k s D, lo := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun t _ => (hT.grow k (s t) x ζ a).1
    · calc _ ≤ ∑ _t ∈ T.kept k s D, hi := Finset.sum_le_sum fun t _ => (hT.grow k (s t) x ζ a).2
        _ = hi * (T.kept k s D).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

variable [Fintype ι] {G₁ G₂ : ℝ} (hs : SmoothScore T.score lo hi G₁ G₂)
include hs

omit hT in
/-- **Finitely many trees cost `O(1/B)` in the mean score.** The noise of the trees does not enter to first order. With `p` the probability that a tree avoids `D`, `w = hi - lo` and `c` outputs, the
error is at most `c (G₂ (w/2)² (2 - p)/(B p) + G₁ w (1 - p)^B)`; the last term comes from the event that no tree avoids `D`. -/
theorem mean_score_error {M : ℝ} (hM : T.LossLe B M) (hT : T.Range lo hi) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) {k : Fin K} {D : Finset (Pt K b)} (hB : 0 < (B : ℝ) * ∫ w, T.avoid k D w ∂ν k)
    (x : Pt K b → Z) (ζ : Z) :
    |∫ s : Fin B → 𝒲, T.score ζ (T.vote k s x D ζ) ∂(Measure.pi fun _ : Fin B => ν k) - T.score ζ (T.infVote ν k x D ζ)|
      ≤ Fintype.card ι * (G₂ * (((hi - lo) / 2) ^ 2 * ((2 - ∫ w, T.avoid k D w ∂ν k) / (B * ∫ w, T.avoid k D w ∂ν k)))
        + G₁ * ((hi - lo) * (1 - ∫ w, T.avoid k D w ∂ν k) ^ B)) := by
  have hp : 0 < ∫ w, T.avoid k D w ∂ν k := pos_of_mul_pos_right hB (Nat.cast_nonneg B)
  set v := T.infVote ν k x D ζ with hv
  have hvm : ∀ a, v a ∈ Set.Icc lo hi := fun a => hT.infVote_mem ν hp x ζ a
  obtain ⟨g, hg1, hg2⟩ := hs.expand ζ v hvm
  let X : ι → (Fin B → 𝒲) → ℝ := fun a s => keptPart (T.avoid k D) (fun w => T.grow k w x ζ a) (v a) s
  let e : (Fin B → 𝒲) → ℝ := fun s => if ∑ t, T.avoid k D (s t) = 0 then 1 else 0
  have mom : ∀ a : ι, ∫ s, X a s ∂(Measure.pi fun _ : Fin B => ν k) = 0 ∧ ∫ s, X a s ^ 2 ∂(Measure.pi fun _ : Fin B => ν k)
      ≤ ((hi - lo) / 2) ^ 2 * ((2 - ∫ w, T.avoid k D w ∂ν k) / (B * ∫ w, T.avoid k D w ∂ν k)) := fun a =>
    keptPart_moments (B := B) (ν k) (T.measurable_avoid k D) (T.avoid_zero_or_one k D) (T.measurable_grow k x ζ a) (fun w => hT.near k w x ζ a) hB
  have bX : ∀ a, BM (X a) := fun a => bm_keptPart (T.measurable_avoid k D) (T.avoid_zero_or_one k D) (T.measurable_grow k x ζ a) (fun w => hT.near k w x ζ a) (v a)
  have be : BM e := bm_empty_count (T.measurable_avoid k D)
  have he : ∫ s, e s ∂(Measure.pi fun _ : Fin B => ν k) = (1 - ∫ w, T.avoid k D w ∂ν k) ^ B := integral_empty_count (ν k) (T.measurable_avoid k D) (T.avoid_zero_or_one k D)
  have ev : ∀ (s : Fin B → 𝒲) a, T.vote k s x D ζ a - v a = X a s + (T.noTree ζ a - v a) * e s := fun s a => by
    rw [T.vote_eq]
    exact keptMean_sub (T.avoid k D) (fun w => T.grow k w x ζ a) (T.noTree ζ a) (v a) s
  have bS : BM fun s : Fin B → 𝒲 => T.score ζ (T.vote k s x D ζ) := hM.seeded.bm_seed x k D ζ
  have bl : BM fun s : Fin B → 𝒲 => ∑ a, g a * X a s := BM.sum _ fun a _ => (bX a).const_mul _
  have bq : BM fun s : Fin B → 𝒲 => G₂ * ∑ a, X a s ^ 2 := (BM.sum _ fun a _ => (bX a).pow 2).const_mul _
  -- pointwise: the expansion when some tree is kept, the Lipschitz bound when none is
  have pt : ∀ s : Fin B → 𝒲, |T.score ζ (T.vote k s x D ζ) - T.score ζ v - ∑ a, g a * X a s| ≤ G₂ * ∑ a, X a s ^ 2 + G₁ * (Fintype.card ι * (hi - lo)) * e s := fun s => by
    by_cases h : ∑ t, T.avoid k D (s t) = 0
    · have h1 : ∀ a, X a s = 0 := fun a => keptPart_of_empty h
      have h2 : e s = 1 := ite_eq_left h
      have h3 : |T.score ζ (T.vote k s x D ζ) - T.score ζ v| ≤ G₁ * (Fintype.card ι * (hi - lo)) := by
        refine (hs.lip ζ _ _ (fun a => hT.vote_mem k s x D ζ a) hvm).trans (mul_le_mul_of_nonneg_left ?_ hG₁)
        calc _ ≤ ∑ _a : ι, (hi - lo) := Finset.sum_le_sum fun a _ => by
              have h4 := hT.vote_mem k s x D ζ a
              have h5 := hvm a
              rw [abs_le]
              constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simpa [h1, h2] using h3
    · have h2 : e s = 0 := ite_eq_right h
      have h1 : ∀ a, X a s = T.vote k s x D ζ a - v a := fun a => by rw [ev, h2, mul_zero, add_zero]
      simp only [h1, h2, mul_zero, add_zero]
      exact hg2 _ fun a => hT.vote_mem k s x D ζ a
  have e1 : ∫ s : Fin B → 𝒲, T.score ζ (T.vote k s x D ζ) ∂(Measure.pi fun _ : Fin B => ν k) - T.score ζ v
      = ∫ s : Fin B → 𝒲, (T.score ζ (T.vote k s x D ζ) - T.score ζ v - ∑ a, g a * X a s) ∂(Measure.pi fun _ : Fin B => ν k) := by
    rw [integral_sub (bS.sub (BM.const _)).integrable bl.integrable, integral_sub bS.integrable (BM.const _).integrable,
      integral_finsetSum _ fun a _ => ((bX a).const_mul _).integrable]
    simp only [integral_const_mul, (mom _).1, integral_const, probReal_univ, one_smul, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [e1]
  refine (abs_integral_le_integral_abs).trans ((integral_mono ((bS.sub (BM.const _)).sub bl).abs.integrable (bq.add (be.const_mul _)).integrable pt).trans ?_)
  rw [integral_add bq.integrable (be.const_mul _).integrable, integral_const_mul, integral_const_mul, he, integral_finsetSum _ fun a _ => ((bX a).pow 2).integrable]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (mom a).2) hG₂) le_rfl).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Rows of the table of the infinite forest have bounded square sum.** -/
theorem sum_sq_infVote_le [Nonempty ι] {p₁ p₂ : ℝ} (h : T.AvoidLaw ν p₁ p₂) (hq : p₂ ≤ p₁) (k : Fin K) (x : Pt K b → Z) (ζ : Z) :
    ∑ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ k), (T.score ζ (T.infVote ν k x ∅ ζ) - T.score ζ (T.infVote ν k x {j} ζ)) ^ 2
      ≤ G₁ ^ 2 * Fintype.card ι ^ 2 * (hi - lo) ^ 2 / 4 * ((p₁ - p₂) / p₁ ^ 2) := by
  have hp0 : ∫ w, T.avoid k ∅ w ∂ν k = 1 := by simp [avoid_empty]
  have hv0 : ∀ a, T.infVote ν k x ∅ ζ a = ∫ w, T.grow k w x ζ a ∂ν k := fun a => by simp [infVote, avoid_empty]
  have hm0 : ∀ a, T.infVote ν k x ∅ ζ a ∈ Set.Icc lo hi := fun a => hT.infVote_mem ν (by rw [hp0]; exact one_pos) x ζ a
  have hone : ∀ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ k), (T.score ζ (T.infVote ν k x ∅ ζ) - T.score ζ (T.infVote ν k x {j} ζ)) ^ 2
      ≤ G₁ ^ 2 * Fintype.card ι / p₁ ^ 2 * ∑ a, (∫ w, T.avoid k {j} w * T.grow k w x ζ a ∂ν k - p₁ * ∫ w, T.grow k w x ζ a ∂ν k) ^ 2 := by
    intro j hj
    have hjk : j.1 ≠ k := (Finset.mem_filter.1 hj).2
    have hpj := h.integral_one hjk
    have hmj : ∀ a, T.infVote ν k x {j} ζ a ∈ Set.Icc lo hi := fun a => hT.infVote_mem ν (by rw [hpj]; exact h.pos) x ζ a
    have h1 := hs.lip ζ _ _ hm0 hmj
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    have h2 : (∑ a, |T.infVote ν k x ∅ ζ a - T.infVote ν k x {j} ζ a|) ^ 2 ≤ Fintype.card ι * ∑ a, |T.infVote ν k x ∅ ζ a - T.infVote ν k x {j} ζ a| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun a => |T.infVote ν k x ∅ ζ a - T.infVote ν k x {j} ζ a|)
      simpa using this
    have h3 : ∀ a, |T.infVote ν k x ∅ ζ a - T.infVote ν k x {j} ζ a| ^ 2
        = (∫ w, T.avoid k {j} w * T.grow k w x ζ a ∂ν k - p₁ * ∫ w, T.grow k w x ζ a ∂ν k) ^ 2 / p₁ ^ 2 := fun a => by
      rw [sq_abs, hv0]
      unfold infVote
      rw [hpj, ← div_pow]
      have := h.pos.ne'
      rw [← neg_sq]
      congr 1
      field_simp
      ring
    rw [mul_pow]
    calc _ ≤ G₁ ^ 2 * (Fintype.card ι * ∑ a, |T.infVote ν k x ∅ ζ a - T.infVote ν k x {j} ζ a| ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by
        simp only [h3]
        rw [← Finset.sum_div]
        ring
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcov : ∀ a, ∑ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ k), (∫ w, T.avoid k {j} w * T.grow k w x ζ a ∂ν k - p₁ * ∫ w, T.grow k w x ζ a ∂ν k) ^ 2
      ≤ (p₁ - p₂) * ((hi - lo) / 2) ^ 2 := fun a => by
    refine (sum_sq_cov_avoid_le (ν k) _ (hT.bm_grow k x ζ a) (A := fun j => T.avoid k {j}) (fun j _ => T.bm_avoid k {j})
      (fun j hj => h.integral_one (Finset.mem_filter.1 hj).2) (fun j hj => h.integral_sq (Finset.mem_filter.1 hj).2)
      (fun i hi j hj hij => h.integral_two (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij) h.neg hq).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hq)
    refine (integral_sq_sub_mean_le (ν k) (hT.bm_grow k x ζ a) ((lo + hi) / 2)).trans ?_
    refine (integral_mono (((hT.bm_grow k x ζ a).sub (BM.const _)).pow 2).integrable (BM.const (((hi - lo) / 2) ^ 2)).integrable fun w => ?_).trans (by simp)
    show (T.grow k w x ζ a - (lo + hi) / 2) ^ 2 ≤ ((hi - lo) / 2) ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT.near k w x ζ a) 2
  have hp := h.pos
  calc _ ≤ G₁ ^ 2 * Fintype.card ι / p₁ ^ 2 * ∑ _a : ι, (p₁ - p₂) * ((hi - lo) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hcov a) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end Bounds
end BaggedLearner
end CVNet
