import NoSignal.NcmFinal
import NoSignal.Final

/-! Nearest class mean: the convention used when a class is absent from the training set does not
matter.  In particular the theorem holds with score zero in that case. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology
open PriceOfTable (gaussCoord)

variable {K b p : ℕ}

/-- two rules that agree whenever both classes are present -/
lemma variance_convention (hK : 2 ≤ K) (hb : 1 ≤ b) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : Fin K × Fin b → Ω → ℝ} (hy : FairSigns P y)
    {f g : Fin K × Fin b → (Fin K × Fin b → ℝ) → ℝ} (hf : OwnBlind Prod.fst f)
    (hg : OwnBlind Prod.fst g)
    (hfg : ∀ i (s : Fin K × Fin b → Bool), (∑ j ∈ off i, sg (s j)) ^ 2 < (#(off i) : ℝ) ^ 2 →
      f i (fun j => sg (s j)) = g i fun j => sg (s j)) :
    |4 * (K * b : ℝ) * variance (fun ω => errOf f (fun i => y i ω)) P -
        4 * (K * b : ℝ) * variance (fun ω => errOf g (fun i => y i ω)) P| ≤
      2 * (K + 1) * √(4 / trn K b) := by
  have hne : Nonempty (Fin K × Fin b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hL := trn_pos hK hb
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hn : (0:ℝ) < K * b := by rw [← hcard]; exact_mod_cast Fintype.card_pos
  obtain ⟨hbf, -, hvf⟩ := variance_errOf hf hy
  obtain ⟨hbg, -, hvg⟩ := variance_errOf hg hy
  rw [hcard] at hvf hvg
  have h2 := perturb_le hbf hbg (fun i s => abs_sgn_le_one _) (fun i s => abs_sgn_le_one _)
  rw [hcard, Fintype.card_fin] at h2
  have hrow : ∀ i, avg (fun s : Fin K × Fin b → Bool => (sgn (f i fun j => sg (s j)) -
      sgn (g i fun j => sg (s j))) ^ 2) ≤ 4 / trn K b := by
    intro i
    have hc := card_off' (K := K) (b := b) i
    calc _ ≤ avg (fun s : Fin K × Fin b → Bool =>
            4 / trn K b ^ 2 * (∑ j ∈ off i, sg (s j)) ^ 2) := by
          refine avg_mono fun s => ?_
          by_cases h : (∑ j ∈ off i, sg (s j)) ^ 2 < (#(off i) : ℝ) ^ 2
          · rw [hfg i s h, sub_self, zero_pow two_ne_zero]
            exact mul_nonneg (by positivity) (sq_nonneg _)
          · refine (sgn_diff_sq_le _ _).trans ?_
            rw [hc, not_lt] at h
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
      _ = 4 / trn K b := by
          rw [avg_const_mul, avg_sum_sg_sq, hc]; field_simp
  have hsum : ∑ i, avg (fun s : Fin K × Fin b → Bool => (sgn (f i fun j => sg (s j)) -
      sgn (g i fun j => sg (s j))) ^ 2) ≤ (K * b : ℝ) * (4 / trn K b) := by
    refine (sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  rw [hvf, hvg, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h2.trans ?_
  have h3 := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul hn.le] at h3
  have hs : √(K * b : ℝ) * √(K * b : ℝ) = K * b := Real.mul_self_sqrt hn.le
  calc _ ≤ 2 * ((K:ℝ) + 1) * (√(K * b : ℝ) * (√(K * b : ℝ) * √(4 / trn K b))) := by gcongr
    _ = 2 * ((K:ℝ) + 1) * √(4 / trn K b) * (√(K * b : ℝ) * √(K * b : ℝ)) := by ring
    _ = _ := by rw [hs]

/-- nearest class mean with score zero when one of the classes has no training point -/
noncomputable def ncmRule0 (X : Fin K × Fin b → Fin p → ℝ) (i : Fin K × Fin b)
    (y : Fin K × Fin b → ℝ) : ℝ := by
  classical
  exact if (∃ j ∈ off i, y j = 1) ∧ ∃ j ∈ off i, y j = -1 then ncmRule X i y else 0

lemma ncmRule0_blind (X : Fin K × Fin b → Fin p → ℝ) : OwnBlind Prod.fst (ncmRule0 X) := by
  intro i j hij v x
  have hj : j ∉ off i := by simp [off, hij]
  have e : ∀ k ∈ off i, Function.update v j x k = v k := by
    intro k hk
    have hne : k ≠ j := by rintro rfl; exact hj hk
    exact Function.update_of_ne hne _ _
  have h1 : ∀ c : ℝ, (∃ k ∈ off i, Function.update v j x k = c) ↔ ∃ k ∈ off i, v k = c := by
    intro c
    constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
    · rw [← e k hk]; exact h
    · rw [e k hk]; exact h
  unfold ncmRule0
  simp only [h1, ncmRule_blind X i j hij v x]

lemma ncmRule0_agree (X : Fin K × Fin b → Fin p → ℝ) (i : Fin K × Fin b)
    (s : Fin K × Fin b → Bool) (h : (∑ j ∈ off i, sg (s j)) ^ 2 < (#(off i) : ℝ) ^ 2) :
    ncmRule0 X i (fun j => sg (s j)) = ncmRule X i fun j => sg (s j) := by
  have hs : ∀ j, sg (s j) = 1 ∨ sg (s j) = -1 := fun j => by cases s j <;> simp [sg]
  unfold ncmRule0
  refine ite_eq_left ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : ∑ j ∈ off i, sg (s j) = -(#(off i) : ℝ) := by
      rw [sum_congr rfl fun j hj => (hs j).resolve_left (hc j hj)]; simp
    rw [this, neg_sq] at h; exact lt_irrefl _ h
  · by_contra hc
    push Not at hc
    have : ∑ j ∈ off i, sg (s j) = (#(off i) : ℝ) := by
      rw [sum_congr rfl fun j hj => (hs j).resolve_right (hc j hj)]; simp
    rw [this] at h; exact lt_irrefl _ h

/-- **Nearest class mean, any convention for an absent class.**  `f t X` is any fold-blind rule that
coincides with the nearest class mean rule whenever both classes occur in the training set. -/
theorem nearest_class_mean_convention (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (b t : ℝ) ^ 2) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t))
    (f : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Fin K × Fin (b t) →
      (Fin K × Fin (b t) → ℝ) → ℝ) (hf : ∀ t X, OwnBlind Prod.fst (f t X))
    (hfg : ∀ t X i (s : Fin K × Fin (b t) → Bool),
      (∑ j ∈ off i, sg (s j)) ^ 2 < (#(off i) : ℝ) ^ 2 →
      f t X i (fun j => sg (s j)) = ncmRule X i fun j => sg (s j)) (e : ℝ) (he : 0 < e) :
    Tendsto (fun t => (gaussCoord (Fin K × Fin (b t)) (Fin (p t))).real
        {X | e ≤ |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (f t X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|})
      atTop (𝓝 0) := by
  have h1 := (nearest_class_mean hK b p hb hp hpn P y hy).2.1 (e / 2) (by positivity)
  have hL := tendsto_trn hK hb
  have h2 : Tendsto (fun t => 2 * ((K:ℝ) + 1) * √(4 / trn K (b t))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t => 4 / trn K (b t)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    have h4 := h3.sqrt.const_mul (2 * ((K:ℝ) + 1))
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun t => measureReal_nonneg) ?_
  filter_upwards [h2.eventually_lt_const (show (0:ℝ) < e / 2 by positivity),
    hb.eventually_ge_atTop 1] with t h5 h6
  refine measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hX ⊢
  have h7 := variance_convention hK h6 (hy t) (hf t X) (ncmRule_blind X) (hfg t X)
  set a := 4 * (K * b t : ℝ) * variance (fun ω => errOf (f t X) (fun i => y t i ω)) (P t)
  set c := 4 * (K * b t : ℝ) * variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t)
  have h8 : |a - (1 + 2 / Real.pi)| ≤ |a - c| + |c - (1 + 2 / Real.pi)| := abs_sub_le _ _ _
  linarith

/-- the empty-class convention: score zero if a class is absent -/
theorem nearest_class_mean_zero (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (b t : ℝ) ^ 2) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t)) (e : ℝ) (he : 0 < e) :
    Tendsto (fun t => (gaussCoord (Fin K × Fin (b t)) (Fin (p t))).real
        {X | e ≤ |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (ncmRule0 X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|})
      atTop (𝓝 0) :=
  nearest_class_mean_convention hK b p hb hp hpn P y hy (fun _ X => ncmRule0 X)
    (fun _ X => ncmRule0_blind X) (fun _ X i s h => ncmRule0_agree X i s h) e he

end NoSignal
