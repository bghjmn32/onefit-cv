import CVNet.Transformer.TokenReadout
import CVNet.Reading.RademacherCorollaries
import CVNet.Reading.HistoryGD
/-! # Networks on several tokens: the general theorem -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

section utemp
variable {Λ S : Type*} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniformly temperate family of functions: each is smooth, and every derivative has a
polynomial bound that holds for the whole family. -/
def UTemp (f : Λ → E → F) : Prop :=
  (∀ l, ContDiff ℝ ∞ (f l)) ∧ ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), ∀ l x, ‖iteratedFDeriv ℝ n (f l) x‖ ≤ C * (1 + ‖x‖) ^ k

theorem UTemp.temperate {f : Λ → E → F} (h : UTemp f) (l : Λ) : (f l).HasTemperateGrowth :=
  ⟨h.1 l, fun n => by obtain ⟨k, C, hC⟩ := h.2 n; exact ⟨k, C, hC l⟩⟩

theorem UTemp.prod_finite [Finite S] {f : Λ → S → E → F} (h : ∀ s, UTemp fun l => f l s) :
    UTemp fun q : Λ × S => f q.1 q.2 := by
  classical
  cases nonempty_fintype S
  refine ⟨fun q => (h q.2).1 q.1, fun n => ?_⟩
  choose k C hC using fun s => (h s).2 n
  refine ⟨univ.sup k, ∑ s, |C s|, fun q x => (hC q.2 q.1 x).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h2 : C q.2 ≤ ∑ s, |C s| :=
    (le_abs_self _).trans (single_le_sum (f := fun s => |C s|) (fun s _ => abs_nonneg _) (mem_univ q.2))
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_sup (mem_univ q.2))) (sum_nonneg fun _ _ => abs_nonneg _)

theorem UTemp.of_temperate {f : E → F} (h : f.HasTemperateGrowth) : UTemp fun _ : Λ => f :=
  ⟨fun _ => h.1, fun n => by obtain ⟨k, C, hC⟩ := h.2 n; exact ⟨k, C, fun _ => hC⟩⟩

theorem UTemp.unif {f : Λ → E → F} (h : UTemp f) (N : ℕ) :
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ ∀ l x, ∀ i ≤ N, ‖iteratedFDeriv ℝ i (f l) x‖ ≤ C * (1 + ‖x‖) ^ c := by
  choose k C hC using h.2
  refine ⟨1 + ∑ i ∈ range (N + 1), |C i|, (range (N + 1)).sup k, ?_, fun l x i hi => (hC i l x).trans ?_⟩
  · have : 0 ≤ ∑ i ∈ range (N + 1), |C i| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hi' : i ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_of_le hi)
  have h2 : C i ≤ 1 + ∑ i ∈ range (N + 1), |C i| := by
    have := single_le_sum (f := fun s => |C s|) (fun s _ => abs_nonneg _) hi'
    have := le_abs_self (C i)
    linarith
  have h3 : 0 ≤ 1 + ∑ i ∈ range (N + 1), |C i| := by
    have : 0 ≤ ∑ i ∈ range (N + 1), |C i| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_sup hi')) h3)

theorem UTemp.gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : Λ → E → ℝ}
    (h : UTemp f) : UTemp fun l => _root_.gradient (f l) := by
  refine ⟨fun l => (tg_temperate_gradient (h.temperate l)).1, fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := h.2 (n + 1)
  let L : StrongDual ℝ E →L[ℝ] E := ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨k, ‖L‖ * C, fun l x => ?_⟩
  have h1 : ContDiffAt ℝ n (fderiv ℝ (f l)) x :=
    ((contDiff_infty_iff_fderiv.1 (h.1 l)).2.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ (f l)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ (f l)) x‖ :=
    L.norm_iteratedFDeriv_comp_left h1 le_rfl
  refine h2.trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC l x) L.opNorm_nonneg

theorem UTemp.frozen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V × E → F} (hG : G.HasTemperateGrowth) {R : ℝ}
    (hR : 0 ≤ R) : UTemp fun (w : Metric.closedBall (0 : V) R) (e : E) => G (w, e) := by
  have e1 : ∀ w : V, (fun e : E => G (w, e)) = (fun p : V × E => G ((w, 0) + p)) ∘ ContinuousLinearMap.inr ℝ V E := by
    intro w
    funext e
    simp
  have hs : ∀ w : V, ContDiff ℝ ∞ fun p : V × E => G ((w, 0) + p) := fun w => hG.1.comp (contDiff_const.add contDiff_id)
  refine ⟨fun w => by
    show ContDiff ℝ ∞ fun e : E => G ((w : V), e)
    rw [e1]
    exact (hs w).comp (ContinuousLinearMap.contDiff _), fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := hG.2 n
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  refine ⟨k, C * (1 + R) ^ k, fun w e => ?_⟩
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  show ‖iteratedFDeriv ℝ n (fun e : E => G ((w : V), e)) e‖ ≤ _
  rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_right _ (hs w) e (i := n) (by exact_mod_cast hn), iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin n, ‖ContinuousLinearMap.inr ℝ V E‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ V E
  refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ((hC _).trans ?_)
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC0
  have h2 : ‖((w : V), (0 : E)) + ContinuousLinearMap.inr ℝ V E e‖ ≤ R + ‖e‖ := by
    have h3 : ((w : V), (0 : E)) + ContinuousLinearMap.inr ℝ V E e = ((w : V), e) := by simp
    rw [h3, Prod.norm_def]
    have h4 : ‖(w : V)‖ ≤ R := mem_closedBall_zero_iff.1 w.2
    exact max_le (h4.trans (by linarith [norm_nonneg e])) (by linarith)
  have h5 := mul_nonneg hR (norm_nonneg e)
  nlinarith

end utemp

/-- A network on several tokens: `N` tokens, `μ` indexes the rows of `W`, `ι` the remaining
parameters; `S` is the finite part of a sample and `Λ` an exogenous quantity that does not depend
on the data. -/
structure TokNet (N : ℕ) (μ ι S Λ : Type) [Fintype μ] [Fintype ι] where
  loss : Λ → S → TRd N μ ι → ℝ
  score : Λ → S → TRd N μ ι → ℝ
  loss_temp : UTemp fun q : Λ × S => loss q.1 q.2
  score_temp : UTemp fun q : Λ × S => score q.1 q.2

/-- Settings of the linear-history training rule: initial values, three tables of
history weights, sample weights. -/
structure THP (d : ℕ) (μ ι : Type) [Fintype μ] [Fintype ι] (K b : ℕ) where
  init : Fin K → TPar d μ ι
  α : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  γ : ℕ → ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ

/-- The settings are bounded, for `τ ≤ t < T` only. -/
structure THP.Bdd {d : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {K b : ℕ} (q : THP d μ ι K b) (T : ℕ) (A C₀ : ℝ) : Prop where
  init_le : ∀ k, ‖q.init k‖ ≤ C₀
  α_le : ∀ t < T, ∀ τ ≤ t, |q.α t τ| ≤ A
  β_le : ∀ t < T, ∀ τ ≤ t, |q.β t τ| ≤ A
  γ_le : ∀ t < T, ∀ τ ≤ t, |q.γ t τ| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |q.wt k t s| ≤ A

theorem tok_measurable_side {Z S E F : Type*} [MeasurableSpace Z] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {side : Z → S} (hs : Measurable side) (g : S → E → F) (hg : ∀ s, Continuous (g s)) :
    Measurable (Function.uncurry fun (z : Z) (e : E) => g (side z) e) := by
  have h : Measurable (Function.uncurry g) := measurable_from_prod_countable_right fun s => (hg s).measurable
  exact h.comp ((hs.comp measurable_fst).prodMk measurable_snd)

section net
variable {N : ℕ} {μ ι S Λ : Type} [Fintype μ] [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {Z : Type} [MeasurableSpace Z] {d K b : ℕ}

/-- Training rule and score on the sample space `Z`: the tokens are `feat z`, the finite side
information is `side z`, and the training gradient at one sample is the gradient of `loss` with
respect to the readings. -/
noncomputable def TokNet.spec (net : TokNet N μ ι S Λ) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
    (hs : Measurable side) (q : THP d μ ι K b) : LSpec Z (TPar d μ ι) (TRd N μ ι) K b where
  read z := trdL (feat z)
  grad _ z := gradient (net.loss l (side z))
  score z := net.score l (side z)
  init := q.init
  α := q.α
  β := q.β
  γ := q.γ
  wt := q.wt
  meas_read ϑ := (continuous_trdL ϑ).measurable.comp hf
  meas_grad _ := tok_measurable_side hs (fun s => gradient (net.loss l s)) fun s => (net.loss_temp.gradient.1 (l, s)).continuous
  meas_score := tok_measurable_side hs (net.score l) fun s => (net.score_temp.1 (l, s)).continuous

theorem TokNet.spec_pgrad (net : TokNet N μ ι S Λ) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
    (hs : Measurable side) (q : THP d μ ι K b) (t : ℕ) (z : Z) (θ : TPar d μ ι) :
    (net.spec l hf hs q).pgrad t z θ = gradient (fun θ => net.loss l (side z) (trdL (feat z) θ)) θ :=
  (net.spec l hf hs q).pgrad_eq_gradient ((net.loss_temp.1 (l, side z)).differentiable (by norm_num)) rfl θ

theorem TokNet.spec_loss (net : TokNet N μ ι S Λ) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
    (hs : Measurable side) (q : THP d μ ι K b) (z : Z) (θ : TPar d μ ι) :
    (net.spec l hf hs q).loss z θ = net.score l (side z) (trdL (feat z) θ) := rfl

end net

theorem tok_inst {N : ℕ} {μ ι S Λ : Type} [Fintype μ] [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (net : TokNet N μ ι S Λ) {M : ℝ} (hM : 1 ≤ M) (hbd : ∀ l s e, |net.score l s e| ≤ M) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀)
    (hC₁ : 0 < C₁) : ∃ κ : Const, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
          (hs : Measurable side), TokSubG C₁ P feat → ∀ (l : Λ) (q : THP d μ ι κ.K b), q.Bdd T A C₀ →
            LHyp (net.spec l hf hs q) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp := by
  classical
  choose Cd hCd1 hCd using fun q => tok_dir N μ ι C₁ hC₁ q
  choose Co hCo1 hCo using fun q => tok_op N μ ι C₀ C₁ hC₀ hC₁ q
  obtain ⟨Cg, cg, hCg1, hCg⟩ := net.loss_temp.gradient.unif 3
  obtain ⟨Cs, cs, hCs1, hCs⟩ := net.score_temp.unif 3
  have mono : ∀ {C C' : ℝ} {c c' : ℕ} (r : ℝ), 1 ≤ C → C ≤ C' → c ≤ c' → 0 ≤ r → C * (1 + r) ^ c ≤ C' * (1 + r) ^ c' := by
    intro C C' c c' r hC hCC hcc hr
    exact mul_le_mul hCC (pow_le_pow_right₀ (by linarith) hcc) (by positivity) (by linarith)
  let κ : Const :=
    { K := K
      T := T
      c := max cg cs
      A := max A 1
      C₀ := max C₀ 1
      C := max Cg Cs
      M := M
      Cp := fun q => max (Cd q) (Co q)
      two_le_K := hK
      one_le_A := le_max_right _ _
      one_le_C₀ := le_max_right _ _
      one_le_C := hCg1.trans (le_max_left _ _)
      one_le_M := hM
      one_le_Cp := fun q => (hCd1 q).trans (le_max_left _ _) }
  refine ⟨κ, rfl, rfl, fun b d hb hd P _ feat hf side hs hP l q hq => ?_⟩
  exact
    { init_le := fun k => (hq.init_le k).trans (le_max_left _ _)
      α_le := fun t ht τ hτ => (hq.α_le t ht τ hτ).trans (le_max_left _ _)
      β_le := fun t ht τ hτ => (hq.β_le t ht τ hτ).trans (le_max_left _ _)
      γ_le := fun t ht τ hτ => (hq.γ_le t ht τ hτ).trans (le_max_left _ _)
      wt_le := fun k t ht s => (hq.wt_le k t ht s).trans (le_max_left _ _)
      grad_smooth := fun _ z => by exact_mod_cast contDiff_infty.1 (net.loss_temp.gradient.1 (l, side z)) 3
      grad_le := fun _ _ z e i hi => (hCg (l, side z) e i hi).trans
        (mono ‖e‖ hCg1 (le_max_left _ _) (le_max_left _ _) (norm_nonneg _))
      score_smooth := fun z => by exact_mod_cast contDiff_infty.1 (net.score_temp.1 (l, side z)) 3
      score_le := fun z e i hi => (hCs (l, side z) e i hi).trans
        (mono ‖e‖ hCs1 (le_max_right _ _) (le_max_right _ _) (norm_nonneg _))
      score_bdd := fun z e => hbd l (side z) e
      dir_int := fun r ϑ => (hCd r P feat hf hP ϑ).1
      dir_mom := fun r ϑ => ((hCd r P feat hf hP ϑ).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      op_int := fun r => (hCo r K b d P feat (le_trans one_le_two hK) (le_trans one_le_two hb) hd hf hP).1
      op_mom := fun r => ((hCo r K b d P feat (le_trans one_le_two hK) (le_trans one_le_two hb) hd hf hP).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) }

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The interval `R̂ ± z √((D̂ + Ĉ_h^ξ)₊ / n)` without retraining, where `Ĉ_h^ξ` is the estimator
with random signs (one sign per source) and the table of readings `D` is taken along
the training trajectory. Two conclusions with tolerance `η`. `cover`: the probability that `R̄`
lies in the interval differs from `1 - α` by at most `η`. `width`: the width divided by the ideal
width `2 z √(s²/n)` differs from 1 by at most `η` in mean absolute value. Probability and
expectation are over the sample, the sources and the signs. -/
structure ReadOK (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (z α η : ℝ) : Prop where
  cover : |srcMean h (fun a => signMean fun ξ => (sampleLaw K b P).real {x | A.Rbar P x ∈ Set.Icc
      (A.Rhat x - z * √(max (A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) 0 / ((K : ℝ) * b)))
      (A.Rhat x + z * √(max (A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) 0 / ((K : ℝ) * b)))}) - (1 - α)| ≤ η
  width : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |√(max (A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) 0) / √(A.s2 P) - 1| ∂sampleLaw K b P) ≤ η

end

theorem readOK_linst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (I : LInst.{0} κ) (h : ℕ), n₀ ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → ReadOK I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N₁, h₁⟩ := trace_reading_history_rad_Icc.{0} κ hσ hz hτ hη
  obtain ⟨N₂, h₂⟩ := trace_reading_history_rad_width.{0} κ hσ hτ hη
  exact ⟨max N₁ N₂, fun I h hb h1 h2 hs => ⟨h₁ I h ((le_max_left _ _).trans hb) h1 h2 hs, h₂ I h ((le_max_right _ _).trans hb) h1 h2 hs⟩⟩

theorem tok_interval {N : ℕ} {μ ι S Λ : Type} [Fintype μ] [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (net : TokNet N μ ι S Λ) {M : ℝ} (hM : 1 ≤ M) (hbd : ∀ l s e, |net.score l s e| ≤ M) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀)
    (hC₁ : 0 < C₁) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
        (hs : Measurable side), TokSubG C₁ P feat → ∀ (l : Λ) (q : THP d μ ι K b), q.Bdd T A C₀ →
          σ ^ 2 ≤ ((net.spec l hf hs q).toCV T).s2 P → ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadOK ((net.spec l hf hs q).toCV T) P ((net.spec l hf hs q).dfold T) h z α η := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := tok_inst net hM hbd K T hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨n₀, hn⟩ := readOK_linst κ hσ hz hτ hη
  refine ⟨max n₀ 2, fun {Z} _ b d hb hd P _ feat hf side hs hP l q hq hs2 h h1 h2 => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  let I : LInst.{0} κ :=
    { b := b
      two_le_b := hb2
      Z := Z
      Θ := TPar d μ ι
      E := TRd N μ ι
      P := P
      S := net.spec l hf hs q
      hyp := hyp b d hb2 hd P hf hs hP l q hq }
  exact hn I h ((le_max_left _ _).trans hb) h1 h2 hs2

end CVNet
