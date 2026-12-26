import CVNet.Transformer.TokenNetworks
import CVNet.Unbounded.Response
/-! # Networks on several tokens with an unbounded score -/

open MeasureTheory Finset Function

namespace CVNet

section
variable {N : ℕ} {μ ι S Λ : Type} [Fintype μ] [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

theorem tok_instP (net : TokNet N μ ι S Λ) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : ConstP, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
          (hs : Measurable side), TokSubG C₁ P feat → ∀ (l : Λ) (q : THP d μ ι κ.K b), q.Bdd T A C₀ →
            LHypP (net.spec l hf hs q) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  classical
  choose Cd hCd1 hCd using fun q => tok_dir N μ ι C₁ hC₁ q
  choose Co hCo1 hCo using fun q => tok_op N μ ι C₀ C₁ hC₀ hC₁ q
  obtain ⟨Cg, cg, hCg1, hCg⟩ := net.loss_temp.gradient.unif 3
  obtain ⟨Cs, cs, hCs1, hCs⟩ := net.score_temp.unif 3
  have mono : ∀ {C C' : ℝ} {c c' : ℕ} (r : ℝ), 1 ≤ C → C ≤ C' → c ≤ c' → 0 ≤ r → C * (1 + r) ^ c ≤ C' * (1 + r) ^ c' := by
    intro C C' c c' r hC hCC hcc hr
    exact mul_le_mul hCC (pow_le_pow_right₀ (by linarith) hcc) (by positivity) (by linarith)
  let κ : ConstP :=
    { K := K
      T := T
      c := max cg cs
      A := max A 1
      C₀ := max C₀ 1
      C := max Cg Cs
      Cp := fun q => max (Cd q) (Co q)
      two_le_K := hK
      one_le_A := le_max_right _ _
      one_le_C₀ := le_max_right _ _
      one_le_C := hCg1.trans (le_max_left _ _)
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
      dir_int := fun r ϑ => (hCd r P feat hf hP ϑ).1
      dir_mom := fun r ϑ => ((hCd r P feat hf hP ϑ).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      op_int := fun r => (hCo r K b d P feat (le_trans one_le_two hK) (le_trans one_le_two hb) hd hf hP).1
      op_mom := fun r => ((hCo r K b d P feat (le_trans one_le_two hK) (le_trans one_le_two hb) hd hf hP).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) }

/-- The problem instance built from training settings. -/
noncomputable def TokNet.instP (net : TokNet N μ ι S Λ) (κ : ConstP) {b d : ℕ} (hb : 2 ≤ b) {Z : Type} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side) (l : Λ) (q : THP d μ ι κ.K b)
    (hyp : LHypP (net.spec l hf hs q) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstP.{0} κ where
  b := b
  two_le_b := hb
  Z := Z
  Θ := TPar d μ ι
  E := TRd N μ ι
  P := P
  S := net.spec l hf hs q
  hyp := hyp

theorem tok_error (net : TokNet N μ ι S Λ) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
        (hs : Measurable side), TokSubG C₁ P feat → ∀ (l : Λ) (q : THP d μ ι K b), q.Bdd T A C₀ →
          (∫ x, |((net.spec l hf hs q).toCV T).Vhat x - ((net.spec l hf hs q).toCV T).s2 P| ∂sampleLaw K b P
              ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → ReadRad ((net.spec l hf hs q).toCV T) P ((net.spec l hf hs q).dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := tok_instP net K T hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨C, hC0, h1⟩ := (trace_reading_history_rad_response.{0} κ).1 ε hε
  refine ⟨C, hC0, fun {Z} _ b d hb hd P _ feat hf side hs hP l q hq => ?_⟩
  have h := h1 (net.instP κ hb P hf hs l q (hyp b d hb hd P hf hs hP l q hq)).toR
  exact ⟨h.1.2, h.2⟩

theorem tok_bars (net : TokNet N μ ι S Λ) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {σ : ℝ} (hσ : 0 < σ)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
        (hs : Measurable side), TokSubG C₁ P feat → ∀ (l : Λ) (q : THP d μ ι K b), q.Bdd T A C₀ →
          σ ^ 2 ≤ ((net.spec l hf hs q).toCV T).s2 P →
            BarsOK ((net.spec l hf hs q).toCV T) P ((net.spec l hf hs q).dfold T) τ z α η := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := tok_instP net K T hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨n₀, hn⟩ := LInstP.bars_ok.{0} κ hσ hz hτ hη
  refine ⟨max n₀ 2, fun {Z} _ b d hb hd P _ feat hf side hs hP l q hq hs2 => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  exact hn (net.instP κ hb2 P hf hs l q (hyp b d hb2 hd P hf hs hP l q hq)) ((le_max_left _ _).trans hb) hs2

theorem tok_env (net : TokNet N μ ι S Λ) (K T : ℕ) (hK : 2 ≤ K) {A C₀ C₁ : ℝ} (hC₁ : 0 < C₁) {Z : Type} [MeasurableSpace Z] {b d : ℕ}
    (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
    (hP : TokSubG C₁ P feat) (l : Λ) (q : THP d μ ι K b) (hq : q.Bdd T A C₀) :
    ∃ (R : ℝ) (Y : (Pt K b → Z) → ℝ), Env ((net.spec l hf hs q).toCV T) P 2 2 R Y := by
  have hn0 : 0 < (K : ℝ) * b := NormalApprox.npos hK hb
  set D : ℝ := max (max C₀ ((d : ℝ) / ((K : ℝ) * b))) 1 with hD
  have hD0 : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdD : (d : ℝ) ≤ D * ((K : ℝ) * b) := (div_le_iff₀ hn0).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hq' : q.Bdd T A D := ⟨fun k => (hq.init_le k).trans ((le_max_left _ _).trans (le_max_left _ _)), hq.α_le, hq.β_le, hq.γ_le, hq.wt_le⟩
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := tok_instP net K T hK A D C₁ hD0 hC₁
  subst hKκ
  subst hTκ
  obtain ⟨R, -, hR⟩ := MInstP.env.{0} κ.hist 2 2 (by norm_num) one_pos
  have E := hR (net.instP κ hb P hf hs l q (hyp b d hb hdD P hf hs hP l q hq')).toMInstP
  rw [(net.instP κ hb P hf hs l q (hyp b d hb hdD P hf hs hP l q hq')).toMInstP_cv] at E
  exact ⟨_, _, E⟩

end

end CVNet
