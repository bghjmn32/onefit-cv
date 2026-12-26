import CVNet.Transformer.TokenNetworksUnbounded
import CVNet.Transformer.FullBatch
import CVNet.Unbounded.TanhSquared
/-! # Networks on several tokens for regression -/

open MeasureTheory Finset Function

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem LSpec.theta_gd_sched (S : LSpec Z Θ E K b) (lr : ℕ → ℝ) (hα : ∀ t τ, S.α t τ = if τ = t then 1 else 0)
    (hβ : ∀ t τ, S.β t τ = if τ = t then lr t else 0) (hγ : ∀ t τ, S.γ t τ = if τ = t then 1 else 0) (hw : ∀ k t s, S.wt k t s = 1)
    (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.theta x k D (t + 1) = S.theta x k D t
      - lr t • ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k D, S.pgrad t (x s) (S.theta x k D t)) := by
  have hq : S.query x k D t = S.theta x k D t := by
    unfold LSpec.query
    simp only [hγ]
    rw [sum_ite_last, one_smul]
  rw [LSpec.theta_succ]
  congr 1
  · simp only [hα]
    rw [sum_ite_last, one_smul]
  · have h1 : ∀ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D, S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ)
        = (if τ = t then lr t / (((K : ℝ) - 1) * b) else 0) • ∑ s ∈ GDSpec.trainPts k D, S.pgrad τ (x s) (S.query x k D τ) := fun τ _ => by
      simp only [hw, one_smul, hβ]
      congr 1
      split_ifs
      · rfl
      · exact zero_div _
    rw [sum_congr rfl h1, sum_ite_last (lr t / (((K : ℝ) - 1) * b)) (fun τ => ∑ s ∈ GDSpec.trainPts k D, S.pgrad τ (x s) (S.query x k D τ)) t,
      hq, div_eq_mul_inv, mul_smul]

end

section
variable {N : ℕ} {μ ι S Λ : Type} [Fintype μ] [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {out : Λ × S → TRd N μ ι → ℝ}

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem tok_c3_out (ho : UTemp out) (p : Λ × S) : ContDiff ℝ 3 (out p) := by exact_mod_cast contDiff_infty.1 (ho.1 p) 3

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem tok_c3_grad (ho : UTemp out) (p : Λ × S) : ContDiff ℝ 3 (gradient (out p)) := by exact_mod_cast contDiff_infty.1 (ho.gradient.1 p) 3

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem tok_sq_gradient (ho : UTemp out) (p : Λ × S) (y : ℝ) :
    gradient (fun e => (y - out p e) ^ 2) = fun e => (-2 * (y - out p e)) • gradient (out p) e :=
  funext fun e => gradient_sq ((tok_c3_out ho p).differentiable (by norm_num) e) y

variable {Z : Type} [MeasurableSpace Z] {d K b : ℕ}

theorem tok_meas_out (ho : UTemp out) (l : Λ) {side : Z → S} (hs : Measurable side) :
    Measurable fun p : Z × TRd N μ ι => out (l, side p.1) p.2 :=
  tok_measurable_side hs (fun s => out (l, s)) fun s => (ho.1 (l, s)).continuous

theorem tok_meas_grad (ho : UTemp out) (l : Λ) {side : Z → S} (hs : Measurable side) :
    Measurable fun p : Z × TRd N μ ι => gradient (out (l, side p.1)) p.2 :=
  tok_measurable_side hs (fun s => gradient (out (l, s))) fun s => (ho.gradient.1 (l, s)).continuous

/-- A network on several tokens trained by the linear-history rule on the squared loss and scored
by the squared loss; the tokens of `z` are `feat z`, the finite side information is `side z`, the
response is `y z`. -/
noncomputable def sqSpec (ho : UTemp out) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
    {y : Z → ℝ} (hy : Measurable y) (q : THP d μ ι K b) : LSpec Z (TPar d μ ι) (TRd N μ ι) K b where
  read z := trdL (feat z)
  grad _ z := gradient fun e => (y z - out (l, side z) e) ^ 2
  score z := fun e => (y z - out (l, side z) e) ^ 2
  init := q.init
  α := q.α
  β := q.β
  γ := q.γ
  wt := q.wt
  meas_read ϑ := (continuous_trdL ϑ).measurable.comp hf
  meas_grad _ := by
    have h1 : (Function.uncurry fun (z : Z) (e : TRd N μ ι) => gradient (fun e => (y z - out (l, side z) e) ^ 2) e)
        = fun p : Z × TRd N μ ι => (-2 * (y p.1 - out (l, side p.1) p.2)) • gradient (out (l, side p.1)) p.2 :=
      funext fun p => congrFun (tok_sq_gradient ho (l, side p.1) (y p.1)) p.2
    rw [h1]
    exact measurable_smul_fin (((hy.comp measurable_fst).sub (tok_meas_out ho l hs)).const_mul _) (tok_meas_grad ho l hs)
  meas_score := ((hy.comp measurable_fst).sub (tok_meas_out ho l hs)).pow_const 2

theorem sqSpec_loss (ho : UTemp out) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
    {y : Z → ℝ} (hy : Measurable y) (q : THP d μ ι K b) (z : Z) (θ : TPar d μ ι) :
    (sqSpec ho l hf hs hy q).loss z θ = (y z - out (l, side z) (trdL (feat z) θ)) ^ 2 := rfl

theorem sqSpec_gd (ho : UTemp out) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
    {y : Z → ℝ} (hy : Measurable y) (init : Fin K → TPar d μ ι) (lr : ℕ → ℝ) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (sqSpec ho l hf hs hy (THP.gd (b := b) init lr)).theta x k D (t + 1) = (sqSpec ho l hf hs hy (THP.gd (b := b) init lr)).theta x k D t
      - lr t • gradient (fun θ : TPar d μ ι => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, (y (x s) - out (l, side (x s)) (trdL (feat (x s)) θ)) ^ 2)
            ((sqSpec ho l hf hs hy (THP.gd (b := b) init lr)).theta x k D t) := by
  rw [LSpec.theta_gd_sched (sqSpec ho l hf hs hy (THP.gd (b := b) init lr)) lr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) x k D t]
  rw [gradient_avg (GDSpec.trainPts k D) (((K : ℝ) - 1) * b)⁻¹
    (f := fun s (θ : TPar d μ ι) => (y (x s) - out (l, side (x s)) (trdL (feat (x s)) θ)) ^ 2)
    (g := fun s => (sqSpec ho l hf hs hy (THP.gd (b := b) init lr)).pgrad t (x s) ((sqSpec ho l hf hs hy (THP.gd (b := b) init lr)).theta x k D t))
    fun s _ => tg_hasGradientAt_comp (f := fun e => (y (x s) - out (l, side (x s)) e) ^ 2) (trdL (feat (x s))) _
      (((contDiff_const.sub (tok_c3_out ho (l, side (x s)))).pow 2).differentiable (by norm_num) _)]

theorem sq_inst (ho : UTemp out) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (My : ℕ → ℝ) :
    ∃ κ : ConstP, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
          {y : Z → ℝ} (hy : Measurable y), TokSubG C₁ P feat → (∀ q : ℕ, Integrable (fun z => |y z| ^ q) P ∧ ∫ z, |y z| ^ q ∂P ≤ My q) →
            ∀ (l : Λ) (q : THP d μ ι κ.K b), q.Bdd T A C₀ → LHypR (sqSpec ho l hf hs hy q) P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  classical
  choose Cd hCd1 hCd using fun q => tok_dir N μ ι C₁ hC₁ q
  choose Co hCo1 hCo using fun q => tok_op N μ ι C₀ C₁ hC₀ hC₁ q
  obtain ⟨Cn, cn, hn1, hN⟩ := ho.unif 3
  obtain ⟨Cg, cg, hg1, hG⟩ := ho.gradient.unif 3
  have key := fun (p : Λ × S) (y : ℝ) (e : TRd N μ ι) (i : ℕ) (hi : i ≤ 3) =>
    sq_growth (tok_c3_out ho p) (tok_c3_grad ho p) hn1 hg1 (hN p) (hG p) y e hi
  let κ : ConstP :=
    { K := K
      T := T
      c := 2 * (cn + 1) + cg
      A := max A 1
      C₀ := max C₀ 1
      C := 32 * Cn ^ 2 + 32 * Cn * Cg
      Cp := fun q => max (max (Cd q) (Co q)) (My q)
      two_le_K := hK
      one_le_A := le_max_right _ _
      one_le_C₀ := le_max_right _ _
      one_le_C := by nlinarith
      one_le_Cp := fun q => (hCd1 q).trans ((le_max_left _ _).trans (le_max_left _ _)) }
  refine ⟨κ, rfl, rfl, fun {Z} _ b d hb hd P _ feat hf side hs y hy hP hm l q hq => ?_⟩
  have hpos : ∀ r : ℕ, Cd r ≤ κ.Cp r ∧ Co r ≤ κ.Cp r ∧ My r ≤ κ.Cp r := fun r =>
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  exact
    { init_le := fun k => (hq.init_le k).trans (le_max_left _ _)
      α_le := fun t ht τ hτ => (hq.α_le t ht τ hτ).trans (le_max_left _ _)
      β_le := fun t ht τ hτ => (hq.β_le t ht τ hτ).trans (le_max_left _ _)
      γ_le := fun t ht τ hτ => (hq.γ_le t ht τ hτ).trans (le_max_left _ _)
      wt_le := fun k t ht s => (hq.wt_le k t ht s).trans (le_max_left _ _)
      grad_smooth := fun _ z => by
        show ContDiff ℝ 3 (gradient fun e => (y z - out (l, side z) e) ^ 2)
        rw [tok_sq_gradient ho]
        exact (contDiff_const.mul (contDiff_const.sub (tok_c3_out ho (l, side z)))).smul (tok_c3_grad ho (l, side z))
      grad_le := fun _ _ z e i hi => by
        show ‖iteratedFDeriv ℝ i (gradient fun e => (y z - out (l, side z) e) ^ 2) e‖ ≤ _
        rw [tok_sq_gradient ho]
        exact (key (l, side z) (y z) e i hi).2
      score_smooth := fun z => (contDiff_const.sub (tok_c3_out ho (l, side z))).pow 2
      score_le := fun z e i hi => (key (l, side z) (y z) e i hi).1
      dir_int := fun r ϑ => (hCd r P feat hf hP ϑ).1
      dir_mom := fun r ϑ => ((hCd r P feat hf hP ϑ).2).trans (mul_le_mul_of_nonneg_right (hpos r).1 (by positivity))
      op_int := fun r => (hCo r K b d P feat (le_trans one_le_two hK) (le_trans one_le_two hb) hd hf hP).1
      op_mom := fun r => ((hCo r K b d P feat (le_trans one_le_two hK) (le_trans one_le_two hb) hd hf hP).2).trans
        (mul_le_mul_of_nonneg_right (hpos r).2.1 (by positivity))
      resp_meas := hy
      resp_int := fun r => (hm r).1
      resp_mom := fun r => (hm r).2.trans (hpos r).2.2 }

/-- The problem instance built from training settings. -/
noncomputable def sqInst (ho : UTemp out) (κ : ConstP) {b d : ℕ} (hb : 2 ≤ b) {Z : Type} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side) {y : Z → ℝ} (hy : Measurable y)
    (l : Λ) (q : THP d μ ι κ.K b) (hyp : LHypR (sqSpec ho l hf hs hy q) P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstR.{0} κ where
  b := b
  two_le_b := hb
  Z := Z
  Θ := TPar d μ ι
  E := TRd N μ ι
  P := P
  S := sqSpec ho l hf hs hy q
  y := y
  hyp := hyp

theorem sq_bars (ho : UTemp out) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (My : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {Z : Type} [MeasurableSpace Z] (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
        {y : Z → ℝ} (hy : Measurable y), TokSubG C₁ P feat → (∀ q : ℕ, Integrable (fun z => |y z| ^ q) P ∧ ∫ z, |y z| ^ q ∂P ≤ My q) →
          ∀ (l : Λ) (q : THP d μ ι K b), q.Bdd T A C₀ → σ ^ 2 ≤ ((sqSpec ho l hf hs hy q).toCV T).s2 P →
            BarsOK ((sqSpec ho l hf hs hy q).toCV T) P ((sqSpec ho l hf hs hy q).dfold T) τ z α η := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := sq_inst ho K T hK A C₀ C₁ hC₀ hC₁ My
  subst hKκ
  subst hTκ
  obtain ⟨n₀, hn⟩ := (trace_reading_history_rad_response.{0} κ).2 σ hσ z α hz τ hτ η hη
  refine ⟨max n₀ 2, fun {Z} _ b d hb hd P _ feat hf side hs y hy hP hm l q hq hs2 => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  exact hn (sqInst ho κ hb2 P hf hs hy l q (hyp b d hb2 hd P hf hs hy hP hm l q hq)) ((le_max_left _ _).trans hb) hs2

theorem sq_env (ho : UTemp out) (K T : ℕ) (hK : 2 ≤ K) {A C₀ C₁ : ℝ} (hC₁ : 0 < C₁) (My : ℕ → ℝ) {Z : Type} [MeasurableSpace Z] {b d : ℕ}
    (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S} (hs : Measurable side)
    {y : Z → ℝ} (hy : Measurable y) (hP : TokSubG C₁ P feat) (hm : ∀ q : ℕ, Integrable (fun z => |y z| ^ q) P ∧ ∫ z, |y z| ^ q ∂P ≤ My q)
    (l : Λ) (q : THP d μ ι K b) (hq : q.Bdd T A C₀) :
    ∃ (R : ℝ) (Y : (Pt K b → Z) → ℝ), Env ((sqSpec ho l hf hs hy q).toCV T) P 2 2 R Y := by
  have hn0 : 0 < (K : ℝ) * b := NormalApprox.npos hK hb
  set D : ℝ := max (max C₀ ((d : ℝ) / ((K : ℝ) * b))) 1 with hD
  have hD0 : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdD : (d : ℝ) ≤ D * ((K : ℝ) * b) := (div_le_iff₀ hn0).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hq' : q.Bdd T A D := ⟨fun k => (hq.init_le k).trans ((le_max_left _ _).trans (le_max_left _ _)), hq.α_le, hq.β_le, hq.γ_le, hq.wt_le⟩
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := sq_inst ho K T hK A D C₁ hD0 hC₁ My
  subst hKκ
  subst hTκ
  obtain ⟨R, -, hR⟩ := MInstP.env.{0} κ.hist.resp 2 2 (by norm_num) one_pos
  have E := hR (sqInst ho κ hb P hf hs hy l q (hyp b d hb hdD P hf hs hy hP hm l q hq')).toMInstP
  rw [(sqInst ho κ hb P hf hs hy l q (hyp b d hb hdD P hf hs hy hP hm l q hq')).toMInstP_cv] at E
  exact ⟨_, _, E⟩

end

end CVNet
