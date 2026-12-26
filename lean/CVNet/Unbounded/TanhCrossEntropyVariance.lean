import CVNet.Unbounded.CrossEntropyVariance
/-! # Cross-entropy below `log 2` and label noise replace the variance condition -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- The network whose score is the logit itself, trained as `netCE`; it only serves to transfer
moment bounds for the logit. -/
noncomputable def netLogit {d m H K b : ℕ} (q : HistHP d m H K b) : LSpec (Smp d) (Par d m H) (Rd m H) K b :=
  { netHist q with
    score := fun _ e => netOut e
    meas_score := tg_measurable_label (fun _ e => netOut e) fun _ => (tg_temperate_netOut (m := m) (H := H)).1.continuous }

theorem netLogit_inst (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : ConstP, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
          ∀ q : HistHP d m H κ.K b, q.Bdd T A C₀ → LHypP (netLogit q) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  obtain ⟨Cs, cs, hCs1, hCs⟩ := tg_uniform_bound (fun _ (e : Rd m H) => netOut e) (fun _ => tg_temperate_netOut) 3
  have mono : ∀ {C C' : ℝ} {c c' : ℕ} (r : ℝ), 1 ≤ C → C ≤ C' → c ≤ c' → 0 ≤ r → C * (1 + r) ^ c ≤ C' * (1 + r) ^ c' := by
    intro C C' c c' r hC hCC hcc hr
    exact mul_le_mul hCC (pow_le_pow_right₀ (by linarith) hcc) (by positivity) (by linarith)
  let κ' : ConstP :=
    { K := κ.K
      T := κ.T
      c := max κ.c cs
      A := κ.A
      C₀ := κ.C₀
      C := max κ.C Cs
      Cp := κ.Cp
      two_le_K := κ.two_le_K
      one_le_A := κ.one_le_A
      one_le_C₀ := κ.one_le_C₀
      one_le_C := κ.one_le_C.trans (le_max_left _ _)
      one_le_Cp := κ.one_le_Cp }
  refine ⟨κ', hKκ, hTκ, fun b d hb hd P _ hP q hq => ?_⟩
  have h0 := hyp b d hb hd P hP q hq
  exact
    { init_le := h0.init_le
      α_le := h0.α_le
      β_le := h0.β_le
      γ_le := h0.γ_le
      wt_le := h0.wt_le
      grad_smooth := h0.grad_smooth
      grad_le := fun t ht z e i hi => (h0.grad_le t ht z e i hi).trans
        (mono ‖e‖ κ.one_le_C (le_max_left _ _) (le_max_left _ _) (norm_nonneg _))
      score_smooth := fun _ => by exact_mod_cast contDiff_infty.1 (tg_temperate_netOut (m := m) (H := H)).1 3
      score_le := fun _ e i hi => (hCs true e i hi).trans (mono ‖e‖ hCs1 (le_max_right _ _) (le_max_right _ _) (norm_nonneg _))
      dir_int := h0.dir_int
      dir_mom := h0.dir_mom
      op_int := h0.op_int
      op_mom := h0.op_mom }

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- Changes the score function only; training is unchanged. -/
noncomputable def LSpec.withScore (S : LSpec Z Θ E K b) (sc : Z → E → ℝ) (hsc : Measurable (Function.uncurry sc)) : LSpec Z Θ E K b :=
  { S with score := sc, meas_score := hsc }

theorem LSpec.withScore_theta (S : LSpec Z Θ E K b) (sc : Z → E → ℝ) (hsc : Measurable (Function.uncurry sc)) (x : Pt K b → Z) (k : Fin K)
    (D : Finset (Pt K b)) (t : ℕ) : (S.withScore sc hsc).theta x k D t = S.theta x k D t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [LSpec.theta_zero, LSpec.theta_zero]; rfl
    | succ t =>
      rw [LSpec.theta_succ, LSpec.theta_succ]
      congr 1
      · refine sum_congr rfl fun τ hτ => ?_
        exact congrArg (fun v => S.α t τ • v) (ih τ (by have := mem_range.mp hτ; omega))
      · refine sum_congr rfl fun τ hτ => ?_
        have hq : (S.withScore sc hsc).query x k D τ = S.query x k D τ := by
          unfold LSpec.query
          refine sum_congr rfl fun u hu => ?_
          exact congrArg (fun v => S.γ τ u • v) (ih u (by have := mem_range.mp hτ; have := mem_range.mp hu; omega))
        show (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D, S.wt k τ s • S.pgrad τ (x s) ((S.withScore sc hsc).query x k D τ) = _
        rw [hq]

theorem LSpec.withScore_phi (S : LSpec Z Θ E K b) (sc : Z → E → ℝ) (hsc : Measurable (Function.uncurry sc)) (T : ℕ) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) (ζ : Z) : ((S.withScore sc hsc).toCV T).φ x k B ζ = sc ζ (S.read ζ (S.theta x k B T)) := by
  show sc ζ (S.read ζ ((S.withScore sc hsc).theta x k B T)) = _
  rw [LSpec.withScore_theta]

end

section
variable {d m H K b : ℕ} (q : HistHP d m H K b) (T : ℕ)

theorem netCE_phi (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (ζ : Smp d) :
    ((netCE q).toCV T).φ x k B ζ = logis ζ.2 (netOut (rdL d m H ζ.1 ((netHist q).theta x k B T))) :=
  LSpec.withScore_phi (netHist q) (fun z e => logis z.2 (netOut e)) (netCE q).meas_score T x k B ζ

theorem netLogit_phi (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (ζ : Smp d) :
    ((netLogit q).toCV T).φ x k B ζ = netOut (rdL d m H ζ.1 ((netHist q).theta x k B T)) :=
  LSpec.withScore_phi (netHist q) (fun _ e => netOut e) (netLogit q).meas_score T x k B ζ

variable {P : Measure (Smp d)} [IsProbabilityMeasure P] {C₁ A C₀ : ℝ}

theorem netCE_env (hK : 2 ≤ K) (hb : 2 ≤ b) (hC₁ : 0 < C₁) (hP : SubG C₁ P) (hC₀ : 0 < C₀) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) (hq : q.Bdd T A C₀) :
    ∃ (R : ℝ) (Y : (Pt K b → Smp d) → ℝ), Env ((netCE q).toCV T) P 2 2 R Y := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netCE_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  have h := hyp b d hb hd P hP q hq
  obtain ⟨R, -, hR⟩ := MInstP.env.{0} κ.hist 2 2 (by norm_num) one_pos
  have E := hR (netCEInst κ hb P q h).toMInstP
  rw [(netCEInst κ hb P q h).toMInstP_cv] at E
  exact ⟨_, _, E⟩

/-- The problem instance built from training settings, with the logit as score. -/
noncomputable def netLogitInst (κ : ConstP) {m H b d : ℕ} (hb : 2 ≤ b) (P : Measure (Smp d)) [IsProbabilityMeasure P]
    (q : HistHP d m H κ.K b) (hyp : LHypP (netLogit q) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstP.{0} κ where
  b := b
  two_le_b := hb
  Z := Smp d
  Θ := Par d m H
  E := Rd m H
  P := P
  S := netLogit q
  hyp := hyp

theorem netLogit_env (hK : 2 ≤ K) (hb : 2 ≤ b) (hC₁ : 0 < C₁) (hP : SubG C₁ P) (hC₀ : 0 < C₀) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) (hq : q.Bdd T A C₀) :
    ∃ (R : ℝ) (Y : (Pt K b → Smp d) → ℝ), Env ((netLogit q).toCV T) P 1 1 R Y := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netLogit_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  have h := hyp b d hb hd P hP q hq
  obtain ⟨R, -, hR⟩ := MInstP.env.{0} κ.hist 1 1 le_rfl one_pos
  have E := hR (netLogitInst κ hb P q h).toMInstP
  rw [(netLogitInst κ hb P q h).toMInstP_cv] at E
  exact ⟨_, _, E⟩

theorem netCE_s2_ge (hK : 2 ≤ K) (hb : 2 ≤ b) (hC₁ : 0 < C₁) (hP : SubG C₁ P) (hq : q.Bdd T A C₀) {γ : ℝ} (hγ : 0 ≤ γ) (hn : NoisyLabel γ P)
    {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (hbeat : ∫ x, ((netCE q).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀) :
    (4 * γ * κ₀) ^ 2 ≤ ((netCE q).toCV T).s2 P := by
  have hn0 : 0 < (K : ℝ) * b := NormalApprox.npos hK hb
  have hD0 : 0 < max (max C₀ ((d : ℝ) / ((K : ℝ) * b))) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdD : (d : ℝ) ≤ max (max C₀ ((d : ℝ) / ((K : ℝ) * b))) 1 * ((K : ℝ) * b) :=
    (div_le_iff₀ hn0).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hq' : q.Bdd T A (max (max C₀ ((d : ℝ) / ((K : ℝ) * b))) 1) :=
    ⟨fun k => (hq.init_le k).trans ((le_max_left _ _).trans (le_max_left _ _)), hq.α_le, hq.β_le, hq.γ_le, hq.wt_le⟩
  obtain ⟨π, hπ, hγπ⟩ := hn
  obtain ⟨R₁, Y₁, E1⟩ := netCE_env q T hK hb hC₁ hP hD0 hdD hq'
  obtain ⟨R₂, Y₂, E2⟩ := netLogit_env q T hK hb hC₁ hP hD0 hdD hq'
  have hB : ∀ (x : Pt K b → Smp d) (k : Fin K) (ξ : EuclideanSpace ℝ (Fin d)) (y : Bool),
      ((netLogit q).toCV T).φ x k ∅ (ξ, y) = ((netLogit q).toCV T).φ x k ∅ (ξ, false) := fun x k ξ y => by
    rw [netLogit_phi, netLogit_phi]
  have hA : ∀ (x : Pt K b → Smp d) (k : Fin K) (ζ : Smp d), ((netCE q).toCV T).φ x k ∅ ζ
      = Real.log (1 + Real.exp (((netLogit q).toCV T).φ x k ∅ ζ)) - lab01 ζ.2 * ((netLogit q).toCV T).φ x k ∅ ζ := fun x k ζ => by
    rw [netLogit_phi, netCE_phi]
    rfl
  exact logit_s2_ge E1 E2 le_rfl le_rfl le_rfl le_rfl hK hb hB hA hπ hγ hγπ hκ hbeat

end

theorem two_layer_tanh_crossEntropy_beats_chance (K T m : ℕ) (hK : 2 ≤ K) (lr r₀ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ}
    (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) → NoisyLabel γ P →
        ∀ init : Fin K → Par d m 0, (∀ k, ‖init k‖ ≤ r₀) →
          ∫ x, ((netCE (gdHist (b := b) init lr)).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀ →
            BarsOK ((netCE (gdHist (b := b) init lr)).toCV T) P ((netCE (gdHist (b := b) init lr)).dfold T) τ z α η := by
  obtain ⟨N, hN⟩ := two_layer_tanh_crossEntropy K T m hK lr r₀ C₀ (σ := 4 * γ * κ₀) (by positivity) hz hτ hη
  refine ⟨max N 2, fun b d hb hd P _ hP hn init hi hbeat => ?_⟩
  refine hN b d ((le_max_left _ _).trans hb) hd P hP init hi ?_
  exact netCE_s2_ge (gdHist init lr) T hK ((le_max_right _ _).trans hb) two_pos (subG_of_gauss hP) (gdHist_bdd init lr T hi) hγ.le hn hκ.le hbeat

end CVNet
