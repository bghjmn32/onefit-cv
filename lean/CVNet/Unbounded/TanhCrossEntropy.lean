import CVNet.Unbounded.Bars
import CVNet.Reading.TanhHistory
import CVNet.Nondeg.GaussianFeatures
/-! # `tanh` networks trained and scored by the cross-entropy -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

/-- Settings of full-batch gradient descent with fixed step size `lr` and initial values `init
k`. -/
noncomputable def gdHist {d m H K b : ℕ} (init : Fin K → Par d m H) (lr : ℝ) : HistHP d m H K b where
  init := init
  α t τ := if τ = t then 1 else 0
  β t τ := if τ = t then lr else 0
  γ t τ := if τ = t then 1 else 0
  wt _ _ _ := 1

theorem gdHist_bdd {d m H K b : ℕ} (init : Fin K → Par d m H) (lr : ℝ) (T : ℕ) {C₀ : ℝ} (h : ∀ k, ‖init k‖ ≤ C₀) :
    (gdHist (b := b) init lr).Bdd T (max |lr| 1) C₀ where
  init_le := h
  α_le t _ τ _ := by
    show |(if τ = t then (1 : ℝ) else 0)| ≤ _
    split_ifs
    · rw [abs_one]; exact le_max_right _ _
    · rw [abs_zero]; exact (abs_nonneg lr).trans (le_max_left _ _)
  β_le t _ τ _ := by
    show |(if τ = t then lr else 0)| ≤ _
    split_ifs
    · exact le_max_left _ _
    · rw [abs_zero]; exact (abs_nonneg lr).trans (le_max_left _ _)
  γ_le t _ τ _ := by
    show |(if τ = t then (1 : ℝ) else 0)| ≤ _
    split_ifs
    · rw [abs_one]; exact le_max_right _ _
    · rw [abs_zero]; exact (abs_nonneg lr).trans (le_max_left _ _)
  wt_le _ _ _ _ := by
    show |(1 : ℝ)| ≤ _
    rw [abs_one]; exact le_max_right _ _

/-- The label written as `±1`. -/
def pm (y : Bool) : ℝ := if y then 1 else -1

theorem logis_eq_pm (y : Bool) (f : ℝ) : logis y f = Real.log (1 + Real.exp (-(pm y * f))) := by
  cases y
  · have h1 : lab false = 0 := by unfold lab; simp
    have h2 : pm false = -1 := by unfold pm; simp
    unfold logis; rw [h1, h2]; ring_nf
  · have h1 : lab true = 1 := by unfold lab; simp
    have h2 : pm true = 1 := by unfold pm; simp
    unfold logis; rw [h1, h2, one_mul]
    have h3 : 1 + Real.exp f = Real.exp f * (1 + Real.exp (-f)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [h3, Real.log_mul (Real.exp_pos f).ne' (by positivity), Real.log_exp]
    ring

/-- The tanh network trained by the linear-history rule on the logistic loss and scored by the
logistic loss (cross-entropy). -/
noncomputable def netCE {d m H K b : ℕ} (q : HistHP d m H K b) : LSpec (Smp d) (Par d m H) (Rd m H) K b :=
  { netHist q with
    score := fun z e => logis z.2 (netOut e)
    meas_score := tg_measurable_label (fun y e => logis y (netOut e)) fun y => (tg_temperate_loss y).1.continuous }

theorem netCE_loss {d m H K b : ℕ} (q : HistHP d m H K b) (z : Smp d) (θ : Par d m H) :
    (netCE q).loss z θ = Real.log (1 + Real.exp (-(pm z.2 * netOut (rdL d m H z.1 θ)))) := logis_eq_pm _ _

theorem netCE_gd {d m H K b : ℕ} (init : Fin K → Par d m H) (lr : ℝ) (x : Pt K b → Smp d) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (netCE (gdHist (b := b) init lr)).theta x k D (t + 1) = (netCE (gdHist (b := b) init lr)).theta x k D t
      - lr • gradient (fun θ : Par d m H => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, logis (x s).2 (netOut (rdL d m H (x s).1 θ))) ((netCE (gdHist (b := b) init lr)).theta x k D t) := by
  rw [LSpec.theta_gd (netCE (gdHist (b := b) init lr)) lr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) x k D t]
  rw [gradient_avg (GDSpec.trainPts k D) (((K : ℝ) - 1) * b)⁻¹
    (f := fun s (θ : Par d m H) => logis (x s).2 (netOut (rdL d m H (x s).1 θ)))
    (g := fun s => (netCE (gdHist (b := b) init lr)).pgrad t (x s) ((netCE (gdHist (b := b) init lr)).theta x k D t)) fun s _ =>
      tg_hasGradientAt_comp (rdL d m H (x s).1) _ ((tg_temperate_loss (x s).2).1.differentiable (by simp) _)]

theorem netCE_inst (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : ConstP, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
          ∀ q : HistHP d m H κ.K b, q.Bdd T A C₀ → LHypP (netCE q) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  obtain ⟨Cs, cs, hCs1, hCs⟩ := tg_uniform_bound (fun y (e : Rd m H) => logis y (netOut e)) tg_temperate_loss 3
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
      score_smooth := fun z => by exact_mod_cast contDiff_infty.1 (tg_temperate_loss (m := m) (H := H) z.2).1 3
      score_le := fun z e i hi => (hCs z.2 e i hi).trans (mono ‖e‖ hCs1 (le_max_right _ _) (le_max_right _ _) (norm_nonneg _))
      dir_int := h0.dir_int
      dir_mom := h0.dir_mom
      op_int := h0.op_int
      op_mom := h0.op_mom }

/-- The problem instance built from training settings. -/
noncomputable def netCEInst (κ : ConstP) {m H b d : ℕ} (hb : 2 ≤ b) (P : Measure (Smp d)) [IsProbabilityMeasure P]
    (q : HistHP d m H κ.K b) (hyp : LHypP (netCE q) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstP.{0} κ where
  b := b
  two_le_b := hb
  Z := Smp d
  Θ := Par d m H
  E := Rd m H
  P := P
  S := netCE q
  hyp := hyp

theorem tanh_network_crossEntropy (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        (∫ x, |((netCE q).toCV T).Vhat x - ((netCE q).toCV T).s2 P| ∂sampleLaw K b P ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
        ∀ h : ℕ, 1 ≤ h → h ≤ b → ReadRad ((netCE q).toCV T) P ((netCE q).dfold T) h
          (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netCE q).toCV T).s2 P →
          BarsOK ((netCE q).toCV T) P ((netCE q).dfold T) τ z α η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netCE_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C₁', hC₁0, h1⟩ := (multistep_history_unbounded.{0} κ).1 ε hε
    obtain ⟨C₂', hC₂0, h2⟩ := LInstP.readRad.{0} κ hε
    refine ⟨C₁' + C₂', by positivity, fun b d hb hd P _ hP q hq => ?_⟩
    have hn : (0 : ℝ) < (κ.K : ℝ) * b := (netCEInst κ hb P q (hyp b d hb hd P hP q hq)).n_pos
    refine ⟨((h1 (netCEInst κ hb P q (hyp b d hb hd P hP q hq))).2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn.le _)), fun h hh1 hh2 => ?_⟩
    have r := h2 (netCEInst κ hb P q (hyp b d hb hd P hP q hq)) h hh1 hh2
    have hle : C₂' * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b))
        ≤ (C₁' + C₂') * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn.le _)) (by positivity)
    exact ⟨r.chat.trans hle, r.var.trans hle, r.varSign.trans hle, r.intChat, r.intChatSign, r.int, r.intSign⟩
  · obtain ⟨N, hN⟩ := LInstP.bars_ok.{0} κ hσ hz hτ hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netCEInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) ((le_max_left _ _).trans hb) hs

theorem subG_of_gauss {d : ℕ} {P : Measure (Smp d)} (h : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) : SubG 2 P := by
  intro u hu
  have h1 := nd_gaussFeat_subG d (C₁ := 2) two_pos u hu
  have h2 : gaussFeat d (2 / 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    unfold gaussFeat
    have h3 : (fun x : EuclideanSpace ℝ (Fin d) => (2 / 2 : ℝ) • x) = id := by funext x; simp
    rw [h3, Measure.map_id]
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / 2 ^ 2)) := by fun_prop
  rw [h2, ← h, lintegral_map hm measurable_fst] at h1
  exact h1

theorem netOut_two_layer {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) (θ : Par d m 0) :
    netOut (rdL d m 0 x θ) = (∑ i, θ.snd (.inr (.inr (.inl i))) * Real.tanh ((∑ j, θ.fst (i, j) * x j) + θ.snd (.inr (.inl (0, i)))))
      + θ.snd (.inr (.inr (.inr ()))) := by
  unfold netOut hid bias
  simp only [rdL_fst, rdL_snd, zero_add, Nat.lt_one_iff, dite_true]
  rfl

theorem two_layer_tanh_crossEntropy (K T m : ℕ) (hK : 2 ≤ K) (lr r₀ C₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) →
        ∀ init : Fin K → Par d m 0, (∀ k, ‖init k‖ ≤ r₀) → σ ^ 2 ≤ ((netCE (gdHist (b := b) init lr)).toCV T).s2 P →
          BarsOK ((netCE (gdHist (b := b) init lr)).toCV T) P ((netCE (gdHist (b := b) init lr)).dfold T) τ z α η := by
  have hC : 0 < max (max C₀ r₀) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N, hN⟩ := (tanh_network_crossEntropy K T m 0 hK (max |lr| 1) (max (max C₀ r₀) 1) 2 hC two_pos).2 σ hσ z α hz τ hτ η hη
  refine ⟨N, fun b d hb hd P _ hP init hi hs => ?_⟩
  refine hN b d hb (hd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))) P (subG_of_gauss hP)
    (gdHist init lr) (gdHist_bdd init lr T fun k => (hi k).trans ((le_max_right _ _).trans (le_max_left _ _))) hs

end CVNet
