import CVNet.Unbounded.Response
import CVNet.Unbounded.TanhCrossEntropy
import CVNet.Unbounded.SquaredLoss
import CVNet.Unbounded.RegressionMoments
/-! # `tanh` networks for regression, trained and scored by the squared loss -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem measurable_smul_fin {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {c : α → ℝ} {g : α → V} (hc : Measurable c) (hg : Measurable g) : Measurable fun a => c a • g a :=
  hc.smul hg

theorem measurable_sqGrad (d m H : ℕ) : Measurable (Function.uncurry fun (z : Sq d) (e : Rd m H) => gradient (sqLoss z.2) e) := by
  have hG : Continuous (gradient fun e : Rd m H => netOut e) := netOutGrad_contDiff.continuous
  have h1 : (Function.uncurry fun (z : Sq d) (e : Rd m H) => gradient (sqLoss z.2) e)
      = fun p : Sq d × Rd m H => (-2 * (p.1.2 - netOut p.2)) • gradient (fun e : Rd m H => netOut e) p.2 :=
    funext fun p => congrFun (sqLoss_gradient p.1.2) p.2
  rw [h1]
  have h2 : Measurable fun p : Sq d × Rd m H => -2 * (p.1.2 - netOut p.2) :=
    ((measurable_snd.comp measurable_fst).sub (netOut_contDiff.continuous.measurable.comp measurable_snd)).const_mul _
  exact measurable_smul_fin h2 (hG.measurable.comp measurable_snd)

theorem measurable_sqScore (d m H : ℕ) : Measurable (Function.uncurry fun (z : Sq d) (e : Rd m H) => sqLoss z.2 e) := by
  have h2 : Measurable fun p : Sq d × Rd m H => (p.1.2 - netOut p.2) ^ 2 :=
    ((measurable_snd.comp measurable_fst).sub (netOut_contDiff.continuous.measurable.comp measurable_snd)).pow_const 2
  exact h2

/-- The tanh network trained by the linear-history rule on the squared loss and scored by the
squared loss. -/
noncomputable def netSq {d m H K b : ℕ} (q : HistHP d m H K b) : LSpec (Sq d) (Par d m H) (Rd m H) K b where
  read z := rdL d m H z.1
  grad _ z := gradient (sqLoss z.2)
  score z := sqLoss z.2
  init := q.init
  α := q.α
  β := q.β
  γ := q.γ
  wt := q.wt
  meas_read := measurable_rdLx d m H
  meas_grad _ := measurable_sqGrad d m H
  meas_score := measurable_sqScore d m H

theorem netSq_loss {d m H K b : ℕ} (q : HistHP d m H K b) (z : Sq d) (θ : Par d m H) :
    (netSq q).loss z θ = (z.2 - netOut (rdL d m H z.1 θ)) ^ 2 := rfl

theorem netSq_gd {d m H K b : ℕ} (init : Fin K → Par d m H) (lr : ℝ) (x : Pt K b → Sq d) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (netSq (gdHist (b := b) init lr)).theta x k D (t + 1) = (netSq (gdHist (b := b) init lr)).theta x k D t
      - lr • gradient (fun θ : Par d m H => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, ((x s).2 - netOut (rdL d m H (x s).1 θ)) ^ 2) ((netSq (gdHist (b := b) init lr)).theta x k D t) := by
  rw [LSpec.theta_gd (netSq (gdHist (b := b) init lr)) lr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) x k D t]
  rw [gradient_avg (GDSpec.trainPts k D) (((K : ℝ) - 1) * b)⁻¹
    (f := fun s (θ : Par d m H) => ((x s).2 - netOut (rdL d m H (x s).1 θ)) ^ 2)
    (g := fun s => (netSq (gdHist (b := b) init lr)).pgrad t (x s) ((netSq (gdHist (b := b) init lr)).theta x k D t)) fun s _ =>
      tg_hasGradientAt_comp (f := sqLoss (x s).2) (rdL d m H (x s).1) _ ((sqLoss_contDiff (x s).2).differentiable (by norm_num) _)]

theorem netSq_inst (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (My : ℕ → ℝ) :
    ∃ κ : ConstP, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Sq d)) [IsProbabilityMeasure P], SubGx C₁ P →
          (∀ q : ℕ, Integrable (fun z : Sq d => |z.2| ^ q) P ∧ ∫ z, |z.2| ^ q ∂P ≤ My q) →
            ∀ q : HistHP d m H κ.K b, q.Bdd T A C₀ → LHypR (netSq q) P (fun z => z.2) κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  obtain ⟨Cg, cg, hCg1, hCs, hCg⟩ := sqLoss_growth m H
  choose Cd hCd1 hCd using fun q => subG_dir m H C₁ hC₁ q
  choose Co hCo1 hCo using fun q => subG_op m H C₀ C₁ hC₀ hC₁ q
  let κ : ConstP :=
    { K := K
      T := T
      c := cg
      A := max A 1
      C₀ := max C₀ 1
      C := Cg
      Cp := fun q => max (max (Cd q) (Co q)) (My q)
      two_le_K := hK
      one_le_A := le_max_right _ _
      one_le_C₀ := le_max_right _ _
      one_le_C := hCg1
      one_le_Cp := fun q => (hCd1 q).trans ((le_max_left _ _).trans (le_max_left _ _)) }
  refine ⟨κ, rfl, rfl, fun b d hb hd P _ hP hy q hq => ?_⟩
  have hdir := fun (r : ℕ) (ϑ : Par d m H) => subGx_dir (hCd r) hP ϑ
  have hop := fun r : ℕ => subGx_op (K := K) (b := b) (hCo r) (by omega) (by omega) hd hP
  have hpos : ∀ r : ℕ, Cd r ≤ κ.Cp r ∧ Co r ≤ κ.Cp r ∧ My r ≤ κ.Cp r := fun r =>
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  exact
    { init_le := fun k => (hq.init_le k).trans (le_max_left _ _)
      α_le := fun t ht τ hτ => (hq.α_le t ht τ hτ).trans (le_max_left _ _)
      β_le := fun t ht τ hτ => (hq.β_le t ht τ hτ).trans (le_max_left _ _)
      γ_le := fun t ht τ hτ => (hq.γ_le t ht τ hτ).trans (le_max_left _ _)
      wt_le := fun k t ht s => (hq.wt_le k t ht s).trans (le_max_left _ _)
      grad_smooth := fun _ z => sqLoss_grad_contDiff z.2
      grad_le := fun _ _ z e i hi => hCg z.2 e i hi
      score_smooth := fun z => sqLoss_contDiff z.2
      score_le := fun z e i hi => hCs z.2 e i hi
      dir_int := fun r ϑ => (hdir r ϑ).1
      dir_mom := fun r ϑ => (hdir r ϑ).2.trans (mul_le_mul_of_nonneg_right (hpos r).1 (by positivity))
      op_int := fun r => (hop r).1
      op_mom := fun r => (hop r).2.trans (mul_le_mul_of_nonneg_right (hpos r).2.1 (by positivity))
      resp_meas := measurable_snd
      resp_int := fun r => (hy r).1
      resp_mom := fun r => (hy r).2.trans (hpos r).2.2 }

/-- The problem instance built from training settings. -/
noncomputable def netSqInst (κ : ConstP) {m H b d : ℕ} (hb : 2 ≤ b) (P : Measure (Sq d)) [IsProbabilityMeasure P]
    (q : HistHP d m H κ.K b) (hyp : LHypR (netSq q) P (fun z => z.2) κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstR.{0} κ where
  b := b
  two_le_b := hb
  Z := Sq d
  Θ := Par d m H
  E := Rd m H
  P := P
  S := netSq q
  y := fun z => z.2
  hyp := hyp

theorem tanh_network_squared (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (My : ℕ → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Sq d)) [IsProbabilityMeasure P], SubGx C₁ P →
        (∀ q : ℕ, Integrable (fun z : Sq d => |z.2| ^ q) P ∧ ∫ z, |z.2| ^ q ∂P ≤ My q) → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
          (∫ x, |((netSq q).toCV T).Vhat x - ((netSq q).toCV T).s2 P| ∂sampleLaw K b P ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → ReadRad ((netSq q).toCV T) P ((netSq q).dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Sq d)) [IsProbabilityMeasure P], SubGx C₁ P →
        (∀ q : ℕ, Integrable (fun z : Sq d => |z.2| ^ q) P ∧ ∫ z, |z.2| ^ q ∂P ≤ My q) →
          ∀ q : HistHP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netSq q).toCV T).s2 P →
            BarsOK ((netSq q).toCV T) P ((netSq q).dfold T) τ z α η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netSq_inst K T m H hK A C₀ C₁ hC₀ hC₁ My
  subst hKκ
  subst hTκ
  obtain ⟨H1, H2⟩ := trace_reading_history_rad_response.{0} κ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, h1⟩ := H1 ε hε
    refine ⟨C, hC0, fun b d hb hd P _ hP hy q hq => ?_⟩
    have h := h1 (netSqInst κ hb P q (hyp b d hb hd P hP hy q hq))
    exact ⟨h.1.2, h.2⟩
  · obtain ⟨N, hN⟩ := H2 σ hσ z α hz τ hτ η hη
    refine ⟨max N 2, fun b d hb hd P _ hP hy q hq hs => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netSqInst κ hb2 P q (hyp b d hb2 hd P hP hy q hq)) ((le_max_left _ _).trans hb) hs

end CVNet
