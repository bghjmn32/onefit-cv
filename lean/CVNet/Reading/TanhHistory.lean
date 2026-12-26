import CVNet.Reading.HistoryMain
import CVNet.NetMain
/-! # General linear history updates for `tanh` networks -/

open MeasureTheory Finset

namespace CVNet

/-- Settings of a history update: initial values, three tables of history weights, sample
weights. -/
structure HistHP (d m H K b : ℕ) where
  init : Fin K → Par d m H
  α : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  γ : ℕ → ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ

/-- The settings are bounded: `‖θ_0^{(k)}‖ ≤ C₀` and `max{|α|, |β|, |γ|, |ω|} ≤ A`, for `τ ≤ t <
T` only. -/
structure HistHP.Bdd {d m H K b : ℕ} (q : HistHP d m H K b) (T : ℕ) (A C₀ : ℝ) : Prop where
  init_le : ∀ k, ‖q.init k‖ ≤ C₀
  α_le : ∀ t < T, ∀ τ ≤ t, |q.α t τ| ≤ A
  β_le : ∀ t < T, ∀ τ ≤ t, |q.β t τ| ≤ A
  γ_le : ∀ t < T, ∀ τ ≤ t, |q.γ t τ| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |q.wt k t s| ≤ A

/-- The tanh network trained on the logistic loss by the linear-history rule and evaluated by the
Brier score. -/
noncomputable def netHist {d m H K b : ℕ} (q : HistHP d m H K b) : LSpec (Smp d) (Par d m H) (Rd m H) K b where
  read z := rdL d m H z.1
  grad _ z := netGrad m H z.2
  score z e := brier z.2 (netOut e)
  init := q.init
  α := q.α
  β := q.β
  γ := q.γ
  wt := q.wt
  meas_read := measurable_rdL d m H
  meas_grad _ := measurable_netGrad d m H
  meas_score := measurable_netScore d m H

theorem netHist_pgrad {d m H K b : ℕ} (q : HistHP d m H K b) (t : ℕ) (z : Smp d) (θ : Par d m H) :
    (netHist q).pgrad t z θ = gradient (fun θ => logis z.2 (netOut (rdL d m H z.1 θ))) θ :=
  (netHist q).pgrad_eq_gradient ((tg_temperate_loss (m := m) (H := H) z.2).1.differentiable (by norm_num)) rfl θ

theorem net_hist_inst (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : Const, ∃ _hKκ : κ.K = K, κ.T = T ∧
      ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
          ∀ q : HistHP d m H κ.K b, q.Bdd T A C₀ →
            LHyp (netHist q) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp := by
  obtain ⟨κ, hKκ, hTκ, -, hyp⟩ := net_inst K T m H hK A C₀ C₁ hC₀ hC₁
  let κ' : Const :=
    { K := κ.K
      T := κ.T
      c := κ.c
      A := max κ.A A
      C₀ := κ.C₀
      C := κ.C
      M := κ.M
      Cp := κ.Cp
      two_le_K := κ.two_le_K
      one_le_A := κ.one_le_A.trans (le_max_left _ _)
      one_le_C₀ := κ.one_le_C₀
      one_le_C := κ.one_le_C
      one_le_M := κ.one_le_M
      one_le_Cp := κ.one_le_Cp }
  refine ⟨κ', hKκ, hTκ, fun b d hb hd P _ hP q hq => ?_⟩
  let q₀ : HP d m H κ.K b := ⟨q.init, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, q.wt⟩
  have hA : ∀ t < T, |(0 : ℝ)| ≤ A := fun t ht => by
    rw [abs_zero]; exact (abs_nonneg _).trans (hq.α_le t ht t le_rfl)
  have h0 := hyp b d hb hd P hP q₀ ⟨hq.init_le, hA, hA, hA, hA, hq.wt_le⟩
  have hTκ' : κ'.T = T := hTκ
  exact
    { init_le := h0.init_le
      α_le := fun t ht τ hτ => (hq.α_le t (hTκ' ▸ ht) τ hτ).trans (le_max_right _ _)
      β_le := fun t ht τ hτ => (hq.β_le t (hTκ' ▸ ht) τ hτ).trans (le_max_right _ _)
      γ_le := fun t ht τ hτ => (hq.γ_le t (hTκ' ▸ ht) τ hτ).trans (le_max_right _ _)
      wt_le := fun k t ht s => (hq.wt_le k t (hTκ' ▸ ht) s).trans (le_max_right _ _)
      grad_smooth := fun _ => h0.grad_smooth
      grad_le := fun _ _ => h0.grad_le
      score_smooth := h0.score_smooth
      score_le := h0.score_le
      score_bdd := h0.score_bdd
      dir_int := h0.dir_int
      dir_mom := h0.dir_mom
      op_int := h0.op_int
      op_mom := h0.op_mom }

/-- The problem instance built from training settings. -/
noncomputable def netHistInst (κ : Const) {m H b d : ℕ} (hb : 2 ≤ b) (P : Measure (Smp d)) [IsProbabilityMeasure P]
    (q : HistHP d m H κ.K b) (hyp : LHyp (netHist q) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) : LInst.{0} κ where
  b := b
  two_le_b := hb
  Z := Smp d
  Θ := Par d m H
  E := Rd m H
  P := P
  S := netHist q
  hyp := hyp

theorem tanh_network_history (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        ∀ h : ℕ, 1 ≤ h → h ≤ b →
          ReadErr ((netHist q).toCV T) P ((netHist q).dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netHist q).toCV T).s2 P →
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadCov ((netHist q).toCV T) P ((netHist q).dfold T) h z α η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := Reading.readErr_linst.{0} κ hε
    exact ⟨C, fun b d hb hd P _ hP q hq h hh1 hh2 => hC (netHistInst κ hb P q (hyp b d hb hd P hP q hq)) h hh1 hh2⟩
  · obtain ⟨N, hN⟩ := Reading.readCov_linst.{0} κ hσ hz hτ hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netHistInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) h ((le_max_left _ _).trans hb) hh1 hh2 hs

end CVNet
