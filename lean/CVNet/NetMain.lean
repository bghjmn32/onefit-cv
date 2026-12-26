import CVNet.NetData
import CVNet.NetSmooth
/-! # The main theorems for `tanh` networks -/

open MeasureTheory Finset

namespace CVNet

theorem net_inst (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : Const, ∃ _hKκ : κ.K = K, κ.T = T ∧ κ.M = 1 ∧
      ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
          ∀ q : HP d m H κ.K b, q.Bdd T A C₀ →
            GDHyp (netSpec q) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp := by
  classical
  choose Cd hCd1 hCd using fun q => subG_dir m H C₁ hC₁ q
  choose Co hCo1 hCo using fun q => subG_op m H C₀ C₁ hC₀ hC₁ q
  obtain ⟨Cg, cg, hCg1, hCg⟩ := netGrad_le m H
  obtain ⟨Cs, cs, hCs1, hCs⟩ := netScore_le m H
  have mono : ∀ {C C' : ℝ} {c c' : ℕ} (r : ℝ), 1 ≤ C → C ≤ C' → c ≤ c' → 0 ≤ r →
      C * (1 + r) ^ c ≤ C' * (1 + r) ^ c' := by
    intro C C' c c' r hC hCC hcc hr
    exact mul_le_mul hCC (pow_le_pow_right₀ (by linarith) hcc) (by positivity) (by linarith)
  let κ : Const :=
    { K := K
      T := T
      c := max cg cs
      A := max A 1
      C₀ := max C₀ 1
      C := max Cg Cs
      M := 1
      Cp := fun q => max (Cd q) (Co q)
      two_le_K := hK
      one_le_A := le_max_right _ _
      one_le_C₀ := le_max_right _ _
      one_le_C := hCg1.trans (le_max_left _ _)
      one_le_M := le_rfl
      one_le_Cp := fun q => (hCd1 q).trans (le_max_left _ _) }
  refine ⟨κ, rfl, rfl, rfl, fun b d hb hd P _ hP q hq => ?_⟩
  exact
    { init_le := fun k => (hq.init_le k).trans (le_max_left _ _)
      keep_le := fun t ht => (hq.keep_le t ht).trans (le_max_left _ _)
      mom_le := fun t ht => (hq.mom_le t ht).trans (le_max_left _ _)
      lr_le := fun t ht => (hq.lr_le t ht).trans (le_max_left _ _)
      ext_le := fun t ht => (hq.ext_le t ht).trans (le_max_left _ _)
      wt_le := fun k t ht s => (hq.wt_le k t ht s).trans (le_max_left _ _)
      grad_smooth := fun z => netGrad_smooth m H z.2
      grad_le := fun z e i hi => (hCg z.2 e i hi).trans
        (mono ‖e‖ hCg1 (le_max_left _ _) (le_max_left _ _) (norm_nonneg _))
      score_smooth := fun z => netScore_smooth m H z.2
      score_le := fun z e i hi => (hCs z.2 e i hi).trans
        (mono ‖e‖ hCs1 (le_max_right _ _) (le_max_right _ _) (norm_nonneg _))
      score_bdd := fun z e => brier_bdd z.2 (netOut e)
      dir_int := fun r ϑ => (hCd r d P hP ϑ).1
      dir_mom := fun r ϑ => ((hCd r d P hP ϑ).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      op_int := fun r => (hCo r K b d P (le_trans one_le_two hK) (le_trans one_le_two hb) hd hP).1
      op_mom := fun r => ((hCo r K b d P (le_trans one_le_two hK) (le_trans one_le_two hb) hd hP).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) }

/-- The problem instance built from training settings. -/
noncomputable def netInst (κ : Const) {m H b d : ℕ} (hb : 2 ≤ b) (P : Measure (Smp d)) [IsProbabilityMeasure P]
    (q : HP d m H κ.K b) (hyp : GDHyp (netSpec q) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) : Inst.{0} κ where
  b := b
  two_le_b := hb
  Z := Smp d
  Θ := Par d m H
  E := Rd m H
  P := P
  S := netSpec q
  hyp := hyp

theorem tanh_network (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HP d m H K b, q.Bdd T A C₀ →
        ∫ x, |((netSpec q).toCV T).Vhat x - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P
          ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netSpec q).toCV T).s2 P →
          |((netSpec q).toCV T).cover P z - (1 - α)| ≤ η) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netSpec q).toCV T).s2 P →
          ∀ (h : ℕ) (w : ℝ) (all : Bool), (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → |w - 1| ≤ 2 * h / b →
            |srcMean h (fun a => signMean fun e => (sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
                  ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatSign T h w all x a e)}) - (1 - α)| ≤ η) := by
  obtain ⟨κ, hKκ, hTκ, -, hyp⟩ := net_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨-, h2, h3⟩ := multistep_network.{0} κ
  obtain ⟨-, h4⟩ := trace_reading.{0} κ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz η hη => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC⟩ := h2 ε hε
    exact ⟨C, fun b d hb hd P _ hP q hq => hC (netInst κ hb P q (hyp b d hb hd P hP q hq))⟩
  · obtain ⟨N, hN⟩ := h3 σ hσ z α hz η hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) ((le_max_left _ _).trans hb) hs
  · obtain ⟨N, hN⟩ := h4 σ hσ z α hz τ hτ η hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs h w all hh1 hh2 hw => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) h w all ((le_max_left _ _).trans hb) hh1 hh2 hw hs

end CVNet
