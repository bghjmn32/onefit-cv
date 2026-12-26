import CVNet.NetData
import CVNet.Nondeg.SmallStepTraj
import CVNet.Nondeg.PredictionFixed
/-! # Training with small steps: deviation of the predictions -/

open MeasureTheory Finset

namespace CVNet

theorem nd_prob_diff_mean (m H : ℕ) (C₁ : ℝ) (hC₁ : 0 < C₁) {V : ℝ} (hV : 0 ≤ V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ θ θ' : Par d m H,
      ‖θ.snd‖ ≤ V → ‖θ'.snd‖ ≤ V →
        ∫ z : Smp d, |prob1 (netOut (rdL d m H z.1 θ)) - prob1 (netOut (rdL d m H z.1 θ'))| ∂P ≤ C * ‖θ - θ'‖ := by
  obtain ⟨L, hL, hlip⟩ := nd_netOut_lip m H hV
  obtain ⟨Cd, hCd1, hCd⟩ := subG_dir m H C₁ hC₁ 1
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd1
  refine ⟨L * Cd, mul_nonneg hL hCd0, fun d P _ hP θ θ' h1 h2 => ?_⟩
  have hBM := (nd_bm_prob_fix (d := d) θ).sub (nd_bm_prob_fix θ')
  obtain ⟨hi, hm⟩ := hCd d P hP (θ - θ')
  simp only [pow_one] at hi hm
  have hpt : ∀ z : Smp d, |prob1 (netOut (rdL d m H z.1 θ)) - prob1 (netOut (rdL d m H z.1 θ'))|
      ≤ L * ‖rdL d m H z.1 (θ - θ')‖ := by
    intro z
    refine (nd_prob1_lip _ _).trans ?_
    rw [map_sub]
    exact hlip _ _ h1 h2
  refine (integral_mono hBM.abs.integrable (hi.const_mul L) hpt).trans ?_
  rw [integral_const_mul]
  calc L * ∫ z : Smp d, ‖rdL d m H z.1 (θ - θ')‖ ∂P ≤ L * (Cd * ‖θ - θ'‖) := mul_le_mul_of_nonneg_left hm hL
    _ = L * Cd * ‖θ - θ'‖ := by ring

theorem nd_dev_x (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
      ∀ (q : HP d m H K b) (η : ℝ), 0 ≤ η → η ≤ 1 → q.SmallStep T A C₀ η → ∀ (k : Fin K) (x : Pt K b → Smp d),
        ∫ z : Smp d, |prob1 (netOut (rdL d m H z.1 ((netSpec q).par x k ∅ T))) - initProb q k z.1| ∂P
          ≤ η * C * (1 + nd_Xt d m H x) := by
  obtain ⟨Q, hQ, htraj⟩ := nd_traj_small m H hA hC₀.le T
  obtain ⟨C, hC, hdiff⟩ := nd_prob_diff_mean m H C₁ hC₁ (V := C₀ + Q) (by linarith)
  refine ⟨C * Q, mul_nonneg hC hQ, fun K b d hK hb P _ hP q η hη hη1 hq k x => ?_⟩
  obtain ⟨⟨i1, -⟩, i3, -⟩ := htraj d K b q η hK hb hη hη1 hq x k ∅
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (netSpec q).par x k ∅ T := ⟨_, rfl⟩
  have h1 : ‖(q.init k).snd‖ ≤ C₀ := (WithLp.norm_snd_le _ (q.init k)).trans (hq.init_le k)
  have i1' : ‖θ.snd - (q.init k).snd‖ ≤ η * Q := by rw [hθ]; exact i1
  have i3' : ‖θ - q.init k‖ ≤ η * (Q * (1 + nd_Xt d m H x)) := by rw [hθ]; exact i3
  have h2 : ‖θ.snd‖ ≤ C₀ + Q := by
    have h3 : ‖θ.snd‖ ≤ ‖θ.snd - (q.init k).snd‖ + ‖(q.init k).snd‖ := by
      simpa using norm_add_le (θ.snd - (q.init k).snd) (q.init k).snd
    have h4 : η * Q ≤ Q := mul_le_of_le_one_left hQ hη1
    linarith
  rw [← hθ]
  refine (hdiff d P hP θ (q.init k) h2 (by linarith)).trans ?_
  refine (mul_le_mul_of_nonneg_left i3' hC).trans (le_of_eq ?_)
  ring

end CVNet
