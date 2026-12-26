import CVNet.Nondeg.GradientUpper
import CVNet.Nondeg.GradientBound
/-! # Trajectory bounds for training with small steps -/

open MeasureTheory Finset

namespace CVNet

section
variable {d m H K b : ℕ}

/-- Small-step settings: no decay, bounded momentum and sample weights, step sizes at most `η`. -/
structure HP.SmallStep (q : HP d m H K b) (T : ℕ) (A C₀ η : ℝ) : Prop where
  init_le : ∀ k, ‖q.init k‖ ≤ C₀
  keep_eq : ∀ t < T, q.keep t = 1
  mom_le : ∀ t < T, |q.mom t| ≤ A
  lr_le : ∀ t < T, |q.lr t| ≤ η
  ext_le : ∀ t < T, |q.ext t| ≤ η
  wt_le : ∀ k, ∀ t < T, ∀ s, |q.wt k t s| ≤ A

theorem nd_step_small {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ₀ θ μ g : W} {mo lr ex A η a a' c : ℝ}
    (hη : 0 ≤ η) (hmo : |mo| ≤ A) (hlr : |lr| ≤ η) (hex : |ex| ≤ η) (hθ : ‖θ - θ₀‖ ≤ η * a) (hμ : ‖μ‖ ≤ a')
    (hg : ‖g‖ ≤ c) :
    ‖mo • μ + g‖ ≤ A * a' + c ∧ ‖(θ - lr • (mo • μ + g) - ex • g) - θ₀‖ ≤ η * (a + A * a' + 2 * c) := by
  have h1 : ‖mo • μ + g‖ ≤ A * a' + c := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hg)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hmo hμ (norm_nonneg _) ((abs_nonneg _).trans hmo)
  refine ⟨h1, ?_⟩
  have e : (θ - lr • (mo • μ + g) - ex • g) - θ₀ = (θ - θ₀) - lr • (mo • μ + g) - ex • g := by abel
  rw [e]
  have h2 : ‖lr • (mo • μ + g)‖ ≤ η * (A * a' + c) := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hlr h1 (norm_nonneg _) hη
  have h3 : ‖ex • g‖ ≤ η * c := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hex hg (norm_nonneg _) hη
  calc ‖(θ - θ₀) - lr • (mo • μ + g) - ex • g‖ ≤ ‖(θ - θ₀) - lr • (mo • μ + g)‖ + ‖ex • g‖ := norm_sub_le _ _
    _ ≤ (‖θ - θ₀‖ + ‖lr • (mo • μ + g)‖) + ‖ex • g‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ η * (a + A * a' + 2 * c) := by linarith

end

theorem nd_traj_small (m H : ℕ) {A C₀ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) : ∀ t : ℕ, ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ (d K b : ℕ) (q : HP d m H K b) (η : ℝ), 2 ≤ K → 1 ≤ b → 0 ≤ η → η ≤ 1 → q.SmallStep t A C₀ η →
      ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)),
        (‖((netSpec q).run x k B t).1.snd - (q.init k).snd‖ ≤ η * Q ∧ ‖((netSpec q).run x k B t).2.snd‖ ≤ Q) ∧
        ‖((netSpec q).run x k B t).1 - q.init k‖ ≤ η * (Q * (1 + nd_Xt d m H x)) ∧
          ‖((netSpec q).run x k B t).2‖ ≤ Q * (1 + nd_Xt d m H x)
  | 0 => by
    refine ⟨0, le_rfl, fun d K b q η _ _ _ _ _ x k B => ?_⟩
    have h1 : ((netSpec q).run x k B 0).1 = q.init k := rfl
    have h2 : ((netSpec q).run x k B 0).2 = 0 := rfl
    rw [h1, h2]
    simp
  | t + 1 => by
    obtain ⟨Q, hQ, ih⟩ := nd_traj_small m H hA hC₀ t
    obtain ⟨G, hG, hg⟩ := nd_netGrad_bdd m H (V := C₀ + Q) (by linarith)
    have hAG : 0 ≤ A * G := mul_nonneg hA hG
    refine ⟨Q + A * Q + 2 * (A * G), by positivity, fun d K b q η hK hb hη hη1 hq x k B => ?_⟩
    have hq' : q.SmallStep t A C₀ η :=
      ⟨hq.init_le, fun s hs => hq.keep_eq s (by omega), fun s hs => hq.mom_le s (by omega),
        fun s hs => hq.lr_le s (by omega), fun s hs => hq.ext_le s (by omega), fun k s hs => hq.wt_le k s (by omega)⟩
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih d K b q η hK hb hη hη1 hq' x k B
    have hX := nd_Xt_nonneg (m := m) (H := H) x
    set θ := ((netSpec q).run x k B t).1 with hθ
    set μ := ((netSpec q).run x k B t).2 with hμ
    have hV : ‖θ.snd‖ ≤ C₀ + Q := by
      have h1 : ‖(q.init k).snd‖ ≤ C₀ := (WithLp.norm_snd_le _ (q.init k)).trans (hq.init_le k)
      have h2 : ‖θ.snd‖ ≤ ‖θ.snd - (q.init k).snd‖ + ‖(q.init k).snd‖ := by
        simpa using norm_add_le (θ.snd - (q.init k).snd) (q.init k).snd
      have h3 : η * Q ≤ Q := mul_le_of_le_one_left hQ hη1
      linarith
    have hwt : ∀ s, |q.wt k t s| ≤ A := fun s => hq.wt_le k t (Nat.lt_succ_self t) s
    have g1 := nd_gsum_small_snd q hK hb hA hG hg x k B t hwt θ hV
    have g2 := nd_gsum_small_op q hK hb hA hG hg x k B t hwt θ hV
    set g := (netSpec q).gsum x k B t θ with hgdef
    have r1 : ((netSpec q).run x k B (t + 1)).1
        = θ - q.lr t • (q.mom t • μ + g) - q.ext t • g := by
      show q.keep t • θ - q.lr t • (q.mom t • μ + g) - q.ext t • g = _
      rw [hq.keep_eq t (Nat.lt_succ_self t), one_smul]
    have r2 : ((netSpec q).run x k B (t + 1)).2 = q.mom t • μ + g := rfl
    have hmo := hq.mom_le t (Nat.lt_succ_self t)
    have hlr := hq.lr_le t (Nat.lt_succ_self t)
    have hex := hq.ext_le t (Nat.lt_succ_self t)
    obtain ⟨s1, s2⟩ := nd_step_small hη hmo hlr hex i1 i2 g1
    obtain ⟨w1, w2⟩ := nd_step_small hη hmo hlr hex i3 i4 g2
    rw [r1, r2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show ‖(θ.snd - q.lr t • (q.mom t • μ.snd + g.snd) - q.ext t • g.snd) - (q.init k).snd‖ ≤ _
      exact s2
    · show ‖q.mom t • μ.snd + g.snd‖ ≤ _
      linarith
    · refine w2.trans (mul_le_mul_of_nonneg_left ?_ hη)
      nlinarith [mul_nonneg hAG hX]
    · refine w1.trans ?_
      nlinarith [mul_nonneg hAG hX, mul_nonneg hQ hX, mul_nonneg hA hQ, mul_nonneg (mul_nonneg hA hQ) hX]

end CVNet
