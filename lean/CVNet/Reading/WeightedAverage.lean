import CVNet.Group.Orders
/-! # Weighted averages preserve bounds in the sense of `Dom` -/

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace CVNet
universe u v w
variable {κ : Const} {ι : Inst.{u} κ → Type v}

theorem Dom.wavg {F : Inst.{u} κ → Type w} [∀ I, Fintype (F I)] {a : ℝ}
    {X : (I : Inst.{u} κ) → ι I → F I → I.Ω → ℝ}
    (h : Dom (ι := fun I => ι I × F I) (fun I q => X I q.1 q.2) a)
    (ω : (I : Inst.{u} κ) → ι I → F I → ℝ) (h0 : ∀ I i f, 0 ≤ ω I i f) (h1 : ∀ I i, ∑ f, ω I i f ≤ 1) :
    Dom (fun I i x => ∑ f, ω I i f * |X I i f x|) a := by
  refine Dom.of_large 1 fun p => ⟨p + 1, by omega, by omega, ?_⟩
  obtain ⟨C, hC⟩ := h (p + 1) 1 one_pos
  refine ⟨C, fun I i => ?_⟩
  choose W hW hb hI using fun f => hC I (i, f)
  set θ : F I → ℝ≥0∞ := fun f => ENNReal.ofReal (ω I i f) with hθ
  have hθ1 : ∑ f, θ f ≤ 1 := by
    rw [hθ, ← ENNReal.ofReal_sum_of_nonneg fun f _ => h0 I i f]
    exact ENNReal.ofReal_le_one.2 (h1 I i)
  refine ⟨fun x => ∑ f, θ f * W f x, ?_, fun x => ?_, ?_⟩
  · exact Finset.measurable_fun_sum _ fun f _ => (hW f).const_mul _
  · have h2 : 0 ≤ ∑ f, ω I i f * |X I i f x| := sum_nonneg fun f _ => mul_nonneg (h0 I i f) (abs_nonneg _)
    rw [abs_of_nonneg h2, ENNReal.ofReal_sum_of_nonneg fun f _ => mul_nonneg (h0 I i f) (abs_nonneg _)]
    refine sum_le_sum fun f _ => ?_
    rw [ENNReal.ofReal_mul (h0 I i f)]
    exact mul_le_mul_right (hb f x) _
  ·
    have hJ : ∀ x, (∑ f, θ f * W f x) ^ (p + 1) ≤ ∑ f, θ f * W f x ^ (p + 1) := by
      intro x
      have h3 := ENNReal.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (Option (F I)))
        (fun o => o.elim (1 - ∑ f, θ f) θ) (fun o => o.elim 0 fun f => W f x) (by
          rw [Fintype.sum_option]
          exact tsub_add_cancel_of_le hθ1) (p := ((p + 1 : ℕ) : ℝ)) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) p])
      rw [Fintype.sum_option, Fintype.sum_option] at h3
      simp only [Option.elim_none, Option.elim_some, mul_zero, zero_add, ENNReal.rpow_natCast] at h3
      rw [zero_pow (by omega), mul_zero, zero_add] at h3
      exact h3
    calc ∫⁻ x, (∑ f, θ f * W f x) ^ (p + 1) ∂I.law
        ≤ ∫⁻ x, ∑ f, θ f * W f x ^ (p + 1) ∂I.law := lintegral_mono hJ
      _ = ∑ f, θ f * ∫⁻ x, W f x ^ (p + 1) ∂I.law := by
          rw [lintegral_finsetSum _ fun f _ => ((hW f).pow_const _).const_mul _]
          exact sum_congr rfl fun f _ => lintegral_const_mul _ ((hW f).pow_const _)
      _ ≤ ∑ f, θ f * (C * ENNReal.ofReal (I.n ^ (1 + ((p + 1 : ℕ) : ℝ) * a))) :=
          sum_le_sum fun f _ => mul_le_mul_right (hI f) _
      _ = (∑ f, θ f) * (C * ENNReal.ofReal (I.n ^ (1 + ((p + 1 : ℕ) : ℝ) * a))) := (sum_mul _ _ _).symm
      _ ≤ 1 * (C * ENNReal.ofReal (I.n ^ (1 + ((p + 1 : ℕ) : ℝ) * a))) := mul_le_mul_left hθ1 _
      _ = _ := one_mul _

end CVNet
