import BB.ClassBB
import BB.Real
/-! # The asymptotic price in the black-box setting is exactly `√(1+μ_K)` -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

lemma pick_worst {ι : Type*} {A : Set ι} (hA : A.Nonempty) (p : ι → Prop) :
    ∃ q ∈ A, p q → ∀ q' ∈ A, p q' := by
  by_cases h : ∀ q' ∈ A, p q'
  · obtain ⟨q, hq⟩ := hA
    exact ⟨q, hq, fun _ => h⟩
  · push Not at h
    obtain ⟨q, hq, hn⟩ := h
    exact ⟨q, hq, fun hp => absurd hp hn⟩

lemma pick_best {ι : Type*} {A : Set ι} (hA : A.Nonempty) (p : ι → Prop) :
    ∃ q ∈ A, (∃ q' ∈ A, p q') → p q := by
  by_cases h : ∃ q' ∈ A, p q'
  · obtain ⟨q, hq, hp⟩ := h
    exact ⟨q, hq, fun _ => hp⟩
  · obtain ⟨q, hq⟩ := hA
    exact ⟨q, hq, fun h' => absurd h' h⟩

/-- An environment with real labels and real model outputs: `b m` points per fold, input space
`Fin (N m)`, evaluation loss `ev m : ℝ → ℝ → ℝ`. -/
abbrev realEnv (b N : ℕ → ℕ) (ev : ℕ → ℝ → ℝ → ℝ) (mev : ∀ m, Measurable (Function.uncurry (ev m))) : Env :=
  ⟨b, N, fun _ => ℝ, fun _ => ℝ, fun _ => inferInstance, fun _ => inferInstance, ev, mev⟩

/-- In this environment, on some sequence of problems in the class with `C_n/D_n → 0`, the
expected width of the method `M` is at least `√(1+μ_K)` times the textbook width (lower limit). -/
def LowerAt (K : ℕ) (b N : ℕ → ℕ) (ev : ℕ → ℝ → ℝ → ℝ) (mev : ∀ m, Measurable (Function.uncurry (ev m))) (α : ℝ)
    (M : BBMethod K (realEnv b N ev mev)) : Prop :=
  ∃ A P, BBClass K (realEnv b N ev mev) A P ∧
    Tendsto (fun m => Cn K (b m) (lossOf (A m) (ev m)) (P m)
      / Dn K (b m) (lossOf (A m) (ev m)) (P m)) atTop (𝓝 0) ∧
    ∀ lam < √(1 + muLim K), ∀ᶠ m in atTop, ENNReal.ofReal
      (lam * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (lossOf (A m) (ev m)) (P m)))
        < bbWidth (A m) (P m) (M.law m) (M.region m)

/-- From finite-sample lower bounds on layers to an asymptotic lower bound: if every layer
provides an easy and a hard family that meet the requirements, together with their finite-sample
lower bound, with parameters `c* → μ_K`, `ρ → 0`, `J → ∞`, then for every black-box method that
is asymptotically valid on the class there is a sequence of easy members on which its width is
`√(1+μ_K)` times the textbook width. -/
theorem lower_of_packs {K : ℕ} (hK : 2 ≤ K) {b N : ℕ → ℕ} (hb : Tendsto b atTop atTop) (hb2 : ∀ m, 2 ≤ b m)
    {ev : ℕ → ℝ → ℝ → ℝ} (mev : ∀ m, Measurable (Function.uncurry (ev m))) {cs ρ σ : ℕ → ℝ} {J : ℕ → ℕ}
    (hcs0 : ∀ m, 0 ≤ cs m) (cslim : Tendsto cs atTop (𝓝 (muLim K))) (hρ : ∀ m, 0 < ρ m)
    (hρ13 : ∀ m, ρ m ≤ 1 / 3) (ρlim : Tendsto ρ atTop (𝓝 0)) (hJ : Tendsto J atTop atTop)
    (hσ : ∀ m, 0 < σ m) {Easy Hard : ∀ m, Set (BBRule (Fin (N m)) ℝ ℝ × Measure (Fin (N m) × ℝ))}
    (ne₀ : ∀ m, (Easy m).Nonempty) (ne₁ : ∀ m, (Hard m).Nonempty)
    (L₀ : ∀ m, ∀ Q ∈ Easy m, Lvl K (b m) (ev m) (σ m) 0 (ρ m) (J m) Q)
    (L₁ : ∀ m, ∀ Q ∈ Hard m, Lvl K (b m) (ev m) (σ m) (cs m) (ρ m) (J m) Q)
    (low : ∀ m, ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (C : Set ((ObsSpace K (b m) (Fin (N m)) ℝ ℝ × 𝒰) × ℝ)) (β : ℝ), MeasurableSet C → 0 < β → β + 3 * ρ m < 1 →
      (∀ Q ∈ Hard m, ENNReal.ofReal (1 - β) ≤ bbCover Q.1 (ev m) Q.2 ν C) →
      ∃ Q ∈ Easy m, ENNReal.ofReal (σ m * (2 * ((√(1 + cs m) - ρ m) * √(1 / ((K : ℝ) * b m)))
        * zq ((β + 3 * ρ m) / 2))) ≤ bbWidth Q.1 Q.2 ν C)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : BBMethod K (realEnv b N ev mev)) (hV : M.Valid α) :
    LowerAt K b N ev mev α M := by
  have hμ := muLim_pos hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : ∀ m, (0 : ℝ) < b m := fun m => by exact_mod_cast (by have := hb2 m; omega : 0 < b m)
  have inv : ∀ c : ℝ, Tendsto (fun m : ℕ => 1 / ((m : ℝ) + c)) atTop (𝓝 0) := fun c => by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have clsE : ∀ Q : ∀ m, BBRule (Fin (N m)) ℝ ℝ × Measure (Fin (N m) × ℝ),
      (∀ m, Q m ∈ Easy m) → BBClass K (realEnv b N ev mev) (fun m => (Q m).1) (fun m => (Q m).2) := fun Q hQ =>
    ⟨fun m => (L₀ m _ (hQ m)).reg, inClass_of_lvl (by omega) mev hb hb2 hσ (c := fun _ => 0)
      (fun _ => le_rfl) ρlim hρ13 hJ (fun m => L₀ m _ (hQ m))⟩
  have clsH : ∀ Q : ∀ m, BBRule (Fin (N m)) ℝ ℝ × Measure (Fin (N m) × ℝ),
      (∀ m, Q m ∈ Hard m) → BBClass K (realEnv b N ev mev) (fun m => (Q m).1) (fun m => (Q m).2) := fun Q hQ =>
    ⟨fun m => (L₁ m _ (hQ m)).reg, inClass_of_lvl (by omega) mev hb hb2 hσ (c := cs)
      hcs0 ρlim hρ13 hJ (fun m => L₁ m _ (hQ m))⟩
  have cov : ∀ e : ℝ, 0 < e → ∀ᶠ m in atTop, ∀ Q ∈ Hard m, ENNReal.ofReal (1 - α - e)
      ≤ bbCover Q.1 (ev m) Q.2 (M.law m) (M.region m) := fun e he => by
    choose Q hQ hQ' using fun m => pick_worst (ne₁ m) fun Q => ENNReal.ofReal (1 - α - e)
      ≤ bbCover Q.1 (ev m) Q.2 (M.law m) (M.region m)
    filter_upwards [hV _ _ (clsH Q hQ) e he] with m hm
    exact hQ' m hm
  obtain ⟨k, hk, hkp⟩ := diagonal (p := fun m k => ∀ Q ∈ Hard m, ENNReal.ofReal (1 - α - 1 / ((k : ℝ) + 1))
    ≤ bbCover Q.1 (ev m) Q.2 (M.law m) (M.region m)) fun k => cov _ (by positivity)
  let β : ℕ → ℝ := fun m => α + 1 / ((k m : ℝ) + 1)
  have βlim : Tendsto β atTop (𝓝 α) := by
    have h1 : Tendsto (fun m : ℕ => α + 1 / ((k m : ℝ) + 1)) atTop (𝓝 (α + 0)) :=
      ((inv 1).comp hk).const_add α
    rw [add_zero] at h1
    exact h1
  have β3 : Tendsto (fun m => β m + 3 * ρ m) atTop (𝓝 α) := by
    simpa using βlim.add (ρlim.const_mul 3)
  let W : ℕ → ℝ := fun m =>
    σ m * (2 * ((√(1 + cs m) - ρ m) * √(1 / ((K : ℝ) * b m))) * zq ((β m + 3 * ρ m) / 2))
  have ex : ∀ᶠ m in atTop, ∃ Q ∈ Easy m, ENNReal.ofReal (W m)
      ≤ bbWidth Q.1 Q.2 (M.law m) (M.region m) := by
    filter_upwards [hkp, β3.eventually (gt_mem_nhds hα1)] with m h1 h2
    refine low m (M.seed m) (M.law m) (M.region m) (β m) (M.meas m) ?_ h2 fun Q hQ => ?_
    · show 0 < α + 1 / ((k m : ℝ) + 1); positivity
    · have h3 := h1 Q hQ
      rwa [sub_sub] at h3
  choose Q hQ hQw using fun m => pick_best (ne₀ m) fun Q => ENNReal.ofReal (W m)
    ≤ bbWidth Q.1 Q.2 (M.law m) (M.region m)
  have hσ2 : ∀ m, 0 < σ m ^ 2 := fun m => by have := hσ m; positivity
  refine ⟨fun m => (Q m).1, fun m => (Q m).2, clsE Q hQ, ?_, fun lam hlam => ?_⟩
  · -- `C/D → 0`
    refine squeeze_zero_norm (fun m => ?_)
      (by simpa using ρlim.const_mul (3 / 2) : Tendsto (fun m => 3 / 2 * ρ m) atTop (𝓝 0))
    have hD := (abs_le.1 (L₀ m _ (hQ m)).D).1
    have hC := (L₀ m _ (hQ m)).C
    have h1 := mul_le_mul_of_nonneg_right (hρ13 m) (hσ2 m).le
    have hs := hσ2 m
    rw [zero_mul, sub_zero] at hC
    show ‖Cn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2 / Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2‖ ≤ _
    have hD' : 2 / 3 * σ m ^ 2 ≤ Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2 := by linarith
    have hDpos : 0 < Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2 := lt_of_lt_of_le (by positivity) hD'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
    calc _ ≤ ρ m * σ m ^ 2 := hC
      _ = 3 / 2 * ρ m * (2 / 3 * σ m ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD' (by have := hρ m; positivity)
  ·
    set Λ := √(1 + muLim K) with hΛ
    have hΛ0 : 0 < Λ := Real.sqrt_pos.2 (by linarith)
    set l := max lam 0 with hl
    have hl0 : 0 ≤ l := le_max_right _ _
    have hlΛ : l < Λ := max_lt hlam hΛ0
    have Flim : Tendsto (fun m => (√(1 + cs m) - ρ m) * zq ((β m + 3 * ρ m) / 2)) atTop
        (𝓝 (Λ * zq (α / 2))) := by
      have h1 : Tendsto (fun m => √(1 + cs m)) atTop (𝓝 Λ) :=
        (Real.continuous_sqrt.tendsto _).comp (cslim.const_add 1)
      have h2 : Tendsto (fun m => zq ((β m + 3 * ρ m) / 2)) atTop (𝓝 (zq (α / 2))) :=
        (zq_continuousAt (by linarith) (by linarith)).tendsto.comp (β3.div_const 2)
      simpa using (h1.sub ρlim).mul h2
    have Glim : Tendsto (fun m => l * zq (α / 2) * √(1 + ρ m)) atTop (𝓝 (l * zq (α / 2))) := by
      have h1 : Tendsto (fun m => √(1 + ρ m)) atTop (𝓝 √(1 + 0)) :=
        (Real.continuous_sqrt.tendsto _).comp (ρlim.const_add 1)
      simpa using h1.const_mul (l * zq (α / 2))
    filter_upwards [ex, Glim.eventually_lt Flim (mul_lt_mul_of_pos_right hlΛ hz)] with m h1 h2
    refine lt_of_lt_of_le ?_ (hQw m h1)
    have hn : 0 < (K : ℝ) * b m := mul_pos hK' (hb' m)
    have hr : 0 < √(1 / ((K : ℝ) * b m)) := Real.sqrt_pos.2 (by positivity)
    have hD := (abs_le.1 (L₀ m _ (hQ m)).D).2
    have hD' : Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2 ≤ (1 + ρ m) * σ m ^ 2 := by linarith
    have hG0 : 0 ≤ l * zq (α / 2) * √(1 + ρ m) := by positivity
    have pl : plainWidth ((K : ℝ) * b m) α (Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2)
        ≤ 2 * zq (α / 2) * (√(1 + ρ m) * σ m * √(1 / ((K : ℝ) * b m))) := by
      unfold plainWidth
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ √((1 + ρ m) * σ m ^ 2 / ((K : ℝ) * b m)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hD' hn.le)
        _ = _ := by
            rw [show (1 + ρ m) * σ m ^ 2 / ((K : ℝ) * b m)
                = (1 + ρ m) * (σ m ^ 2 * (1 / ((K : ℝ) * b m))) by ring,
              Real.sqrt_mul (by linarith [hρ m]), Real.sqrt_mul (hσ2 m).le, Real.sqrt_sq (hσ m).le,
              mul_assoc]
    have pl0 : 0 ≤ plainWidth ((K : ℝ) * b m) α (Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2) := by
      unfold plainWidth; positivity
    have hs : 0 < σ m * (2 * √(1 / ((K : ℝ) * b m))) := mul_pos (hσ m) (by positivity)
    have hWe : W m = σ m * (2 * √(1 / ((K : ℝ) * b m)))
        * ((√(1 + cs m) - ρ m) * zq ((β m + 3 * ρ m) / 2)) := by
      show σ m * (2 * ((√(1 + cs m) - ρ m) * √(1 / ((K : ℝ) * b m))) * zq ((β m + 3 * ρ m) / 2)) = _
      ring
    have hW0 : 0 < W m := by rw [hWe]; exact mul_pos hs (hG0.trans_lt h2)
    refine (ENNReal.ofReal_lt_ofReal_iff hW0).2 ?_
    calc lam * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2)
        ≤ l * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (lossOf (Q m).1 (ev m)) (Q m).2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) pl0
      _ ≤ l * (2 * zq (α / 2) * (√(1 + ρ m) * σ m * √(1 / ((K : ℝ) * b m)))) :=
          mul_le_mul_of_nonneg_left pl hl0
      _ = σ m * (2 * √(1 / ((K : ℝ) * b m))) * (l * zq (α / 2) * √(1 + ρ m)) := by ring
      _ < σ m * (2 * √(1 / ((K : ℝ) * b m))) * ((√(1 + cs m) - ρ m) * zq ((β m + 3 * ρ m) / 2)) :=
          mul_lt_mul_of_pos_left h2 hs
      _ = W m := hWe.symm

/-- The sequence of accuracies: `c*_m = μ_{K,b}(1 - 1/(m+2))`, `ρ_m = 1/(m+3)`. -/
noncomputable def csq (K b m : ℕ) : ℝ := mu K b * (1 - 1 / ((m : ℝ) + 2))
noncomputable def rhq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 3)

lemma rhq_pos (m : ℕ) : 0 < rhq m := by unfold rhq; positivity
lemma rhq_le (m : ℕ) : rhq m ≤ 1 / 3 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])

lemma one_div_add_tendsto (c : ℝ) : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + c)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

lemma rhq_tendsto : Tendsto rhq atTop (𝓝 0) := one_div_add_tendsto 3

lemma csq_mem {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (m : ℕ) : 0 < csq K b m ∧ csq K b m < mu K b := by
  have hμ := mu_pos hK hb
  have h1 : 0 < 1 / ((m : ℝ) + 2) := by positivity
  have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  unfold csq
  constructor
  · exact mul_pos hμ (by linarith)
  · nlinarith

lemma csq_tendsto {K : ℕ} (hK : 2 ≤ K) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun m => csq K (b m) m) atTop (𝓝 (muLim K)) := by
  have h1 := ((mu_tendsto hK).comp hb).mul ((one_div_add_tendsto 2).const_sub 1)
  rw [sub_zero, mul_one] at h1
  exact h1

theorem bb_lower (K : ℕ) (hK : 2 ≤ K) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hb2 : ∀ m, 2 ≤ b m) :
    ∃ (N : ℕ → ℕ) (ev : ℕ → ℝ → ℝ → ℝ) (mev : ∀ m, Measurable (Function.uncurry (ev m))),
      (∀ m o y, ev m o y ∈ Icc (0 : ℝ) 1) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ M : BBMethod K (realEnv b N ev mev), M.Valid α → LowerAt K b N ev mev α M := by
  have hb1 : ∀ m, 1 ≤ b m := fun m => by have := hb2 m; omega
  choose N ev σ Easy Hard mev ev01 hσ ne₀ ne₁ L₀ L₁ low using fun m : ℕ =>
    level_pack_real.{0} K (b m) hK (hb1 m) (csq_mem hK (hb1 m) m).1 (csq_mem hK (hb1 m) m).2 (rhq_pos m)
      (by linarith [rhq_le m]) m
  exact ⟨N, ev, mev, ev01, fun α hα hα1 M hV => lower_of_packs hK hb hb2 mev (fun m => (csq_mem hK (hb1 m) m).1.le)
    (csq_tendsto hK hb) rhq_pos rhq_le rhq_tendsto tendsto_id hσ ne₀ ne₁ L₀ L₁ low hα hα1 M hV⟩

theorem exact_of_lower {K : ℕ} (hK : 2 ≤ K) {b N : ℕ → ℕ} {ev : ℕ → ℝ → ℝ → ℝ}
    {mev : ∀ m, Measurable (Function.uncurry (ev m))} {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (low : ∀ M : BBMethod K (realEnv b N ev mev), M.Valid α → LowerAt K b N ev mev α M) :
    IsLeast {lam : ℝ | ∃ M : BBMethod K (realEnv b N ev mev), M.Valid α ∧ M.CostLe α lam} √(1 + muLim K) ∧
    IsLeast {lam : ℝ | ∃ M : BBMethod K (realEnv b N ev mev), M.Valid α ∧ M.CostLeEasy α lam}
      √(1 + muLim K) := by
  have up := widened_bb hK (realEnv b N ev mev) hα hα1
  have lo : ∀ (M : BBMethod K (realEnv b N ev mev)) (lam : ℝ), M.Valid α → M.CostLeEasy α lam →
      √(1 + muLim K) ≤ lam := by
    intro M lam hV hC
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨A, P, hc, h0, h1⟩ := low M hV
    obtain ⟨m, h2, h3⟩ := ((h1 (lam + (√(1 + muLim K) - lam) / 2) (by linarith)).and
      (hC A P hc h0 ((√(1 + muLim K) - lam) / 2) (by linarith))).exists
    exact absurd h3 (not_le.2 h2)
  exact ⟨⟨⟨_, up.1, up.2⟩, fun lam ⟨M, hV, hC⟩ => lo M lam hV hC.easy⟩,
    ⟨⟨_, up.1, up.2.easy⟩, fun lam ⟨M, hV, hC⟩ => lo M lam hV hC⟩⟩

theorem blackbox_exact (K : ℕ) (hK : 2 ≤ K) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hb2 : ∀ m, 2 ≤ b m) :
    ∃ (N : ℕ → ℕ) (ev : ℕ → ℝ → ℝ → ℝ) (mev : ∀ m, Measurable (Function.uncurry (ev m))),
      (∀ m o y, ev m o y ∈ Icc (0 : ℝ) 1) ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        IsLeast {lam : ℝ | ∃ M : BBMethod K (realEnv b N ev mev), M.Valid α ∧ M.CostLe α lam}
          √(1 + muLim K) ∧
        IsLeast {lam : ℝ | ∃ M : BBMethod K (realEnv b N ev mev), M.Valid α ∧ M.CostLeEasy α lam}
          √(1 + muLim K) := by
  obtain ⟨N, ev, mev, ev01, low⟩ := bb_lower K hK b hb hb2
  exact ⟨N, ev, mev, ev01, fun α hα hα1 => exact_of_lower hK hα hα1 (low α hα hα1)⟩

end PriceOfTable.BB
