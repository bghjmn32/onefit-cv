import PubRecord.MixLower
import PubRecord.Own
/-! # Public records with an arbitrary correlation of the losses -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- Puts the two blocks of the hard example into one table of constants. -/
noncomputable abbrev join (κa κf : Const) : Const := wide κa (Wide.of κa κf)

theorem public_record_lower_all (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc : 0 < c) (hcc : c ≤ cKT K T) (hϖ : (c - 1) / (c + 1) ≤ ϖ) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Pair κ b,
      (∀ t, D.S₁.lr t = 1) ∧ D.Own c ϖ ε ∧ PubPays.{v} D α δ (√(1 + c) - ε) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc0 := cKT_gt hK T
  obtain ⟨c₀, hcd⟩ : ∃ c₀, c₀ = cKT K T := ⟨_, rfl⟩
  rw [← hcd] at hc0 hcc
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = c / c₀ := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγd]; positivity
  have hγ1 : γ ≤ 1 := by rw [hγd]; exact (div_le_one hc0).2 hcc
  have hγc : γ * c₀ = c := by rw [hγd]; field_simp
  obtain ⟨hβ, hβ1, hback⟩ := share hc hϖ hϖ1
  obtain ⟨β, hβd⟩ : ∃ β, β = c * (1 - ϖ) / (1 + ϖ) := ⟨_, rfl⟩
  rw [← hβd] at hβ hβ1 hback
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 12 + 2 * c + 12 / c := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; have : 0 < 12 / c := by positivity
                         linarith
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨e, hed⟩ : ∃ e, e = min (min β c / 8) (ε / Λ) := ⟨_, rfl⟩
  have hm : 0 < min β c := lt_min hβ hc
  have he0 : 0 < e := by rw [hed]; positivity
  have he1 : 8 * e ≤ min β c := by
    have h3 : e ≤ min β c / 8 := hed ▸ min_le_left _ _
    linarith
  have he2 : e * Λ ≤ ε := by
    have h3 : e ≤ ε / Λ := hed ▸ min_le_right _ _
    rwa [le_div_iff₀ hΛ0] at h3
  have heε : e ≤ ε := by nlinarith
  obtain ⟨m, r, H, hH, tau, lam, κE, hκ, H₁, hH₁, tau₁, lam₁, δ, hδ, h⟩ :=
    mix_params.{v} core var_id K T hK hT hα hα1 (half_pos he0) hγ hγ1
  obtain ⟨m', H', hH', tau', lam', h'⟩ := mir_params var_id K T hK hT he0 (half_pos hδ)
  have hκ' : (1 / 2 : ℝ) ^ 2 ≤ 1 := by norm_num
  refine ⟨(wide (join (Train.tabC K T m r hK hH lam) (Train.tabC K T 0 1 hK hH₁ lam₁)).dbl
      (Wide.of (join (Train.tabC K T m r hK hH lam) (Train.tabC K T 0 1 hK hH₁ lam₁)).dbl (Train.tabC K T m' 1 hK hH' lam').dbl)).dbl,
    rfl, rfl, δ - δ / 2, by linarith, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by omega
  obtain ⟨nearP, ⟨f1, f2, f3, f4⟩, hD⟩ := h b hb hκ'
  obtain ⟨mir, tv'⟩ := h' b hb
  have hcd' : (if T = 1 then (1 : ℝ) else muLim K) = c₀ := hcd.symm
  rw [hcd'] at nearP hD
  obtain ⟨Da, hDa⟩ : ∃ Da : Duo (join (Train.tabC K T m r hK hH lam) (Train.tabC K T 0 1 hK hH₁ lam₁)) b,
    Da = widen (Train.duoC hK hH tau lam hκ T m r hb) (Wide.of_left _ (Train.tabC K T 0 1 hK hH₁ lam₁)) := ⟨_, rfl⟩
  obtain ⟨Fa, hFa⟩ : ∃ Fa : Duo (join (Train.tabC K T m r hK hH lam) (Train.tabC K T 0 1 hK hH₁ lam₁)) b,
    Fa = widen (Train.duoC hK hH₁ tau₁ lam₁ hκ' T 0 1 hb) (Wide.of_right (Train.tabC K T m r hK hH lam) _) := ⟨_, rfl⟩
  have hO : SameOpt Da.S Fa.S := by rw [hDa, hFa]; exact sameOpt _ _ rfl
  have hx : |√γ| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 hγ1
  have hw : |√(1 - γ)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
  have hx2 : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hw2 : √(1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have nearC := Train.near_C hK hH tau lam hκ T m r hb nearP
  have nearA : Da.Near c₀ (e / 2) := by
    rw [hDa]
    exact ⟨nearC.dH_eq, nearC.dH, nearC.dE, nearC.s2H, nearC.s2E, nearC.s2E_dE, nearC.s2H_ge, nearC.s2E_ge, nearC.dE_ge⟩
  have eF1 : Fa.s2H = (Train.duoP hK hH₁ tau₁ lam₁ hκ' T 0 1 hb).s2H := by
    rw [hFa]; exact Train.duoC_s2H hK hH₁ tau₁ lam₁ hκ' T 0 1 hb
  have eF2 : Fa.dH = (Train.duoP hK hH₁ tau₁ lam₁ hκ' T 0 1 hb).dH := by
    rw [hFa]; exact Train.duoC_dH hK hH₁ tau₁ lam₁ hκ' T 0 1 hb
  have eD : Da.dE = (Train.duoP hK hH tau lam hκ T m r hb).dE := by
    rw [hDa]; exact Train.duoC_dE hK hH tau lam hκ T m r hb
  have near1 : (mixFlat Da Fa hx hw).Near c e := by
    have h1 := mixFlat_near hO hx hw nearA (by rw [eF1]; exact f1) (by rw [eF2]; exact f2) (by rw [eF1]; exact f3) (by rw [eF2]; exact f4)
      hγ.le hγ1 hx2 hw2
    rw [hγc, mul_div_cancel₀ e two_ne_zero] at h1
    exact h1
  have pays1 : PathPays.{v} (mixFlat Da Fa hx hw) α δ (√(1 + c) - e / 2) := by
    refine pathPays_mix hO hx hw fun 𝒰 _ ν _ C hC hcv => ?_
    have eL : (mixFlat Da Fa hx hw).dE = γ * (Train.duoP hK hH tau lam hκ T m r hb).dE + (1 - γ) * (Train.duoP hK hH₁ tau₁ lam₁ hκ' T 0 1 hb).dH := by
      rw [mixFlat_dE hO, hx2, hw2, eD, eF2]
    rw [eL]
    rw [hγc] at hD
    subst hDa hFa
    exact pair_of_table hK hb1 hD 𝒰 ν C hC hcv
  have hy : |√β| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 hβ1
  have hw' : |√(1 - β)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
  have mirB := addFlat_mirr (duoM hK hH' tau' lam' T m' hb) hy hw' mir hβ.le hβ1 (Real.sq_sqrt hβ.le) (Real.sq_sqrt (by linarith))
  have tvB := addFlat_tv (duoM hK hH' tau' lam' T m' hb) hy hw' tv'
  have lrA : ∀ t, (mixFlat Da Fa hx hw).S.lr t = 1 := fun t => by subst hDa hFa; rfl
  obtain ⟨J, j1, j2, j3⟩ := biPair_all (ε := ε)
    (widen (mixFlat Da Fa hx hw) (Wide.of_left _ (Train.tabC K T m' 1 hK hH' lam').dbl))
    (widen (addFlat (duoM hK hH' tau' lam' T m' hb) hy hw')
      (Wide.of_right (join (Train.tabC K T m r hK hH lam) (Train.tabC K T 0 1 hK hH₁ lam₁)).dbl _))
    lrA (fun _ => rfl) hc hβ hβ1 (he1.trans (min_le_right _ _)) (he1.trans (min_le_left _ _)) (by rw [← hΛ]; exact he2)
    ⟨near1.dH_eq, near1.dH, near1.dE, near1.s2H, near1.s2E, near1.s2E_dE, near1.s2H_ge, near1.s2E_ge, near1.dE_ge⟩
    ⟨mirB.s2H, mirB.s2E, mirB.dH, mirB.dE⟩ (widen_pays _ _ pays1) (widen_tv _ _ tvB)
  rw [hback] at j2
  exact ⟨J, j1, j2, j3.mono hz.le (by linarith)⟩

lemma cw_all {c₀ ϖ : ℝ} (hc : 0 < c₀) (h1 : -1 < ϖ) (h2 : ϖ < 1) :
    0 < min c₀ ((1 + ϖ) / (1 - ϖ)) ∧ min c₀ ((1 + ϖ) / (1 - ϖ)) ≤ c₀ ∧
      (min c₀ ((1 + ϖ) / (1 - ϖ)) - 1) / (min c₀ ((1 + ϖ) / (1 - ϖ)) + 1) ≤ ϖ ∧
      1 + min c₀ ((1 + ϖ) / (1 - ϖ)) = min (1 + c₀) (2 / (1 - ϖ)) := by
  have h3 : 0 < 1 - ϖ := by linarith
  have h4 : 0 < (1 + ϖ) / (1 - ϖ) := div_pos (by linarith) h3
  have h5 : 0 < min c₀ ((1 + ϖ) / (1 - ϖ)) := lt_min hc h4
  refine ⟨h5, min_le_left _ _, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    have h6 := min_le_right c₀ ((1 + ϖ) / (1 - ϖ))
    rw [le_div_iff₀ h3] at h6
    linarith
  · rw [← min_add_add_left]
    congr 1
    field_simp
    ring

end PubRecord
