import PubRecord.BiNear
import PubRecord.Reduce2
import PubRecord.MirDuo
import PubRecord.Part1
/-! # Public records: the individual textbook intervals are correct -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

lemma cKT_gt {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : 0 < cKT K T := by
  unfold cKT
  split_ifs with h
  · exact one_pos
  · unfold muLim
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    rcases Nat.lt_or_ge 2 K with h2 | h2
    · have h3 : (2 : ℝ) < K := by exact_mod_cast h2
      have a : 0 < (K : ℝ) - 1 := by linarith
      have c : 0 < (K : ℝ) - 2 := by linarith
      positivity
    · have e : K = 2 := by omega
      subst e; norm_num

theorem biPair_all {κ : Const} {b : ℕ} (D D' : Duo κ b) (hlr : ∀ t, D.S.lr t = 1) (hlr' : ∀ t, D'.S.lr t = 1) {c β e ε α δ δ' q : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hβ1 : β ≤ 1) (he : 8 * e ≤ c) (he1 : 8 * e ≤ β) (hε : e * (12 + 2 * c + 12 / c) ≤ ε)
    (h : D.Near c e) (h' : MirrB D' β e) (hp : PathPays.{v} D α δ q)
    (tv : TVLe (D'.hard.law.map (pathTbl D'.hard)) (D'.easy.law.map (pathTbl D'.easy)) δ') :
    ∃ J : Pair κ.dbl b, (∀ t, J.S₁.lr t = 1) ∧ J.Own c (1 - 2 * (β / (c + β))) ε ∧ PubPays.{v} J α (δ - δ') q := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans h.dH
  have a1 := abs_le.1 h.s2H
  have a2 := abs_le.1 h.s2E
  have a3 := abs_le.1 h'.s2H
  have a4 := abs_le.1 h'.s2E
  have hdH : 1 / 2 ≤ D.dH := by linarith [(abs_le.1 h.dH).1]
  have hA : |(D.s2H - D.s2E) - c| ≤ 2 * e := abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  have hB : |(D'.s2E - D'.s2H) - β| ≤ 2 * e := abs_le.2 ⟨by linarith [a4.1, a3.2], by linarith [a4.2, a3.1]⟩
  obtain ⟨x, y, hx0, hx, hy, hxy, hbal, hX⟩ := balance hc hβ he0 he he1 hA hB
  have hbal' : x ^ 2 * D.s2H + y ^ 2 * D'.s2H = x ^ 2 * D.s2E + y ^ 2 * D'.s2E := by linear_combination hbal
  have hlreq : D'.S.lr = D.S.lr := funext fun t => (hlr' t).trans (hlr t).symm
  have hs : 0 < c + β := by linarith
  have hX0 : 0 ≤ β / (c + β) := by positivity
  have hX1 : β / (c + β) ≤ 1 := (div_le_one hs).2 (by linarith)
  have hε' : 8 * e + 4 * (3 * e / c) + 2 * e * (2 + c) ≤ ε := by
    have h1 : 8 * e + 4 * (3 * e / c) + 2 * e * (2 + c) = e * (12 + 2 * c + 12 / c) := by ring
    rw [h1]; exact hε
  exact ⟨biPair D D' hx hy, hlr, biPair_own hlreq hc.le h hdH h'.s2E h'.dH h'.dE hx0 hx hy hxy hbal' hX0 hX1 hX (by linarith) hε',
    pubPays_of_path2 (sameOpt D D' hlreq) hx hy hx0 hp tv rfl hbal'.symm⟩

lemma share {c ϖ : ℝ} (hc : 0 < c) (h1 : (c - 1) / (c + 1) ≤ ϖ) (h2 : ϖ < 1) :
    0 < c * (1 - ϖ) / (1 + ϖ) ∧ c * (1 - ϖ) / (1 + ϖ) ≤ 1 ∧
      1 - 2 * (c * (1 - ϖ) / (1 + ϖ) / (c + c * (1 - ϖ) / (1 + ϖ))) = ϖ := by
  have h3 : 0 < c + 1 := by linarith
  have h4 : c - 1 ≤ ϖ * (c + 1) := (div_le_iff₀ h3).1 h1
  have h5 : 0 < 1 + ϖ := by
    by_contra h
    push Not at h
    nlinarith
  have h6 : 0 < 1 - ϖ := by linarith
  refine ⟨by positivity, (div_le_one h5).2 (by linarith), ?_⟩
  field_simp
  ring

theorem public_record_lower_own (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hϖ : (cKT K T - 1) / (cKT K T + 1) ≤ ϖ) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Pair κ b,
      (∀ t, D.S₁.lr t = 1) ∧ D.Own (cKT K T) ϖ ε ∧ PubPays.{v} D α δ (√(1 + cKT K T) - ε) := by
  have hc := cKT_gt hK T
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = cKT K T := ⟨_, rfl⟩
  rw [← hcd] at hc hϖ ⊢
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
  obtain ⟨m, r, H, hH, tau, lam, κE, hκ, δ, hδ, h⟩ := lower_params_tv.{v} core var_id K T hK hT hα hα1 he0
  obtain ⟨m', H', hH', tau', lam', h'⟩ := mir_params var_id K T hK hT he0 (half_pos hδ)
  refine ⟨(wide (Train.tabC K T m r hK hH lam) (Wide.of (Train.tabC K T m r hK hH lam) (Train.tabC K T m' 1 hK hH' lam').dbl)).dbl,
    rfl, rfl, δ - δ / 2, by linarith, fun b hb => ?_⟩
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, hD, -, d9⟩ := h b hb
  obtain ⟨mir, tv'⟩ := h' b hb
  have hcd' : (if T = 1 then (1 : ℝ) else muLim K) = c := hcd.symm
  rw [hcd'] at d3 hD
  have near : (Train.duoP hK hH tau lam hκ T m r hb).Near c e := ⟨d9, d1, d2, d3, d4, d8, d5, d6, d7⟩
  have nearC := Train.near_C hK hH tau lam hκ T m r hb near
  have h1 : PathPays.{v} (Train.duoC hK hH tau lam hκ T m r hb) α δ (√(1 + c) - e) :=
    Train.path_of_table hK hH tau lam hκ T m r hb fun 𝒰 _ ν _ C hC hcv => hD 𝒰 ν C hC hcv
  have hy : |√β| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 hβ1
  have hw : |√(1 - β)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
  have mirB := addFlat_mirr (duoM hK hH' tau' lam' T m' hb) hy hw mir hβ.le hβ1 (Real.sq_sqrt hβ.le) (Real.sq_sqrt (by linarith))
  have tvB := addFlat_tv (duoM hK hH' tau' lam' T m' hb) hy hw tv'
  obtain ⟨J, j1, j2, j3⟩ := biPair_all (ε := ε)
    (widen (Train.duoC hK hH tau lam hκ T m r hb) (Wide.of_left _ (Train.tabC K T m' 1 hK hH' lam').dbl))
    (widen (addFlat (duoM hK hH' tau' lam' T m' hb) hy hw) (Wide.of_right (Train.tabC K T m r hK hH lam) _))
    (fun _ => rfl) (fun _ => rfl) hc hβ hβ1 (he1.trans (min_le_right _ _)) (he1.trans (min_le_left _ _)) (by rw [← hΛ]; exact he2)
    ⟨nearC.dH_eq, nearC.dH, nearC.dE, nearC.s2H, nearC.s2E, nearC.s2E_dE, nearC.s2H_ge, nearC.s2E_ge, nearC.dE_ge⟩
    ⟨mirB.s2H, mirB.s2E, mirB.dH, mirB.dE⟩ (widen_pays _ _ h1) (widen_tv _ _ tvB)
  rw [hback] at j2
  exact ⟨J, j1, j2, j3.mono hz.le (by linarith)⟩

end PubRecord
