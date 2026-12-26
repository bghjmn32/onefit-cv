import BB.Members
/-! # The price in the black-box setting -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

lemma choose_params {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) : ∃ cs ρ : ℝ, 0 < cs ∧ cs < mu K b ∧ mu K b - η < cs ∧ 0 < ρ ∧ ρ ≤ η ∧
      ∀ ε e u v : ℝ, 0 ≤ ε → ε ≤ ρ → 0 ≤ e → e ≤ ρ → 0 ≤ u → u ≤ ρ → 0 ≤ v → v ≤ ρ →
        α + ε + v + ε < 1 ∧ 0 < √((1 + cs) / ((K : ℝ) * b)) - √u ∧
        (√(1 + mu K b) - η) * (2 * zq (α / 2) * √((1 + e) / ((K : ℝ) * b)))
          ≤ 2 * (√((1 + cs) / ((K : ℝ) * b)) - √u) * zq ((α + ε + v + ε) / 2) := by
  have hμ := mu_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  set μ := mu K b with hμd
  set n : ℝ := (K : ℝ) * b with hnd
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  -- `c*`
  have c1 : ∀ᶠ c in 𝓝[<] μ, √(1 + μ) - η / 2 < √(1 + c) := by
    have h1 : ContinuousAt (fun c : ℝ => √(1 + c)) μ := by fun_prop
    exact nhdsWithin_le_nhds (h1.eventually (lt_mem_nhds (by linarith)))
  have c2 : ∀ᶠ c in 𝓝[<] μ, c ∈ Ioo (max 0 (μ - η)) μ :=
    Ioo_mem_nhdsLT (max_lt hμ (by linarith))
  obtain ⟨cs, h1, h2⟩ := (c1.and c2).exists
  have hcs0 : 0 < cs := (le_max_left _ _).trans_lt h2.1
  have hcsη : μ - η < cs := (le_max_right _ _).trans_lt h2.1
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun x =>
    2 * (√((1 + cs) / n) - √x.2.2.1) * zq ((α + x.1 + x.2.2.2 + x.1) / 2)
      - (√(1 + μ) - η) * (2 * zq (α / 2) * √((1 + x.2.1) / n))
  have hzc : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => zq ((α + x.1 + x.2.2.2 + x.1) / 2)) 0 := by
    refine ContinuousAt.comp (g := zq) ?_ (by fun_prop)
    have e : ((α + (0 : ℝ × ℝ × ℝ × ℝ).1 + (0 : ℝ × ℝ × ℝ × ℝ).2.2.2 + (0 : ℝ × ℝ × ℝ × ℝ).1) / 2)
        = α / 2 := by simp
    rw [e]; exact zq_continuousAt (by linarith) (by linarith)
  have hF : ContinuousAt F 0 := by
    have m1 : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => 2 * (√((1 + cs) / n) - √x.2.2.1)) 0 := by fun_prop
    have m2 : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ =>
        (√(1 + μ) - η) * (2 * zq (α / 2) * √((1 + x.2.1) / n))) 0 := by fun_prop
    exact (m1.mul hzc).sub m2
  have hF0 : 0 < F 0 := by
    have e : F 0 = 2 * zq (α / 2) * √(1 / n) * (√(1 + cs) - √(1 + μ) + η) := by
      have e1 : √((1 + cs) / n) = √(1 + cs) * √(1 / n) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      show 2 * (√((1 + cs) / n) - √0) * zq ((α + 0 + 0 + 0) / 2)
        - (√(1 + μ) - η) * (2 * zq (α / 2) * √((1 + 0) / n)) = _
      rw [Real.sqrt_zero, add_zero, add_zero, add_zero, add_zero, e1]; ring
    rw [e]
    have : 0 < √(1 / n) := Real.sqrt_pos.2 (by positivity)
    exact mul_pos (by positivity) (by linarith)
  have ev1 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ × ℝ), 0 < F x := hF.eventually (lt_mem_nhds hF0)
  have ev2 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ × ℝ), α + x.1 + x.2.2.2 + x.1 < 1 := by
    have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => α + x.1 + x.2.2.2 + x.1) 0 := by fun_prop
    exact h1.eventually (gt_mem_nhds (by simpa using hα1))
  have ev3 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ × ℝ), 0 < √((1 + cs) / n) - √x.2.2.1 := by
    have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ => √((1 + cs) / n) - √x.2.2.1) 0 := by fun_prop
    refine h1.eventually (lt_mem_nhds ?_)
    have : 0 < √((1 + cs) / n) := Real.sqrt_pos.2 (by positivity)
    simpa using this
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  refine ⟨cs, min (r / 2) η, hcs0, h2.2, hcsη, lt_min (by linarith) hη, min_le_right _ _, ?_⟩
  intro ε e u v h1 h1' h2 h2' h3 h3' h4 h4'
  have hle : ∀ {x : ℝ}, 0 ≤ x → x ≤ min (r / 2) η → |x| < r := fun hx hx' => by
    rw [abs_of_nonneg hx]; linarith [min_le_left (r / 2) η]
  have hd : dist ((ε, e, u, v) : ℝ × ℝ × ℝ × ℝ) 0 < r := by
    rw [dist_zero_right]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hle h1 h1', hle h2 h2', hle h3 h3', hle h4 h4'⟩
  obtain ⟨g1, g2, g3⟩ := H hd
  refine ⟨g2, g3, ?_⟩
  have g4 : 0 < 2 * (√((1 + cs) / n) - √u) * zq ((α + ε + v + ε) / 2)
      - (√(1 + μ) - η) * (2 * zq (α / 2) * √((1 + e) / n)) := g1
  linarith

/-- A typical member of the easy family: `|D-1| ≤ η` and `|C| ≤ η`. -/
noncomputable abbrev easyT (K b N : ℕ) (θ cs η : ℝ) : Set (Hid N UnitAddCircle) :=
  typ K b encC decC θ (easyP cs (mu K b)) 0 η

/-- A typical member of the hard family: `|D-1| ≤ η` and `|C-c*| ≤ η`. -/
noncomputable abbrev hardT (K b N : ℕ) (θ cs η : ℝ) : Set (Hid N UnitAddCircle) :=
  typ K b encC decC θ (hardP cs (mu K b)) cs η

/-- The rule of the member `ω` (easy side). -/
noncomputable abbrev easyR (K b : ℕ) {N : ℕ} (θ cs : ℝ) (ω : Hid N UnitAddCircle) :=
  memR K encC θ (easyP cs (mu K b)) ω
/-- The rule of the member `ω` (hard side). -/
noncomputable abbrev hardR (K b : ℕ) {N : ℕ} (θ cs : ℝ) (ω : Hid N UnitAddCircle) :=
  memR K encC θ (hardP cs (mu K b)) ω

section Core
variable {K b : ℕ}

lemma typ_mono {N : ℕ} {θ c η η' : ℝ} {π : HPar} (h : η' ≤ η) :
    typ (N := N) K b encC decC θ π c η' ⊆ typ K b encC decC θ π c η :=
  fun _ hω => ⟨hω.1.trans h, hω.2.trans h⟩

lemma typ_eventually (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N],
      (priorC N) (typ (N := N) K b encC decC θ π (π.a1 ^ 2 * mu K b) η)ᶜ ≤ ENNReal.ofReal ε := by
  have hL := L_pos hK hb
  have ht : 0 < (η / (((K - 1) * b : ℕ) : ℝ)) ^ 2 := by positivity
  have h1 : Tendsto (fun N : ℕ => kapS π K b N / (η / (((K - 1) * b : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (kapS_tendsto π K b).div_const ((η / (((K - 1) * b : ℕ) : ℝ)) ^ 2)
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN _ => ?_⟩
  exact (typ_prob volume measurable_decC decC_encC θ hu hK hb hη).trans
    (ENNReal.ofReal_le_ofReal (h N hN).le)

lemma nonempty_of_compl {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {E : Set Ω} {ε : ℝ} (hε : ε < 1) (h : π Eᶜ ≤ ENNReal.ofReal ε) : E.Nonempty := by
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  rw [hc, compl_empty, measure_univ] at h
  exact absurd h (not_le.2 (by simpa using (ENNReal.ofReal_lt_one).2 hε))

lemma cover_avg_of_good {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ≥0∞} {α ε : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hε0 : 0 ≤ ε)
    (hε : π Eᶜ ≤ ENNReal.ofReal ε) (h : ∀ ω ∈ E, ENNReal.ofReal (1 - α) ≤ f ω) :
    ENNReal.ofReal (1 - (α + ε)) ≤ ∫⁻ ω, f ω ∂π := by
  have h1 : ENNReal.ofReal (1 - ε) ≤ π E := by
    have h2 : 1 ≤ π E + ENNReal.ofReal ε := by
      have := prob_add_prob_compl (μ := π) hE
      rw [← this]; gcongr
    rw [ENNReal.ofReal_sub _ hε0, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 h2
  calc ENNReal.ofReal (1 - (α + ε)) ≤ ENNReal.ofReal ((1 - α) * (1 - ε)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = ENNReal.ofReal (1 - α) * ENNReal.ofReal (1 - ε) := ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1 - α) * π E := by gcongr
    _ = ∫⁻ _ in E, ENNReal.ofReal (1 - α) ∂π := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in E, f ω ∂π := setLIntegral_mono' hE h
    _ ≤ ∫⁻ ω, f ω ∂π := setLIntegral_le_lintegral _ _

universe u

theorem blackbox_price_explicit (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) : ∃ cs : ℝ, 0 < cs ∧ cs < mu K b ∧ mu K b - η < cs ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N],
      (easyT K b N θ cs η).Nonempty ∧ (hardT K b N θ cs η).Nonempty ∧
      ∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsC K b N × 𝒰) × ℝ)), MeasurableSet C →
        ((∀ ω ∈ hardT K b N θ cs η, ENNReal.ofReal (1 - α)
            ≤ bbCover (hardR K b θ cs ω) (evLoss decC) (memP ω) ν C) ∨
          ENNReal.ofReal (1 - α)
            ≤ ∫⁻ ω, bbCover (hardR K b θ cs ω) (evLoss decC) (memP ω) ν C ∂priorC N) →
        ∃ ω ∈ easyT K b N θ cs η,
          ENNReal.ofReal ((√(1 + mu K b) - η) * (2 * zq (α / 2)
              * √(Dn K b (lossOf (easyR K b θ cs ω) (evLoss decC)) (memP ω) / ((K : ℝ) * b))))
            ≤ bbWidth (easyR K b θ cs ω) (memP ω) ν C := by
  obtain ⟨cs, ρ, hcs0, hcsμ, hcsη, hρ, hρη, H⟩ := choose_params hK hb hα hα1 hη
  refine ⟨cs, hcs0, hcsμ, hcsη, ?_⟩
  obtain ⟨N₁, h₁⟩ := typ_eventually (K := K) (b := b) hK hb θ (π := easyP cs (mu K b)) easyP_unit hρ hρ
  obtain ⟨N₂, h₂⟩ := typ_eventually (K := K) (b := b) hK hb θ (π := hardP cs (mu K b))
    (hardP_unit hcs0.le hcsμ) hη hρ
  rw [easyP_a1, zero_mul] at h₁
  rw [hardP_a1 hcs0.le hcsμ] at h₂
  have t3 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t4 : Tendsto (fun N : ℕ => (1 + bigA cs (mu K b)) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₃, h₃⟩ := eventually_atTop.1 (t3.eventually (gt_mem_nhds hρ))
  obtain ⟨N₄, h₄⟩ := eventually_atTop.1 (t4.eventually (gt_mem_nhds hρ))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN _ => ?_⟩
  have g₁ := h₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have g₂ := h₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have g₃ := (h₃ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))).le
  have g₄ := (h₄ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))).le
  have hδ0 : 0 ≤ dltN K b N := by unfold dltN; positivity
  have hA0 : 0 ≤ (1 + bigA cs (mu K b)) / N := by
    have := bigA_pos (μ := mu K b) hcs0.le
    positivity
  have hρ1 : ρ < 1 := by
    have := (H ρ 0 0 0 hρ.le le_rfl le_rfl hρ.le le_rfl hρ.le le_rfl hρ.le).1
    linarith
  obtain ⟨k1, k2, k3⟩ := H ρ ρ _ _ hρ.le le_rfl hρ.le le_rfl hA0 g₄ hδ0 g₃
  refine ⟨(nonempty_of_compl hρ1 g₁).mono (typ_mono hρη), nonempty_of_compl hρ1 g₂, ?_⟩
  intro 𝒰 _ ν _ C hC hcov
  have havg : ENNReal.ofReal (1 - (α + ρ))
      ≤ ∫⁻ ω, bbCover (hardR K b θ cs ω) (evLoss decC) (memP ω) ν C ∂priorC N := by
    rcases hcov with h | h
    · exact cover_avg_of_good (measurableSet_typ measurable_decC decC_encC θ _ _ _) hα.le hα1.le hρ.le g₂ h
    · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h
  obtain ⟨ω, hω, hw⟩ := blackbox_exists hK hb θ hcs0.le hcsμ (α := α + ρ) (ε := ρ) hρ.le (by linarith)
    k1 k2 ν hC (measurableSet_typ measurable_decC decC_encC θ (easyP cs (mu K b)) 0 ρ) g₁ havg
  refine ⟨ω, typ_mono hρη hω, le_trans ?_ hw⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have h1 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h2 : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hD : Dn K b (lossOf (easyR K b θ cs ω) (evLoss decC)) (memP ω) ≤ 1 + ρ := by
    linarith [(abs_le.1 hω.1).2]
  rcases le_or_gt 0 (√(1 + mu K b) - η) with hs | hs
  · refine le_trans ?_ k3
    gcongr
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg hs.le (by positivity)) ?_
    have : 0 ≤ zq ((α + ρ + dltN K b N + ρ) / 2) := zq_nonneg (by linarith)
    exact mul_nonneg (mul_nonneg (by norm_num) k2.le) this

end Core
end PriceOfTable.BB
