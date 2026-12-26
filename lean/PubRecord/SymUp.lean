import PubRecord.MainOwn
import NetPrice.Sym
/-! # Matching upper bound from two loss columns -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section rule
variable {K b T₁ T₂ : ℕ} {𝒰 : Type v}

/-- Pointwise difference of the last loss columns (the ones usually published). -/
def lastDiff (r : PubIn K b T₁ T₂) : CVNet.Pt K b → ℝ := fun p => r.1.1 (Fin.last T₁) p - r.1.2 (Fin.last T₂) p

/-- Left endpoint `(R̂¹ - R̂²) - z√(m·D̂_diff/n)` of the textbook interval of the difference
widened by the factor `√m`; reads only the two final loss columns, no seed. -/
noncomputable def wideLo (z m : ℝ) (q : PubIn K b T₁ T₂ × 𝒰) : ℝ := NetPrice.loT z m (lastDiff q.1, q.2)
/-- Right endpoint `(R̂¹ - R̂²) + z√(m·D̂_diff/n)`. -/
noncomputable def wideHi (z m : ℝ) (q : PubIn K b T₁ T₂ × 𝒰) : ℝ := NetPrice.hiT z m (lastDiff q.1, q.2)

lemma measurable_lastDiff : Measurable (lastDiff : PubIn K b T₁ T₂ → CVNet.Pt K b → ℝ) := by unfold lastDiff; fun_prop

variable [MeasurableSpace 𝒰]

lemma measurable_wideLo (z m : ℝ) : Measurable (wideLo z m : PubIn K b T₁ T₂ × 𝒰 → ℝ) :=
  (NetPrice.measurable_loT z m).comp ((measurable_lastDiff.comp measurable_fst).prodMk measurable_snd)
lemma measurable_wideHi (z m : ℝ) : Measurable (wideHi z m : PubIn K b T₁ T₂ × 𝒰 → ℝ) :=
  (NetPrice.measurable_hiT z m).comp ((measurable_lastDiff.comp measurable_fst).prodMk measurable_snd)
end rule

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰)

lemma lastDiff_pub (x : CVNet.Pt κ₁.K J.b → J.Z) : lastDiff (pub J x) = NetPrice.tbl J.toInstDiff x := by
  funext p
  show _ = J.toInstDiff.cv.loss x p ∅
  rw [J.toInstDiff_cv]
  rfl

lemma pubCover_wide (z m : ℝ) : pubCover J ν (wideLo z m) (wideHi z m)
    = NetPrice.tableCover J.toInstDiff ν (NetPrice.loT z m) (NetPrice.hiT z m) := by
  unfold pubCover NetPrice.tableCover
  refine congrArg (J.law.prod ν).real (Set.ext fun q => ?_)
  show (NetPrice.loT z m (lastDiff (pub J q.1), q.2) ≤ gap J q.1 ∧ gap J q.1 ≤ NetPrice.hiT z m (lastDiff (pub J q.1), q.2))
    ↔ (NetPrice.loT z m (NetPrice.tbl J.toInstDiff q.1, q.2) ≤ J.toInstDiff.cv.Rbar J.toInstDiff.P q.1 ∧
        J.toInstDiff.cv.Rbar J.toInstDiff.P q.1 ≤ NetPrice.hiT z m (NetPrice.tbl J.toInstDiff q.1, q.2))
  rw [lastDiff_pub, gap_diff]
  exact Iff.rfl

lemma pubWidth_wide (z m : ℝ) : pubWidth J ν (wideLo z m) (wideHi z m)
    = NetPrice.tableWidth J.toInstDiff ν (NetPrice.loT z m) (NetPrice.hiT z m) := by
  unfold pubWidth NetPrice.tableWidth
  refine lintegral_congr fun q => ?_
  show ENNReal.ofReal (NetPrice.hiT z m (lastDiff (pub J q.1), q.2) - NetPrice.loT z m (lastDiff (pub J q.1), q.2)) = _
  rw [lastDiff_pub]
  rfl

/-- Each run is symmetric in the training points: one initial value for all folds and all batch
weights equal to one. Networks, numbers of steps, step sizes, momentum and decay may differ
between the two runs. -/
def Symm : Prop :=
  ((∀ k k', J.S.init k = J.S.init k') ∧ ∀ k t s, J.S.wt k t s = 1) ∧
    ((∀ k k', J.S'.init k = J.S'.init k') ∧ ∀ k t s, J.S'.wt k t s = 1)

theorem sym_diff (h : Symm J) : J.diff.Cn J.P ≤ mu κ₁.K J.b * J.diff.Dn J.P ∧
    J.diff.s2 J.P ≤ (1 + mu κ₁.K J.b) * J.diff.Dn J.P := by
  have hb : 1 ≤ J.b := Nat.le_of_succ_le J.two_le_b
  have k₀ : Fin κ₁.K := ⟨0, Nat.lt_of_lt_of_le Nat.two_pos κ₁.two_le_K⟩
  have hM : ∀ x k B ζ, |J.diff.φ x k B ζ| ≤ κ₁.M + κ₂.M := fun x k B ζ => by
    have h1 := J.bdd_A x k B ζ
    have h2 := J.bdd_B x k B ζ
    show |J.cvA.φ x k B ζ - J.cvB.φ x k B ζ| ≤ _
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have h1 := NetPrice.Cn_le_mu_mul J.diff J.P hM
    (ℓ := fun M z => NetPrice.mrule J.S (J.S.init k₀) κ₁.T M z - NetPrice.mrule J.S' (J.S'.init k₀) κ₂.T M z)
    (fun x k ζ => congrArg₂ (fun a c : ℝ => a - c) (NetPrice.phi_eq J.S h.1.1 h.1.2 κ₁.T k₀ x k ζ)
      (NetPrice.phi_eq J.S' h.2.1 h.2.2 κ₂.T k₀ x k ζ)) κ₁.two_le_K hb
  have h2 : J.diff.Cn J.P = J.diff.s2 J.P - J.diff.Dn J.P := Cn_eq J
  exact ⟨h1, by linarith⟩
end

lemma Pair.symm_hard {κ : Const} {b : ℕ} (D : Pair κ b) : Symm D.hard := by
  have e := D.same
  refine ⟨⟨D.sameInit, D.fullBatch⟩, ?_⟩
  show (∀ k k', D.S₂.init k = D.S₂.init k') ∧ ∀ k t s, D.S₂.wt k t s = 1
  rw [e]
  exact ⟨D.sameInit, D.fullBatch⟩

lemma Pair.symm_easy {κ : Const} {b : ℕ} (D : Pair κ b) : Symm D.easy := by
  have e := D.same
  refine ⟨⟨D.sameInit, D.fullBatch⟩, ?_⟩
  show (∀ k k', D.S₂.init k = D.S₂.init k') ∧ ∀ k t s, D.S₂.wt k t s = 1
  rw [e]
  exact ⟨D.sameInit, D.fullBatch⟩

theorem table_suffices (κ₁ κ₂ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α ≤ pubCover J ν (wideLo ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b)) (wideHi ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b)) ∧
        pubWidth J ν (wideLo ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b)) (wideHi ((1 + η) * zq (α / 2)) (1 + mu κ₁.K J.b))
          ≤ ENNReal.ofReal ((1 + η) ^ 2 * √(1 + mu κ₁.K J.b) * (2 * zq (α / 2) * √(J.diff.Dn J.P / J.n))) := by
  obtain ⟨r, hr, N, H⟩ := NetPrice.table_interval.{u, v} (κ₁.duel κ₂) hσ h0 h1 (mb := (κ₁.K : ℝ)) (Nat.cast_nonneg _) hη
  refine ⟨N, fun J hN hJ hs 𝒰 _ ν _ => ?_⟩
  have hb : 1 ≤ J.b := Nat.le_of_succ_le J.two_le_b
  have hμ0 := mu_pos κ₁.two_le_K hb
  have hμ1 := NetPrice.mu_le κ₁.two_le_K hb
  have h := H J.toInstDiff hN (by rw [s2_toInstDiff]; exact hs) (1 + mu κ₁.K J.b) (by linarith) (by linarith)
    (by rw [s2_toInstDiff, dn_diffInst]; linarith [(sym_diff J hJ).2]) 𝒰 ν
  rw [dn_diffInst] at h
  rw [pubCover_wide, pubWidth_wide]
  exact h

/-- At sample size `b` the factor `ρ` is enough: some measurable confidence set that reads the
public record (loss columns of both learners at every step, both exact standard errors, an
independent seed) covers `R̄¹ - R̄²` with probability at least `1-α` and has expected length at
most `ρ` times the textbook width of the difference, for any two symmetric runs of the class
whose difference has true variance at least `σ²`. -/
def TablesOK (κ₁ κ₂ : Const) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (C : (b : ℕ) → Set ((PubIn κ₁.K b κ₁.T κ₂.T × 𝒰) × ℝ)), (∀ b, MeasurableSet (C b)) ∧
      ∀ J : Duel.{0} κ₁ κ₂, J.b = b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P →
        1 - α ≤ pubSetCover J ν (C J.b) ∧
        pubSetSize J ν (C J.b) ≤ ENNReal.ofReal (ρ * (2 * zq (α / 2) * √(J.diff.Dn J.P / J.n)))

theorem tablesOK_of (κ₁ κ₂ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ}
    (hρ : √(1 + muLim κ₁.K) < ρ) : ∃ N : ℕ, ∀ b, N ≤ b → TablesOK κ₁ κ₂ σ α ρ b := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun b => √(1 + mu κ₁.K b)) atTop (𝓝 √(1 + muLim κ₁.K)) :=
    ((mu_tendsto κ₁.two_le_K).const_add 1).sqrt
  obtain ⟨ρ', h2, h3⟩ := exists_between hρ
  obtain ⟨N₁, H₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds h2))
  have hρ0 : 0 < ρ' := lt_of_le_of_lt (Real.sqrt_nonneg _) h2
  obtain ⟨η, hη, hη2⟩ := NetPrice.exists_eta (m := ρ' ^ 2) (ρ := ρ) (by positivity) (by rwa [Real.sqrt_sq hρ0.le])
  rw [Real.sqrt_sq hρ0.le] at hη2
  obtain ⟨N₂, H₂⟩ := table_suffices.{0, 0} κ₁ κ₂ hσ h0 h1 hη
  refine ⟨max N₁ N₂, fun b hb => ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    fun b => Between (wideLo ((1 + η) * zq (α / 2)) (1 + mu κ₁.K b)) (wideHi ((1 + η) * zq (α / 2)) (1 + mu κ₁.K b)),
    fun b => measurableSet_between (measurable_wideLo _ _) (measurable_wideHi _ _), fun J hJ hs hs2 => ?_⟩⟩
  have hNb : max N₁ N₂ ≤ J.b := by rw [hJ]; exact hb
  obtain ⟨a1, a2⟩ := H₂ J ((le_max_right _ _).trans hNb) hs hs2 Unit (Measure.dirac ())
  refine ⟨a1, (pubSetSize_between J _ _ _).trans_le (a2.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  have h4 := (H₁ J.b ((le_max_left _ _).trans hNb)).le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans hη2

theorem not_tablesOK (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : ρ < √(1 + cKT K T)) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ b, 2 ≤ b → ¬ TablesOK κ κ σ α ρ b := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := cKT_gt hK T
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + cKT K T) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  rw [← hq] at hρ
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = max ρ 0 := ⟨_, rfl⟩
  have r1 : ρ ≤ ρ₀ := hρ₀ ▸ le_max_left _ _
  have r2 : 0 ≤ ρ₀ := hρ₀ ▸ le_max_right _ _
  have r3 : ρ₀ < q := hρ₀ ▸ max_lt hρ hq0
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min ((q - ρ₀) / 2) (1 / 8) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact lt_min (by linarith) (by norm_num)
  have e1 : ε ≤ (q - ρ₀) / 2 := hεd ▸ min_le_left _ _
  have e2 : ε ≤ 1 / 8 := hεd ▸ min_le_right _ _
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower.{0} K T hK hT h0 h1 hε
  refine ⟨κ, hκK, hκT, 1, one_pos, fun b hb hOK => ?_⟩
  obtain ⟨D, -, hN, hP⟩ := h b hb
  obtain ⟨𝒰, m𝒰, ν, pν, C, mC, H⟩ := hOK
  have sH := hN.s2H hε.le (by linarith) hc.le
  have sE := hN.s2E hε.le (by linarith)
  have dE := abs_le.1 hN.dE
  have oneH : (1 : ℝ) ^ 2 ≤ D.hard.diff.s2 D.hard.P := by
    have a1 := (abs_le.1 sH).1
    show (1 : ℝ) ^ 2 ≤ D.hard.diff.s2 D.PH
    nlinarith
  have oneE : (1 : ℝ) ^ 2 ≤ D.easy.diff.s2 D.easy.P := by
    have a1 := (abs_le.1 sE).1
    show (1 : ℝ) ^ 2 ≤ D.easy.diff.s2 D.PE
    linarith [dE.1]
  obtain ⟨cH, -⟩ := H D.hard rfl D.symm_hard oneH
  obtain ⟨-, wE⟩ := H D.easy rfl D.symm_easy oneE
  have lo := hP 𝒰 ν (C b) (mC b) (by linarith [show 1 - α ≤ pubSetCover D.hard ν (C b) from cH])
  have hn : 0 < D.easy.n := D.easy.n_pos
  have hd : 0 < D.easy.diff.Dn D.PE := by linarith [dE.1]
  have hr : 0 < 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n) := by positivity
  have up : ENNReal.ofReal ((√(1 + cKT K T) - ε) * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)))
      ≤ ENNReal.ofReal (ρ₀ * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n))) :=
    (lo.trans wE).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right r1 hr.le))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← hq] at up
  have := le_of_mul_le_mul_right up hr
  linarith

lemma cKT_eq_muLim {K T : ℕ} (hK : 2 ≤ K) (h : 2 ≤ T ∨ K ≤ 3) : cKT K T = muLim K := by
  unfold cKT
  split_ifs with h1
  · have h3 : K = 2 ∨ K = 3 := by omega
    rcases h3 with rfl | rfl
    · exact NetPrice.muLim_two.symm
    · exact NetPrice.muLim_three.symm
  · rfl

theorem pair_price_exact (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) (hKT : 2 ≤ T ∨ K ≤ 3) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (ρ : ℝ) :
    (√(1 + muLim K) < ρ → ∀ κ₁ κ₂ : Const, κ₁.K = K → ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → TablesOK κ₁ κ₂ σ α ρ b) ∧
    (ρ < √(1 + muLim K) → ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ b, 2 ≤ b → ¬ TablesOK κ κ σ α ρ b) := by
  refine ⟨fun hρ κ₁ κ₂ hκ σ hσ => tablesOK_of κ₁ κ₂ hσ h0 h1 (by rw [hκ]; exact hρ), fun hρ => ?_⟩
  exact not_tablesOK K T hK hT h0 h1 (by rw [cKT_eq_muLim hK hKT]; exact hρ)

end PubRecord
