import PolyPrice.AsymLower
/-! # Batches fixed by index: lower bound when the loss table of every step is kept -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train
universe v

lemma bat_per {r : ℕ} (k : Fin (r + 1)) (t : ℕ) : bat k (t + r) = bat k t := by
  unfold bat; simp only [Nat.add_mod_right]

lemma bat_anti {r : ℕ} (k : Fin (r + 1)) {t t' : ℕ} (h : t < t') (h' : t' < r) : bat k t' < bat k t := by
  rw [bat_lt k h', bat_lt k (h.trans h')]
  unfold ord
  refine Fin.strictMono_succAbove k (Fin.rev_lt_rev.2 ?_)
  exact h

lemma byIndex_wtA {r M : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : (r : ℝ) / M ≤ γ) (b : ℕ) :
    ByIndex γ (wtA M b : Fin (r + 1) → ℕ → Pt (r + 1) b → ℝ) :=
  ⟨om M, bat, fun j => ⟨one_le_om M j, (om_le M j).trans (by linarith)⟩, bat_ne (by omega), fun k t => bat_per k t,
    fun k t t' h h' => bat_anti k h (by simpa using h'), fun _ _ _ => rfl⟩

/-- The hard example: the star-shaped training rule, correlation `1/2` on the hard side and `κE`
on the easy side, `T` independent noises per sample, feature dimension `b`. -/
noncomputable def duoA (m r M T : ℕ) (hr : 1 ≤ r) (hrM : r ≤ M) {γ : ℝ} (hγ : (r : ℝ) / M ≤ γ) {H : ℝ} (hH : 0 < H) (tau lam : ℝ)
    {κE : ℝ} (hκ : κE ^ 2 ≤ 1) {b : ℕ} (hb : 2 ≤ b) : BatchDuo γ (tabA m r M T hr hH lam) b where
  two_le_b := hb
  Z := Zc m r b T
  Θ := Tz m r b
  E := Ez m r
  S := specA H tau lam m r b b M T
  PH := popC true (1 / 2) m r b T
  PE := popC false κE m r b T
  hypH := hyp_allA hr (by omega) (by omega) hrM hH tau lam true (by norm_num) (by
    have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    exact le_mul_of_one_le_left (Nat.cast_nonneg b) h1)
  hypE := hyp_allA hr (by omega) (by omega) hrM hH tau lam false hκ (by
    have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    exact le_mul_of_one_le_left (Nat.cast_nonneg b) h1)
  trainLoss := fun _ => PsiA m r M T
  isGrad := fun _ e => hasGradientAt_PsiA m r M T e
  byIndex := byIndex_wtA hr hγ b
  sameInit := fun _ _ => rfl
  noMomentum := fun _ => rfl
  noDecay := fun _ => ⟨rfl, rfl⟩

section
variable {m r b M T : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

omit [MeasurableSpace 𝒰] in
lemma path_eqA (hr : 2 ≤ r) (hb : 1 ≤ b) (hT : r ≤ T) (hM : T * r < M) (H tau lam : ℝ) (x : Pt (r + 1) b → Zc m r b T) (u : 𝒰) :
    ((fun (t : Fin (T + 1)) p => ((specA H tau lam m r b b M T).toCV t).loss x p ∅), u)
      = asm H ((fun p => (cvS H tau lam m r b b).loss (fun p => (x p).1) p ∅), (fun p => (x p).2, u)) := by
  unfold asm
  refine Prod.ext (funext fun t => funext fun p => ?_) rfl
  by_cases h : (t : ℕ) < T
  · simp only [h, dite_true]
    exact phiA_early hr hb hM H tau lam x p.1 (x p) ⟨t, h⟩
  · have e : (t : ℕ) = T := by have := t.2; omega
    simp only [h, dite_false]
    rw [e]
    exact phiA_cvS hr hb hT hM H tau lam x p.1 (x p)

lemma Rbar_A (hr : 2 ≤ r) (hb : 1 ≤ b) (hT : r ≤ T) (hM : T * r < M) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (x : Pt (r + 1) b → Zc m r b T) :
    ((specA H tau lam m r b b M T).toCV T).Rbar (popC hd kap m r b T) x
      = (cvS H tau lam m r b b).Rbar (popP hd kap m r b) fun p => (x p).1 :=
  lift_Rbar _ _ (mp_fstC hd kap) (phiA_cvS hr hb hT hM H tau lam) x

lemma measurable_pathA (H tau lam : ℝ) : Measurable fun q : (Pt (r + 1) b → Zp m r b) × ((Pt (r + 1) b → Fin T → ℝ) × 𝒰) =>
    asm H ((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2) :=
  (measurable_asm H).comp (((measurable_tblx (cvS H tau lam m r b b)).comp measurable_fst).prodMk measurable_snd)

lemma cover_pathA (hr : 2 ≤ r) (hb : 1 ≤ b) (hT : r ≤ T) (hM : T * r < M) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Fin (T + 1) → Pt (r + 1) b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((sampleLaw (r + 1) b (popC hd kap m r b T)).prod ν).real
        {q | (((fun (t : Fin (T + 1)) p => ((specA H tau lam m r b b M T).toCV t).loss q.1 p ∅), q.2),
              ((specA H tau lam m r b b M T).toCV T).Rbar (popC hd kap m r b T) q.1) ∈ C}
      = ((sampleLaw (r + 1) b (popP hd kap m r b)).prod ((Measure.pi fun _ : Pt (r + 1) b => gs (Fin T)).prod ν)).real
        {q | (asm H ((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2),
              (cvS H tau lam m r b b).Rbar (popP hd kap m r b) q.1) ∈ C} := by
  have mT := measurable_pathA (b := b) (m := m) (r := r) (T := T) (𝒰 := 𝒰) H tau lam
  have mR : Measurable fun q : (Pt (r + 1) b → Zp m r b) × ((Pt (r + 1) b → Fin T → ℝ) × 𝒰) =>
      (cvS H tau lam m r b b).Rbar (popP hd kap m r b) q.1 := (measurable_Rbarx _ _).comp measurable_fst
  have mS := (mT.prodMk mR) hC
  have h1 := (mp_unzC (K := r + 1) (b := b) (m := m) (r := r) (d := b) (T := T) hd kap ν).measureReal_preimage mS.nullMeasurableSet
  refine Eq.trans ?_ h1
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  rw [path_eqA hr hb hT hM H tau lam q.1 q.2, Rbar_A hr hb hT hM H tau lam hd kap q.1]
  rfl

lemma width_pathA (hr : 2 ≤ r) (hb : 1 ≤ b) (hT : r ≤ T) (hM : T * r < M) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Fin (T + 1) → Pt (r + 1) b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ q, volume {s : ℝ | (((fun (t : Fin (T + 1)) p => ((specA H tau lam m r b b M T).toCV t).loss q.1 p ∅), q.2), s) ∈ C}
          ∂(sampleLaw (r + 1) b (popC hd kap m r b T)).prod ν
      = ∫⁻ q, volume {s : ℝ | (asm H ((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2), s) ∈ C}
          ∂(sampleLaw (r + 1) b (popP hd kap m r b)).prod ((Measure.pi fun _ : Pt (r + 1) b => gs (Fin T)).prod ν) := by
  have mT := measurable_pathA (b := b) (m := m) (r := r) (T := T) (𝒰 := 𝒰) H tau lam
  have mW : Measurable fun q : (Pt (r + 1) b → Zp m r b) × ((Pt (r + 1) b → Fin T → ℝ) × 𝒰) =>
      volume {s : ℝ | (asm H ((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2), s) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp mT
  have h1 := (mp_unzC (K := r + 1) (b := b) (m := m) (r := r) (d := b) (T := T) hd kap ν).lintegral_comp mW
  refine Eq.trans (lintegral_congr fun q => ?_) h1
  rw [path_eqA hr hb hT hM H tau lam q.1 q.2]
  rfl

end

section
variable (m r M T : ℕ) (hr : 2 ≤ r) (hT : r ≤ T) (hM : T * r < M) (hrM : r ≤ M) {γ : ℝ} (hγ : (r : ℝ) / M ≤ γ) {H : ℝ} (hH : 0 < H)
  (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) {b : ℕ} (hb : 2 ≤ b)
include hr hT hM

lemma duoA_s2H : (duoA m r M T (by omega) hrM hγ hH tau lam hκ hb).s2H = (cvS H tau lam m r b b).s2 (popP true (1 / 2) m r b) :=
  lift_s2 _ _ (mp_fstC true (1 / 2)) (phiA_cvS hr (show 1 ≤ b by omega) hT hM H tau lam)
lemma duoA_s2E : (duoA m r M T (by omega) hrM hγ hH tau lam hκ hb).s2E = (cvS H tau lam m r b b).s2 (popP false κE m r b) :=
  lift_s2 _ _ (mp_fstC false κE) (phiA_cvS hr (show 1 ≤ b by omega) hT hM H tau lam)
lemma duoA_dH : (duoA m r M T (by omega) hrM hγ hH tau lam hκ hb).dH = (cvS H tau lam m r b b).Dn (popP true (1 / 2) m r b) :=
  lift_Dn _ _ (mp_fstC true (1 / 2)) (phiA_cvS hr (show 1 ≤ b by omega) hT hM H tau lam)
lemma duoA_dE : (duoA m r M T (by omega) hrM hγ hH tau lam hκ hb).dE = (cvS H tau lam m r b b).Dn (popP false κE m r b) :=
  lift_Dn _ _ (mp_fstC false κE) (phiA_cvS hr (show 1 ≤ b by omega) hT hM H tau lam)

end

theorem asym_full (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : BatchDuo γ κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near ((K : ℝ) - 1) ε ∧ BatchDuo.PathPays.{v} D α δ (√(K : ℝ) - ε) ∧ BatchDuo.PathAlike.{v} D ε := by
  obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 := ⟨K - 1, by omega⟩
  have hr : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hT' : r ≤ T := by omega
  have eK : (((r + 1 : ℕ) : ℝ)) = 1 + (r : ℝ) := by push_cast; ring
  have eK1 : (((r + 1 : ℕ) : ℝ)) - 1 = (r : ℝ) := by push_cast; ring
  obtain ⟨M, hM, hrM, hMγ⟩ : ∃ M : ℕ, T * r < M ∧ r ≤ M ∧ (r : ℝ) / M ≤ γ := by
    refine ⟨max (T * r + 1) ⌈(r : ℝ) / γ⌉₊, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · have h1 : r ≤ T * r := Nat.le_mul_of_pos_left r (by omega)
      exact (h1.trans (Nat.le_succ _)).trans (le_max_left _ _)
    · have h1 : (r : ℝ) / γ ≤ ((max (T * r + 1) ⌈(r : ℝ) / γ⌉₊ : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      have h2 : (0 : ℝ) < ((max (T * r + 1) ⌈(r : ℝ) / γ⌉₊ : ℕ) : ℝ) :=
        by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos (T * r)) (le_max_left _ _)
      rw [div_le_iff₀ hγ] at h1
      rw [div_le_iff₀ h2]; linarith
  obtain ⟨m, H, tau, lam, κE, δ, hH, hκ, hδ, h⟩ := lower_S.{v} r hr1 hα hα1 hε
  refine ⟨tabA m r M T hr1 hH lam, rfl, rfl, δ, hδ, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by omega
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, d9, hD, hA⟩ := h b hb1
  have f1 := duoA_s2H m r M T hr hT' hM hrM hMγ hH tau lam hκ hb
  have f2 := duoA_s2E m r M T hr hT' hM hrM hMγ hH tau lam hκ hb
  have f3 := duoA_dH m r M T hr hT' hM hrM hMγ hH tau lam hκ hb
  have f4 := duoA_dE m r M T hr hT' hM hrM hMγ hH tau lam hκ hb
  refine ⟨duoA m r M T hr1 hrM hMγ hH tau lam hκ hb, fun _ => rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f3, f4]; exact d9
    · rw [f3]; exact d1
    · rw [f4]; exact d2
    · rw [f1, eK1]; exact d3
    · rw [f2]; exact d4
    · rw [f2, f4]; exact d8
    · rw [f1]; exact d5
    · rw [f2]; exact d6
    · rw [f4]; exact d7
  · intro 𝒰 _ ν _ C hC hc
    have mC : MeasurableSet {w : ((Pt (r + 1) b → ℝ) × ((Pt (r + 1) b → Fin T → ℝ) × 𝒰)) × ℝ | (asm H w.1, w.2) ∈ C} :=
      (((measurable_asm H).comp measurable_fst).prodMk measurable_snd) hC
    have e1 := cover_pathA (m := m) hr hb1 hT' hM H tau lam true (1 / 2) ν hC
    have e2 := width_pathA (m := m) hr hb1 hT' hM H tau lam false κE ν hC
    have key := hD ((Pt (r + 1) b → Fin T → ℝ) × 𝒰) ((Measure.pi fun _ : Pt (r + 1) b => gs (Fin T)).prod ν)
      {w | (asm H w.1, w.2) ∈ C} mC (hc.trans_eq e1)
    rw [f4, eK]
    exact key.trans_eq e2.symm
  · intro 𝒰 _ ν _ W hW
    have e1 := cover_pathA (m := m) hr hb1 hT' hM H tau lam true (1 / 2) ν (C := Prod.fst ⁻¹' W) (measurable_fst hW)
    have e2 := cover_pathA (m := m) hr hb1 hT' hM H tau lam false κE ν (C := Prod.fst ⁻¹' W) (measurable_fst hW)
    have key := hA ((Pt (r + 1) b → Fin T → ℝ) × 𝒰) ((Measure.pi fun _ : Pt (r + 1) b => gs (Fin T)).prod ν) {q | asm H q ∈ W}
      (measurable_asm H hW)
    refine le_trans (le_of_eq ?_) key
    exact congrArg₂ (fun u w : ℝ => |u - w|) e1 e2

end PolyPrice.Asym

namespace PolyPrice
open PriceOfTable CVNet
universe v

theorem asym_lower (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : BatchDuo γ κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near ((K : ℝ) - 1) ε ∧ BatchDuo.PathPays.{v} D α δ (√(K : ℝ) - ε) := by
  obtain ⟨κ, h1, h2, δ, hδ, h⟩ := Asym.asym_full.{v} K T hK hT hα hα1 hε hγ
  exact ⟨κ, h1, h2, δ, hδ, fun b hb => (h b hb).imp fun D hD => ⟨hD.1, hD.2.1, hD.2.2.1⟩⟩

theorem asym_alike (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∀ b, 2 ≤ b → ∃ D : BatchDuo γ κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near ((K : ℝ) - 1) ε ∧ BatchDuo.PathAlike.{v} D ε := by
  obtain ⟨κ, h1, h2, δ, hδ, h⟩ := Asym.asym_full.{v} K T hK hT (α := 1 / 2) (by norm_num) (by norm_num) hε hγ
  exact ⟨κ, h1, h2, fun b hb => (h b hb).imp fun D hD => ⟨hD.1, hD.2.1, hD.2.2.2⟩⟩

end PolyPrice
