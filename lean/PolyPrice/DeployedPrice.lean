import PolyPrice.DeployedParams
import PolyPrice.DeployedSwap
import PolyPrice.DeployedRead
import PolyPrice.Widen
/-! # Keeping only the loss tables costs the same factor when the target is the deployed model

* `gapOf`: the size `√n E|R(f_n) - R̄|` of the difference between the two targets;
* `DeployPays`: the price for the target `R(f_n)`, for every measurable confidence set, not only for intervals;
* `target_swap`: on the hard pair a set read from all the loss tables covers `R(f_n)` with at most the probability with which it covers `R̄`,
  up to `s`, once the squashing height is large;
* `lower_high`: the hard pair of the headline can be chosen with the difference of the two targets below any `t > 0`, on both populations
  and for every sample size, and with the price for both targets; the margin `δ` is fixed before `t`;
* `deployed_price`: the statement for the deployed risk.

The factor in the statements is `√(1+c) - ε`: the pair, and with it the table of constants, depends on `ε` through the squashing height. At a
fixed height the difference of the two targets need not vanish in the limit, so no exact constant is claimed for a fixed pair. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u v

/-- The size of the difference between the deployed risk and the average fold risk, in units of `1/√n`. -/
noncomputable def gapOf {κ : Const} (I : Inst.{u} κ) : ℝ := √(I.n) * ∫ x, |I.riskAll x - I.cv.Rbar I.P x| ∂I.law

/-- Probability that the set `C`, read from the `T+1` loss tables of the path and an independent seed, contains the target `g`: on seeing the
tables `t` and the seed `u` one reports `{r | ((t, u), r) ∈ C}`. With `g = R̄` this is `setCover`. -/
noncomputable def setCoverOf {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰] (g : I.Ω → ℝ) (ν : Measure 𝒰)
    (C : Set (((Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  (I.law.prod ν).real {q | ((pathTbl I q.1, q.2), g q.1) ∈ C}

/-- The same probability for the interval `[A, B]`. With `g = R̄` this is `pathCover`. -/
noncomputable def pathCoverOf {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰] (g : I.Ω → ℝ) (ν : Measure 𝒰)
    (A B : (Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ :=
  (I.law.prod ν).real {q | A (pathTbl I q.1, q.2) ≤ g q.1 ∧ g q.1 ≤ B (pathTbl I q.1, q.2)}

lemma setCoverOf_Rbar {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    (C : Set (((Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰) × ℝ)) : setCoverOf I (I.cv.Rbar I.P) ν C = setCover I ν C := rfl

/-- **The price for the deployed target**: every measurable confidence set (not only intervals), read from all the loss tables of the path and
an independent seed, that covers `R(f_n)` on the hard population with probability at least `1-α-δ` has on the easy population an average
length of at least `q` times the usual width `2 z √(D/n)`. -/
def DeployPays {κ : Const} {b : ℕ} (D : Duo κ b) (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
    1 - α - δ ≤ setCoverOf D.hard D.hard.riskAll ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ setSize D.easy ν C

/-- The same price for intervals. -/
lemma DeployPays.interval {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q : ℝ} (h : DeployPays.{v} D α δ q) (𝒰 : Type v) [MeasurableSpace 𝒰]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hc : 1 - α - δ ≤ pathCoverOf D.hard D.hard.riskAll ν A B) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ pathWidth D.easy ν A B :=
  (h 𝒰 ν (Between A B) (measurableSet_between hA hB) hc).trans_eq (setSize_between D.easy ν A B)

/-- If changing the target from `R(f_n)` to `R̄` costs at most `δ/2` of coverage, the price for `R̄` is the price for `R(f_n)`. -/
lemma PathPays.deployed {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q : ℝ} (h : PathPays.{v} D α δ q)
    (hs : ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (C : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
      setCoverOf D.hard D.hard.riskAll ν C ≤ setCover D.hard ν C + δ / 2) : DeployPays.{v} D α (δ / 2) q :=
  fun 𝒰 _ ν _ C hC hc => h 𝒰 ν C hC (by have := hs 𝒰 ν C hC; linarith)

namespace Train
open NetPrice

section
variable {K m r d b T : ℕ} {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- The probability that a set read from all the tables covers a target that depends on the sample through its first coordinates: it is that of
a set read from one table and a seed. -/
lemma cover_path_of (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {gC : (Pt K b → Zc m r d T) → ℝ} {gP : (Pt K b → Zp m r d) → ℝ} (mg : Measurable gP) (hg : ∀ x, gC x = gP fun p => (x p).1)
    {C : Set (((Fin (T + 1) → Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((sampleLaw K b (popC hd kap m r d T)).prod ν).real
        {q | (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1 p ∅), q.2), gC q.1) ∈ C}
      = ((sampleLaw K b (popP hd kap m r d)).prod ((Measure.pi fun _ : Pt K b => NetPrice.gs (Fin T)).prod ν)).real
        {q | (asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), gP q.1) ∈ C} := by
  have mT := measurable_path (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) (𝒰 := 𝒰) H tau lam
  have mR : Measurable fun q : (Pt K b → Zp m r d) × ((Pt K b → Fin T → ℝ) × 𝒰) => gP q.1 := mg.comp measurable_fst
  have mS := (mT.prodMk mR) hC
  have h1 := (mp_unzC (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) hd kap ν).measureReal_preimage mS.nullMeasurableSet
  refine Eq.trans ?_ h1
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  rw [path_eq hK hb H tau lam q.1 q.2, hg q.1]
  rfl

section
attribute [local irreducible] popP smp tab flM specP

/-- The same probability in the coordinates of the resampling, with the unsquashed table. -/
lemma cover_flat (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (hT : stp r ≤ T) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {gP : (Pt K b → Zp m r d) → ℝ} (mg : Measurable gP) {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((sampleLaw K b (popP hd kap m r d)).prod ν).real
        {q | (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), gP q.1) ∈ C}
      = ((flM K b m r d).prod ν).real
        {w | ((tab hd tau lam kap w.1, w.2), gP (smp hd kap w.1)) ∈ {w : ((Pt K b → ℝ) × 𝒰) × ℝ | (((fun p => sq H (w.1.1 p)), w.1.2), w.2) ∈ C}} := by
  have m1 : Measurable fun q : (Pt K b → Zp m r d) × 𝒰 =>
      (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), gP q.1) :=
    (((measurable_tblx ((specP H tau lam m r d K b).toCV T)).comp measurable_fst).prodMk measurable_snd).prodMk (mg.comp measurable_fst)
  have h1 := seed_real (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap) ν (m1 hC)
  refine h1.symm.trans (congrArg ((flM K b m r d).prod ν).real (Set.ext fun w => ?_))
  have e : (fun p => ((specP H tau lam m r d K b).toCV T).loss (smp hd kap w.1) p ∅) = fun p => sq H (tab hd tau lam kap w.1 p) :=
    funext fun p => loss_eq hr hcw H tau lam hd kap hT w.1 p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [e]

end

/-- The deployed risk of the constant-step rule, in the coordinates without the clock and the noise. -/
lemma riskC_all (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (H tau lam : ℝ) (hT : stp r ≤ T) (hd : Bool) (kap : ℝ) (x : Pt K b → Zc m r d T)
    (k : Fin K) :
    ∫ ζ, (specC H tau lam m r d K b T).score ζ ((specC H tau lam m r d K b T).read ζ
        ((specC H tau lam m r d K b T).wrun (specC H tau lam m r d K b T).allWt ((specC H tau lam m r d K b T).init k) x T).1)
          ∂popC hd kap m r d T = Ra hd kap H tau lam fun p => (x p).1 := by
  simp only [lossC_all hK hb hr H tau lam hT]
  obtain ⟨x', hx'⟩ : ∃ x', x' = fun p => (x p).1 := ⟨_, rfl⟩
  rw [← hx']
  exact mp_int (mp_fstC hd kap) (F := fun z => sq H (Yf tau (Wa x') (Va x') z + ta lam x'))
    ((measurable_sq H).comp ((measurable_Yf tau _ _).add_const _)).aestronglyMeasurable

end

/-- **Change of target on the hard pair, for every measurable set read from all the loss tables.** For every `s > 0` there is a height `H₁`
such that at every height `H ≥ H₁`, for every sample size, the probability of covering `R(f_n)` on the hard population exceeds the probability
of covering `R̄` by at most `s`. -/
theorem target_swap {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (ht0 : 0 < tau) (ht : tau ^ 2 ≤ 1) {lam : ℝ}
    (hl : lam ≠ 0) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T : ℕ) (hT : stp r ≤ T) {s : ℝ} (hs : 0 < s) :
    ∃ H₁ : ℝ, 1 ≤ H₁ ∧ ∀ (H : ℝ) (hH : 0 < H), H₁ ≤ H → ∀ (b : ℕ) (hb : 2 ≤ b) (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰)
      [IsProbabilityMeasure ν] (C : Set (((Fin (T + 1) → Pt K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
      setCoverOf (duoC hK hH tau lam hκ T m r hb).hard (duoC hK hH tau lam hκ T m r hb).hard.riskAll ν C
        ≤ setCover (duoC hK hH tau lam hκ T m r hb).hard ν C + s := by
  obtain ⟨H₁, h1, h2⟩ := pair_swap.{v} hK hr hm ht0 ht hl true (kap := 1 / 2) (by norm_num) hs
  refine ⟨H₁, h1, fun H hH hHH b hb 𝒰 _ ν _ C hC => ?_⟩
  have hb1 : 1 ≤ b := by omega
  have hcw := cw_eq (b := b) hK hb1
  have mC : MeasurableSet {w : ((Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰)) × ℝ | (asm H w.1, w.2) ∈ C} :=
    (((measurable_asm H).comp measurable_fst).prodMk measurable_snd) hC
  have mC1 : MeasurableSet {w : ((Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰)) × ℝ | (((fun p => sq H (w.1.1 p)), w.1.2), w.2)
      ∈ {w : ((Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰)) × ℝ | (asm H w.1, w.2) ∈ C}} :=
    (((((measurable_sqv H).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
      measurable_snd) : Measurable _) mC
  have mR := measurable_Rbarx ((specP H tau lam m r ((K - 1) * b) K b).toCV T) (popP true (1 / 2) m r ((K - 1) * b))
  have mA := measurable_Ra (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) true (1 / 2) H tau lam
  have a1 := cover_path_of (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam true (1 / 2) ν mA
    (fun x => riskC_all hK hb1 hr H tau lam hT true (1 / 2) x ⟨0, by omega⟩) hC
  have a2 := cover_path (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam true (1 / 2) ν hC
  have b1 := cover_flat (m := m) (r := r) hr hcw hT H tau lam true (1 / 2)
    ((Measure.pi fun _ : Pt K b => NetPrice.gs (Fin T)).prod ν) mA mC
  have b2 := cover_flat (m := m) (r := r) hr hcw hT H tau lam true (1 / 2)
    ((Measure.pi fun _ : Pt K b => NetPrice.gs (Fin T)).prod ν) mR mC
  have key := h2 b T hb1 hT H hHH ((Pt K b → Fin T → ℝ) × 𝒰) ((Measure.pi fun _ : Pt K b => NetPrice.gs (Fin T)).prod ν) _ mC1
  exact (a1.trans b1).trans_le (key.trans (add_le_add (a2.trans b2).symm.le le_rfl))

end Train

/-- **The hard pair, with the two targets as close as one likes and the same price for both.** The margin `δ` is fixed first; for every
`t > 0` there is one table `κ` such that every `b ≥ 2` has a rule with constant step size one and two populations in the class of `κ`, with the
four numbers and the price of `headline_path`, with the same price for the target `R(f_n)`, and with `√n E|R(f_n) - R̄| ≤ t` on both
populations. -/
theorem lower_high (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∀ b, 2 ≤ b → ∃ D : Duo κ b,
      (∀ s, D.S.lr s = 1) ∧ D.Near (cKT K T) ε ∧ PathPays.{v} D α δ (√(1 + cKT K T) - ε) ∧
        DeployPays.{v} D α δ (√(1 + cKT K T) - ε) ∧ PathAlike.{v} D ε ∧ gapOf D.hard ≤ t ∧ gapOf D.easy ≤ t := by
  obtain ⟨m, r, tau, lam, κE, hκ, δ, H₀, hδ, hH₀, hm, hr, hstp, ht0, ht2, hl, h⟩ :=
    Train.lower_params_high.{v} core var_id K T hK hT hα hα1 hε
  obtain ⟨C, hC, hgap⟩ := Train.pair_gap hK hr hm ht2 lam
  obtain ⟨H₁, hH₁, hswap⟩ := Train.target_swap.{v} hK hr hm ht0 ht2 hl hκ T hstp (half_pos hδ)
  refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = max (max H₀ H₁) (C / t) := ⟨_, rfl⟩
  have h1 : H₀ ≤ H := hHd ▸ (le_max_left _ _).trans (le_max_left _ _)
  have h3 : H₁ ≤ H := hHd ▸ (le_max_right _ _).trans (le_max_left _ _)
  have h2 : C / t ≤ H := hHd ▸ le_max_right _ _
  have hH1 : 1 ≤ H := hH₀.trans h1
  have hH : 0 < H := by linarith
  have hCt : C / H ≤ t := by rw [div_le_iff₀ hH]; rw [div_le_iff₀ ht] at h2; linarith
  refine ⟨Train.tabC K T m r hK hH lam, rfl, rfl, fun b hb => ?_⟩
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, hD, hA, d9⟩ := h H hH h1 b hb
  have pays : PathPays.{v} (Train.duoC hK hH tau lam hκ T m r hb) α δ (√(1 + cKT K T) - ε) :=
    Train.path_of_table hK hH tau lam hκ T m r hb fun 𝒰 _ ν _ C hC hc => hD 𝒰 ν C hC hc
  refine ⟨Train.duoC hK hH tau lam hκ T m r hb, fun _ => rfl,
    Train.near_C hK hH tau lam hκ T m r hb ⟨d9, d1, d2, d3, d4, d8, d5, d6, d7⟩,
    fun 𝒰 _ ν _ C hC hc => pays 𝒰 ν C hC (by linarith),
    pays.deployed (fun 𝒰 _ ν _ C hC => hswap H hH h3 b hb 𝒰 ν C hC), Train.alike_of_table hK hH tau lam hκ T m r hb hA, ?_, ?_⟩
  · exact (hgap b T (by omega) hstp true (1 / 2) (by norm_num) H hH1 _).trans hCt
  · exact (hgap b T (by omega) hstp false κE hκ H hH1 _).trans hCt

/-- **Keeping only the loss tables costs a factor `√(1+c)` for the deployed model too.** Any number of folds `K ≥ 2` and of steps `T ≥ 1`,
any level `α ∈ (0,1)` and any `ε > 0`, `c = cKT K T`. There are one table `κ` and one margin `δ > 0` such that every `b ≥ 2` has a
training rule with constant step size one and two populations in the class of `κ`, and: every measurable confidence set read from the loss
tables of all `T+1` steps (and an independent seed) that covers the risk of the model trained on all the data with probability at least
`1-α-δ` on the hard population is on the easy population on average at least `√(1+c) - ε` times as long as the usual interval. -/
theorem deployed_price (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Duo κ b,
      (∀ s, D.S.lr s = 1) ∧ D.Near (cKT K T) ε ∧ gapOf D.hard ≤ ε ∧ gapOf D.easy ≤ ε ∧
        DeployPays.{v} D α δ (√(1 + cKT K T) - ε) := by
  obtain ⟨δ, hδ, h⟩ := lower_high.{v} K T hK hT hα hα1 hε
  obtain ⟨κ, h1, h2, h3⟩ := h ε hε
  refine ⟨κ, h1, h2, δ, hδ, fun b hb => ?_⟩
  obtain ⟨D, d1, d2, -, d4, -, d5, d6⟩ := h3 b hb
  exact ⟨D, d1, d2, d5, d6, d4⟩

end PolyPrice
