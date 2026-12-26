import OpenInterp.UsualI
import OpenInterp.EasyLimit
import OpenInterp.HardMeas
import OpenInterp.RefI
/-! # Assembly: the theorem on training to zero error from the facts about training, limits and constants

The first section shows that on the easy family with a normal prior on the location, too, residuals and target follow the
reference experiment. So the usual width is the smallest possible one if only the easy family has to be covered. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## The easy family with a normal prior: joint law of held-out residuals and target -/

section JointEasy
variable {π : IPrm} {K b : ℕ}

/-- Coefficients of (target, residuals) of the easy family in the limit; the location is `τ x₀`. -/
noncomputable def cE (D τ : ℝ) (t c : Option (Pt K b)) : ℝ :=
  match t, c with
  | _, none => τ
  | none, some _ => 0
  | some i, some j => if i = j then √D else 0

lemma cE_none (D τ : ℝ) (x : Option (Pt K b) → ℝ) : ∑ c, cE D τ none c * x c = τ * x none := by
  rw [Fintype.sum_option]
  show τ * x none + ∑ j : Pt K b, 0 * x (some j) = _
  simp

lemma cE_some (D τ : ℝ) (i : Pt K b) (x : Option (Pt K b) → ℝ) : ∑ c, cE D τ (some i) c * x c = τ * x none + √D * x (some i) := by
  rw [Fintype.sum_option]
  show τ * x none + ∑ j : Pt K b, (if i = j then √D else 0) * x (some j) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The same as an invertible linear map. -/
noncomputable def cEe {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) : (Option (Pt K b) → ℝ) ≃ₗ[ℝ] Option (Pt K b) → ℝ :=
  LinearEquiv.ofInjectiveEndo (Matrix.of (cE (K := K) (b := b) D τ)).mulVecLin ((injective_iff_map_eq_zero _).2 fun x hx => by
    have h : ∀ t, ∑ c, cE D τ t c * x c = 0 := fun t => congrFun hx t
    have h0 : x none = 0 := by
      have := h none
      rw [cE_none] at this
      exact (mul_eq_zero.1 this).resolve_left hτ.ne'
    funext t
    cases t with
    | none => exact h0
    | some i =>
      have := h (some i)
      rw [cE_some, h0, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 hD).ne')

/-- Target and residuals of the easy family in their own units, at the location `τ x₀`. -/
noncomputable def TE (π : IPrm) (τ ε : ℝ) (v : Typ K b → ℝ) (x : Option (Pt K b) → ℝ) (t : Option (Pt K b)) : ℝ :=
  t.elim (τ * x none - ε * ((τ * x none) ^ 2 + π.D K b
      + ε ^ 2 * π.θ ^ 2 * Easy.WE π ε v (τ * x none) fun i => x (some i)) / (2 * π.lam0 K b))
    fun i => τ * x none + Easy.YE π ε v (τ * x none) (fun i => x (some i)) i

lemma TE_zero (τ : ℝ) (v : Typ K b → ℝ) (x : Option (Pt K b) → ℝ) (t : Option (Pt K b)) :
    TE π τ 0 v x t = ∑ c, cE (π.D K b) τ t c * x c := by
  cases t with
  | none => rw [cE_none]; show τ * x none - 0 * _ / _ = _; simp
  | some i => rw [cE_some]; show τ * x none + Easy.YE π 0 v _ _ i = _; rw [Easy.YE_zero]

lemma smooth_TE (hθ : 0 < π.θ) (τ : ℝ) (v : Typ K b → ℝ) (x : Option (Pt K b) → ℝ) :
    ContDiffAt ℝ 1 (fun q : (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ) => TE π τ q.1.1 q.1.2 q.2) ((0, v), x) := by
  let P : (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ) → Easy.Vars K b :=
    fun q => ((q.1.1, (q.1.2, τ * q.2 none)), fun i => q.2 (some i))
  have cP : ContDiff ℝ 1 P := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 fun i => ?_)
    fun_prop
  have h1 := fun i => (Easy.smooth_YE hθ v (τ * x none) (fun i => x (some i)) i).comp ((0, v), x) (f := P) cP.contDiffAt
  have h2 := (Easy.smooth_WE hθ v (τ * x none) (fun i => x (some i))).comp ((0, v), x) (f := P) cP.contDiffAt
  refine contDiffAt_pi.2 fun t => ?_
  cases t with
  | none =>
    have h3 : ContDiffAt ℝ 1 (fun q : (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ) =>
      Easy.WE π q.1.1 q.1.2 (τ * q.2 none) fun i => q.2 (some i)) ((0, v), x) := h2
    show ContDiffAt ℝ 1 (fun q : (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ) => τ * q.2 none - q.1.1 * ((τ * q.2 none) ^ 2
      + π.D K b + q.1.1 ^ 2 * π.θ ^ 2 * Easy.WE π q.1.1 q.1.2 (τ * q.2 none) fun i => q.2 (some i)) / (2 * π.lam0 K b)) _
    fun_prop
  | some i =>
    have h3 : ContDiffAt ℝ 1 (fun q : (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ) =>
      Easy.YE π q.1.1 q.1.2 (τ * q.2 none) (fun i => q.2 (some i)) i) ((0, v), x) := h1 i
    show ContDiffAt ℝ 1 (fun q : (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ) => τ * q.2 none
      + Easy.YE π q.1.1 q.1.2 (τ * q.2 none) (fun i => q.2 (some i)) i) _
    fun_prop

/-- The exact formula on the good event. -/
lemma outE_TE (hS : SolFacts) (hK : 1 ≤ K) (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) {ζ : Fin (p ^ 2) → Pt K b → ℝ} (hζ : Good ζ)
    (τ : ℝ) (x : Option (Pt K b) → ℝ) :
    π.outE (τ * x none) (fun i => x (some i)) ζ = π.post p (TE π τ (eps p) (cnt ζ) x) := by
  have l0 := IPrm.lam_pos hπ
  refine Prod.ext (funext fun i => ?_) ?_
  · exact Easy.outE_fst hS hπ.θ_pos hp hζ _ _ i
  · rw [Easy.outE_snd hS hK hπ.θ_pos (IPrm.D_pos hπ).le hp hζ]
    show _ = π.lam0 K b ^ 2 - 2 * π.lam0 K b * eps p * (τ * x none - eps p * ((τ * x none) ^ 2 + π.D K b
      + eps p ^ 2 * π.θ ^ 2 * Easy.WE π (eps p) (cnt ζ) (τ * x none) fun i => x (some i)) / (2 * π.lam0 K b))
    field_simp
    ring

lemma measurable_TE (hS : SolFacts) (hK : 1 ≤ K) (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) {ζ : Fin (p ^ 2) → Pt K b → ℝ}
    (hζ : Good ζ) (τ : ℝ) : Measurable (TE π τ (eps p) (cnt ζ)) := by
  have l0 := (IPrm.lam_pos hπ).ne'
  have e0 := (OpenPrice.eps_pos hp).ne'
  have m : Measurable fun x : Option (Pt K b) → ℝ => (π.outE (τ * x none) (fun i => x (some i)) ζ : (Pt K b → ℝ) × ℝ) := by
    have h := (measurable_outE hS hπ hp).comp (by fun_prop : Measurable fun x : Option (Pt K b) → ℝ =>
      ((τ * x none, ((fun i => x (some i)), ζ)) : ℝ × (Pt K b → ℝ) × (Fin (p ^ 2) → Pt K b → ℝ)))
    have e : (fun c : ℝ × (Pt K b → ℝ) × (Fin (p ^ 2) → Pt K b → ℝ) => gd c.2.2 (π.outE c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ))
        ∘ (fun x : Option (Pt K b) → ℝ => ((τ * x none, ((fun i => x (some i)), ζ)) : ℝ × (Pt K b → ℝ) × (Fin (p ^ 2) → Pt K b → ℝ)))
        = fun x => (π.outE (τ * x none) (fun i => x (some i)) ζ : (Pt K b → ℝ) × ℝ) := funext fun x => gd_good hζ _
    rwa [e] at h
  refine Measurable.of_eval fun t => ?_
  cases t with
  | none =>
    have e : (fun x => TE π τ (eps p) (cnt ζ) x none)
        = fun x => (π.lam0 K b ^ 2 - (π.outE (τ * x none) (fun i => x (some i)) ζ).2) / (2 * π.lam0 K b * eps p) := by
      funext x
      rw [outE_TE hS hK hπ hp hζ]
      show _ = (π.lam0 K b ^ 2 - (π.lam0 K b ^ 2 - 2 * π.lam0 K b * eps p * TE π τ (eps p) (cnt ζ) x none)) / (2 * π.lam0 K b * eps p)
      field_simp; ring
    rw [e]; fun_prop
  | some i =>
    have e : (fun x => TE π τ (eps p) (cnt ζ) x (some i))
        = fun x => (π.lam0 K b - (π.outE (τ * x none) (fun i => x (some i)) ζ).1 i) / eps p := by
      funext x
      rw [outE_TE hS hK hπ hp hζ]
      show _ = (π.lam0 K b - (π.lam0 K b - eps p * TE π τ (eps p) (cnt ζ) x (some i))) / eps p
      field_simp; ring
    rw [e]; fun_prop

/-- Weight of the table in the target when the location is `N(0, τ²)`. -/
noncomputable def gE (π : IPrm) (K b : ℕ) (τ : ℝ) : ℝ := τ ^ 2 / (π.D K b / (K * b) + τ ^ 2)

/-- In the limit residuals and target follow the reference experiment, with conditional variance `gE · D / n`. -/
lemma cE_law (hK : 1 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) {τ : ℝ} (hτ : 0 < τ) (p : ℕ) :
    (linG (cE (K := K) (b := b) (π.D K b) τ)).map (π.post p) = gaussTarget (easyRef π K b (τ ^ 2) p) (ctr π K b (gE π K b τ))
      (Real.toNNReal ((2 * π.lam0 K b * eps p) ^ 2 * (gE π K b τ * (π.D K b / (K * b))))) := by
  have D0 := IPrm.D_pos hπ
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have Q0 : 0 < π.D K b / (K * b) + τ ^ 2 := by positivity
  have hg : gE π K b τ * (π.D K b / (K * b) + τ ^ 2) = τ ^ 2 := by unfold gE; exact div_mul_cancel₀ _ Q0.ne'
  have g0 : 0 ≤ gE π K b τ := by unfold gE; positivity
  have qD := Real.mul_self_sqrt D0.le
  rw [← CovC.refI_law π hK hb (sq_nonneg τ) (mul_nonneg g0 (by positivity)) p]
  congr 1
  refine CovC.refI_congr hK hb (sq_nonneg τ) D0.le (mul_nonneg g0 (by positivity)) (fun i j => ?_) (fun i => ?_) ?_
  · rw [cE_some]
    show τ * τ + √(π.D K b) * (if j = i then √(π.D K b) else 0) = _
    by_cases h : i = j
    · subst h; simp only [ite_true]; rw [qD]; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  · rw [cE_none, hg]
    show τ * τ = _; ring
  · rw [cE_none]
    show τ * τ = _
    linear_combination -(1 + gE π K b τ) * hg

/-- **Joint law of held-out residuals and target of the easy family**, when the location is `N(0, τ²)`. -/
theorem jointE (h : SolFacts) (hP : PatAll K b) (hK : 1 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
      TVLe (((gaussianReal 0 (Real.toNNReal (τ ^ 2))).prod (drawI K b (p ^ 2))).map
        fun c => gd c.2.2 (π.outE c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ))
        (gaussTarget (easyRef π K b (τ ^ 2) p) (ctr π K b (gE π K b τ))
          (Real.toNNReal ((2 * π.lam0 K b * eps p) ^ 2 * (gE π K b τ * (π.D K b / (K * b)))))) η := by
  have D0 := IPrm.D_pos hπ
  obtain ⟨R, hR⟩ := Hard.good_counts hP (η := η / 2) (by linarith)
  have near := perturb_loc_aff (T := fun ε v x => TE π τ ε v x) (isCompact_closedBall (0 : Typ K b → ℝ) R)
    (cEe (K := K) (b := b) D0 hτ) (ℓ := fun _ _ => 0) (fun v _ => contDiffAt_const)
    (fun v _ x t => by rw [TE_zero, add_zero]; rfl) (fun v _ x => smooth_TE hπ.θ_pos τ v x) (η := η / 2) (by linarith)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (((tendsto_pow_atTop (α := ℕ) two_ne_zero).eventually hR).and
    ((OpenPrice.eps_tendsto.eventually near).and (eventually_ge_atTop 1)))
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨h1, h2, hp1⟩ := hp₀ p hp
  have mP := CovC.measurable_postI (K := K) (b := b) π p
  have mL := measurable_linG (cE (K := K) (b := b) (π.D K b) τ)
  have mp := mp_draw (K := K) (b := b) (p ^ 2) τ
  have mO := measurable_outE (K := K) (b := b) h hπ hp1
  have t := tvLe_mix (Measure.pi fun _ : Fin (p ^ 2) => colLaw K b) (stdG (Option (Pt K b)))
    (F := fun c => gd c.1 (π.outE (τ * c.2 none) (fun i => c.2 (some i)) c.1 : (Pt K b → ℝ) × ℝ))
    (F' := fun c => π.post p fun t => ∑ s, cE (π.D K b) τ t s * c.2 s) (mO.comp mp.measurable) ((mP.comp mL).comp measurable_snd)
    (Hard.measurableSet_good_counts R) (by linarith : (0 : ℝ) ≤ η / 2) h1 fun ζ hζ => by
      have mT := measurable_TE h hK hπ hp1 hζ.1 τ
      have h5 := (h2 (cnt ζ) hζ.2 mT.aemeasurable).map mP
      have mM : Measurable fun (x : Option (Pt K b) → ℝ) t => cEe (K := K) (b := b) D0 hτ x t + 0 := by
        simp only [add_zero]; exact mL
      rw [Measure.map_map mP mT, Measure.map_map mP mM] at h5
      have e1 : (fun x : Option (Pt K b) → ℝ => gd ζ (π.outE (τ * x none) (fun i => x (some i)) ζ : (Pt K b → ℝ) × ℝ))
          = π.post p ∘ TE π τ (eps p) (cnt ζ) := funext fun x => (gd_good hζ.1 _).trans (outE_TE h hK hπ hp1 hζ.1 τ x)
      have e2 : (π.post p ∘ fun (x : Option (Pt K b) → ℝ) t => cEe (K := K) (b := b) D0 hτ x t + 0)
          = fun x => π.post p fun t => ∑ s, cE (π.D K b) τ t s * x s := by
        funext x; simp only [add_zero, Function.comp_apply]; rfl
      rw [← e1, e2] at h5
      exact h5
  have e3 : ((Measure.pi fun _ : Fin (p ^ 2) => colLaw K b).prod (stdG (Option (Pt K b)))).map
      (fun c => π.post p fun t => ∑ s, cE (π.D K b) τ t s * c.2 s) = (linG (cE (K := K) (b := b) (π.D K b) τ)).map (π.post p) := by
    unfold linG
    have h6 := Measure.map_map (μ := (Measure.pi fun _ : Fin (p ^ 2) => colLaw K b).prod (stdG (Option (Pt K b)))) (mP.comp mL)
      measurable_snd
    rw [Measure.map_snd_prod, measure_univ, one_smul] at h6
    rw [Measure.map_map mP mL]
    exact h6.symm
  rw [e3, cE_law hK hb hπ hτ] at t
  have e4 : ((gaussianReal 0 (Real.toNNReal (τ ^ 2))).prod (drawI K b (p ^ 2))) = drawLaw K b (p ^ 2) τ := rfl
  rw [e4, ← mp.map_eq, Measure.map_map mO mp.measurable]
  exact t.mono (by linarith)

/-- A wide prior: the conditional variance of the target is close to `D / n`. -/
lemma gE_wide (hK : 1 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) {δ : ℝ} (hδ : 0 < δ) : ∃ τ : ℝ, 0 < τ ∧ 1 - δ ≤ gE π K b τ := by
  have D0 := IPrm.D_pos hπ
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have n0 : 0 < π.D K b / ((K : ℝ) * b) := by positivity
  refine ⟨√(π.D K b / (K * b) / δ), Real.sqrt_pos.2 (by positivity), ?_⟩
  unfold gE
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  have := div_mul_cancel₀ (π.D K b / ((K : ℝ) * b)) hδ.ne'
  nlinarith

end JointEasy

/-! ## Small lemmas -/

lemma exists_Lam3 (u v w : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ Λ : ℝ, 0 < Λ ∧ (gaussianReal 0 u).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ ∧
    (gaussianReal 0 v).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ ∧ (gaussianReal 0 w).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ := by
  obtain ⟨Λ₁, h0, h1, h2⟩ := exists_Lam u v hδ
  obtain ⟨Λ₂, -, h3, -⟩ := exists_Lam w w hδ
  have key : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ), R ≤ max Λ₁ Λ₂ → μ.real (Set.Icc (-R) R)ᶜ ≤ δ →
      μ.real (Set.Icc (-(max Λ₁ Λ₂)) (max Λ₁ Λ₂))ᶜ ≤ δ := fun μ _ R hR h =>
    (measureReal_mono (Set.compl_subset_compl.2 (Set.Icc_subset_Icc (by linarith) hR))).trans h
  exact ⟨_, h0.trans_le (le_max_left _ _), key _ _ (le_max_left _ _) h1, key _ _ (le_max_left _ _) h2,
    key _ _ (le_max_right _ _) h3⟩

variable {K b : ℕ}

lemma rK_pos (K : ℕ) {x : ℝ} (hx : 0 < x) : 0 < rK K x :=
  div_pos (mul_pos hx (Real.cosh_pos _)) (Real.sinh_pos_iff.2 hx)

/-- For many data points the coverage `tCover` at `t / √(1 + x)`, `x` close to `r`, is close to the normal value at
`t / √(1 + r)`. -/
lemma cover_limit_at (hK : 1 ≤ K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ b : ℕ in atTop, ∀ x : ℝ, |x - r| ≤ ρ →
      |tCover K b (t / √(1 + x)) - (2 * PriceOfTable.Phi (t / √(1 + r)) - 1)| ≤ ε := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => 2 * PriceOfTable.Phi (t / √(1 + x)) - 1 := ⟨_, rfl⟩
  have cF : ContinuousAt F r := by
    have h1 : ContinuousAt (fun x : ℝ => t / √(1 + x)) r := by
      refine continuousAt_const.div (by fun_prop) ?_
      exact (Real.sqrt_pos.2 (by linarith)).ne'
    rw [hF]
    exact ((ContinuousAt.comp (f := fun x : ℝ => t / √(1 + x)) Phi_continuous.continuousAt h1).const_mul 2).sub continuousAt_const
  obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 cF (ε / 2) (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (d / 2) (1 / 2) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) (by norm_num)
  have ρ1 : ρ ≤ d / 2 := by rw [hρ]; exact min_le_left _ _
  have ρ2 : ρ ≤ 1 / 2 := by rw [hρ]; exact min_le_right _ _
  have near : ∀ x, |x - r| ≤ ρ → |F x - F r| < ε / 2 := fun x hx => by
    have := hd (x := x) (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  have lim : ∀ x, Tendsto (fun b => tCover K b (t / √(1 + x))) atTop (𝓝 (F x)) := fun x => by
    rw [hF]; exact tCover_tendsto hK (by positivity)
  refine ⟨ρ, ρ0, ?_⟩
  have ev2 := Metric.tendsto_nhds.1 (lim (r - ρ)) (ε / 2) (by linarith)
  have ev3 := Metric.tendsto_nhds.1 (lim (r + ρ)) (ε / 2) (by linarith)
  filter_upwards [ev2, ev3] with b h2 h3 x hx
  rw [Real.dist_eq] at h2 h3
  have a1 := abs_le.1 hx
  have a3 := abs_lt.1 h2
  have a4 := abs_lt.1 h3
  have a5 := abs_lt.1 (near (r - ρ) (by rw [show r - ρ - r = -ρ by ring, abs_neg, abs_of_pos ρ0]))
  have a6 := abs_lt.1 (near (r + ρ) (by rw [show r + ρ - r = ρ by ring, abs_of_pos ρ0]))
  have b1 : tCover K b (t / √(1 + x)) ≤ tCover K b (t / √(1 + (r - ρ))) :=
    tCover_mono (div_le_div_of_nonneg_left ht (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith)))
  have b2 : tCover K b (t / √(1 + (r + ρ))) ≤ tCover K b (t / √(1 + x)) :=
    tCover_mono (div_le_div_of_nonneg_left ht (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith)))
  have hFm : F r = 2 * PriceOfTable.Phi (t / √(1 + r)) - 1 := by rw [hF]
  rw [← hFm, abs_le]
  constructor <;> linarith

lemma chi_small (K : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, (K : ℝ) * chiTail b s ≤ ε := by
  have h := (chiTail_tendsto hs).const_mul (K : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with b hb using hb.le

/-- What the theorem says about one choice of the constants: `ω` is the scale of the starting point, `W` the width of the
usual interval, `PE` and `PH` are the two families, `|ϑ| ≤ Λ` is the range of the location. This is the text of `Headline` with
three additions. At the end of the second part the usual interval is cut off at the length `W`: the factor `1 + ε` gives coverage
at least `1 - α` on the easy family, the factor `√(1 + r) + ε` on both; these intervals are never longer than `(1 + ε) W` and
`(√(1 + r) + ε) W`. In the last part coverage at least `1 - α - δ` is enough. And sets that are valid on the easy family only have
at least the expected length `(1 - ε) W`. So `W` and `√(1 + r) W` are the smallest worst-case expected lengths on the easy family
for sets that are valid on the easy family and for sets that are valid on both. -/
def Claim.{w} (K b p : ℕ) (κ α ε δ Λ ω W : ℝ) (PE PH : ℝ → Measure (Feat (p + p ^ 2) × ℝ)) : Prop :=
  0 < ω ∧ 0 < W ∧
    (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
      (PE ϑ).map Prod.snd = signCoin ∧ (PH ϑ).map Prod.snd = signCoin ∧
      (PH ϑ).map (fun z => (z.1.1, z.2)) = ((PH ϑ).map fun z => z.1.1).prod signCoin) ∧
    (∀ ϑ, |ϑ| ≤ Λ →
      (1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | AllFit ω x} ∧ 1 - ε ≤ (sampleLaw K b (PH ϑ)).real {x | AllFit ω x} ∧
      |(sampleLaw K b (PE ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PE ϑ) x|
          ≤ widC ω (zq (α / 2)) x / 2} - (1 - α)| ≤ ε ∧
      1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | |widC ω (zq (α / 2)) x - W| ≤ ε * W} ∧
      |(sampleLaw K b (PH ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PH ϑ) x|
          ≤ widC ω (zq (α / 2)) x / 2} - (2 * (gaussianReal 0 1).real (Set.Iic (zq (α / 2) / √(1 + rK K κ))) - 1)| ≤ ε ∧
      1 - α - ε ≤ (sampleLaw K b (PE ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PE ϑ) x|
          ≤ widC ω (√(1 + rK K κ) * zq (α / 2)) x / 2} ∧
      1 - α - ε ≤ (sampleLaw K b (PH ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PH ϑ) x|
          ≤ widC ω (√(1 + rK K κ) * zq (α / 2)) x / 2}) ∧
      1 - α ≤ (sampleLaw K b (PE ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PE ϑ) x|
          ≤ (1 + ε) * min (widC ω (zq (α / 2)) x) W / 2} ∧
      1 - α ≤ (sampleLaw K b (PE ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PE ϑ) x|
          ≤ (√(1 + rK K κ) + ε) * min (widC ω (zq (α / 2)) x) W / 2} ∧
      1 - α ≤ (sampleLaw K b (PH ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PH ϑ) x|
          ≤ (√(1 + rK K κ) + ε) * min (widC ω (zq (α / 2)) x) W / 2}) ∧
    ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (S : Set (Obs K b 𝒰 × ℝ)), MeasurableSet S →
      ((∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ covI ω (PH ϑ) ν S) →
        ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + rK K κ) - ε) * W) ≤ widI ω (PE ϑ) ν S) ∧
      ((∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ covI ω (PE ϑ) ν S) →
        ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((1 - ε) * W) ≤ widI ω (PE ϑ) ν S)

/-- **The assembly**, with the scale of the starting point, the width and the two families written down. The theorem follows
from the facts about training (`h1`, `h2`, `h3`), about many features (`h4`, `h5`) and about the constants (`h6`). The tolerance
`δ` does not depend on the number of data points. -/
theorem explicit_of.{w} (h1 : SolFacts) (h2 : FlowH) (h3 : FlowE) (h4 : ∀ K b, 3 ≤ K → 1 ≤ b → PatAll K b)
    (h5 : ∀ K b (π : IPrm), 3 ≤ K → 1 ≤ b → π.Valid K b → JointH π K b ∧ PivH π K b ∧ TabE π K b ∧ PivE π K b)
    (h6 : Consts) (K : ℕ) (κ α ε : ℝ) (hK : 3 ≤ K) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (δ : ℝ) (b₀ : ℕ), 0 < δ ∧ ∀ b : ℕ, b₀ ≤ b → 1 ≤ b ∧ ∃ (π : IPrm) (Λ : ℝ) (p₀ : ℕ), π.Valid K b ∧ 0 < Λ ∧
      ∀ p : ℕ, p₀ ≤ p → 1 ≤ p ∧
        Claim.{w} K b p κ α ε δ Λ (π.om p) (usualW π K b p (zq (α / 2))) (π.PE K b p) (π.PH K b p) := by
  have r0 := rK_pos K hκ
  have z0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hΦ : 2 * PriceOfTable.Phi (zq (α / 2)) - 1 = 1 - α := by rw [Phi_zq (by linarith) (by linarith)]; ring
  have M1 : 1 ≤ √(1 + rK K κ) := Real.one_le_sqrt.2 (by linarith)
  have M0 : 0 < √(1 + rK K κ) := by linarith
  have t0 : 0 ≤ √(1 + rK K κ) * zq (α / 2) := by positivity
  have hq : √(1 + rK K κ) * zq (α / 2) / √(1 + rK K κ) = zq (α / 2) := by field_simp
  have hmono : PriceOfTable.Phi (zq (α / 2)) ≤ PriceOfTable.Phi (√(1 + rK K κ) * zq (α / 2)) :=
    Phi_strictMono.monotone (le_mul_of_one_le_left z0.le M1)
  obtain ⟨ρ₁, r1, c1⟩ := cover_limit_at (K := K) (by omega) r0.le z0.le (half_pos hε)
  obtain ⟨ρ₂, r2, c2⟩ := cover_limit_at (K := K) (by omega) r0.le t0 (half_pos hε)
  rw [hq] at c2
  -- a factor that is a little larger gives room above `1 - α`, on both families and on the easy family alone
  have t0' : 0 ≤ (√(1 + rK K κ) + ε / 2) * zq (α / 2) := by positivity
  have hq' : zq (α / 2) < (√(1 + rK K κ) + ε / 2) * zq (α / 2) / √(1 + rK K κ) := by
    rw [lt_div_iff₀ M0]; nlinarith
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * PriceOfTable.Phi ((√(1 + rK K κ) + ε / 2) * zq (α / 2) / √(1 + rK K κ)) - 1 - (1 - α) :=
    ⟨_, rfl⟩
  have G0 : 0 < G := by have := Phi_strictMono hq'; rw [hG]; linarith
  have t1' : 0 ≤ (1 + ε / 2) * zq (α / 2) := by positivity
  obtain ⟨G', hG'⟩ : ∃ G', G' = 2 * PriceOfTable.Phi ((1 + ε / 2) * zq (α / 2)) - 1 - (1 - α) := ⟨_, rfl⟩
  have G0' : 0 < G' := by
    have := Phi_strictMono (show zq (α / 2) < (1 + ε / 2) * zq (α / 2) by nlinarith)
    rw [hG']; linarith
  have e1 : 0 < ε / (2 * √(1 + rK K κ) + ε) := by positivity
  have e2 : 0 < ε / (2 * 1 + ε) := by positivity
  obtain ⟨ρ₃, r3, c3⟩ := cover_limit_at (K := K) (by omega) r0.le t0' (show 0 < G / 4 by linarith)
  obtain ⟨δ, δ0, δρ, δ1, δα, hs, hs'⟩ := slack (r := rK K κ) hα hα1 hε (lt_min (lt_min (show 0 < ε / 4 by linarith)
    (lt_min (show 0 < G / 8 by linarith) (show 0 < G' / 8 by linarith))) (lt_min r1 (lt_min r2 r3)))
  have δε : δ ≤ ε / 4 := δρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have δG : δ ≤ G / 8 := δρ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have δG' : δ ≤ G' / 8 := δρ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have δr1 : δ ≤ ρ₁ := δρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have δr2 : δ ≤ ρ₂ := δρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have δr3 : δ ≤ ρ₃ := δρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b₁, hb₁⟩ := h6 K κ δ hK hκ δ0 δ1
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 (((tCover_near (K := K) (by omega) z0.le (half_pos hε)).and
    (tCover_near (K := K) (by omega) t0 (half_pos hε))).and ((c1.and (c2.and c3)).and ((chi_small K hε (half_pos hε)).and
    ((tCover_near (K := K) (by omega) t1' (show 0 < G' / 4 by linarith)).and
      ((chi_small K e1 (show 0 < G / 4 by linarith)).and (chi_small K e2 (show 0 < G' / 4 by linarith)))))))
  refine ⟨δ, max b₁ b₂, δ0, fun b hb => ?_⟩
  obtain ⟨hb1, π, β, γ, s2, hπ, hR, hC, hs2⟩ := hb₁ b ((le_max_left _ _).trans hb)
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4, t6⟩, t5, t8, t9, t10⟩ := hb₂ b ((le_max_right _ _).trans hb)
  have t3' := t3 _ (hC.trans δr1)
  have t4' := t4 _ (hC.trans δr2)
  have t6' := abs_le.1 (t6 _ (hC.trans δr3))
  have CD0 : 0 ≤ π.C K b / π.D K b := div_nonneg (IPrm.C_nonneg) (IPrm.D_pos hπ).le
  have t7 : tCover K b ((√(1 + rK K κ) + ε / 2) * zq (α / 2) / √(1 + π.C K b / π.D K b))
      ≤ tCover K b ((√(1 + rK K κ) + ε / 2) * zq (α / 2)) :=
    tCover_mono (div_le_self t0' (Real.one_le_sqrt.2 (by linarith)))
  rw [hΦ] at t1 t4'
  obtain ⟨τ, τ0, hg⟩ := gE_wide (show 1 ≤ K by omega) hb1 hπ δ0
  obtain ⟨Λ, Λ0, l1, l2, l3⟩ := exists_Lam3 (Real.toNNReal (π.τH ^ 2)) (Real.toNNReal β) (Real.toNNReal (τ ^ 2)) δ0
  obtain ⟨J, QH, T, QE⟩ := h5 K b π hK hb1 hπ
  obtain ⟨p₁, hp₁⟩ := h4 K b hK hb1 δ δ0
  obtain ⟨p₂, hp₂⟩ := J δ δ0
  obtain ⟨p₃, hp₃⟩ := QH Λ δ δ0
  obtain ⟨p₄, hp₄⟩ := T Λ δ δ0
  obtain ⟨p₅, hp₅⟩ := QE Λ δ δ0
  obtain ⟨p₆, hp₆⟩ := jointE h1 (h4 K b hK hb1) (by omega) hb1 hπ τ0 δ0
  refine ⟨hb1, π, Λ, p₁ + p₂ + p₃ + p₄ + p₅ + p₆ + 1, hπ, Λ0, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hpp : p₁ ≤ p ^ 2 := (show p₁ ≤ p by omega).trans (Nat.le_self_pow two_ne_zero p)
  refine ⟨hp1, IPrm.om_pos hπ.θ_pos hp1,
    usualW_pos hπ (by omega) hb1 hp1 z0, fun ϑ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun ϑ hϑ => ?_, fun 𝒰 _ ν _ S hS =>
      ⟨fun hcov => ?_, fun hcov => ?_⟩⟩
  · unfold IPrm.PE; infer_instance
  · unfold IPrm.PH; infer_instance
  · exact label_law _ (measurable_ptE _ _ _ _ _) fun _ => rfl
  · exact label_law _ (measurable_ptH _ _ _ _) fun _ => rfl
  · exact base_indep _ _ _ _
  · obtain ⟨a1, a2, a3⟩ := easy_usual (K := K) (b := b) h1 h3 hπ (by omega) hb1 hp1 (hp₁ _ hpp) (hp₅ p (by omega) ϑ hϑ)
    obtain ⟨b1, b2, b3⟩ := hard_usual h1 h2 hπ (by omega) hb1 hR hp1 (hp₁ p (by omega)) (hp₃ p (by omega) ϑ hϑ)
    have iE : IsProbabilityMeasure (π.PE K b p ϑ) := by unfold IPrm.PE; infer_instance
    have iH : IsProbabilityMeasure (π.PH K b p ϑ) := by unfold IPrm.PH; infer_instance
    have k1 := cut_cover (K := K) (b := b) (ω := π.om p) (W := usualW π K b p (zq (α / 2))) (π.PE K b p ϑ) z0.le one_pos hε
    have k2 := cut_cover (K := K) (b := b) (ω := π.om p) (W := usualW π K b p (zq (α / 2))) (π.PE K b p ϑ) z0.le M0 hε
    have k3 := cut_cover (K := K) (b := b) (ω := π.om p) (W := usualW π K b p (zq (α / 2))) (π.PH K b p ϑ) z0.le M0 hε
    have k4 := (a3 _ (ε / (2 * 1 + ε)) z0).2
    have k5 := (a3 _ (ε / (2 * √(1 + rK K κ) + ε)) z0).2
    have k6 := b3 _ (ε / (2 * √(1 + rK K κ) + ε)) z0
    have k7 := abs_le.1 (a2 ((1 + ε / 2) * zq (α / 2)))
    have k8 := abs_le.1 t8
    have e1 := abs_le.1 (a2 (zq (α / 2)))
    have e2 := abs_le.1 (a2 (√(1 + rK K κ) * zq (α / 2)))
    have e3 := abs_le.1 (b2 (zq (α / 2)))
    have e4 := abs_le.1 (b2 (√(1 + rK K κ) * zq (α / 2)))
    have f1 := abs_le.1 t1
    have f2 := abs_le.1 t2
    have f3 := abs_le.1 t3'
    have f4 := abs_le.1 t4'
    have e5 := abs_le.1 (a2 ((√(1 + rK K κ) + ε / 2) * zq (α / 2)))
    have e6 := abs_le.1 (b2 ((√(1 + rK K κ) + ε / 2) * zq (α / 2)))
    refine ⟨⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩, by linarith, by linarith, by linarith⟩
    · rw [abs_le]; constructor <;> linarith
    · exact (by linarith : 1 - ε ≤ 1 - K * chiTail b ε - (δ + δ)).trans (a3 _ ε z0).1
    · show |_ - (2 * PriceOfTable.Phi (zq (α / 2) / √(1 + rK K κ)) - 1)| ≤ ε
      rw [abs_le]; constructor <;> linarith
    · linarith
    · linarith
  · obtain ⟨ϑ, hϑ, h⟩ := lower_at (α := α + δ) h1 h2 h3 hπ (by omega) hb1 hR hp1 (by linarith) (by linarith) δ1
      (hp₂ p (by omega)) (hp₄ p (by omega)) l1 l2 ν hS fun ϑ hϑ => by have := hcov ϑ hϑ; linarith
    rw [show (α + δ + 5 * δ) / 2 = (α + 6 * δ) / 2 by ring] at h
    refine ⟨ϑ, hϑ, (ENNReal.ofReal_le_ofReal ?_).trans h⟩
    exact lower_compare hπ (by omega) hb1 hp1 (by linarith) δ1.le (zq_pos_iff.2 ⟨by linarith, by linarith⟩).le hs2 hC hs
  · have n0 : 0 < π.D K b / ((K : ℝ) * b) := div_pos (IPrm.D_pos hπ)
      (mul_pos (by exact_mod_cast (show 0 < K by omega)) (by exact_mod_cast hb1))
    obtain ⟨ϑ, hϑ, h⟩ := lower_gen (α := α + δ) h1 h3 hπ (by omega) hb1 (pow_pos τ0 2) (mul_pos (by linarith) n0) hp1 (by linarith)
      (by linarith) δ1 (famE h1 h3 hπ (by omega) hb1 hp1) (measurable_outE h1 hπ hp1) (hp₆ p (by omega)) (hp₄ p (by omega)) l3 l3 ν hS
      fun ϑ hϑ => (show 1 - (α + δ) ≤ 1 - α - δ by linarith).trans (hcov ϑ hϑ)
    rw [show (α + δ + 5 * δ) / 2 = (α + 6 * δ) / 2 by ring] at h
    refine ⟨ϑ, hϑ, (ENNReal.ofReal_le_ofReal ?_).trans h⟩
    exact compare_width hπ hp1 (by linarith) (zq_pos_iff.2 ⟨by linarith, by linarith⟩).le (mul_le_mul_of_nonneg_right hg n0.le) hs'

/-- **The assembly.** -/
theorem headline_of.{w} (h1 : SolFacts) (h2 : FlowH) (h3 : FlowE) (h4 : ∀ K b, 3 ≤ K → 1 ≤ b → PatAll K b)
    (h5 : ∀ K b (π : IPrm), 3 ≤ K → 1 ≤ b → π.Valid K b → JointH π K b ∧ PivH π K b ∧ TabE π K b ∧ PivE π K b)
    (h6 : Consts) : Headline.{w} := by
  intro K κ α ε hK hκ hα hα1 hε
  obtain ⟨δ, b₀, hδ, H⟩ := explicit_of.{w} h1 h2 h3 h4 h5 h6 K κ α ε hK hκ hα hα1 hε
  refine ⟨b₀, fun b hb => ?_⟩
  obtain ⟨-, π, Λ, p₀, -, hΛ, H⟩ := H b hb
  refine ⟨Λ, p₀, hΛ, fun p hp => ?_⟩
  obtain ⟨-, hω, hW, H1, H2, H3⟩ := H p hp
  exact ⟨_, _, _, _, hω, hW, H1, fun ϑ hϑ => (H2 ϑ hϑ).1, fun 𝒰 _ ν _ S hS hcov =>
    (H3 𝒰 ν S hS).1 fun ϑ hϑ => (sub_le_self _ hδ.le).trans (hcov ϑ hϑ)⟩

end OpenInterp
