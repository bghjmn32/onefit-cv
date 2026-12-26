import OpenInterp.MainI
import OpenInterp.FitE
import OpenInterp.HardPiv
import OpenInterp.EasyLimit
import OpenInterp.ConstI
/-! # The theorem on training to zero error

First the theorem. Then two facts that make its statement unambiguous: for **every** training set the gradient flow exists for
all times and is unique (`exists_flow`, `flow_unique`), and the trained models are measurable functions of the sample
(`measurable_fit`), so that every probability in the theorem is the probability of a measurable event. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OpenInterp
open PriceOfTable OpenPrice

/-- **All parts of the proof put together**, with the scale of the starting point, the width and the two families written down.
Compared with `Headline`: sets that cover with probability `1 - α - δ` on the hard family already pay, with a tolerance `δ > 0`
that does not depend on the number of data points; an interval that is never longer than `(√(1 + r) + ε) W` has coverage at
least `1 - α` on both families, so the lower bound is sharp; and `W` is the smallest possible length for sets that are valid on the
easy family only. -/
theorem open_interp_explicit.{w} (K : ℕ) (κ α ε : ℝ) (hK : 3 ≤ K) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (δ : ℝ) (b₀ : ℕ), 0 < δ ∧ ∀ b : ℕ, b₀ ≤ b → 1 ≤ b ∧ ∃ (π : IPrm) (Λ : ℝ) (p₀ : ℕ), π.Valid K b ∧ 0 < Λ ∧
      ∀ p : ℕ, p₀ ≤ p → 1 ≤ p ∧
        Claim.{w} K b p κ α ε δ Λ (π.om p) (usualW π K b p (zq (α / 2))) (π.PE K b p) (π.PH K b p) :=
  explicit_of solFacts flowH flowE (fun K b _ _ => patAll K b)
    (fun K b _ hK hb hπ => ⟨jointH solFacts (patAll K b) hK hb hπ, pivH solFacts (patAll K b) hK hb hπ,
      tabE solFacts hK hb hπ, pivE solFacts hK hb hπ⟩) consts K κ α ε hK hκ hα hα1 hε

/-- **Training to zero error, all predictions revealed.** Two layers, trained by gradient flow from a public starting point
until the training error is zero; the analyst sees all labels and the whole `K × n` table of predictions of the `K` models.
See `Headline` for the statement and `open_interp_spelled` for the statement with every definition written out. -/
theorem open_interp.{w} : Headline.{w} :=
  headline_of solFacts flowH flowE (fun K b _ _ => patAll K b)
    (fun K b _ hK hb hπ => ⟨jointH solFacts (patAll K b) hK hb hπ, pivH solFacts (patAll K b) hK hb hπ,
      tabE solFacts hK hb hπ, pivE solFacts hK hb hπ⟩) consts

/-! ## The gradient flow exists for all times and depends continuously on the data -/

namespace FlowAll
open OpenInterp.Fit

section Exist
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniqueness on a bounded interval. -/
lemma unique_Icc {v : E → E} (hv : ContDiff ℝ 1 v) {γ γ' : ℝ → E} {T : ℝ} (c1 : ContinuousOn γ (Set.Icc 0 T))
    (m1 : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Set.Ici t) t) (c2 : ContinuousOn γ' (Set.Icc 0 T))
    (m2 : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt γ' (v (γ' t)) (Set.Ici t) t) (h0 : γ 0 = γ' 0) :
    Set.EqOn γ γ' (Set.Icc 0 T) := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn c1).union
    (isCompact_Icc.image_of_continuousOn c2)).isBounded.subset_closedBall (0 : E)
  obtain ⟨L, hL⟩ := (hv.contDiffOn (s := Metric.closedBall (0 : E) R)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => Metric.closedBall (0 : E) R) (fun _ _ => hL)
    c1 m1 (fun t ht => hR (Or.inl ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩))
    c2 m2 (fun t ht => hR (Or.inr ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩)) h0

/-- Growth of a flow along `χ · (-∇F)` with a factor `0 ≤ χ ≤ 1` and `F ≥ 0`: at most linear in time. -/
lemma growth {F : E → ℝ} (F0 : ∀ x, 0 ≤ F x) (hd : Differentiable ℝ F) {χ : E → ℝ} (χ0 : ∀ x, 0 ≤ χ x) (χ1 : ∀ x, χ x ≤ 1)
    {γ : ℝ → E} (h : Solves (fun x => χ x • -gradient F x) γ) {t : ℝ} (ht : 0 ≤ t) : ‖γ t‖ ≤ ‖γ 0‖ + F (γ 0) + t := by
  have c1 : ContinuousOn γ (Set.Icc 0 t) := h.continuousOn.mono Set.Icc_subset_Ici_self
  have d1 : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt γ (χ (γ s) • -gradient F (γ s)) (Set.Ici s) s := fun s hs =>
    (h s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)
  have d2 : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun s => ‖γ 0‖ + F (γ 0) + s - F (γ s))
      (1 + χ (γ s) * ‖gradient F (γ s)‖ ^ 2) (Set.Ici s) s := fun s hs => by
    have g := ((hd (γ s)).hasGradientAt.hasFDerivAt).comp_hasDerivWithinAt s (d1 s hs)
    have g' := ((hasDerivWithinAt_id s (Set.Ici s)).const_add (‖γ 0‖ + F (γ 0))).sub g
    refine g'.congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have c2 : ContinuousOn (fun s => ‖γ 0‖ + F (γ 0) + s - F (γ s)) (Set.Icc 0 t) :=
    (continuousOn_const.add continuousOn_id).sub (hd.continuous.comp_continuousOn c1)
  have b := image_norm_le_of_norm_deriv_right_le_deriv_boundary' c1 d1 (by simp) c2 d2 (fun s _ => by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (χ0 _)]
    nlinarith [χ0 (γ s), χ1 (γ s), mul_nonneg (χ0 (γ s)) (sq_nonneg (‖gradient F (γ s)‖ - 1))]) (Set.right_mem_Icc.2 ht)
  exact b.trans (by linarith [F0 (γ t)])

/-- **A gradient flow of a nonnegative function exists for all times.** -/
theorem flow_exists {F : E → ℝ} (F0 : ∀ x, 0 ≤ F x) (hd : Differentiable ℝ F) (hF : ContDiff ℝ 1 fun x => -gradient F x)
    (x₀ : E) : ∃ γ : ℝ → E, γ 0 = x₀ ∧ Solves (fun x => -gradient F x) γ := by
  have r0 : ∀ n : ℕ, 0 < ‖x₀‖ + F x₀ + n + 1 := fun n => by have := F0 x₀; positivity
  let χ : ℕ → ContDiffBump (0 : E) := fun n => ⟨‖x₀‖ + F x₀ + n + 1, ‖x₀‖ + F x₀ + n + 2, r0 n, by linarith⟩
  have ex : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧ Solves (fun x => χ n x • -gradient F x) γ := fun n => by
    have hG : ContDiff ℝ 1 fun x => χ n x • -gradient F x := (χ n).contDiff.smul hF
    have hcs : HasCompactSupport fun x => χ n x • -gradient F x := (χ n).hasCompactSupport.smul_right
    obtain ⟨L, hL⟩ := hG.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
    obtain ⟨M, hM⟩ := hG.continuous.bounded_above_of_compact_support hcs
    exact solves_exists hL (M := M.toNNReal) (fun x => (hM x).trans (Real.le_coe_toNNReal M)) x₀
  choose γ g0 gs using ex
  -- up to time `n + 1` the cut is not felt
  have near : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ n + 1 → HasDerivWithinAt (γ n) (-gradient F (γ n t)) (Set.Ici 0) t :=
    fun n t ht htn => by
      have h1 := growth F0 hd (fun x => (χ n).nonneg) (fun x => (χ n).le_one) (gs n) ht
      rw [g0] at h1
      have h2 : χ n (γ n t) = 1 := (χ n).one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]; show _ ≤ ‖x₀‖ + F x₀ + n + 1; linarith)
      have h3 : HasDerivWithinAt (γ n) (χ n (γ n t) • -gradient F (γ n t)) (Set.Ici 0) t := gs n t ht
      rwa [h2, one_smul] at h3
  have agree : ∀ m n : ℕ, m ≤ n → Set.EqOn (γ m) (γ n) (Set.Icc (0 : ℝ) m) := fun m n hmn => by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine unique_Icc hF ((gs m).continuousOn.mono Set.Icc_subset_Ici_self) (fun t ht => ?_)
      ((gs n).continuousOn.mono Set.Icc_subset_Ici_self) (fun t ht => ?_) ((g0 m).trans (g0 n).symm)
    · exact (near m t ht.1 (by linarith [ht.2])).mono (Set.Ici_subset_Ici.2 ht.1)
    · exact (near n t ht.1 (by linarith [ht.2])).mono (Set.Ici_subset_Ici.2 ht.1)
  let Γ : ℝ → E := fun t => γ ⌈t⌉₊ t
  have key : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ n → Γ t = γ n t := fun n t ht htn =>
    agree _ _ (Nat.ceil_le.2 htn) ⟨ht, Nat.le_ceil t⟩
  refine ⟨Γ, ?_, fun t ht => ?_⟩
  · rw [key 0 0 le_rfl (by simp)]; exact g0 0
  · have h1 : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil t]
    have h2 : Γ =ᶠ[𝓝[Set.Ici 0] t] γ (⌈t⌉₊ + 1) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with s hs hs'
      exact key _ s hs (le_of_lt hs')
    have h3 := near (⌈t⌉₊ + 1) t ht (by push_cast at h1 ⊢; linarith)
    have h4 := key (⌈t⌉₊ + 1) t ht h1.le
    show HasDerivWithinAt Γ (-gradient F (Γ t)) (Set.Ici 0) t
    rw [h4]
    exact h3.congr_of_eventuallyEq h2 h4

/-- **Flows depend continuously on the data.** -/
theorem flow_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {V : X × E → E}
    (hV : ContDiff ℝ 1 V) {γ : X → ℝ → E} {x₀ : E} (g0 : ∀ x, γ x 0 = x₀) (hs : ∀ x, Solves (fun e => V (x, e)) (γ x))
    {B : X → ℝ} (hB : Continuous B) (bd : ∀ x t, 0 ≤ t → ‖γ x t‖ ≤ B x + t) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun x => γ x t := by
  refine continuous_iff_continuousAt.2 fun x₁ => ?_
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn hB.continuousOn
  let r : ℝ := max (‖x₁‖ + 1) (M + t)
  have hW : ContDiff ℝ 1 fun z : X × E => ((0 : X), V z) := contDiff_const.prodMk hV
  obtain ⟨L, hL⟩ := (hW.contDiffOn (s := Metric.closedBall (0 : X × E) r)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have cz : ∀ x, ContinuousOn (fun s => (x, γ x s)) (Set.Icc 0 t) := fun x =>
    continuousOn_const.prodMk ((hs x).continuousOn.mono Set.Icc_subset_Ici_self)
  have dz : ∀ x, ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun s => (x, γ x s)) ((0 : X), V (x, γ x s)) (Set.Ici s) s := fun x s hs' =>
    (hasDerivWithinAt_const s _ x).prodMk ((hs x s hs'.1).mono (Set.Ici_subset_Ici.2 hs'.1))
  have mz : ∀ x ∈ Metric.closedBall x₁ 1, ∀ s ∈ Set.Ico 0 t, (x, γ x s) ∈ Metric.closedBall (0 : X × E) r := fun x hx s hs' => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((?_ : ‖x‖ ≤ ‖x₁‖ + 1).trans (le_max_left _ _)) ((?_ : ‖γ x s‖ ≤ M + t).trans (le_max_right _ _))
    · have h1 : ‖x - x₁‖ ≤ 1 := by rw [← dist_eq_norm]; exact hx
      have h2 := norm_le_norm_add_norm_sub' x x₁
      linarith
    · have h1 := bd x s hs'.1
      have h2 := (le_abs_self _).trans (hM x hx)
      linarith [hs'.2]
  have est : ∀ x ∈ Metric.closedBall x₁ 1, dist (γ x t) (γ x₁ t) ≤ dist x x₁ * Real.exp (L * (t - 0)) := fun x hx => by
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ z => ((0 : X), V z)) (s := fun _ => Metric.closedBall (0 : X × E) r)
      (fun _ _ => hL) (cz x) (dz x) (mz x hx) (cz x₁) (dz x₁) (mz x₁ (Metric.mem_closedBall_self zero_le_one))
      (δ := dist x x₁) (by rw [g0, g0, Prod.dist_eq]; simp) t (Set.right_mem_Icc.2 ht)
    refine le_trans ?_ h
    rw [Prod.dist_eq]; exact le_max_right _ _
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds x₁ one_pos) est) ?_)
  have h : Tendsto (fun x => dist x x₁ * Real.exp (L * (t - 0))) (𝓝 x₁) (𝓝 (dist x₁ x₁ * Real.exp (L * (t - 0)))) :=
    ((continuous_id.dist continuous_const).mul continuous_const).tendsto x₁
  rwa [dist_self, zero_mul] at h

end Exist
/-! ## Limits of measurable families of curves -/

section Limit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Convergence can be read at rational times. -/
lemma tendsto_rat {γ : ℝ → E} (c : ContinuousOn γ (Set.Ici 0)) (e : E) :
    Tendsto γ atTop (𝓝 e) ↔ Tendsto (fun q : ℚ => γ (max (q : ℝ) 0)) atTop (𝓝 e) := by
  constructor
  · intro h
    exact h.comp (tendsto_atTop_mono (fun q : ℚ => le_max_left (q : ℝ) 0) (tendsto_ratCast_atTop_iff.2 tendsto_id))
  · intro h
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by linarith)
    refine ⟨max (Q : ℝ) 0 + 1, fun t ht => ?_⟩
    have t1 : max (Q : ℝ) 0 < t := by linarith
    have t0 : 0 < t := (le_max_right _ _).trans_lt t1
    by_contra hcon
    have h1 : ε / 2 < dist (γ t) e := by linarith [not_lt.1 hcon]
    have ca : ContinuousAt (fun s => dist (γ s) e) t := ((c.continuousAt (Ici_mem_nhds t0)).dist continuousAt_const)
    have ev := (ca.tendsto.eventually (lt_mem_nhds h1)).and (Ioi_mem_nhds t1)
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ev
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (hl.trans hu)
    obtain ⟨a1, a2⟩ := hsub ⟨q1, q2⟩
    have a3 : max (Q : ℝ) 0 < (q : ℝ) := a2
    have q0 : max (q : ℝ) 0 = q := max_eq_left ((le_max_right _ _).trans a3.le)
    have := hQ q (by exact_mod_cast ((le_max_left _ _).trans a3.le : (Q : ℝ) ≤ q))
    rw [q0] at this
    exact absurd a1 (not_lt.2 this.le)

/-- The limit of a measurable family of curves is measurable. -/
theorem measurable_limit {X : Type*} [MeasurableSpace X] {γ : X → ℝ → E} (m : ∀ t, 0 ≤ t → Measurable fun x => γ x t)
    (c : ∀ x, ContinuousOn (γ x) (Set.Ici 0)) (e₀ : E) {G : X → E}
    (h1 : ∀ x, (∃ e, Tendsto (γ x) atTop (𝓝 e)) → Tendsto (γ x) atTop (𝓝 (G x)))
    (h0 : ∀ x, (¬ ∃ e, Tendsto (γ x) atTop (𝓝 e)) → G x = e₀) :
    MeasurableSet {x | ∃ e, Tendsto (γ x) atTop (𝓝 e)} ∧ Measurable G := by
  classical
  have mA : MeasurableSet {x | ∃ e, Tendsto (γ x) atTop (𝓝 e)} := by
    have h := measurableSet_exists_tendsto (l := (atTop : Filter ℚ)) (f := fun (q : ℚ) x => γ x (max (q : ℝ) 0))
      fun q => m _ (le_max_right _ _)
    simpa only [tendsto_rat (c _)] using h
  refine ⟨mA, measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) x => if x ∈ {x | ∃ e, Tendsto (γ x) atTop (𝓝 e)} then γ x n else e₀)
    (fun n => (m n n.cast_nonneg).ite mA measurable_const) (tendsto_pi_nhds.2 fun x => ?_)⟩
  by_cases hx : x ∈ {x | ∃ e, Tendsto (γ x) atTop (𝓝 e)}
  · simp only [ite_eq_left hx]
    exact (h1 x hx).comp tendsto_natCast_atTop_atTop
  · simp only [ite_eq_right hx, h0 x hx]
    exact tendsto_const_nhds

end Limit

/-! ## Training -/

section Training
variable {K b N : ℕ}

lemma trainLoss_nonneg (S : Multiset (Feat N × ℝ)) (θ : Par N 1) : 0 ≤ trainLoss S θ := by
  unfold trainLoss
  refine div_nonneg (Multiset.sum_nonneg fun a ha => ?_) (Nat.cast_nonneg _)
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha
  exact sq_nonneg _

lemma differentiable_trainLoss (S : Multiset (Feat N × ℝ)) : Differentiable ℝ (trainLoss (p := N) (h := 1) S) := fun θ =>
  (hasFDerivAt_trainLoss S θ).differentiableAt

/-- **For every training set the gradient flow exists for all times.** -/
theorem exists_flow (ω : ℝ) (S : Multiset (Feat N × ℝ)) : ∃ γ, IsFlow ω S γ := by
  obtain ⟨γ, h0, h1⟩ := flow_exists (trainLoss_nonneg S) (differentiable_trainLoss S) (contDiff_field S) (start N fun _ => ω)
  exact ⟨γ, h0, h1⟩

/-- Two gradient flows on the same training set agree. -/
theorem flow_unique {ω : ℝ} {S : Multiset (Feat N × ℝ)} {γ γ' : ℝ → Par N 1} (h : IsFlow ω S γ) (h' : IsFlow ω S γ') :
    Set.EqOn γ γ' (Set.Ici 0) := solves_unique (contDiff_field S) h.2 h'.2 (h.1.trans h'.1.symm)

/-- Convergence of training can be read on any flow. -/
lemma trained_iff {ω : ℝ} {S : Multiset (Feat N × ℝ)} {γ : ℝ → Par N 1} (h : IsFlow ω S γ) (θ : Par N 1) :
    Trained ω S θ ↔ Tendsto γ atTop (𝓝 θ) := by
  constructor
  · rintro ⟨γ', h1, h2⟩
    exact h2.congr' ((eventually_ge_atTop 0).mono fun t ht => flow_unique h1 h ht)
  · exact fun h1 => ⟨γ, h, h1⟩

lemma trainLoss_set (x : Pt K b → Feat N × ℝ) (k : Fin K) (θ : Par N 1) : trainLoss (trainSet x k) θ
    = (∑ j ∈ outFold K b k, ((x j).2 - predict θ (x j).1) ^ 2) / ((outFold K b k).card : ℝ) := by
  unfold trainLoss trainSet
  rw [Multiset.map_map, Multiset.card_map]; rfl

lemma contDiff_entry (j : Pt K b) : ContDiff ℝ 1 fun z : (Pt K b → Feat N × ℝ) × Par N 1 => z.1 j :=
  contDiff_pi.1 contDiff_fst j

lemma contDiff_joint_predict (j : Pt K b) :
    ContDiff ℝ 1 fun z : (Pt K b → Feat N × ℝ) × Par N 1 => predict z.2 (z.1 j).1 := by
  have e := contDiff_entry (N := N) j
  have c : ∀ i, ContDiff ℝ 1 fun z : (Pt K b → Feat N × ℝ) × Par N 1 => z.2 i := fun i => (contDiff_coord i).comp contDiff_snd
  unfold predict
  exact (e.fst.fst.add ((c none).mul e.fst.snd.fst)).add
    (ContDiff.sum fun u _ => (contDiff_prod fun l _ => c (some (u, l))).mul (contDiff_pi.1 e.fst.snd.snd u))

lemma contDiff_joint_gvec (j : Pt K b) :
    ContDiff ℝ 1 fun z : (Pt K b → Feat N × ℝ) × Par N 1 => gvec z.2 (z.1 j).1 := by
  have e := contDiff_entry (N := N) j
  have c : ∀ i, ContDiff ℝ 1 fun z : (Pt K b → Feat N × ℝ) × Par N 1 => z.2 i := fun i => (contDiff_coord i).comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  match i with
  | none => exact e.fst.snd.fst
  | some (u, l) => exact (contDiff_prod fun j _ => c (some (u, j))).mul (contDiff_pi.1 e.fst.snd.snd u)

/-- The gradient field is continuously differentiable in data and parameters together. -/
theorem contDiff_joint (k : Fin K) :
    ContDiff ℝ 1 fun z : (Pt K b → Feat N × ℝ) × Par N 1 => -gradient (trainLoss (trainSet z.1 k)) z.2 := by
  have e : ∀ z : (Pt K b → Feat N × ℝ) × Par N 1, -gradient (trainLoss (trainSet z.1 k)) z.2
      = -((-(2 / ((outFold K b k).card : ℝ))) • ∑ j ∈ outFold K b k, ((z.1 j).2 - predict z.2 (z.1 j).1) • gvec z.2 (z.1 j).1) :=
    fun z => by
      rw [gradient_trainLoss]
      unfold trainSet
      rw [Multiset.map_map, Multiset.card_map]; rfl
  simp only [e]
  exact ((ContDiff.sum fun j _ => ((contDiff_entry j).snd.sub (contDiff_joint_predict j)).smul (contDiff_joint_gvec j)).const_smul _).neg

/-- **The trained model of every fold is a measurable function of the sample**, and so is the event that training converges. -/
theorem measurable_fit (ω : ℝ) (k : Fin K) :
    MeasurableSet {x : Pt K b → Feat N × ℝ | ∃ θ, Trained ω (trainSet x k) θ} ∧
      Measurable fun x : Pt K b → Feat N × ℝ => fitInf ω (trainSet x k) := by
  choose γ hγ using fun x : Pt K b → Feat N × ℝ => exists_flow ω (trainSet x k)
  have sv : ∀ x, Solves (fun θ => -gradient (trainLoss (trainSet x k)) θ) (γ x) := fun x => (hγ x).2
  have B : Continuous fun x : Pt K b → Feat N × ℝ =>
      ‖start N fun _ : Fin 1 => ω‖ + trainLoss (trainSet x k) (start N fun _ : Fin 1 => ω) := by
    simp only [trainLoss_set]
    have h1 : ∀ j, Continuous fun x : Pt K b → Feat N × ℝ => predict (start N fun _ : Fin 1 => ω) (x j).1 := fun j =>
      (contDiff_joint_predict j).continuous.comp (continuous_id.prodMk continuous_const)
    fun_prop
  have bd : ∀ (x : Pt K b → Feat N × ℝ) (t : ℝ), 0 ≤ t →
      ‖γ x t‖ ≤ ‖start N fun _ : Fin 1 => ω‖ + trainLoss (trainSet x k) (start N fun _ : Fin 1 => ω) + t := fun x t ht => by
    have h := growth (trainLoss_nonneg (trainSet x k)) (differentiable_trainLoss _) (χ := fun _ => 1) (fun _ => zero_le_one)
      (fun _ => le_rfl) (γ := γ x) (fun s hs => by simpa only [one_smul] using sv x s hs) ht
    rwa [(hγ x).1] at h
  have m : ∀ t, 0 ≤ t → Measurable fun x => γ x t := fun t ht =>
    (flow_continuous (contDiff_joint k) (fun x => (hγ x).1) sv B bd ht).measurable
  have h := measurable_limit m (fun x => (sv x).continuousOn) (start N fun _ => ω)
    (G := fun x => fitInf ω (trainSet x k)) (fun x hx => ?_) fun x hx => ?_
  · simpa only [trained_iff (hγ _)] using h
  · have ex : ∃ θ, Trained ω (trainSet x k) θ := by simpa only [trained_iff (hγ x)] using hx
    unfold fitInf
    rw [dite_eq_left ex]
    exact (trained_iff (hγ x) _).1 ex.choose_spec
  · have ex : ¬ ∃ θ, Trained ω (trainSet x k) θ := by simpa only [trained_iff (hγ x)] using hx
    unfold fitInf
    rw [dite_eq_right ex]

end Training
end FlowAll

/-! ## Every event of the theorem is measurable; accuracy of the trained classifiers -/

/-- The gradient flow has at most one limit, for every training set. -/
lemma trained_unique {N : ℕ} {ω : ℝ} {S : Multiset (Feat N × ℝ)} {ϑ ϑ' : Par N 1} (h : Trained ω S ϑ) (h' : Trained ω S ϑ') :
    ϑ = ϑ' := by
  obtain ⟨γ, h1, h2⟩ := h
  exact tendsto_nhds_unique h2 ((FlowAll.trained_iff h1 _).1 h')

section Events
variable {K b N : ℕ}

lemma measurable_par (i : Option (Fin N × Fin 2)) : Measurable fun θ : Par N 1 => θ i := (Fit.contDiff_coord i).continuous.measurable

/-- All predictions of all models are measurable functions of the sample. -/
theorem measurable_predTab (ω : ℝ) : Measurable (predTab (K := K) (b := b) (N := N) ω) :=
  Measurable.of_eval fun k => Measurable.of_eval fun i => OpenPrice.measurable_predict₂
    (fun j => (measurable_par j).comp (FlowAll.measurable_fit ω k).2) (measurable_fst.comp (measurable_pi_apply i))

/-- The target is a measurable function of the sample, for every population. -/
theorem measurable_Rbar (ω : ℝ) (P : Measure (Feat N × ℝ)) [SFinite P] :
    Measurable fun x : Pt K b → Feat N × ℝ => Rbar (flowRule N ω) P x := by
  unfold Rbar foldRisk
  refine (Finset.measurable_sum _ fun k _ => ?_).div_const _
  have h : Measurable fun q : (Pt K b → Feat N × ℝ) × (Feat N × ℝ) => flowRule N ω (trainSet q.1 k) q.2 := by
    unfold flowRule
    exact ((measurable_snd.comp measurable_snd).sub (OpenPrice.measurable_predict₂
      (fun j => (measurable_par j).comp ((FlowAll.measurable_fit ω k).2.comp measurable_fst))
      (measurable_fst.comp measurable_snd))).pow_const 2
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- `AllFit` read on the trained models. -/
lemma allFit_fitInf {ω : ℝ} {x : Pt K b → Feat N × ℝ} : AllFit ω x ↔ ∀ k, (∃ θ, Trained ω (trainSet x k) θ) ∧
    OpenPrice.trainLoss (trainSet x k) (fitInf ω (trainSet x k)) = 0 := by
  refine forall_congr' fun k => ⟨?_, ?_⟩
  · rintro ⟨θ, a1, a2, a3⟩
    rw [Fit.fitInf_eq a1 a2]; exact ⟨⟨θ, a1⟩, a3⟩
  · rintro ⟨⟨θ, a1⟩, a3⟩
    rw [Fit.fitInf_eq a1 fun θ' h => trained_unique h a1] at a3
    exact ⟨θ, a1, fun θ' h => trained_unique h a1, a3⟩

/-- The event that training succeeds is measurable. -/
theorem measurableSet_allFit (ω : ℝ) : MeasurableSet {x : Pt K b → Feat N × ℝ | AllFit ω x} := by
  simp only [allFit_fitInf, FlowAll.trainLoss_set, Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => (FlowAll.measurable_fit ω k).1.inter (measurableSet_eq_fun ?_ measurable_const)
  refine (Finset.measurable_sum _ fun j _ => ?_).div_const _
  exact ((measurable_snd.comp (measurable_pi_apply j)).sub (OpenPrice.measurable_predict₂
    (fun i => (measurable_par i).comp (FlowAll.measurable_fit ω k).2) (measurable_fst.comp (measurable_pi_apply j)))).pow_const 2

/-- So is the accuracy of every trained classifier. -/
theorem measurable_acc (ω : ℝ) (P : Measure (Feat N × ℝ)) [SFinite P] (k : Fin K) : Measurable fun x : Pt K b → Feat N × ℝ =>
    P.real {s | 0 < s.2 * OpenPrice.predict (fitInf ω (trainSet x k)) s.1} := by
  have h : MeasurableSet {q : (Pt K b → Feat N × ℝ) × (Feat N × ℝ) |
      0 < q.2.2 * OpenPrice.predict (fitInf ω (trainSet q.1 k)) q.2.1} :=
    measurableSet_lt measurable_const ((measurable_snd.comp measurable_snd).mul (OpenPrice.measurable_predict₂
      (fun j => (measurable_par j).comp ((FlowAll.measurable_fit ω k).2.comp measurable_fst))
      (measurable_fst.comp measurable_snd)))
  exact (measurable_measure_prodMk_left h).ennreal_toReal

/-- If held-out points are rarely on the wrong side, then with large probability all `K` classifiers `sign f_k` are accurate at a
new point. -/
theorem acc_of_table (hK : 1 ≤ K) (hb : 1 ≤ b) (ω : ℝ) (P : Measure (Feat N × ℝ)) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε)
    (H : ∀ i : Pt K b, (sampleLaw K b P).real {x | (x i).2 * predTab ω x i.1 i ≤ 0} ≤ ε ^ 2 / K) :
    1 - ε ≤ (sampleLaw K b P).real {x : Pt K b → Feat N × ℝ |
      ∀ k, 1 - ε ≤ P.real {s | 0 < s.2 * OpenPrice.predict (fitInf ω (trainSet x k)) s.1}} := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let W : Fin K → Set ((Pt K b → Feat N × ℝ) × (Feat N × ℝ)) := fun k =>
    {q | q.2.2 * OpenPrice.predict (fitInf ω (trainSet q.1 k)) q.2.1 ≤ 0}
  let bad : Fin K → (Pt K b → Feat N × ℝ) → ℝ := fun k x => P.real (Prod.mk x ⁻¹' W k)
  have key : ∀ k, MeasurableSet (W k) ∧ ((sampleLaw K b P).prod P).real (W k) ≤ ε ^ 2 / K := fun k => by
    have mi : MeasurableSet {x : Pt K b → Feat N × ℝ | (x (k, ⟨0, hb⟩)).2 * predTab ω x k (k, ⟨0, hb⟩) ≤ 0} :=
      measurableSet_le ((measurable_snd.comp (measurable_pi_apply _)).mul
        ((measurable_pi_apply _).comp ((measurable_pi_apply k).comp (measurable_predTab ω)))) measurable_const
    have mp := update_mp P ((k, ⟨0, hb⟩) : Pt K b)
    have e : W k = (fun q : (Pt K b → Feat N × ℝ) × (Feat N × ℝ) => Function.update q.1 (k, ⟨0, hb⟩) q.2) ⁻¹'
        {x | (x (k, ⟨0, hb⟩)).2 * predTab ω x k (k, ⟨0, hb⟩) ≤ 0} := by
      ext q
      have h1 : trainSet (Function.update q.1 (k, ⟨0, hb⟩) q.2) k = trainSet q.1 k := trainSet_update_self q.1 (k, ⟨0, hb⟩) q.2
      show _ ↔ (Function.update q.1 (k, ⟨0, hb⟩) q.2 (k, ⟨0, hb⟩)).2
        * OpenPrice.predict (fitInf ω (trainSet (Function.update q.1 (k, ⟨0, hb⟩) q.2) k))
          (Function.update q.1 (k, ⟨0, hb⟩) q.2 (k, ⟨0, hb⟩)).1 ≤ 0
      rw [h1, Function.update_self]; rfl
    rw [e]
    exact ⟨mp.measurable mi, by rw [mp.measureReal_preimage mi.nullMeasurableSet]; exact H _⟩
  have mbad : ∀ k, Measurable (bad k) := fun k => (measurable_measure_prodMk_left (key k).1).ennreal_toReal
  have markov : ∀ k, (sampleLaw K b P).real {x | ε ≤ bad k x} ≤ ε / K := fun k => by
    have ib : Integrable (bad k) (sampleLaw K b P) :=
      Integrable.of_bound (mbad k).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (measureReal_nonneg : 0 ≤ bad k x)) ib ε
    have h2 : ∫ x, bad k x ∂sampleLaw K b P = ((sampleLaw K b P).prod P).real (W k) := by
      rw [measureReal_def, Measure.prod_apply (key k).1]
      exact integral_toReal (measurable_measure_prodMk_left (key k).1).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)
    have h3 := h1.trans (h2.le.trans (key k).2)
    rw [le_div_iff₀ hK']
    rw [le_div_iff₀ hK', pow_two, mul_assoc] at h3
    exact le_of_mul_le_mul_left h3 hε
  have un : (sampleLaw K b P).real (⋃ k, {x | ε ≤ bad k x}) ≤ ε :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ => markov k).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)))
  have mU : MeasurableSet (⋃ k, {x | ε ≤ bad k x}) := MeasurableSet.iUnion fun k => measurableSet_le measurable_const (mbad k)
  have h1 := probReal_compl_eq_one_sub (μ := sampleLaw K b P) mU
  refine (by rw [h1]; linarith : 1 - ε ≤ (sampleLaw K b P).real (⋃ k, {x | ε ≤ bad k x})ᶜ).trans (measureReal_mono fun x hx k => ?_)
  have hx' : bad k x < ε := not_le.1 fun hc => hx (Set.mem_iUnion.2 ⟨k, hc⟩)
  have e : {s : Feat N × ℝ | 0 < s.2 * OpenPrice.predict (fitInf ω (trainSet x k)) s.1} = (Prod.mk x ⁻¹' W k)ᶜ := by
    ext s; show (0 : ℝ) < _ ↔ ¬ (_ : ℝ) ≤ 0; exact not_le.symm
  show 1 - ε ≤ P.real _
  rw [e, probReal_compl_eq_one_sub (measurable_prodMk_left (key k).1)]
  show 1 - ε ≤ 1 - bad k x
  linarith

end Events

end OpenInterp
