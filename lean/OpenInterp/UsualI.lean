import OpenInterp.LowerI
/-! # The usual interval `R̂ ± t √(D̂/n)` after training to zero error, on both families

On the good event the losses are `R̄ - 2 λ₀ ε · piv_i`. Whether the interval covers depends only on `piv`, whose law is close
to a normal law: independent entries on the easy family, a common part of variance `C/n` on the hard family. The common part does
not change the width, so on both families the interval is rarely longer than usual and can be cut off (`cut_cover`). -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

variable {K b q N : ℕ}

/-! ## Losses in their own units -/

section Units
variable {π : IPrm}

lemma measurable_piv (p : ℕ) : Measurable fun o : (Pt K b → ℝ) × ℝ => (π.piv p o : Pt K b → ℝ) := by
  unfold IPrm.piv; fun_prop

lemma gd_piv (ζ : Fin q → Pt K b → ℝ) (p : ℕ) (o : (Pt K b → ℝ) × ℝ) :
    gd ζ (π.piv p o : Pt K b → ℝ) = π.piv p (gd ζ o) := by
  by_cases h : Good ζ
  · rw [gd_good h, gd_good h]
  · rw [gd_bad h, gd_bad h]; funext i; simp [IPrm.piv]

lemma unit_ne (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) : -(2 * π.lam0 K b * eps p) ≠ 0 := by
  have := eps_pos hp
  have := IPrm.lam_pos hπ
  exact neg_ne_zero.2 (by positivity)

/-- The losses are an affine function of `piv`. -/
lemma loss_piv (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) (o : (Pt K b → ℝ) × ℝ) :
    (fun i => o.1 i ^ 2) = fun i => o.2 + -(2 * π.lam0 K b * eps p) * π.piv p o i := by
  have h := unit_ne hπ hp
  funext i
  unfold IPrm.piv
  rw [mul_div_cancel₀ _ h]; ring

end Units

/-! ## From the sample to the draws -/

section Sample
variable {ω : ℝ} {pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ}
  {out : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → (Pt K b → ℝ) × ℝ} {π : IPrm}

lemma Fam.mpiv (F : Fam ω pt out) (p : ℕ) :
    Measurable fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 (π.piv p (out c.1 c.2) : Pt K b → ℝ) := by
  simp only [gd_piv]
  exact (measurable_piv p).comp F.mout

/-- Coverage of the usual interval from the law of the losses in their own units. -/
theorem Fam.cover (F : Fam ω pt out) (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {δ η : ℝ}
    (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) {R : Measure (Pt K b → ℝ)}
    (h : TVLe ((drawI K b q).map fun c => gd c.2 (π.piv p (out c.1 c.2) : Pt K b → ℝ)) R η) (t : ℝ) :
    |(sampleLaw K b ((ptLaw q).map pt)).real {x | |Rhat (lossTable (flowRule N ω) x)
        - Rbar (flowRule N ω) ((ptLaw q).map pt) x| ≤ widC ω t x / 2} - R.real (pivotEv K b t)| ≤ δ + η := by
  have a := F.event (F.mpiv (π := π) p) hG (measurableSet_pivotEv (K := K) (b := b) t)
    (S := {x | |Rhat (lossTable (flowRule N ω) x) - Rbar (flowRule N ω) ((ptLaw q).map pt) x| ≤ widC ω t x / 2})
    fun s g ζ hζ => by
      have e : widC ω t (mkI pt (s, g, ζ)) / 2
          = t * √(Dhat (lossTable (flowRule N ω) (mkI pt (s, g, ζ))) / ((K : ℝ) * b)) := by
        unfold widC; ring
      show |Rhat (lossTable (flowRule N ω) (mkI pt (s, g, ζ))) - Rbar (flowRule N ω) ((ptLaw q).map pt) (mkI pt (s, g, ζ))|
        ≤ widC ω t (mkI pt (s, g, ζ)) / 2 ↔ _
      rw [e, F.loss s g hζ, (F.flow s g ζ hζ).2.2, loss_piv hπ hp]
      exact pivot_affine hK hb _ (unit_ne hπ hp) t _
  exact (abs_sub_le _ _ _).trans (add_le_add a (h _ (measurableSet_pivotEv t)))

/-- The usual width as a function of the losses in their own units. -/
noncomputable def widV (π : IPrm) (K b p : ℕ) (z : ℝ) (v : Pt K b → ℝ) : ℝ :=
  2 * (z * √((2 * π.lam0 K b * eps p) ^ 2 * Dhat v / ((K : ℝ) * b)))

lemma measurable_widV (p : ℕ) (z : ℝ) : Measurable (widV π K b p z) := by
  have := measurable_Dhat (K := K) (b := b)
  unfold widV; fun_prop

lemma Fam.widC_eq (F : Fam ω pt out) (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) (z : ℝ)
    (s : Pt K b → Bool) (g : Pt K b → ℝ) {ζ : Fin q → Pt K b → ℝ} (hζ : Good ζ) :
    widC ω z (mkI pt (s, g, ζ)) = widV π K b p z (π.piv p (out g ζ)) := by
  unfold widC widV
  rw [F.loss s g hζ, loss_piv hπ hp, Dhat_affine hK hb, neg_sq]

/-- The usual width from the law of the losses in their own units. -/
theorem Fam.width (F : Fam ω pt out) (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {δ η : ℝ}
    (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) {R : Measure (Pt K b → ℝ)}
    (h : TVLe ((drawI K b q).map fun c => gd c.2 (π.piv p (out c.1 c.2) : Pt K b → ℝ)) R η) (z W e : ℝ) :
    |(sampleLaw K b ((ptLaw q).map pt)).real {x | |widC ω z x - W| ≤ e} - R.real {v | |widV π K b p z v - W| ≤ e}|
      ≤ δ + η := by
  have mT : MeasurableSet {v : Pt K b → ℝ | |widV π K b p z v - W| ≤ e} :=
    measurableSet_le ((measurable_widV p z).sub measurable_const).abs measurable_const
  have a := F.event (F.mpiv (π := π) p) hG mT (S := {x | |widC ω z x - W| ≤ e}) fun s g ζ hζ => by
    show |widC ω z (mkI pt (s, g, ζ)) - W| ≤ _ ↔ |widV π K b p z (π.piv p (out g ζ)) - W| ≤ _
    rw [F.widC_eq hπ hK hb hp z s g hζ]
  exact (abs_sub_le _ _ _).trans (add_le_add a (h _ mT))

/-- The usual interval is rarely long, from the law of the losses in their own units. -/
theorem Fam.wide (F : Fam ω pt out) (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {δ η : ℝ}
    (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) {R : Measure (Pt K b → ℝ)}
    (h : TVLe ((drawI K b q).map fun c => gd c.2 (π.piv p (out c.1 c.2) : Pt K b → ℝ)) R η) (z L : ℝ) :
    (sampleLaw K b ((ptLaw q).map pt)).real {x | L < widC ω z x} ≤ R.real {v | L < widV π K b p z v} + (δ + η) := by
  have mT : MeasurableSet {v : Pt K b → ℝ | L < widV π K b p z v} := measurableSet_lt measurable_const (measurable_widV p z)
  have a := F.event (F.mpiv (π := π) p) hG mT (S := {x | L < widC ω z x}) fun s g ζ hζ => by
    show L < widC ω z (mkI pt (s, g, ζ)) ↔ L < widV π K b p z (π.piv p (out g ζ))
    rw [F.widC_eq hπ hK hb hp z s g hζ]
  linarith [(abs_le.1 a).2, (abs_le.1 (h _ mT)).2]

/-- Cut the usual interval off at the length `W`. A slightly larger factor makes up for it, unless the interval is long. -/
lemma cut_cover (μ : Measure (Feat N × ℝ)) [IsProbabilityMeasure μ] {z M ε W : ℝ} (hz : 0 ≤ z) (hM : 0 < M) (hε : 0 < ε) :
    (sampleLaw K b μ).real {x | |Rhat (lossTable (flowRule N ω) x) - Rbar (flowRule N ω) μ x| ≤ widC ω ((M + ε / 2) * z) x / 2}
      ≤ (sampleLaw K b μ).real {x | |Rhat (lossTable (flowRule N ω) x) - Rbar (flowRule N ω) μ x|
          ≤ (M + ε) * min (widC ω z x) W / 2}
        + (sampleLaw K b μ).real {x | (1 + ε / (2 * M + ε)) * W < widC ω z x} := by
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  by_cases h : (1 + ε / (2 * M + ε)) * W < widC ω z x
  · exact Or.inr h
  have hx' : |Rhat (lossTable (flowRule N ω) x) - Rbar (flowRule N ω) μ x| ≤ widC ω ((M + ε / 2) * z) x / 2 := hx
  refine Or.inl (show |_| ≤ _ from hx'.trans ?_)
  have e : widC ω ((M + ε / 2) * z) x = (M + ε / 2) * widC ω z x := by unfold widC; ring
  have w0 : 0 ≤ widC ω z x := by unfold widC; positivity
  have k : (M + ε / 2) * (1 + ε / (2 * M + ε)) = M + ε := by field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rcases le_total (widC ω z x) W with h1 | h1
  · rw [min_eq_left h1]; exact mul_le_mul_of_nonneg_right (by linarith) w0
  · rw [min_eq_right h1, ← k, mul_assoc]
    exact mul_le_mul_of_nonneg_left (not_lt.1 h) (by positivity)

end Sample

/-! ## The easy family -/

section Easy
variable {π : IPrm}

lemma scale_pivot (hK : 1 ≤ K) (hb : 1 ≤ b) {D : ℝ} (hD : 0 < D) (t : ℝ) :
    ((stdG (Pt K b)).map fun g i => √D * g i).real (pivotEv K b t) = tCover K b t := by
  have m : Measurable fun (g : Pt K b → ℝ) i => √D * g i := by fun_prop
  rw [map_measureReal_apply m (measurableSet_pivotEv t), ← std_pivot hK hb t]
  refine congrArg _ (Set.ext fun g => ?_)
  have h := pivot_affine hK hb 0 (Real.sqrt_pos.2 hD).ne' t g
  simp only [zero_add, sub_zero] at h
  exact h

lemma sqrt_near {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have h1 : |x - 1| = |√x - 1| * (√x + 1) := by
    have h2 : x - 1 = (√x - 1) * (√x + 1) := by linear_combination -(Real.sq_sqrt hx)
    rw [h2, abs_mul, abs_of_pos (show 0 < √x + 1 by positivity)]
  rw [h1]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg x])

/-- On the easy family the usual width is close to `usualW` for many data points. -/
lemma scale_width (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) (e : ℝ) :
    1 - K * chiTail b e ≤ ((stdG (Pt K b)).map fun g i => √(π.D K b) * g i).real
      {v | |widV π K b p z v - usualW π K b p z| ≤ e * usualW π K b p z} := by
  have m : Measurable fun (g : Pt K b → ℝ) i => √(π.D K b) * g i := by fun_prop
  have mD := measurable_Dhat (K := K) (b := b)
  have D0 := IPrm.D_pos hπ
  have W0 := usualW_pos hπ hK hb hp hz
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have mS : MeasurableSet {v : Pt K b → ℝ | |widV π K b p z v - usualW π K b p z| ≤ e * usualW π K b p z} :=
    measurableSet_le ((measurable_widV p z).sub measurable_const).abs measurable_const
  have mA : MeasurableSet {g : Pt K b → ℝ | e < |Dhat g - 1|} := measurableSet_lt measurable_const (mD.sub measurable_const).abs
  rw [map_measureReal_apply m mS]
  have h1 := std_Dhat_tail (b := b) hK e
  have h2 : (stdTable K b).real {g | e < |Dhat g - 1|}ᶜ = 1 - (stdTable K b).real {g | e < |Dhat g - 1|} :=
    probReal_compl_eq_one_sub mA
  refine (show _ ≤ (stdTable K b).real {g | e < |Dhat g - 1|}ᶜ by linarith).trans (measureReal_mono fun g hg => ?_)
  have h3 : |Dhat g - 1| ≤ e := not_lt.1 hg
  have h4 : widV π K b p z (fun i => √(π.D K b) * g i) = √(Dhat g) * usualW π K b p z := by
    unfold widV usualW
    rw [Dhat_scale, Real.sq_sqrt D0.le]
    rw [show (2 * π.lam0 K b * eps p) ^ 2 * (π.D K b * Dhat g) / ((K : ℝ) * b)
      = Dhat g * ((2 * π.lam0 K b * eps p) ^ 2 * π.D K b / ((K : ℝ) * b)) by ring, Real.sqrt_mul (Dhat_nonneg hb g)]
    ring
  show |widV π K b p z (fun i => √(π.D K b) * g i) - usualW π K b p z| ≤ e * usualW π K b p z
  rw [h4, show √(Dhat g) * usualW π K b p z - usualW π K b p z = (√(Dhat g) - 1) * usualW π K b p z by ring, abs_mul,
    abs_of_pos W0]
  exact mul_le_mul_of_nonneg_right ((sqrt_near (Dhat_nonneg hb g)).trans h3) W0.le

lemma scale_wide (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) (e : ℝ) :
    ((stdG (Pt K b)).map fun g i => √(π.D K b) * g i).real {v | (1 + e) * usualW π K b p z < widV π K b p z v}
      ≤ K * chiTail b e := by
  have m : Measurable fun (g : Pt K b → ℝ) i => √(π.D K b) * g i := by fun_prop
  have hP : IsProbabilityMeasure ((stdG (Pt K b)).map fun g i => √(π.D K b) * g i) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have mS : MeasurableSet {v : Pt K b → ℝ | |widV π K b p z v - usualW π K b p z| ≤ e * usualW π K b p z} :=
    measurableSet_le ((measurable_widV p z).sub measurable_const).abs measurable_const
  have h := scale_width (K := K) (b := b) hπ hK hb hp hz e
  have h1 := probReal_compl_eq_one_sub (μ := (stdG (Pt K b)).map fun g i => √(π.D K b) * g i) mS
  have sub : {v : Pt K b → ℝ | (1 + e) * usualW π K b p z < widV π K b p z v}
      ⊆ {v : Pt K b → ℝ | |widV π K b p z v - usualW π K b p z| ≤ e * usualW π K b p z}ᶜ := by
    intro v hv hc
    have hv' : (1 + e) * usualW π K b p z < widV π K b p z v := hv
    have hc' : |widV π K b p z v - usualW π K b p z| ≤ e * usualW π K b p z := hc
    linarith [(abs_le.1 hc').2]
  exact (measureReal_mono sub).trans (h1.le.trans (by linarith))

/-- **The usual interval on the easy family**: training succeeds, coverage is the one for independent losses, and the width is
the usual one. -/
theorem easy_usual (h1 : SolFacts) (h3 : FlowE) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {δ η ϑ : ℝ}
    (hG : 1 - δ ≤ (Measure.pi fun _ : Fin (p ^ 2) => colLaw K b).real {ζ | Good ζ})
    (hP : TVLe ((drawI K b (p ^ 2)).map fun c => gd c.2 (π.piv p (π.outE ϑ c.1 c.2) : Pt K b → ℝ))
      ((stdG (Pt K b)).map fun g i => √(π.D K b) * g i) η) :
    1 - δ ≤ (sampleLaw K b (π.PE K b p ϑ)).real {x | AllFit (π.om p) x} ∧
    (∀ t : ℝ, |(sampleLaw K b (π.PE K b p ϑ)).real {x | |Rhat (lossTable (flowRule _ (π.om p)) x)
        - Rbar (flowRule _ (π.om p)) (π.PE K b p ϑ) x| ≤ widC (π.om p) t x / 2} - tCover K b t| ≤ δ + η) ∧
    ∀ z e : ℝ, 0 < z → 1 - K * chiTail b e - (δ + η) ≤ (sampleLaw K b (π.PE K b p ϑ)).real
        {x | |widC (π.om p) z x - usualW π K b p z| ≤ e * usualW π K b p z} ∧
      (sampleLaw K b (π.PE K b p ϑ)).real {x | (1 + e) * usualW π K b p z < widC (π.om p) z x} ≤ K * chiTail b e + (δ + η) := by
  have F := famE (K := K) (b := b) h1 h3 hπ hK hb hp ϑ
  refine ⟨F.fit hG, fun t => ?_, fun z e hz => ⟨?_, (F.wide hπ (by omega) hb hp hG hP z _).trans
    (add_le_add_left (scale_wide hπ (by omega) hb hp hz e) _)⟩⟩
  · have h := F.cover hπ (by omega) hb hp hG hP t
    rw [scale_pivot (by omega) hb (IPrm.D_pos hπ)] at h
    exact h
  · have h := (abs_le.1 (F.width hπ (by omega) hb hp hG hP z (usualW π K b p z) (e * usualW π K b p z))).1
    have h' := scale_width (K := K) (b := b) hπ (by omega) hb hp hz e
    have h'' : 1 - K * chiTail b e - (δ + η) ≤ (sampleLaw K b ((ptLaw (p ^ 2)).map
      (ptE p (p ^ 2) (π.lam0 K b - eps p * ϑ) (eps p * √(π.D K b)) (1 / p)))).real
        {x | |widC (π.om p) z x - usualW π K b p z| ≤ e * usualW π K b p z} := by linarith
    exact h''

end Easy

/-! ## The hard family -/

section Hard
variable {π : IPrm} {β γ s2 : ℝ}

/-- Covariance of the losses in their own units in the limit: `C/n` everywhere plus `D` on the diagonal. -/
lemma gram_piv (hR : Ref π K b β γ s2) (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    ∑ c, (π.uu (some i) c - π.uu none c) * (π.uu (some j) c - π.uu none c)
      = ∑ o, zref (π.C K b / ((K : ℝ) * b)) (π.D K b) i o * zref (π.C K b / ((K : ℝ) * b)) (π.D K b) j o := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hD := IPrm.D_pos hπ
  have hC := IPrm.C_nonneg (π := π) (K := K) (b := b)
  obtain ⟨κ₀, hκ⟩ := hR.cross
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (K : ℝ) * b := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  have card : ((Finset.univ : Finset (Pt K b)).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn]; push_cast; ring
  obtain ⟨e, he⟩ : ∃ e, e = ∑ c, π.uu (none : Option (Pt K b)) c * π.uu none c := ⟨_, rfl⟩
  -- the variance of the average fixes `β - 2 κ₀ + e`
  have s1 : ∑ c, (∑ i : Pt K b, π.uu (some i) c) ^ 2 = n * (n * β + π.D K b) := by
    have a : ∀ c, (∑ i : Pt K b, π.uu (some i) c) ^ 2 = ∑ i : Pt K b, ∑ j : Pt K b, π.uu (some i) c * π.uu (some j) c :=
      fun c => by rw [pow_two, Finset.sum_mul_sum]
    simp only [a]
    rw [Finset.sum_comm]
    have a' : ∀ i : Pt K b, ∑ c, ∑ j : Pt K b, π.uu (some i) c * π.uu (some j) c = n * β + π.D K b := fun i => by
      rw [Finset.sum_comm]
      simp only [hR.tab, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    simp only [a', Finset.sum_const, nsmul_eq_mul, card]
  have s2' : ∑ c, π.uu (none : Option (Pt K b)) c * ∑ i : Pt K b, π.uu (some i) c = n * κ₀ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hκ, Finset.sum_const, nsmul_eq_mul, card]
  have s3 : β - 2 * κ₀ + e = π.C K b / n := by
    have h := hR.piv
    rw [← hn] at h
    have a : ∀ c, ((∑ i : Pt K b, π.uu (some i) c) / n - π.uu none c) ^ 2 = (n ^ 2)⁻¹ * (∑ i : Pt K b, π.uu (some i) c) ^ 2
        - 2 * n⁻¹ * (π.uu none c * ∑ i : Pt K b, π.uu (some i) c) + π.uu none c * π.uu none c := fun c => by
      field_simp; ring
    simp only [a] at h
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s1, s2', ← he] at h
    field_simp at h ⊢
    nlinarith
  have a : ∀ c, (π.uu (some i) c - π.uu none c) * (π.uu (some j) c - π.uu none c)
      = π.uu (some i) c * π.uu (some j) c - π.uu none c * π.uu (some i) c - π.uu none c * π.uu (some j) c
        + π.uu none c * π.uu none c := fun c => by ring
  simp only [a, Finset.sum_add_distrib, Finset.sum_sub_distrib, hR.tab, hκ, ← he]
  rw [Fintype.sum_option, ← hn]
  have r : zref (π.C K b / n) (π.D K b) i none * zref (π.C K b / n) (π.D K b) j none
      + ∑ a : Pt K b, zref (π.C K b / n) (π.D K b) i (some a) * zref (π.C K b / n) (π.D K b) j (some a)
      = π.C K b / n + if i = j then π.D K b else 0 := by
    show √(π.C K b / n) * √(π.C K b / n)
      + ∑ a : Pt K b, (if i = a then √(π.D K b) else 0) * (if j = a then √(π.D K b) else 0) = _
    rw [Real.mul_self_sqrt (by positivity)]
    congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero,
      Real.mul_self_sqrt hD.le]
  rw [r, ← s3]; ring

/-- A common part of the losses does not change the width. -/
lemma common_wide (hK : 1 ≤ K) (hb : 1 ≤ b) (c D : ℝ) (p : ℕ) (z L : ℝ) :
    (linG (zref (K := K) (b := b) c D)).real {v | L < widV π K b p z v}
      = ((stdG (Pt K b)).map fun g i => √D * g i).real {v | L < widV π K b p z v} := by
  have mT : MeasurableSet {v : Pt K b → ℝ | L < widV π K b p z v} := measurableSet_lt measurable_const (measurable_widV p z)
  have m : Measurable fun (g : Pt K b → ℝ) i => √D * g i := by fun_prop
  unfold linG
  rw [map_measureReal_apply (by fun_prop) mT, map_measureReal_apply m mT]
  refine Eq.trans ?_ (mp_tl.measureReal_preimage (m mT).nullMeasurableSet)
  refine congrArg _ (Set.ext fun x => ?_)
  show L < widV π K b p z (fun i => ∑ o, zref c D i o * x o) ↔ L < widV π K b p z (fun i => √D * tl' x i)
  rw [zref_apply]
  unfold widV
  rw [Dhat_affine hK hb, Dhat_scale]

/-- **The usual interval on the hard family**: training succeeds, coverage is the one for losses with a common part, and the
interval is rarely longer than usual. -/
theorem hard_usual (h1 : SolFacts) (h2 : FlowH) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hR : Ref π K b β γ s2) {p : ℕ}
    (hp : 1 ≤ p) {δ η ϑ : ℝ} (hG : 1 - δ ≤ (Measure.pi fun _ : Fin p => colLaw K b).real {ζ | Good ζ})
    (hP : TVLe ((drawI K b p).map fun c => gd c.2 (π.piv p (π.outH ϑ c.1 c.2) : Pt K b → ℝ))
      (linG fun (i : Pt K b) c => π.uu (some i) c - π.uu none c) η) :
    1 - δ ≤ (sampleLaw K b (π.PH K b p ϑ)).real {x | AllFit (π.om p) x} ∧
    (∀ t : ℝ, |(sampleLaw K b (π.PH K b p ϑ)).real {x | |Rhat (lossTable (flowRule _ (π.om p)) x)
        - Rbar (flowRule _ (π.om p)) (π.PH K b p ϑ) x| ≤ widC (π.om p) t x / 2}
      - tCover K b (t / √(1 + π.C K b / π.D K b))| ≤ δ + η) ∧
    ∀ z e : ℝ, 0 < z → (sampleLaw K b (π.PH K b p ϑ)).real {x | (1 + e) * usualW π K b p z < widC (π.om p) z x}
      ≤ K * chiTail b e + (δ + η) := by
  have F := famH (K := K) (b := b) h1 h2 hπ hK hb hp ϑ
  rw [linG_congr (gram_piv hR hπ (by omega) hb)] at hP
  refine ⟨F.fit hG, fun t => ?_, fun z e hz => (F.wide hπ (by omega) hb hp hG hP z _).trans (add_le_add_left ?_ _)⟩
  · have h := F.cover hπ (by omega) hb hp hG hP t
    rw [gauss_pivot (by omega) hb IPrm.C_nonneg (IPrm.D_pos hπ)] at h
    exact h
  · rw [common_wide (by omega) hb]
    exact scale_wide hπ (by omega) hb hp hz e

end Hard

/-! ## Held-out points on the wrong side -/

section Wrong
variable {K b N q : ℕ}

/-- On the good event a held-out point is on the wrong side exactly when its residual is at least `1`. -/
lemma Fam.wrong {ω : ℝ} {pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ} {out : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → (Pt K b → ℝ) × ℝ}
    (F : Fam ω pt out) {δ : ℝ} (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) (i : Pt K b) :
    (sampleLaw K b ((ptLaw q).map pt)).real {x | (x i).2 * predTab ω x i.1 i ≤ 0}
      ≤ ((drawI K b q).map fun c => gd c.2 ((out c.1 c.2).1 : Pt K b → ℝ)).real {v | 1 ≤ v i} + δ := by
  have mf : Measurable fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 ((out c.1 c.2).1 : Pt K b → ℝ) := by
    have e : (fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 ((out c.1 c.2).1 : Pt K b → ℝ))
        = fun c => (gd c.2 (out c.1 c.2)).1 := funext fun c => gd_fst _ _
    rw [e]; exact measurable_fst.comp F.mout
  have h := F.event (f := fun g ζ => ((out g ζ).1 : Pt K b → ℝ)) mf hG (T := {v | 1 ≤ v i})
    (measurableSet_le measurable_const (measurable_pi_apply i)) (S := {x | (x i).2 * predTab ω x i.1 i ≤ 0}) fun t g ζ hζ => by
      have h1 : (mkI pt (t, g, ζ) i).2 = lab t i := F.label _
      have h2 : lab t i ^ 2 = 1 := sg_sq _
      show (mkI pt (t, g, ζ) i).2 * predTab ω (mkI pt (t, g, ζ)) i.1 i ≤ 0 ↔ 1 ≤ (out g ζ).1 i
      rw [h1, (F.flow t g ζ hζ).2.1]
      unfold tabOf
      rw [ite_eq_left rfl, ← mul_assoc, ← pow_two, h2, one_mul, sub_nonpos]
  linarith [(abs_le.1 h).2]

variable {π : IPrm}

/-- Easy family: held-out points are rarely on the wrong side. -/
lemma wrong_easy (h1 : SolFacts) (h3 : FlowE) (hP : PatAll K b) (hT : TabE π K b) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ → ∀ i : Pt K b,
      (sampleLaw K b (π.PE K b p ϑ)).real {x | (x i).2 * predTab (π.om p) x i.1 i ≤ 0} ≤ δ := by
  obtain ⟨p₁, hp₁⟩ := hP (δ / 3) (by linarith)
  obtain ⟨p₂, hp₂⟩ := hT Λ (δ / 3) (by linarith)
  obtain ⟨R, hR⟩ := exists_ball (stdG (Pt K b)) (η := δ / 3) (by linarith)
  have ev : ∀ᶠ e in 𝓝 (0 : ℝ), e * (Λ + √(π.D K b) * |R|) < 1 - π.lam0 K b := by
    have c1 : Continuous fun e : ℝ => e * (Λ + √(π.D K b) * |R|) := by fun_prop
    exact c1.continuousAt.eventually_lt continuousAt_const (by simpa using IPrm.lam_lt hπ hK hb)
  obtain ⟨p₃, hp₃⟩ := eventually_atTop.1 (eps_tendsto.eventually ev)
  refine ⟨p₁ + p₂ + p₃ + 1, fun p hp ϑ hϑ i => ?_⟩
  have hpp : p₁ ≤ p ^ 2 := (show p₁ ≤ p by omega).trans (Nat.le_self_pow two_ne_zero p)
  have h := (famE (b := b) h1 h3 hπ hK hb (show 1 ≤ p by omega) ϑ).wrong (hp₁ _ hpp) i
  have t := (abs_le.1 (hp₂ p (by omega) ϑ hϑ {v | 1 ≤ v i} (measurableSet_le measurable_const (measurable_pi_apply i)))).2
  have e0 := OpenPrice.eps_pos (show 1 ≤ p by omega)
  have h4 := hp₃ p (by omega)
  have a1 := abs_le.1 hϑ
  have s : ((stdG (Pt K b)).map fun g i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i)).real {v | 1 ≤ v i} ≤ δ / 3 := by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const (measurable_pi_apply i))]
    have sub : (fun (g : Pt K b → ℝ) i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i)) ⁻¹' {v | 1 ≤ v i}
        ⊆ (Metric.closedBall 0 R)ᶜ := by
      intro g hg hc
      have hg' : 1 ≤ π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i) := hg
      have h5 : |g i| ≤ |R| := (norm_le_pi_norm g i).trans ((mem_closedBall_zero_iff.1 hc).trans (le_abs_self R))
      have h6 : -(√(π.D K b) * g i) ≤ √(π.D K b) * |R| := by nlinarith [Real.sqrt_nonneg (π.D K b), abs_le.1 h5]
      nlinarith
    exact (measureReal_mono sub).trans hR
  exact h.trans (by linarith)

end Wrong

end OpenInterp
