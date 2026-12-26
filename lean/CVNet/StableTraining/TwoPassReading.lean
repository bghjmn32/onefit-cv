import CVNet.Reading.Passes
import CVNet.StableTraining.GroupedTangent
import CVNet.StableTraining.TangentInterval
/-! # Two linear passes per fold

In one round every source gets a random sign and all sources are left out of the linearisation. Then all sources share one linear
map per fold model, and the signed reading of the centred deletion table is computed by one forward and one reverse linear pass
through each stored run. When training is stable, this reading agrees with the signed reading of the true deletion differences up to
`O(√(h / b))`, for all but an exponentially small fraction of the signs and for any number of training steps. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

open StableTraining

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- **Variance estimate from two linear passes per fold and round.** The within-fold sample variance plus the average over `R` rounds of
the signed reading of the centred table `GDSpec.dtil`, in which all sources of the round are left out of the linearisation. It uses
the data and the `K` stored runs only; no model is trained again. `sampledForm_two_pass` writes each reading with one forward and
one reverse pass per fold. -/
noncomputable def twoPassVhat (T h : ℕ) {R : ℕ} (x : Pt K b → Z) (ω : Fin R → Round K b) : ℝ :=
  (S.toCV T).Dhat x + (∑ ρ, sampledForm true h (center (S.dtil T 1 true x (ω ρ).src)) (ω ρ).src (ω ρ).sign) / R

/-- All rows of the signed reading come from one forward pass per fold model. -/
theorem sum_sg_center_row (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) (i : Pt K b) :
    ∑ j ∈ srcPts a, sg (e j) * center (S.dtil T 1 true x a) i j
      = looCenter (fun u => inner ℝ (S.readDir T x (i.1, u)) (S.signFwdAll T 1 x a e i.1)) i.2 := by
  have h1 : ∀ u, inner ℝ (S.readDir T x (i.1, u)) (S.signFwdAll T 1 x a e i.1)
      = ∑ j ∈ srcPts a, sg (e j) * S.dtil T 1 true x a (i.1, u) j := fun u =>
    (S.tang_sum_dtil_row_all T 1 x a e (i.1, u)).symm
  simp only [h1]
  exact looCenter_sum (srcPts a) (fun j => sg (e j)) (fun j u => S.dtil T 1 true x a (i.1, u) j) i.2

/-- All columns of the signed reading come from one reverse pass per fold model. -/
theorem sum_sg_center_col (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) (i : Pt K b) :
    ∑ j ∈ srcPts a, sg (e j) * center (S.dtil T 1 true x a) j i
      = ∑ k with k ≠ i.1, ∑ t ∈ range T,
          inner ℝ (S.adj 1 x k (srcPts a) T (S.foldSeed T x a e k) t) (S.force x k t i) := by
  have h0 : ∑ j ∈ srcPts a, sg (e j) * center (S.dtil T 1 true x a) j i
      = ∑ k, ∑ u, signPad a e k u * looCenter (fun u => S.dtil T 1 true x a (k, u) i) u := by
    unfold srcPts
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    unfold signPad
    by_cases hu : u ∈ a k
    · rw [ite_eq_left hu, ite_eq_left hu]; rfl
    · rw [ite_eq_right hu, ite_eq_right hu, zero_mul]
  rw [h0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [looCenter_symm]
  by_cases hk : k = i.1
  · rw [ite_eq_right (not_not.2 hk)]
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold dtil
    rw [ite_eq_left hk, mul_zero]
  · rw [ite_eq_left hk, ← S.inner_tan 1 x k (srcPts a) i, foldSeed, sum_inner]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [real_inner_smul_left, S.tang_dtil_eq_inner T 1 true x a (i := (k, u)) (j := i) hk, tang_remSet_true]

/-- **One forward and one reverse linear pass per fold compute a signed reading.** The forward pass of fold `k` is driven by the
gradients of all sources outside the fold, each multiplied by its sign; the reverse pass starts from the centred signs of the
sources of the fold. Neither depends on the source that is read. -/
theorem sampledForm_two_pass (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) :
    sampledForm true h (center (S.dtil T 1 true x a)) a e = ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a,
      looCenter (fun u => inner ℝ (S.readDir T x (i.1, u)) (S.signFwdAll T 1 x a e i.1)) i.2
        * ∑ k with k ≠ i.1, ∑ t ∈ range T,
            inner ℝ (S.adj 1 x k (srcPts a) T (S.foldSeed T x a e k) t) (S.force x k t i)) / ((K : ℝ) * b) := by
  unfold sampledForm
  simp only [ite_true, sum_sg_center_row, sum_sg_center_col]

/-- Every held-out sample reads the effect of leaving the other sources out of the linearisation at a level at most `u`. -/
def TameGroup (T : ℕ) (u : ℝ) (a : Fin K → Finset (Fin b)) (x : Pt K b → Z) : Prop :=
  ∀ i j : Pt K b, i.1 ≠ j.1 → ‖S.read (x i) (S.groupGap x i.1 (srcPts a) j T)‖ ≤ u * ‖S.groupGap x i.1 (srcPts a) j T‖

theorem measurable_groupGap (hd : ∀ z, Differentiable ℝ (S.grad z)) (T : ℕ) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) :
    Measurable fun x : Pt K b → Z => S.groupGap x k G j T :=
  (S.tang_measurable_tanF hd 1 k {j} (fun x t => S.force x k t j) (fun t => S.tang_measurable_force k t j) T).fst.sub
    (S.tang_measurable_tanF hd 1 k G (fun x t => S.force x k t j) (fun t => S.tang_measurable_force k t j) T).fst

theorem groupGap_update (T : ℕ) (x : Pt K b → Z) (G : Finset (Pt K b)) {i j : Pt K b} (hij : i.1 ≠ j.1) (z : Z) :
    S.groupGap (Function.update x i z) i.1 G j T = S.groupGap x i.1 G j T := by
  have hx : ∀ p : Pt K b, p.1 ≠ i.1 → Function.update x i z p = x p := fun p hp => by
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hp rfl
  have h1 : ∀ G' : Finset (Pt K b), S.tan 1 (Function.update x i z) i.1 G' j T = S.tan 1 x i.1 G' j T := fun G' =>
    S.tang_tanF_congr 1 i.1 G' hx (fun t => S.tang_force_congr i.1 hx t j (Ne.symm hij)) T
  unfold groupGap
  rw [h1, h1]

/-- For every choice of the sources these readings are at the level `u` with high probability. -/
theorem prob_not_tameGroup_le {P : Measure Z} [IsProbabilityMeasure P] {Cx u : ℝ} {T : ℕ}
    (h : SubGaussianReading S.read P Cx) (hd : ∀ z, Differentiable ℝ (S.grad z)) (hK : 1 ≤ K) (hb : 1 ≤ b) (hu0 : 0 ≤ u)
    (hu : Cx * (((4 : ℕ) : ℝ) + 8) * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ u ^ 2) (a : Fin K → Finset (Fin b)) :
    (sampleLaw K b P).real {x | ¬ S.TameGroup T u a x} ≤ Cx / ((K : ℝ) * b) ^ 8 := by
  classical
  obtain ⟨hn1, -⟩ := size_facts (K := K) (b := b) hK hb
  let I : Finset (Pt K b × Pt K b) := univ.filter fun q => q.1.1 ≠ q.2.1
  let d : Pt K b × Pt K b → (Pt K b → Z) → Θ := fun q x => S.groupGap x q.1.1 (srcPts a) q.2 T
  have h1 := h.tail_family S.meas_read I (fun q => q.1) d (fun q _ => S.measurable_groupGap hd T q.1.1 (srcPts a) q.2)
    (fun q hq x z => S.groupGap_update T x (srcPts a) (Finset.mem_filter.1 hq).2 z) hu0
  have hsub : {x | ¬ S.TameGroup T u a x} ⊆ {x | ∃ q ∈ I, u * ‖d q x‖ < ‖S.read (x q.1) (d q x)‖} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
    exact hx fun i j hij => hcon (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have hnN : (K : ℝ) * b ≤ (K : ℝ) * b * (T + 1) := le_mul_of_one_le_right hn0.le hT1
  have hN1 : 1 ≤ (K : ℝ) * b * (T + 1) := hn1.trans hnN
  have hc : (I.card : ℝ) ≤ 1 * ((K : ℝ) * b * (T + 1)) ^ 4 := by
    have c1 : (I.card : ℝ) ≤ (Fintype.card (Pt K b × Pt K b) : ℝ) := by exact_mod_cast Finset.card_le_univ I
    refine c1.trans ?_
    rw [Fintype.card_prod, Nat.cast_mul, card_pt', one_mul, ← sq]
    exact (pow_le_pow_left₀ hn0.le hnN 2).trans (pow_le_pow_right₀ hN1 (by norm_num))
  refine (measureReal_mono hsub).trans (h1.trans ((card_mul_tail_le h.nonneg zero_le_one hN1 hc hu).trans ?_))
  rw [one_mul]
  exact div_le_div_of_nonneg_left h.nonneg (by positivity) (pow_le_pow_left₀ hn0.le hnN 8)

theorem measurable_dtil_all {A : ℝ} (hS : S.PlainGD A) (T : ℕ) (a : Fin K → Finset (Fin b)) (i j : Pt K b) :
    Measurable fun x : Pt K b → Z => S.dtil T 1 true x a i j := by
  unfold dtil
  by_cases h : i.1 = j.1
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]
    have hd : ∀ z, Differentiable ℝ (S.score z) := fun z => (hS.score_smooth z).differentiable (by norm_num)
    have hF := tbl_measurable_fderiv S.meas_score hd
    have hi : Measurable fun x : Pt K b → Z => x i := measurable_pi_apply i
    have hp : Measurable fun x : Pt K b → Z => S.read (x i) (S.par x i.1 ∅ T) :=
      S.measurable_read_uncurry.comp (hi.prodMk (S.measurable_par i.1 ∅ T))
    have ht : Measurable fun x : Pt K b → Z => S.read (x i) (S.tan 1 x i.1 (remSet true a j.1) j T).1 :=
      S.measurable_read_uncurry.comp (hi.prodMk (S.tang_measurable_tanF hS.differentiable_grad 1 i.1 (remSet true a j.1)
        (fun x t => S.force x i.1 t j) (fun t => S.tang_measurable_force i.1 t j) T).fst)
    exact hF.comp (hi.prodMk (hp.prodMk ht))

variable {S}

theorem PlainGD.norm_fderiv_score_le {A : ℝ} (h : S.PlainGD A) (z : Z) (e : E) : ‖fderiv ℝ (S.score z) e‖ ≤ A := by
  have := h.score_le z e 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one] at this

/-- **Entries of the table with one shared linearisation.** On the columns of the sources they are of order `1 / √n`, and they differ from the true
deletion differences by a factor of order `√(h / b)`. -/
theorem dtil_all_entries {A : ℝ} (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 1 ≤ b) {T : ℕ} {ϱ Λ τ : ℝ} {x : Pt K b → Z}
    (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b))
    (hx : ∀ k, S.StableAt T ϱ Λ τ x k) (hst : ∀ k, S.StableSteps T Λ x k) (hg : S.TameGap T τ x)
    {a : Fin K → Finset (Fin b)} (hG : S.TameGroup T τ a x) (i : Pt K b) {j : Pt K b} (hj : j ∈ srcPts a) :
    |(S.toCV T).delTable x i j| ≤ 14004 * (hbd A ϱ ^ 20 * Λ ^ 8 * τ ^ 5) / √((K : ℝ) * b) ∧
      |S.dtil T 1 true x a i j| ≤ 14004 * (hbd A ϱ ^ 20 * Λ ^ 8 * τ ^ 5) / √((K : ℝ) * b) ∧
      |S.dtil T 1 true x a i j - (S.toCV T).delTable x i j|
        ≤ 21000 * (hbd A ϱ ^ 20 * Λ ^ 8 * τ ^ 5) * √((srcPts a).card : ℝ) / √((K : ℝ) * b) ^ 2 := by
  obtain ⟨k1, k2, k3⟩ := tangentTable_entries hS hK hb hΛ hτ hsm hx hg i j
  have hH := one_le_hbd A ϱ
  have hAH : A ≤ hbd A ϱ := (le_abs_self A).trans (le_hbd A ϱ).1
  set H := hbd A ϱ with hHd
  have hH0 : 0 < H := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hs0 : 0 < √((K : ℝ) * b) := lt_of_lt_of_le (by positivity) hsm
  have hcs : √((srcPts a).card : ℝ) ≤ √((K : ℝ) * b) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : ((srcPts a).card : ℝ) ≤ (Fintype.card (Pt K b) : ℝ) := by exact_mod_cast Finset.card_le_univ _
    refine h1.trans (le_of_eq ?_)
    simp [Pt, Fintype.card_prod]
  have hc1 : 1 ≤ √((srcPts a).card : ℝ) := by
    refine Real.one_le_sqrt.2 ?_
    exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
  set s := √((K : ℝ) * b) with hs
  set c := √((srcPts a).card : ℝ) with hc
  have hX1 : 4 * H ^ 3 * Λ * τ ^ 3 ≤ 4 * H ^ 20 * Λ ^ 8 * τ ^ 5 := by
    have := mono_le hH hΛ hτ (le_refl (4 : ℝ)) (by norm_num) (show 3 ≤ 20 by norm_num) (show 1 ≤ 8 by norm_num) (show 3 ≤ 5 by norm_num)
    rwa [pow_one] at this
  have hX2 : 7000 * H ^ 17 * Λ ^ 7 * τ ^ 5 ≤ 7000 * H ^ 20 * Λ ^ 8 * τ ^ 5 :=
    mono_le hH hΛ hτ le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = H ^ 20 * Λ ^ 8 * τ ^ 5 := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  rw [← hX]
  have e1 : 4 * H ^ 20 * Λ ^ 8 * τ ^ 5 = 4 * X := by rw [hX]; ring
  have e2 : 7000 * H ^ 20 * Λ ^ 8 * τ ^ 5 = 7000 * X := by rw [hX]; ring
  rw [e1] at hX1
  rw [e2] at hX2
  have k1' : |(S.toCV T).delTable x i j| ≤ 4 * X / s := k1.trans (div_le_div_of_nonneg_right hX1 hs0.le)
  have k2' : |S.tangentTable T x i j| ≤ 4 * X / s := k2.trans (div_le_div_of_nonneg_right hX1 hs0.le)
  have k3' : |(S.toCV T).delTable x i j - S.tangentTable T x i j| ≤ 7000 * X * c / s ^ 2 := by
    refine k3.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact hX2.trans (le_mul_of_one_le_right (by positivity) hc1)
  have k4 : |S.tangentTable T x i j - S.dtil T 1 true x a i j| ≤ 14000 * X * c / s ^ 2 := by
    by_cases hij : i.1 = j.1
    · have h0 : S.tangentTable T x i j - S.dtil T 1 true x a i j = 0 := by
        unfold tangentTable dtil
        rw [ite_eq_left hij, ite_eq_left hij, sub_zero]
      rw [h0, abs_zero]; positivity
    · have h0 : S.tangentTable T x i j - S.dtil T 1 true x a i j
          = fderiv ℝ (S.score (x i)) (S.read (x i) (S.par x i.1 ∅ T)) (S.read (x i) (S.groupGap x i.1 (srcPts a) j T)) := by
        unfold tangentTable dtil groupGap
        rw [ite_eq_right hij, ite_eq_right hij, tang_remSet_true, map_sub, map_sub]
      have h1 := norm_groupGap_le hS hK hb hΛ hτ hsm (hx i.1) (hst i.1) hj (Ne.symm hij)
      have h2 : ‖S.read (x i) (S.groupGap x i.1 (srcPts a) j T)‖ ≤ τ * (14000 * H ^ 19 * Λ ^ 8 * τ ^ 4 * c / s ^ 2) :=
        (hG i j hij).trans (mul_le_mul_of_nonneg_left h1 hτ0.le)
      rw [h0, ← Real.norm_eq_abs]
      refine ((fderiv ℝ (S.score (x i)) (S.read (x i) (S.par x i.1 ∅ T))).le_opNorm _).trans ?_
      refine (mul_le_mul ((hS.norm_fderiv_score_le _ _).trans hAH) h2 (norm_nonneg _) hH0.le).trans (le_of_eq ?_)
      rw [hX]; ring
  have k5 : 14000 * X * c / s ^ 2 ≤ 14000 * X / s := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    have : 14000 * X * c * s ≤ 14000 * X * s * s := by gcongr
    calc 14000 * X * c * s ≤ 14000 * X * s * s := this
      _ = 14000 * X * s ^ 2 := by ring
  have p0 : 0 ≤ X / s := by positivity
  refine ⟨k1'.trans ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hs0.le
  · have h1 : S.dtil T 1 true x a i j = S.tangentTable T x i j - (S.tangentTable T x i j - S.dtil T 1 true x a i j) := by ring
    rw [h1]
    refine (abs_sub _ _).trans ((add_le_add k2' (k4.trans k5)).trans (le_of_eq ?_))
    ring
  · have h1 : S.dtil T 1 true x a i j - (S.toCV T).delTable x i j
        = -(S.tangentTable T x i j - S.dtil T 1 true x a i j) - ((S.toCV T).delTable x i j - S.tangentTable T x i j) := by ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add k4 k3').trans (le_of_eq ?_)
    ring

/-- **The signed reading of the shared table is close to the signed reading of the true deletion differences**, for all but an
exponentially small fraction of the signs. -/
theorem signMean_two_pass_far_le {A : ℝ} (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 2 ≤ b) {T : ℕ} {ϱ Λ τ u : ℝ} {x : Pt K b → Z}
    (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) (hu : 0 ≤ u) (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b))
    (hx : ∀ k, S.StableAt T ϱ Λ τ x k) (hst : ∀ k, S.StableSteps T Λ x k) (hg : S.TameGap T τ x)
    {h : ℕ} (hh : 1 ≤ h) {a : Fin K → Finset (Fin b)} (ha : ∀ l, (a l).card = h) (hG : S.TameGroup T τ a x) :
    signMean (fun e => if u ^ 2 * (2352672000 * (hbd A ϱ ^ 40 * Λ ^ 16 * τ ^ 10) * √((h : ℝ) / b))
        < |sampledForm true h (center (S.dtil T 1 true x a)) a e - sampledForm true h (center ((S.toCV T).delTable x)) a e|
        then (1 : ℝ) else 0) ≤ 8 * ((K : ℝ) * h) * Real.exp (-(u ^ 2 / 2)) := by
  have key := fun (p : Pt K b) (q : Pt K b) (hq : q ∈ srcPts a) =>
    dtil_all_entries hS hK (by omega) hΛ hτ hsm hx hst hg hG p hq
  have hH := one_le_hbd A ϱ
  have hn4 := four_le_size hK hb
  have hcard : ((srcPts a).card : ℝ) = (K : ℝ) * h := by
    rw [tbl_card_srcPts]; simp [ha]
  rw [hcard] at key
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hn0 : 0 < (K : ℝ) * b := by positivity
  have hr : √((K : ℝ) * h) / √((K : ℝ) * b) = √((h : ℝ) / b) := by
    rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ hK0.ne']
  have hs0 : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr hn0
  have hs2 : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt hn0.le
  set H := hbd A ϱ with hHd
  set s := √((K : ℝ) * b) with hs
  have hH0 : 0 < H := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < τ := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = H ^ 20 * Λ ^ 8 * τ ^ 5 := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at key
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = 14004 * X / s := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, B₂ = 21000 * X * √((K : ℝ) * h) / s ^ 2 := ⟨_, rfl⟩
  have p1 : 0 ≤ 2 * B₁ := by rw [hB₁]; positivity
  have p2 : 0 ≤ 2 * B₂ := by rw [hB₂]; positivity
  rw [← hB₁, ← hB₂] at key
  have c1 : ∀ p, ∀ q ∈ srcPts a, |center (S.dtil T 1 true x a) p q| ≤ 2 * B₁ := fun p q hq =>
    abs_center_entry_le hb (T := fun p' _ => S.dtil T 1 true x a p' q) (fun p' _ => (key p' q hq).2.1) p q
  have c2 : ∀ p, ∀ q ∈ srcPts a, |center ((S.toCV T).delTable x) p q| ≤ 2 * B₁ := fun p q hq =>
    abs_center_entry_le hb (T := fun p' _ => (S.toCV T).delTable x p' q) (fun p' _ => (key p' q hq).1) p q
  have c3 : ∀ p, ∀ q ∈ srcPts a, |center (S.dtil T 1 true x a) p q - center ((S.toCV T).delTable x) p q| ≤ 2 * B₂ := by
    intro p q hq
    rw [center_sub_center]
    exact abs_center_entry_le hb (T := fun p' _ => S.dtil T 1 true x a p' q - (S.toCV T).delTable x p' q)
      (fun p' _ => (key p' q hq).2.2) p q
  have e2 : 2352672000 * (H ^ 40 * Λ ^ 16 * τ ^ 10) * √((h : ℝ) / b) = 2 * ((K : ℝ) * b) * (2 * B₁ * (2 * B₂)) := by
    have e1 : H ^ 40 * Λ ^ 16 * τ ^ 10 = X ^ 2 := by rw [hX]; ring
    rw [e1, hB₁, hB₂, ← hr, ← hs2]
    field_simp
    ring
  rw [e2]
  exact signMean_sampledForm_far_le hn0 p1 p2 hu hh ha c1 c2 c3

end GDSpec
end
end CVNet
