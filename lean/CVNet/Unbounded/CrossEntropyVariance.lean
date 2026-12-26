import CVNet.Unbounded.TanhCrossEntropy
import CVNet.Unbounded.VarianceLower
import CVNet.Nondeg.TanhVariance
/-! # Cross-entropy: the true variance is bounded away from zero -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {X : Type*} [MeasurableSpace X] {P : Measure (X × Bool)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem LabelProb.cond_int {π : X → ℝ} (h : LabelProb π P) {g : X → ℝ} (hg : Measurable g) (hi : Integrable (fun z : X × Bool => g z.1) P) :
    ∫ z, g z.1 * lab01 z.2 ∂P = ∫ z, g z.1 * π z.1 ∂P := by
  set c : ℕ → X → ℝ := fun n x => max (-(n : ℝ)) (min (g x) n) with hc
  have hcm : ∀ n, Measurable (c n) := fun n => measurable_const.max (hg.min measurable_const)
  have hcb : ∀ n x, |c n x| ≤ n := fun n x => by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcg : ∀ n x, |c n x| ≤ |g x| := fun n x => by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine abs_le.mpr ⟨?_, max_le (by linarith [abs_nonneg (g x)]) ((min_le_left _ _).trans (le_abs_self _))⟩
    refine le_trans ?_ (le_max_right _ _)
    exact le_min (neg_abs_le _) (by linarith [abs_nonneg (g x)])
  have hlim : ∀ x, Filter.Tendsto (fun n => c n x) Filter.atTop (nhds (g x)) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_ge |g x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h1 : |g x| ≤ n := hN.trans (by exact_mod_cast hn)
    show g x = max (-(n : ℝ)) (min (g x) n)
    rw [min_eq_left ((le_abs_self _).trans h1), max_eq_right (by linarith [neg_abs_le (g x)])]
  have t1 : Filter.Tendsto (fun n => ∫ z : X × Bool, c n z.1 * lab01 z.2 ∂P) Filter.atTop (nhds (∫ z, g z.1 * lab01 z.2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |g z.1|)
      (fun n => (((hcm n).comp measurable_fst).mul (nd_measurable_lab01.comp measurable_snd)).aestronglyMeasurable) hi.abs
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hlim z.1).mul_const _)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hcg n z.1) (nd_abs_lab01_le z.2) (abs_nonneg _) (abs_nonneg _)).trans (le_of_eq (mul_one _))
  have t2 : Filter.Tendsto (fun n => ∫ z : X × Bool, c n z.1 * π z.1 ∂P) Filter.atTop (nhds (∫ z, g z.1 * π z.1 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |g z.1|)
      (fun n => (((hcm n).comp measurable_fst).mul (h.meas.comp measurable_fst)).aestronglyMeasurable) hi.abs
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hlim z.1).mul_const _)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hcg n z.1) (?_ : |π z.1| ≤ 1) (abs_nonneg _) (abs_nonneg _)).trans (le_of_eq (mul_one _))
    exact abs_le.mpr ⟨by linarith [h.nonneg z.1], h.le_one z.1⟩
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  exact (h.cond (c n) ⟨hcm n, n, hcb n⟩).symm

end

theorem Env.integral_Rhat {Z : Type*} [MeasurableSpace Z] {K b N J : ℕ} {A : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P]
    {R : ℝ} {Y : (Pt K b → Z) → ℝ} (E : Env A P N J R Y) (hJ : 1 ≤ J) (hb : b ≠ 0) :
    ∫ x, A.Rhat x ∂sampleLaw K b P = (∑ k, ∫ x, ∫ ζ, A.φ x k ∅ ζ ∂P ∂sampleLaw K b P) / K := by
  have hbr : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have iL : ∀ p : Pt K b, Integrable (fun x => A.loss x p ∅) (sampleLaw K b P) := fun p =>
    (E.int_le (f := fun x => A.loss x p ∅) (A.measurable_loss p ∅) (c := 1) zero_le_one (k := 1) hJ fun x => by
      rw [one_mul, pow_one]; exact E.loss_le x p ∅ (by simp)).1
  have h1 : ∀ p : Pt K b, ∫ x, A.loss x p ∅ ∂sampleLaw K b P = ∫ x, ∫ ζ, A.φ x p.1 ∅ ζ ∂P ∂sampleLaw K b P := fun p => by
    rw [integral_resample_int P p (iL p)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show A.φ (Function.update x p z) p.1 ∅ (Function.update x p z p) = A.φ x p.1 ∅ z
    rw [Function.update_self]
    exact congrFun (A.phi_update x p.1 ∅ p z (Or.inl rfl)) z
  unfold CVArray.Rhat
  rw [integral_div, integral_finsetSum _ fun p _ => iL p]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm (K : ℝ) b, mul_div_mul_left _ _ hbr]

section
variable {Z : Type*} [MeasurableSpace Z] {K b N J : ℕ} {A : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {R : ℝ}
  {Y : (Pt K b → Z) → ℝ}

theorem Env.int_prod (E : Env A P N J R Y) (hN : 1 ≤ N) (hJ : 1 ≤ J) (k : Fin K) :
    Integrable (fun q : (Pt K b → Z) × Z => A.φ q.1 k ∅ q.2) ((sampleLaw K b P).prod P) := by
  have hm : Measurable fun q : (Pt K b → Z) × Z => A.φ q.1 k ∅ q.2 := A.meas k ∅
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => E.int_phi hN x k (by simp), ?_⟩
  have hm2 : Measurable fun x : Pt K b → Z => ∫ ζ, ‖A.φ x k ∅ ζ‖ ∂P := (hm.norm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  refine (E.int_le (f := fun x => ∫ ζ, ‖A.φ x k ∅ ζ‖ ∂P) hm2 (c := 2) (by norm_num) (k := 1) hJ fun x => ?_).1
  have h := (E.int_pow hN x k (B := ∅) (by simp)).2
  simp only [pow_one] at h
  rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), pow_one]
  simpa only [Real.norm_eq_abs] using h

theorem Env.int_prod_mul (E : Env A P N J R Y) (hN : 1 ≤ N) (hJ : 1 ≤ J) (k : Fin K) {w : Z → ℝ} (hw : Measurable w) {c : ℝ}
    (hc : ∀ z, |w z| ≤ c) : Integrable (fun q : (Pt K b → Z) × Z => A.φ q.1 k ∅ q.2 * w q.2) ((sampleLaw K b P).prod P) := by
  refine ((E.int_prod hN hJ k).abs.mul_const c).mono' ((A.meas k ∅).mul (hw.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  show ‖A.φ q.1 k ∅ q.2 * w q.2‖ ≤ |A.φ q.1 k ∅ q.2| * c
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hc q.2) (abs_nonneg _)

theorem Env.swap_mul (E : Env A P N J R Y) (hN : 1 ≤ N) (hJ : 1 ≤ J) (k : Fin K) {w : Z → ℝ} (hw : Measurable w) {c : ℝ}
    (hc : ∀ z, |w z| ≤ c) :
    ∫ x, ∫ ζ, A.φ x k ∅ ζ * w ζ ∂P ∂sampleLaw K b P = ∫ ζ, (∫ x, A.φ x k ∅ ζ ∂sampleLaw K b P) * w ζ ∂P := by
  rw [integral_integral_swap (f := fun x ζ => A.φ x k ∅ ζ * w ζ) (E.int_prod_mul hN hJ k hw hc)]
  exact integral_congr_ae (ae_of_all _ fun ζ => integral_mul_const _ _)

end

theorem abs_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by nlinarith

theorem log_two_add_le (t : ℝ) : Real.log 2 + t / 2 ≤ Real.log (1 + Real.exp t) := by
  have h1 : Real.log 2 + t / 2 = Real.log (2 * Real.exp (t / 2)) := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  rw [h1]
  refine Real.log_le_log (by positivity) ?_
  have h2 : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by rw [← Real.exp_add]; ring_nf
  rw [h2]; nlinarith [sq_nonneg (Real.exp (t / 2) - 1)]

section
variable {X : Type*} [MeasurableSpace X] {P : Measure (X × Bool)} [IsProbabilityMeasure P]

theorem logit_s2_ge {K b N J N' J' : ℕ} {A B : CVArray (X × Bool) K b} {R R' : ℝ} {Y Y' : (Pt K b → X × Bool) → ℝ}
    (E : Env A P N J R Y) (E' : Env B P N' J' R' Y') (hN : 2 ≤ N) (hJ : 2 ≤ J) (hN' : 1 ≤ N') (hJ' : 1 ≤ J') (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hB : ∀ x k ξ y, B.φ x k ∅ (ξ, y) = B.φ x k ∅ (ξ, false))
    (hA : ∀ x k ζ, A.φ x k ∅ ζ = Real.log (1 + Real.exp (B.φ x k ∅ ζ)) - lab01 ζ.2 * B.φ x k ∅ ζ)
    {π : X → ℝ} (h : LabelProb π P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : ∀ᵐ z ∂P, γ ≤ π z.1 * (1 - π z.1)) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hbeat : ∫ x, A.Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀) : (4 * γ * κ₀) ^ 2 ≤ A.s2 P := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hπ1 : ∀ ξ, |π ξ| ≤ 1 := fun ξ => abs_le.mpr ⟨by linarith [h.nonneg ξ], h.le_one ξ⟩
  have hv : ∀ ξ, 0 ≤ π ξ * (1 - π ξ) := fun ξ => mul_nonneg (h.nonneg ξ) (by linarith [h.le_one ξ])
  have hv4 : ∀ ξ, π ξ * (1 - π ξ) ≤ 1 / 4 := fun ξ => by nlinarith [sq_nonneg (2 * π ξ - 1)]
  set f : Fin K → X × Bool → ℝ := fun k ζ => ∫ x, B.φ x k ∅ ζ ∂sampleLaw K b P with hf
  have hfi : ∀ k, Integrable (f k) P := fun k => (E'.int_prod hN' hJ' k).integral_prod_right
  have hfm : ∀ k, Measurable (f k) := fun k => ((B.meas k ∅).stronglyMeasurable.integral_prod_left' (μ := sampleLaw K b P)).measurable
  have hfξ : ∀ k (ζ : X × Bool), f k (ζ.1, false) = f k ζ := fun k ζ => (integral_congr_ae (ae_of_all _ fun x => hB x k ζ.1 ζ.2)).symm
  set F : X → ℝ := fun ξ => (∑ k, f k (ξ, false)) / K with hF
  have hFm : Measurable F := (Finset.measurable_fun_sum _ fun k _ => (hfm k).comp (measurable_id.prodMk measurable_const)).div_const _
  have hFz : ∀ ζ : X × Bool, F ζ.1 = (∑ k, f k ζ) / K := fun ζ => by
    show (∑ k, f k (ζ.1, false)) / (K : ℝ) = _
    simp only [hfξ]
  have iF : Integrable (fun ζ : X × Bool => F ζ.1) P := by
    simp only [hFz]
    exact (integrable_finsetSum _ fun k _ => hfi k).div_const _
  have avg : ∀ {w : X × Bool → ℝ}, Measurable w → ∀ {c : ℝ}, (∀ z, |w z| ≤ c) →
      (∑ k, ∫ x, ∫ ζ, B.φ x k ∅ ζ * w ζ ∂P ∂sampleLaw K b P) / K = ∫ ζ, F ζ.1 * w ζ ∂P := fun {w} hw {c} hc => by
    have h1 : ∀ k, Integrable (fun ζ => f k ζ * w ζ) P := fun k =>
      ((hfi k).abs.mul_const c).mono' ((hfm k).mul hw).aestronglyMeasurable (ae_of_all _ fun z => by
        show ‖f k z * w z‖ ≤ |f k z| * c
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hc z) (abs_nonneg _))
    rw [Finset.sum_congr rfl fun k _ => E'.swap_mul hN' hJ' k hw hc, ← integral_finsetSum _ fun k _ => h1 k, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    show (∑ k, f k ζ * w ζ) / K = F ζ.1 * w ζ
    rw [hFz, ← Finset.sum_mul]; ring
  have hchance : 2 * κ₀ ≤ ∫ ζ, |F ζ.1| ∂P := by
    rw [E.integral_Rhat (by omega) (by omega)] at hbeat
    have hw : Measurable fun ζ : X × Bool => 1 / 2 - lab01 ζ.2 := measurable_const.sub (nd_measurable_lab01.comp measurable_snd)
    have hwc : ∀ ζ : X × Bool, |1 / 2 - lab01 ζ.2| ≤ 1 / 2 := by
      rintro ⟨ξ, y⟩
      cases y
      · show |1 / 2 - (if false then (1 : ℝ) else 0)| ≤ 1 / 2
        rw [abs_le]; constructor <;> norm_num
      · show |1 / 2 - (if true then (1 : ℝ) else 0)| ≤ 1 / 2
        rw [abs_le]; constructor <;> norm_num
    have h1 : ∀ k x, Real.log 2 + ∫ ζ, B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ∂P ≤ ∫ ζ, A.φ x k ∅ ζ ∂P := fun k x => by
      have i1 : Integrable (fun ζ => B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2)) P :=
        ((E'.int_phi hN' x k (B := ∅) (by simp)).abs.mul_const (1 / 2)).mono' ((Env.meas_phi B x k ∅).mul hw).aestronglyMeasurable (ae_of_all _ fun z => by
          show ‖B.φ x k ∅ z * (1 / 2 - lab01 z.2)‖ ≤ |B.φ x k ∅ z| * (1 / 2)
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hwc z) (abs_nonneg _))
      have h2 : Real.log 2 + ∫ ζ, B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ∂P = ∫ ζ, (Real.log 2 + B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2)) ∂P := by
        rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul]
      rw [h2]
      refine integral_mono ((integrable_const _).add i1) (E.int_phi (by omega) x k (by simp)) fun ζ => ?_
      show Real.log 2 + B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ≤ A.φ x k ∅ ζ
      rw [hA]
      linarith [log_two_add_le (B.φ x k ∅ ζ)]
    have h3 : ∀ k, Real.log 2 + ∫ x, ∫ ζ, B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ∂P ∂sampleLaw K b P
        ≤ ∫ x, ∫ ζ, A.φ x k ∅ ζ ∂P ∂sampleLaw K b P := fun k => by
      have i1 : Integrable (fun x => ∫ ζ, B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ∂P) (sampleLaw K b P) :=
        (E'.int_prod_mul hN' hJ' k hw hwc).integral_prod_left
      have i2 : Integrable (fun x => ∫ ζ, A.φ x k ∅ ζ ∂P) (sampleLaw K b P) := (E.int_prod (by omega) (by omega) k).integral_prod_left
      have h2 := integral_mono ((integrable_const (Real.log 2)).add i1) i2 (h1 k)
      have h4 : ∫ x, (Real.log 2 + ∫ ζ, B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ∂P) ∂sampleLaw K b P
          = Real.log 2 + ∫ x, ∫ ζ, B.φ x k ∅ ζ * (1 / 2 - lab01 ζ.2) ∂P ∂sampleLaw K b P := by
        rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul]
      rw [← h4]; exact h2
    have h5 := div_le_div_of_nonneg_right (Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin K))) => h3 k) hKr.le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, avg hw hwc,
      mul_div_assoc, mul_div_cancel₀ _ hKr.ne'] at h5
    have h6 : -(1 / 2 * ∫ ζ, |F ζ.1| ∂P) ≤ ∫ ζ, F ζ.1 * (1 / 2 - lab01 ζ.2) ∂P := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono (iF.abs.const_mul _).neg ?_ fun ζ => ?_
      · exact (iF.abs.mul_const (1 / 2)).mono' ((hFm.comp measurable_fst).mul hw).aestronglyMeasurable (ae_of_all _ fun z => by
          show ‖F z.1 * (1 / 2 - lab01 z.2)‖ ≤ |F z.1| * (1 / 2)
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hwc z) (abs_nonneg _))
      · show -(1 / 2 * |F ζ.1|) ≤ F ζ.1 * (1 / 2 - lab01 ζ.2)
        have h7 := neg_abs_le (F ζ.1 * (1 / 2 - lab01 ζ.2))
        rw [abs_mul] at h7
        linarith [mul_le_mul_of_nonneg_left (hwc ζ) (abs_nonneg (F ζ.1))]
    linarith
  set s : X → ℝ := fun ξ => if 0 < F ξ then 1 else -1 with hs
  have hsm : Measurable s := Measurable.ite (measurableSet_lt measurable_const hFm) measurable_const measurable_const
  have hs1 : ∀ ξ, |s ξ| ≤ 1 := fun ξ => by simp only [hs]; split_ifs <;> simp
  have hs2 : ∀ ξ, s ξ * s ξ = 1 := fun ξ => by simp only [hs]; split_ifs <;> norm_num
  have hsF : ∀ ξ, F ξ * s ξ = |F ξ| := fun ξ => by
    simp only [hs]
    split_ifs with h0
    · rw [mul_one, abs_of_pos h0]
    · rw [abs_of_nonpos (not_lt.mp h0)]; ring
  set c : ℝ := 8 * γ * κ₀ with hc
  have hc0 : 0 ≤ c := by positivity
  set g : X × Bool → ℝ := fun ζ => c * (s ζ.1 * (π ζ.1 - lab01 ζ.2)) with hg
  have hly : Measurable fun ζ : X × Bool => lab01 ζ.2 := nd_measurable_lab01.comp measurable_snd
  have hgm : Measurable g := ((hsm.comp measurable_fst).mul ((h.meas.comp measurable_fst).sub hly)).const_mul c
  have bdd : ∀ {u : X × Bool → ℝ} (G : ℝ), Measurable u → (∀ z, |u z| ≤ G) → Integrable u P := fun {u} G hu hG =>
    Integrable.of_bound hu.aestronglyMeasurable G (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hG z)
  have hg0 : ∫ ζ, g ζ ∂P = 0 := by
    have i1 : Integrable (fun ζ : X × Bool => s ζ.1 * π ζ.1) P := bdd 1 ((hsm.comp measurable_fst).mul (h.meas.comp measurable_fst)) fun z => by
      rw [abs_mul]; exact abs_mul_le_one (hs1 _) (abs_nonneg _) (hπ1 _)
    have i2 : Integrable (fun ζ : X × Bool => s ζ.1 * lab01 ζ.2) P := bdd 1 ((hsm.comp measurable_fst).mul hly) fun z => by
      rw [abs_mul]; exact abs_mul_le_one (hs1 _) (abs_nonneg _) (nd_abs_lab01_le _)
    have e : ∀ ζ, g ζ = c * (s ζ.1 * π ζ.1 - s ζ.1 * lab01 ζ.2) := fun ζ => by
      show c * (s ζ.1 * (π ζ.1 - lab01 ζ.2)) = _
      ring
    simp only [e]
    rw [integral_const_mul, integral_sub i1 i2, h.cond s ⟨hsm, 1, hs1⟩, sub_self, mul_zero]
  have hgc : ∀ z, |g z| ≤ 2 * c := fun z => by
    show |c * (s z.1 * (π z.1 - lab01 z.2))| ≤ 2 * c
    rw [abs_mul, abs_of_nonneg hc0, abs_mul]
    have h1 : |π z.1 - lab01 z.2| ≤ 2 := (abs_sub _ _).trans (by linarith [hπ1 z.1, nd_abs_lab01_le z.2])
    have h2 : |s z.1| * |π z.1 - lab01 z.2| ≤ 1 * 2 := mul_le_mul (hs1 _) h1 (abs_nonneg _) zero_le_one
    nlinarith
  have hg2 : Integrable (fun ζ => g ζ ^ 2) P := bdd ((2 * c) ^ 2) (hgm.pow_const 2) fun z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgc z) 2
  have hg2v : ∫ ζ, g ζ ^ 2 ∂P ≤ c ^ 2 / 4 := by
    have hm1 : Measurable fun ξ => 1 - 2 * π ξ := measurable_const.sub (h.meas.const_mul 2)
    have hb1 : ∀ ξ, |1 - 2 * π ξ| ≤ 1 := fun ξ => abs_le.mpr ⟨by linarith [h.le_one ξ], by linarith [h.nonneg ξ]⟩
    have i0 : Integrable (fun ζ : X × Bool => π ζ.1 * (1 - π ζ.1)) P := bdd 1 ((h.meas.comp measurable_fst).mul (measurable_const.sub (h.meas.comp measurable_fst))) fun z => by
      rw [abs_of_nonneg (hv z.1)]; linarith [hv4 z.1]
    have i1 : Integrable (fun ζ : X × Bool => (1 - 2 * π ζ.1) * lab01 ζ.2) P := bdd 1 ((hm1.comp measurable_fst).mul hly) fun z => by
      rw [abs_mul]; exact abs_mul_le_one (hb1 _) (abs_nonneg _) (nd_abs_lab01_le _)
    have i2 : Integrable (fun ζ : X × Bool => (1 - 2 * π ζ.1) * π ζ.1) P := bdd 1 ((hm1.comp measurable_fst).mul (h.meas.comp measurable_fst)) fun z => by
      rw [abs_mul]; exact abs_mul_le_one (hb1 _) (abs_nonneg _) (hπ1 _)
    have e : ∀ ζ, g ζ ^ 2 = c ^ 2 * (π ζ.1 * (1 - π ζ.1) + ((1 - 2 * π ζ.1) * lab01 ζ.2 - (1 - 2 * π ζ.1) * π ζ.1)) := fun ζ => by
      have e1 : g ζ ^ 2 = c ^ 2 * ((s ζ.1 * s ζ.1) * (π ζ.1 - lab01 ζ.2) ^ 2) := by
        show (c * (s ζ.1 * (π ζ.1 - lab01 ζ.2))) ^ 2 = _
        ring
      rw [e1, hs2, one_mul]
      have e2 := nd_lab01_sq ζ.2
      congr 1
      linear_combination e2
    simp only [e]
    have i3 : Integrable (fun ζ : X × Bool => (1 - 2 * π ζ.1) * lab01 ζ.2 - (1 - 2 * π ζ.1) * π ζ.1) P := i1.sub i2
    rw [integral_const_mul, integral_add i0 i3, integral_sub i1 i2, h.cond _ ⟨hm1, 1, hb1⟩, sub_self, add_zero]
    have h1 : ∫ ζ : X × Bool, π ζ.1 * (1 - π ζ.1) ∂P ≤ 1 / 4 := by
      have h2 := integral_mono i0 (integrable_const (1 / 4 : ℝ)) fun ζ => hv4 ζ.1
      rwa [integral_const, probReal_univ, one_smul] at h2
    nlinarith [sq_nonneg c]
  have hw : Measurable fun ζ : X × Bool => c * (s ζ.1 * (π ζ.1 * (1 - π ζ.1))) :=
    ((hsm.comp measurable_fst).mul ((h.meas.comp measurable_fst).mul (measurable_const.sub (h.meas.comp measurable_fst)))).const_mul c
  have hwc : ∀ ζ : X × Bool, |c * (s ζ.1 * (π ζ.1 * (1 - π ζ.1)))| ≤ c := fun ζ => by
    rw [abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_nonneg (hv ζ.1)]
    have h1 : |s ζ.1| * (π ζ.1 * (1 - π ζ.1)) ≤ 1 := abs_mul_le_one (hs1 _) (hv _) (by linarith [hv4 ζ.1])
    nlinarith
  have hin : ∀ x k, ∫ ζ, A.φ x k ∅ ζ * g ζ ∂P = ∫ ζ, B.φ x k ∅ ζ * (c * (s ζ.1 * (π ζ.1 * (1 - π ζ.1)))) ∂P := fun x k => by
    set l : X → ℝ := fun ξ => B.φ x k ∅ (ξ, false) with hl
    have hlB : ∀ ζ : X × Bool, B.φ x k ∅ ζ = l ζ.1 := fun ζ => hB x k ζ.1 ζ.2
    have hlm : Measurable l := (Env.meas_phi B x k ∅).comp (measurable_id.prodMk measurable_const)
    have il : Integrable (fun ζ : X × Bool => l ζ.1) P := by
      have h1 := E'.int_phi hN' x k (B := ∅) (by simp)
      simpa only [hlB] using h1
    have ilb : Integrable (fun ζ : X × Bool => lab01 ζ.2 * l ζ.1) P := il.abs.mono' (hly.mul (hlm.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun z => by
      show ‖lab01 z.2 * l z.1‖ ≤ |l z.1|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (nd_abs_lab01_le _))
    set Λ : X → ℝ := fun ξ => Real.log (1 + Real.exp (l ξ)) with hΛ
    have hΛm : Measurable Λ := Real.measurable_log.comp (measurable_const.add (Real.measurable_exp.comp hlm))
    have iΛ : Integrable (fun ζ : X × Bool => Λ ζ.1) P := by
      refine ((E.int_phi (by omega) x k (B := ∅) (by simp)).add ilb).congr (ae_of_all _ fun ζ => ?_)
      show A.φ x k ∅ ζ + lab01 ζ.2 * l ζ.1 = Λ ζ.1
      rw [hA, hlB]; show Λ ζ.1 - lab01 ζ.2 * l ζ.1 + lab01 ζ.2 * l ζ.1 = Λ ζ.1
      ring
    set u₁ : X → ℝ := fun ξ => s ξ * Λ ξ with hu₁
    set u₂ : X → ℝ := fun ξ => s ξ * (l ξ * (1 - π ξ)) with hu₂
    have mu₁ : Measurable u₁ := hsm.mul hΛm
    have mu₂ : Measurable u₂ := hsm.mul (hlm.mul (measurable_const.sub h.meas))
    have iu₁ : Integrable (fun ζ : X × Bool => u₁ ζ.1) P := iΛ.abs.mono' (mu₁.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => by
      show ‖s z.1 * Λ z.1‖ ≤ |Λ z.1|
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs1 _))
    have iu₂ : Integrable (fun ζ : X × Bool => u₂ ζ.1) P := il.abs.mono' (mu₂.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => by
      show ‖s z.1 * (l z.1 * (1 - π z.1))‖ ≤ |l z.1|
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |1 - π z.1| ≤ 1 := abs_le.mpr ⟨by linarith [h.le_one z.1], by linarith [h.nonneg z.1]⟩
      exact (mul_le_of_le_one_left (by positivity) (hs1 _)).trans (mul_le_of_le_one_right (abs_nonneg _) h1))
    have wl : ∀ {u : X → ℝ}, Measurable u → Integrable (fun ζ : X × Bool => u ζ.1) P → Integrable (fun ζ : X × Bool => u ζ.1 * lab01 ζ.2) P := fun {u} hu iu =>
      iu.abs.mono' ((hu.comp measurable_fst).mul hly).aestronglyMeasurable (ae_of_all _ fun z => by
        show ‖u z.1 * lab01 z.2‖ ≤ |u z.1|
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (nd_abs_lab01_le _))
    have wπ : ∀ {u : X → ℝ}, Measurable u → Integrable (fun ζ : X × Bool => u ζ.1) P → Integrable (fun ζ : X × Bool => u ζ.1 * π ζ.1) P := fun {u} hu iu =>
      iu.abs.mono' ((hu.comp measurable_fst).mul (h.meas.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun z => by
        show ‖u z.1 * π z.1‖ ≤ |u z.1|
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hπ1 _))
    have e1 : ∀ ζ : X × Bool, A.φ x k ∅ ζ * g ζ = c * ((u₁ ζ.1 * π ζ.1 - u₁ ζ.1 * lab01 ζ.2) + u₂ ζ.1 * lab01 ζ.2) := fun ζ => by
      rw [hA, hlB]
      show (Λ ζ.1 - lab01 ζ.2 * l ζ.1) * (c * (s ζ.1 * (π ζ.1 - lab01 ζ.2)))
        = c * ((s ζ.1 * Λ ζ.1 * π ζ.1 - s ζ.1 * Λ ζ.1 * lab01 ζ.2) + s ζ.1 * (l ζ.1 * (1 - π ζ.1)) * lab01 ζ.2)
      have e2 := nd_lab01_sq ζ.2
      linear_combination (c * s ζ.1 * l ζ.1) * e2
    have e3 : ∀ ζ : X × Bool, B.φ x k ∅ ζ * (c * (s ζ.1 * (π ζ.1 * (1 - π ζ.1)))) = c * (u₂ ζ.1 * π ζ.1) := fun ζ => by
      rw [hlB]
      show l ζ.1 * (c * (s ζ.1 * (π ζ.1 * (1 - π ζ.1)))) = c * (s ζ.1 * (l ζ.1 * (1 - π ζ.1)) * π ζ.1)
      ring
    simp only [e1, e3]
    have i3 : Integrable (fun ζ : X × Bool => u₁ ζ.1 * π ζ.1 - u₁ ζ.1 * lab01 ζ.2) P := (wπ mu₁ iu₁).sub (wl mu₁ iu₁)
    rw [integral_const_mul, integral_const_mul, integral_add i3 (wl mu₂ iu₂), integral_sub (wπ mu₁ iu₁) (wl mu₁ iu₁),
      h.cond_int mu₁ iu₁, h.cond_int mu₂ iu₂, sub_self, zero_add]
  have ht := E.s2_ge_test hN hJ hK hb hgm hg2 hg0
  simp only [hin] at ht
  rw [avg hw hwc] at ht
  have hmain : c * γ * ∫ ζ, |F ζ.1| ∂P ≤ ∫ ζ, F ζ.1 * (c * (s ζ.1 * (π ζ.1 * (1 - π ζ.1)))) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae (iF.abs.const_mul _) ?_ ?_
    · exact (iF.abs.mul_const c).mono' ((hFm.comp measurable_fst).mul hw).aestronglyMeasurable (ae_of_all _ fun z => by
        show ‖F z.1 * (c * (s z.1 * (π z.1 * (1 - π z.1))))‖ ≤ |F z.1| * c
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hwc z) (abs_nonneg _))
    · filter_upwards [hγ] with z hz
      show c * γ * |F z.1| ≤ F z.1 * (c * (s z.1 * (π z.1 * (1 - π z.1))))
      have e4 : F z.1 * (c * (s z.1 * (π z.1 * (1 - π z.1)))) = c * (π z.1 * (1 - π z.1)) * (F z.1 * s z.1) := by ring
      rw [e4, hsF]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hc0) (abs_nonneg _)
  have h9 : c * γ * (2 * κ₀) ≤ c * γ * ∫ ζ, |F ζ.1| ∂P := mul_le_mul_of_nonneg_left hchance (by positivity)
  have h10 : (4 * γ * κ₀) ^ 2 = 2 * (c * γ * (2 * κ₀)) - c ^ 2 / 4 := by rw [hc]; ring
  rw [h10]
  linarith

end

end CVNet
