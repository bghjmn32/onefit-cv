import PriceLean.RidgePop
import PriceLean.Limit
import PriceLean.Cover
/-! # The Gaussian reference world -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

attribute [local fun_prop] measurable_lin

lemma continuous_hitP {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    Continuous (hitP r B) := by
  have : LipschitzWith (Real.toNNReal (Fintype.card ι / r)) (hitP r B) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]; exact hitP_lip hr hB x y
  exact this.continuous

lemma smear_shift {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v v' : ι → ℝ) : TVLe ((smear r μ).map fun t i => v i + t i) ((smear r μ).map fun t i => v' i + t i)
      (∑ i, |v i - v' i| / r) := by
  intro B hB
  have key : ∀ v : ι → ℝ, ((smear r μ).map fun t i => v i + t i).real B = ∫ x, hitP r B (fun i => v i + x i) ∂μ := by
    intro v
    have mv : Measurable fun (t : ι → ℝ) i => v i + t i := by fun_prop
    rw [map_measureReal_apply mv hB, smear_real μ (mv hB)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold hitP
    simp only
    rw [map_measureReal_apply (by fun_prop) (mv hB), map_measureReal_apply (by fun_prop) hB]
    congr 1
    ext g
    simp only [mem_preimage, add_assoc]
  have int : ∀ v : ι → ℝ, Integrable (fun x : ι → ℝ => hitP r B (fun i => v i + x i)) μ := fun v => by
    refine Integrable.of_bound ((continuous_hitP hr hB).comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hitP_nonneg r B _)]; exact hitP_le_one r B _
  rw [key v, key v', ← integral_sub (int v) (int v')]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := ∑ i, |v i - v' i| / r)
    (f := fun x => hitP r B (fun i => v i + x i) - hitP r B (fun i => v' i + x i)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      refine (shift_scaled hr (fun i => v i + x i) (fun i => v' i + x i) B hB).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [add_sub_add_right_eq_sub])
  simpa using this

lemma mix_noise (π : RPar) {ν ν' : Measure (Pt K b → ℝ)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {ε : ℝ}
    (h : TVLe ν ν' ε) {s : (Pt K b → ℝ) → Pt K b → ℝ} (hs : Measurable s) :
    TVLe (mixJoint π ν s) (mixJoint π ν' s) ε :=
  (h.prod_right _).map (measurable_mix π hs)

lemma mix_shift (π : RPar) {r : ℝ} (hr : 0 < r) (μ : Measure (Pt K b → ℝ)) [IsProbabilityMeasure μ]
    {s s' : (Pt K b → ℝ) → Pt K b → ℝ} (hs : Measurable s) (hs' : Measurable s')
    (hi : Integrable (fun u => ∑ p, |s u p - s' u p| / r) (stdG (Pt K b))) :
    TVLe (mixJoint π (smear r μ) s) (mixJoint π (smear r μ) s')
      (∫ u, ∑ p, |s u p - s' u p| / r ∂stdG (Pt K b)) := by
  intro S hS
  have mc : ∀ u, MeasurableSet {t : Pt K b → ℝ | (t, rtarget K b π u) ∈ S} := fun u => measurable_prodMk_right hS
  have key : ∀ {s : (Pt K b → ℝ) → Pt K b → ℝ}, Measurable s →
      Integrable (fun u => ((smear r μ).map fun t p => s u p + t p).real {t | (t, rtarget K b π u) ∈ S}) (stdG (Pt K b)) ∧
      (mixJoint π (smear r μ) s).real S
        = ∫ u, ((smear r μ).map fun t p => s u p + t p).real {t | (t, rtarget K b π u) ∈ S} ∂stdG (Pt K b) := by
    intro s hs
    have mS := measurable_mix π hs hS
    have e : ∀ u, ((smear r μ).map fun t p => s u p + t p).real {t | (t, rtarget K b π u) ∈ S}
        = ((smear r μ) ((fun t => (t, u)) ⁻¹' ((fun q : (Pt K b → ℝ) × (Pt K b → ℝ) =>
            ((fun p => s q.2 p + q.1 p, rtarget K b π q.2) : (Pt K b → ℝ) × ℝ)) ⁻¹' S))).toReal := by
      intro u
      rw [map_measureReal_apply (by fun_prop) (mc u)]; rfl
    have m := (measurable_measure_prodMk_right (μ := smear r μ) mS).ennreal_toReal
    simp only [e]
    constructor
    · refine Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    · unfold mixJoint
      rw [map_measureReal_apply (measurable_mix π hs) hS, measureReal_def, Measure.prod_apply_symm mS,
        integral_toReal (measurable_measure_prodMk_right mS).aemeasurable (ae_of_all _ fun u => measure_lt_top _ _)]
  rw [(key hs).2, (key hs').2, ← integral_sub (key hs).1 (key hs').1]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((key hs).1.sub (key hs').1).norm hi fun u => ?_)
  exact smear_shift hr μ (s u) (s' u) _ (mc u)

/-- Average size of the minor translation (a function of `K, b` only). -/
noncomputable def nuisM (K b : ℕ) : ℝ :=
  ∫ u, ∑ p : Pt K b, |u p * ((∑ q ∈ outFold K b p.1, u q) / (((K - 1) * b : ℕ) : ℝ))| ∂stdG (Pt K b)

lemma nuisM_nonneg : 0 ≤ nuisM K b := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma nuis_step (π : RPar) (hr : 0 < π.r0) (μ : Measure (Pt K b → ℝ)) [IsProbabilityMeasure μ] :
    TVLe (mixJoint π (smear π.r0 μ) fun u p => rbase K b π u p + rnuis K b π u p)
      (mixJoint π (smear π.r0 μ) (rbase K b π)) (π.τ ^ 2 * nuisM K b / π.r0) := by
  have e : ∀ u : Pt K b → ℝ, ∑ p, |rbase K b π u p + rnuis K b π u p - rbase K b π u p| / π.r0
      = (π.τ ^ 2 / π.r0) * ∑ p : Pt K b, |u p * ((∑ q ∈ outFold K b p.1, u q) / (((K - 1) * b : ℕ) : ℝ))| := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_sub_cancel_left]
    unfold rnuis
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg π.τ)]; ring
  have i : Integrable (fun u : Pt K b → ℝ =>
      ∑ p : Pt K b, |u p * ((∑ q ∈ outFold K b p.1, u q) / (((K - 1) * b : ℕ) : ℝ))|) (stdG (Pt K b)) := by
    refine integrable_finsetSum _ fun p _ => Integrable.abs ?_
    have h : MemLp (fun u : Pt K b → ℝ => (∑ q ∈ outFold K b p.1, u q) / (((K - 1) * b : ℕ) : ℝ)) 2 (stdG (Pt K b)) := by
      simp only [div_eq_mul_inv]
      exact (memLp_finsetSum _ fun q _ => stdG_memLp q).mul_const _
    exact (stdG_memLp p).integrable_mul h
  have h := mix_shift π hr μ ((measurable_rbase π).add (measurable_rnuis π)) (measurable_rbase π) (by
    simp only [Pi.add_apply, e]; exact i.const_mul _)
  simp only [Pi.add_apply, e] at h
  rw [integral_const_mul] at h
  have e2 : π.τ ^ 2 / π.r0 * nuisM K b = π.τ ^ 2 * nuisM K b / π.r0 := by ring
  rw [← e2]
  exact h

/-- Joint law of (table, target) in the Gaussian reference world. -/
noncomputable def refJ (K b : ℕ) (π : RPar) : Measure ((Pt K b → ℝ) × ℝ) :=
  mixJoint π (smear π.r0 (quadLim K b π.lam)) (rbase K b π)

theorem ridge_near (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (hr : 0 < π.r0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
      TVLe (jointLaw K b (ridge _) (rpop π m)) (refJ K b π) (π.τ ^ 2 * nuisM K b / π.r0 + ε) := by
  filter_upwards [smear_tendsto hr (quad_clt hK hb π.lam) hε] with m hm
  rw [rjoint_eq hK hb π hτ hlam m]
  have hm' : TVLe (smear π.r0 (quadLaw K b π.lam m)) (smear π.r0 (quadLim K b π.lam)) ε := hm
  exact (nuis_step π hr _).trans (mix_noise π hm' (measurable_rbase π))

section Glue
variable {κ : Type*} [Fintype κ]

/-- Glues three groups of coefficients into one vector. -/
def glue (x y : Pt K b → ℝ) (z : Pt K b → κ → ℝ) : Pt K b → Option (Option κ) → ℝ
  | p, none => x p
  | p, some none => y p
  | p, some (some c) => z p c

lemma ip_glue (x y x' y' : Pt K b → ℝ) (z z' : Pt K b → κ → ℝ) :
    ip (glue x y z) (glue x' y' z') = ∑ p, x p * x' p + ∑ p, y p * y' p + ip z z' := by
  unfold ip
  simp only [Fintype.sum_option, glue, Finset.sum_add_distrib, add_assoc]

lemma lin_glue (x y : Pt K b → ℝ) (z : Pt K b → κ → ℝ) (γ : Pt K b → Option (Option κ) → ℝ) :
    lin (glue x y z) γ = ∑ p, x p * γ p none + ∑ p, y p * γ p (some none) + lin z fun p c => γ p (some (some c)) := by
  unfold lin
  simp only [Fintype.sum_option, glue, Finset.sum_add_distrib, add_assoc]

end Glue

/-- Coefficients of `u` at entry `p`. -/
noncomputable def xv (K b : ℕ) (a κ : ℝ) (p q : Pt K b) : ℝ :=
  (if q = p then a else 0) - κ / (((K - 1) * b : ℕ) : ℝ) * (if q ∈ outFold K b p.1 then 1 else 0)

/-- Coefficients of entry `p` of the reference table. -/
noncomputable def tv (K b : ℕ) (π : RPar) (p : Pt K b) : Pt K b → Option (Option (Pt K b)) → ℝ :=
  glue (xv K b π.a π.κ p) (fun q => if q = p then π.r0 else 0) (π.lam • gvec K b p)

/-- Coefficients of the reference target. -/
noncomputable def wv (K b : ℕ) (π : RPar) : Pt K b → Option (Option (Pt K b)) → ℝ :=
  glue (fun _ => -(π.κ / ((K : ℝ) * b))) (fun _ => 0) (fun _ _ => 0)

lemma lin_tv (π : RPar) (p : Pt K b) (γ : Pt K b → Option (Option (Pt K b)) → ℝ) :
    lin (tv K b π p) γ = π.a * γ p none - π.κ * ((∑ q ∈ outFold K b p.1, γ q none) / (((K - 1) * b : ℕ) : ℝ))
      + π.r0 * γ p (some none) + π.lam * lin (gvec K b p) fun p c => γ p (some (some c)) := by
  unfold tv
  rw [lin_glue, lin_smul]
  congr 2
  · unfold xv
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    have : ∀ q : Pt K b, π.κ / (((K - 1) * b : ℕ) : ℝ) * (if q ∈ outFold K b p.1 then 1 else 0) * γ q none
        = π.κ / (((K - 1) * b : ℕ) : ℝ) * if q ∈ outFold K b p.1 then γ q none else 0 := fun q => by
      split_ifs <;> ring
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]; ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma lin_wv (π : RPar) (γ : Pt K b → Option (Option (Pt K b)) → ℝ) :
    lin (wv K b π) γ = -(π.κ * ((∑ p, γ p none) / ((K : ℝ) * b))) := by
  unfold wv
  rw [lin_glue]
  have : lin (fun (_ : Pt K b) (_ : Pt K b) => (0 : ℝ)) (fun p c => γ p (some (some c))) = 0 := by simp [lin]
  rw [this, ← Finset.mul_sum]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  ring

lemma refJ_eq (π : RPar) : refJ K b π = (gaussCoord (Pt K b) (Option (Option (Pt K b)))).map
    fun γ => ((fun p => π.θ + lin (tv K b π p) γ, π.θ + lin (wv K b π) γ) : (Pt K b → ℝ) × ℝ) := by
  have sp := opt_split2 (ι := Pt K b) (κ := Pt K b)
  have mW := measurable_quadLim (K := K) (b := b) π.lam
  have e1 : smear π.r0 (quadLim K b π.lam) = ((gaussCoord (Pt K b) (Pt K b)).prod (stdG (Pt K b))).map
      fun q p => π.lam * lin (gvec K b p) q.1 + π.r0 * q.2 p := by
    unfold smear quadLim
    have := Measure.map_prod_map (gaussCoord (Pt K b) (Pt K b)) (stdG (Pt K b)) mW measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map (measurable_smear _) (mW.prodMap measurable_id)]
    rfl
  have mN : Measurable fun (q : (Pt K b → Pt K b → ℝ) × (Pt K b → ℝ)) p =>
      π.lam * lin (gvec K b p) q.1 + π.r0 * q.2 p := (measurable_smear π.r0).comp (mW.prodMap measurable_id)
  unfold refJ mixJoint
  rw [e1]
  have := Measure.map_prod_map ((gaussCoord (Pt K b) (Pt K b)).prod (stdG (Pt K b))) (stdG (Pt K b)) mN measurable_id
  rw [Measure.map_id] at this
  rw [this, Measure.map_map (measurable_mix π (measurable_rbase π)) (mN.prodMap measurable_id), ← sp.map_eq,
    Measure.map_map ((measurable_mix π (measurable_rbase π)).comp (mN.prodMap measurable_id)) sp.measurable]
  congr 1
  funext γ
  refine Prod.ext (funext fun p => ?_) ?_
  · show rbase K b π (fun q => γ q none) p + (π.lam * lin (gvec K b p) (fun p c => γ p (some (some c)))
      + π.r0 * γ p (some none)) = π.θ + lin (tv K b π p) γ
    rw [lin_tv]; unfold rbase; ring
  · show rtarget K b π (fun q => γ q none) = π.θ + lin (wv K b π) γ
    rw [lin_wv]; unfold rtarget; ring

lemma sum_quadS (hK : 2 ≤ K) (hb : 1 ≤ b) (p : Pt K b) : ∑ q, quadS K b p q = 2 / (((K - 1) * b : ℕ) : ℝ) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have e : ∀ q : Pt K b, quadS K b p q = (if p = q then 1 / (((K - 1) * b : ℕ) : ℝ) else 0)
      + if q ∈ outFold K b p.1 then 1 / (((K - 1) * b : ℕ) : ℝ) ^ 2 else 0 := by
    intro q
    unfold quadS
    by_cases h : p = q
    · subst h; simp [notMem_outFold]
    · by_cases h' : p.1 = q.1
      · simp [h, h', outFold]
      · have h'' : ¬ q.1 = p.1 := fun hh => h' hh.symm
        simp [h, h', h'', outFold]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold,
    nsmul_eq_mul]
  simp only [Finset.mem_univ, ite_true]
  field_simp
  norm_num

lemma ip_tv (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (p q : Pt K b) : ip (tv K b π p) (tv K b π q)
    = (if p = q then π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) else 0)
      + (if p.1 = q.1 then 0 else (-2 * π.a * π.κ + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) / (((K - 1) * b : ℕ) : ℝ))
      + (π.κ / (((K - 1) * b : ℕ) : ℝ)) ^ 2 * ((outFold K b p.1 ∩ outFold K b q.1).card : ℝ) := by
  unfold tv
  rw [ip_glue, ip_smul_left, ip_smul_right, ip_gvec hK hb]
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ)
  have e1 : ∑ s, xv K b π.a π.κ p s * xv K b π.a π.κ q s
      = (if p = q then π.a ^ 2 else 0) - π.a * (π.κ / L) * (if p ∈ outFold K b q.1 then 1 else 0)
        - π.a * (π.κ / L) * (if q ∈ outFold K b p.1 then 1 else 0)
        + (π.κ / L) ^ 2 * ((outFold K b p.1 ∩ outFold K b q.1).card : ℝ) := by
    have t : ∀ s, xv K b π.a π.κ p s * xv K b π.a π.κ q s
        = (if s = p then (if p = q then π.a ^ 2 else 0) else 0)
          - (if s = p then π.a * (π.κ / L) * (if p ∈ outFold K b q.1 then 1 else 0) else 0)
          - (if s = q then π.a * (π.κ / L) * (if q ∈ outFold K b p.1 then 1 else 0) else 0)
          + (π.κ / L) ^ 2 * (if s ∈ outFold K b p.1 ∩ outFold K b q.1 then 1 else 0) := by
      intro s
      unfold xv
      simp only [Finset.mem_inter]
      by_cases h1 : s = p
      · subst h1
        by_cases h2 : s = q
        · subst h2; simp only [ite_true, notMem_outFold, ite_false, and_self]; ring
        · simp only [ite_true, h2, notMem_outFold, ite_false, false_and]; ring
      · by_cases h2 : s = q
        · subst h2
          simp only [ite_true, h1, notMem_outFold, ite_false, and_false]; ring
        · simp only [h1, h2, ite_false]
          by_cases h3 : s ∈ outFold K b p.1 <;> by_cases h4 : s ∈ outFold K b q.1 <;>
            simp only [h3, h4, ite_true, ite_false, and_self, and_true, and_false] <;> ring
    simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have e2 : ∑ s : Pt K b, (if s = p then π.r0 else 0) * (if s = q then π.r0 else 0) = if p = q then π.r0 ^ 2 else 0 := by
    by_cases h : p = q
    · subst h
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : s = p
      · subst h1; rw [ite_eq_right h, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [e1, e2]
  unfold quadS
  by_cases h : p = q
  · subst h
    simp only [ite_true, notMem_outFold, ite_false]
    ring
  · by_cases h' : p.1 = q.1
    · have m1 : p ∉ outFold K b q.1 := by simp [outFold, h']
      simp only [h, h', m1, notMem_outFold, ite_true, ite_false]; ring
    · have h'' : ¬ q.1 = p.1 := fun hh => h' hh.symm
      have m1 : p ∈ outFold K b q.1 := by simp [outFold, h']
      have m2 : q ∈ outFold K b p.1 := by simp [outFold, h'']
      simp only [h, h', m1, m2, ite_true, ite_false]
      ring

/-- Coefficients of the error `R̂ - R̄`. -/
noncomputable def ev (K b : ℕ) (π : RPar) : Pt K b → Option (Option (Pt K b)) → ℝ :=
  glue (fun _ => π.a / ((K : ℝ) * b)) (fun _ => π.r0 / ((K : ℝ) * b))
    ((π.lam / ((K : ℝ) * b)) • ∑ p, gvec K b p)

lemma lin_ev (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (γ : Pt K b → Option (Option (Pt K b)) → ℝ) :
    lin (ev K b π) γ = (∑ p, lin (tv K b π p) γ) / ((K : ℝ) * b) - lin (wv K b π) γ := by
  have hK1 : (((K - 1 : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < K - 1 := by omega
    exact_mod_cast this.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have d : ∑ p : Pt K b, ∑ q ∈ outFold K b p.1, γ q none = b * ∑ k : Fin K, ∑ q ∈ outFold K b k, γ q none := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const]
  unfold ev
  rw [lin_glue, lin_smul, lin_sum, lin_wv]
  simp only [lin_tv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [d, sum_outFold]
  push_cast
  field_simp
  ring

lemma ip_tv_ev (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (p : Pt K b) : ip (tv K b π p) (ev K b π)
    = (π.r0 ^ 2 + π.a ^ 2 + 2 * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) - π.a * π.κ) / ((K : ℝ) * b) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  unfold tv ev
  rw [ip_glue, ip_smul_left, ip_smul_right, ip_sum_right]
  simp only [ip_gvec hK hb]
  rw [sum_quadS hK hb]
  have e1 : ∑ q, xv K b π.a π.κ p q * (π.a / ((K : ℝ) * b)) = (π.a - π.κ) * (π.a / ((K : ℝ) * b)) := by
    rw [← Finset.sum_mul]
    congr 1
    unfold xv
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, card_outFold, nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, ite_true]
    field_simp
  rw [e1]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma ip_ev_ev (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) : ip (ev K b π) (ev K b π)
    = (π.r0 ^ 2 + π.a ^ 2 + 2 * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) / ((K : ℝ) * b) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold ev
  rw [ip_glue, ip_smul_left, ip_smul_right, ip_sum_left]
  simp only [ip_sum_right, ip_gvec hK hb, sum_quadS hK hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- Law of the reference table. -/
noncomputable def refTable (K b : ℕ) (π : RPar) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) (Option (Option (Pt K b)))).map fun γ p => π.θ + lin (tv K b π p) γ

lemma refTable_eq (π : RPar) : refTable K b π = ((gaussCoord (Pt K b) (Option (Option (Pt K b)))).map
    fun γ p => lin (tv K b π p) γ).map fun t p => π.θ + t p := by
  unfold refTable
  rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem refTable_same (hK : 2 ≤ K) (hb : 1 ≤ b) {π π' : RPar} (hθ : π.θ = π'.θ) (hκ : π.κ = π'.κ)
    (h1 : π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)
      = π'.r0 ^ 2 + π'.a ^ 2 + π'.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))
    (h2 : -2 * π.a * π.κ + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)
      = -2 * π'.a * π'.κ + π'.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) : refTable K b π = refTable K b π' := by
  rw [refTable_eq, refTable_eq, hθ, map_lin_eq_of_ip_eq (tv K b π) (tv K b π') fun p q => by
    rw [ip_tv hK hb, ip_tv hK hb, h1, h2, hκ]]

lemma refJ_fst (π : RPar) : (refJ K b π).map Prod.fst = refTable K b π := by
  rw [refJ_eq, Measure.map_map measurable_fst (by fun_prop)]; rfl

theorem refJ_hard (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar)
    (h : π.r0 ^ 2 + π.a ^ 2 + 2 * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) = π.a * π.κ) :
    refJ K b π = gaussTarget (refTable K b π) Rhat (Real.toNNReal (π.a * π.κ / ((K : ℝ) * b))) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h0 : ∀ p, ip (tv K b π p) ((-1 : ℝ) • ev K b π) = 0 := fun p => by
    rw [ip_smul_right, ip_tv_ev hK hb, h, sub_self, zero_div, mul_zero]
  have H := map_lin_prod_eq (tv K b π) ((-1 : ℝ) • ev K b π) h0
  rw [ip_smul_left, ip_smul_right, ip_ev_ev hK hb, h,
    show (-1 : ℝ) * (-1 * (π.a * π.κ / ((K : ℝ) * b))) = π.a * π.κ / ((K : ℝ) * b) by ring] at H
  set v := Real.toNNReal (π.a * π.κ / ((K : ℝ) * b))
  have m1 : Measurable fun (t : Pt K b → ℝ) p => π.θ + t p := by fun_prop
  have m2 : Measurable fun γ : Pt K b → Option (Option (Pt K b)) → ℝ =>
      ((fun p => lin (tv K b π p) γ, lin ((-1 : ℝ) • ev K b π) γ) : (Pt K b → ℝ) × ℝ) := by fun_prop
  have m3 : Measurable fun x : (Pt K b → ℝ) × ℝ => (((fun p => π.θ + x.1 p), x.2) : (Pt K b → ℝ) × ℝ) := by fun_prop
  have m4 := measurable_gaussShift (𝒯 := Pt K b → ℝ) (g := Rhat) measurable_Rhat
  unfold gaussTarget
  have e1 : (refTable K b π).prod (gaussianReal 0 v)
      = (((gaussCoord (Pt K b) (Option (Option (Pt K b)))).map fun γ p => lin (tv K b π p) γ).prod
          (gaussianReal 0 v)).map (fun x => ((fun p => π.θ + x.1 p), x.2)) := by
    rw [refTable_eq]
    have := Measure.map_prod_map ((gaussCoord (Pt K b) (Option (Option (Pt K b)))).map fun γ p => lin (tv K b π p) γ)
      (gaussianReal 0 v) m1 measurable_id
    rw [Measure.map_id] at this
    exact this
  rw [e1, ← H, Measure.map_map m3 m2, Measure.map_map m4 (m3.comp m2), refJ_eq]
  congr 1
  funext γ
  refine Prod.ext rfl ?_
  show π.θ + lin (wv K b π) γ = Rhat (fun p => π.θ + lin (tv K b π p) γ) + lin ((-1 : ℝ) • ev K b π) γ
  rw [lin_smul, lin_ev hK hb]
  unfold Rhat
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem refJ_err (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) : (refJ K b π).map (fun q => Rhat q.1 - q.2)
    = gaussianReal 0 (Real.toNNReal
        ((π.r0 ^ 2 + π.a ^ 2 + 2 * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) / ((K : ℝ) * b))) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have H := map_lin_prod_eq (ι := Pt K b) (κ := Option (Option (Pt K b))) (τ := Fin 0) (fun _ => 0) (ev K b π)
    (fun t => t.elim0)
  have H2 := congrArg (Measure.map Prod.snd) H
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod, ip_ev_ev hK hb] at H2
  have pm : IsProbabilityMeasure ((gaussCoord (Pt K b) (Option (Option (Pt K b)))).map
      fun γ (t : Fin 0) => lin ((fun _ => 0 : Fin 0 → Pt K b → Option (Option (Pt K b)) → ℝ) t) γ) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  rw [measure_univ, one_smul] at H2
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  rw [refJ_eq, Measure.map_map mE (by fun_prop), ← H2]
  congr 1
  funext γ
  show Rhat (fun p => π.θ + lin (tv K b π p) γ) - (π.θ + lin (wv K b π) γ) = lin (ev K b π) γ
  rw [lin_ev hK hb]
  unfold Rhat
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

end PriceOfTable
