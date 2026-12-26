import PriceLean.Bridge
/-! # The bridge learner on a Gaussian population -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma two_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f f' : α → ℝ} {g g' : β → ℝ}
    (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) (hg : MemLp g 2 ν) (hg' : MemLp g' 2 ν)
    (f0 : ∫ x, f x ∂μ = 0) (f0' : ∫ x, f' x ∂μ = 0) :
    ∫ q, (f q.1 + g q.2) * (f' q.1 + g' q.2) ∂(μ.prod ν) = ∫ x, f x * f' x ∂μ + ∫ y, g y * g' y ∂ν := by
  have i1 := hf.integrable one_le_two
  have i1' := hf'.integrable one_le_two
  have i2 := hg.integrable one_le_two
  have i2' := hg'.integrable one_le_two
  have a1 : Integrable (fun q : α × β => f q.1 * f' q.1) (μ.prod ν) := (hf.integrable_mul hf').comp_fst ν
  have a2 : Integrable (fun q : α × β => f q.1 * g' q.2) (μ.prod ν) := i1.mul_prod i2'
  have a3 : Integrable (fun q : α × β => f' q.1 * g q.2) (μ.prod ν) := i1'.mul_prod i2
  have a4 : Integrable (fun q : α × β => g q.2 * g' q.2) (μ.prod ν) := (hg.integrable_mul hg').comp_snd μ
  have e : ∀ q : α × β, (f q.1 + g q.2) * (f' q.1 + g' q.2)
      = f q.1 * f' q.1 + f q.1 * g' q.2 + f' q.1 * g q.2 + g q.2 * g' q.2 := fun q => by ring
  simp only [e]
  have a12 : Integrable (fun q : α × β => f q.1 * f' q.1 + f q.1 * g' q.2) (μ.prod ν) := a1.add a2
  have a123 : Integrable (fun q : α × β => f q.1 * f' q.1 + f q.1 * g' q.2 + f' q.1 * g q.2) (μ.prod ν) := a12.add a3
  rw [integral_add a123 a4, integral_add a12 a3, integral_add a1 a2, integral_prod_mul f g', integral_prod_mul f' g, f0, f0',
    integral_fun_fst (fun x => f x * f' x), integral_fun_snd (fun y => g y * g' y)]
  simp

lemma pi_pair_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {j j' : ι}
    (hj : j ≠ j') {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (h0 : ∫ x, f x ∂ρ = 0) :
    ∫ t : ι → Ω, f (t j) * g (t j') ∂Measure.pi (fun _ => ρ) = 0 := by
  have ind : IndepFun (fun t : ι → Ω => t j) (fun t => t j') (Measure.pi fun _ => ρ) :=
    (iIndepFun_pi (μ := fun _ : ι => ρ) (X := fun _ x => x) (fun _ => aemeasurable_id)).indepFun hj
  have ind2 : IndepFun (fun t : ι → Ω => f (t j)) (fun t => g (t j')) (Measure.pi fun _ => ρ) := ind.comp hf hg
  have h := ind2.integral_mul_eq_mul_integral (hf.comp (measurable_pi_apply j)).aestronglyMeasurable
    (hg.comp (measurable_pi_apply j')).aestronglyMeasurable
  refine h.trans ?_
  have mp := measurePreserving_eval (fun _ : ι => ρ) j
  have : ∫ t : ι → Ω, f (t j) ∂Measure.pi (fun _ => ρ) = 0 := by
    have e := integral_map (μ := Measure.pi fun _ : ι => ρ) mp.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [mp.map_eq] at e
    exact e.symm.trans h0
  rw [this, zero_mul]

section KernSum
variable {V : (Pt K b → ℝ) → Pt K b → ℝ} {S : Pt K b → Pt K b → ℝ}

lemma col_mp (m : ℕ) (j : Fin m) : MeasurePreserving (fun (h : Pt K b → Fin m → ℝ) q => h q j)
    (gaussCoord (Pt K b) (Fin m)) (stdG (Pt K b)) :=
  (measurePreserving_eval (fun _ : Fin m => stdG (Pt K b)) j).comp ⟨by fun_prop, gaussCoord_swap (Pt K b) (Fin m)⟩

/-- Joint contribution of the `m` feature coordinates. -/
noncomputable def kernX (V : (Pt K b → ℝ) → Pt K b → ℝ) (lam : ℝ) (m : ℕ) (h : Pt K b → Fin m → ℝ) (p : Pt K b) : ℝ :=
  lam * ((√(m : ℝ))⁻¹ * ∑ j, V (fun q => h q j) p)

lemma kernX_memLp (h : Kern V S) (lam : ℝ) (m : ℕ) (p : Pt K b) :
    MemLp (fun t => kernX V lam m t p) 2 (gaussCoord (Pt K b) (Fin m)) :=
  ((memLp_finsetSum _ fun j _ => (h.two p).comp_measurePreserving (col_mp m j)).const_mul _).const_mul _

lemma kernX_mean (h : Kern V S) (lam : ℝ) (m : ℕ) (p : Pt K b) :
    ∫ t, kernX V lam m t p ∂gaussCoord (Pt K b) (Fin m) = 0 := by
  unfold kernX
  have mV : Measurable fun g : Pt K b → ℝ => V g p := (measurable_pi_apply p).comp h.meas
  have i1 : ∀ j : Fin m, Integrable (fun t : Pt K b → Fin m → ℝ => V (fun q => t q j) p) (gaussCoord (Pt K b) (Fin m)) :=
    fun j => ((h.two p).comp_measurePreserving (col_mp m j)).integrable one_le_two
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => i1 j]
  have : ∀ j : Fin m, ∫ t : Pt K b → Fin m → ℝ, V (fun q => t q j) p ∂gaussCoord (Pt K b) (Fin m) = 0 := fun j => by
    have e := integral_map (μ := gaussCoord (Pt K b) (Fin m)) (col_mp m j).measurable.aemeasurable
      (f := fun g => V g p) mV.aestronglyMeasurable
    rw [(col_mp m j).map_eq] at e
    exact e.symm.trans (h.mean p)
  simp only [this, Finset.sum_const_zero, mul_zero]

lemma kernX_mul (h : Kern V S) (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (p q : Pt K b) :
    ∫ t, kernX V lam m t p * kernX V lam m t q ∂gaussCoord (Pt K b) (Fin m) = lam ^ 2 * S p q := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have mV : ∀ p, Measurable fun g : Pt K b → ℝ => V g p := fun p => (measurable_pi_apply p).comp h.meas
  have L2 : ∀ j p, MemLp (fun t : Pt K b → Fin m → ℝ => V (fun q => t q j) p) 2 (gaussCoord (Pt K b) (Fin m)) := fun j p =>
    (h.two p).comp_measurePreserving (col_mp m j)
  have e : ∀ t : Pt K b → Fin m → ℝ, kernX V lam m t p * kernX V lam m t q
      = (lam ^ 2 * ((√(m : ℝ))⁻¹ * (√(m : ℝ))⁻¹)) * ∑ j, ∑ j', V (fun q => t q j) p * V (fun q => t q j') q := by
    intro t; unfold kernX; rw [← Finset.sum_mul_sum]; ring
  have i2 : ∀ j j' : Fin m, Integrable (fun t : Pt K b → Fin m → ℝ => V (fun q => t q j) p * V (fun q => t q j') q)
      (gaussCoord (Pt K b) (Fin m)) := fun j j' => (L2 j p).integrable_mul (L2 j' q)
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => i2 j j']
  have sw : MeasurePreserving (fun (h : Pt K b → Fin m → ℝ) c i => h i c) (gaussCoord (Pt K b) (Fin m))
    (gaussCoord (Fin m) (Pt K b)) := ⟨by fun_prop, gaussCoord_swap (Pt K b) (Fin m)⟩
  have t : ∀ j j' : Fin m, ∫ t : Pt K b → Fin m → ℝ, V (fun q => t q j) p * V (fun q => t q j') q
      ∂gaussCoord (Pt K b) (Fin m) = if j = j' then S p q else 0 := by
    intro j j'
    by_cases hj : j = j'
    · subst hj
      have e := integral_map (μ := gaussCoord (Pt K b) (Fin m)) (col_mp m j).measurable.aemeasurable
        (f := fun g => V g p * V g q) ((mV p).mul (mV q)).aestronglyMeasurable
      rw [(col_mp m j).map_eq] at e
      rw [ite_eq_left rfl]
      exact e.symm.trans (h.mul p q)
    · rw [ite_eq_right hj]
      have e := integral_map (μ := gaussCoord (Pt K b) (Fin m)) sw.measurable.aemeasurable
        (f := fun t : Fin m → Pt K b → ℝ => V (t j) p * V (t j') q)
        (((mV p).comp (measurable_pi_apply j)).mul ((mV q).comp (measurable_pi_apply j'))).aestronglyMeasurable
      rw [sw.map_eq] at e
      have z : ∫ t : Fin m → Pt K b → ℝ, V (t j) p * V (t j') q ∂gaussCoord (Fin m) (Pt K b) = 0 :=
        pi_pair_zero (ρ := stdG (Pt K b)) (f := fun x => V x p) (g := fun x => V x q) hj (mV p) (mV q) (h.mean p)
      rw [z] at e
      exact e.symm
  have t2 : ∀ j ∈ Finset.univ, ∫ t : Pt K b → Fin m → ℝ, ∑ j', V (fun q => t q j) p * V (fun q => t q j') q
      ∂gaussCoord (Pt K b) (Fin m) = S p q := by
    intro j _
    rw [integral_finsetSum _ fun j' _ => i2 j j']
    simp only [t, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl t2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_inv,
    Real.mul_self_sqrt hm'.le]
  field_simp

end KernSum

/-- Standard deviation of the other features. -/
noncomputable def bσ (K b s m : ℕ) (lam : ℝ) : ℝ :=
  (lam * (√(m : ℝ))⁻¹ * (√(((K - 1) * b : ℕ) : ℝ) ^ s * (√(gM (2 * s) * (((K - 1) * b : ℕ) : ℝ)))⁻¹))
    ^ (((s + 1 : ℕ) : ℝ)⁻¹)

lemma bσ_nonneg (s m : ℕ) {lam : ℝ} (h : 0 ≤ lam) : 0 ≤ bσ K b s m lam := by unfold bσ; positivity

lemma bσ_pow (s m : ℕ) {lam : ℝ} (h : 0 ≤ lam) : bσ K b s m lam ^ (s + 1)
    = lam * (√(m : ℝ))⁻¹ * (√(((K - 1) * b : ℕ) : ℝ) ^ s * (√(gM (2 * s) * (((K - 1) * b : ℕ) : ℝ)))⁻¹) := by
  unfold bσ; exact Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero s)

/-- Rescales the other features and leaves the remaining parameters unchanged. -/
noncomputable def bpar (K b s m : ℕ) (π : RPar) : RPar := { π with lam := bσ K b s m π.lam ^ 2 * √(m : ℝ) }

/-- The population. -/
noncomputable def bpop (K b s : ℕ) (π : RPar) (m : ℕ) : Measure (ℝ × (Option (Fin m) → ℝ)) := rpop (bpar K b s m π) m

instance (s : ℕ) (π : RPar) (m : ℕ) : IsProbabilityMeasure (bpop K b s π m) := by unfold bpop; infer_instance

theorem isGaussian_bpop (s : ℕ) (π : RPar) (m : ℕ) : IsGaussian (bpop K b s π m) := isGaussian_rpop _ _

lemma rx_bpar {s m : ℕ} (hm : 1 ≤ m) {π : RPar} (h : 0 ≤ π.lam) (g : Option (Option (Fin m)) → ℝ) (j : Fin m) :
    rx (bpar K b s m π) m g (some j) = bσ K b s m π.lam * g (some (some j)) := by
  have hm' : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  show √(bσ K b s m π.lam ^ 2 * √(m : ℝ) / √(m : ℝ)) * _ = _
  rw [mul_div_cancel_right₀ _ hm'.ne', Real.sqrt_sq (bσ_nonneg s m h)]

lemma bridge_col (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : Pt K b → ℝ) (p : Pt K b) :
    bσ K b s m lam * h p * (-((bσ K b s m lam * ∑ a ∈ outFold K b p.1, h a) / (((K - 1) * b : ℕ) : ℝ))) ^ s
      = lam * ((√(m : ℝ))⁻¹ * brV K b s h p) := by
  have L0 := bL_pos hK hb
  have q0 : 0 < √(((K - 1) * b : ℕ) : ℝ) := Real.sqrt_pos.2 L0
  have qq : √(((K - 1) * b : ℕ) : ℝ) * √(((K - 1) * b : ℕ) : ℝ) = (((K - 1) * b : ℕ) : ℝ) := Real.mul_self_sqrt L0.le
  have hS : (∑ a ∈ outFold K b p.1, h a) / (((K - 1) * b : ℕ) : ℝ) = outAvg K b p.1 h / √(((K - 1) * b : ℕ) : ℝ) := by
    unfold outAvg; rw [div_div, qq]
  rw [mul_div_assoc, hS, hs.neg_pow, mul_pow, div_pow]
  have e : bσ K b s m lam * h p * -(bσ K b s m lam ^ s * (outAvg K b p.1 h ^ s / √(((K - 1) * b : ℕ) : ℝ) ^ s))
      = -(bσ K b s m lam ^ (s + 1)) * (h p * outAvg K b p.1 h ^ s / √(((K - 1) * b : ℕ) : ℝ) ^ s) := by
    rw [pow_succ]; ring
  rw [e, bσ_pow s m hlam]
  unfold brV
  have qs : √(((K - 1) * b : ℕ) : ℝ) ^ s ≠ 0 := (pow_pos q0 s).ne'
  field_simp

section Pop
variable (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) (π : RPar) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) {m : ℕ} (hm : 1 ≤ m)
include hK hb

include hs hτ hlam hm in
lemma btable (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    lossTable (bridge s _) (fun p => rpoint (bpar K b s m π) m (ω p)) p
      = (rbase K b π (fun q => ω q none) p + rnuis K b π (fun q => ω q none) p)
        + (kernX (brV K b s) π.lam m (fun q j => ω q (some (some j))) p + π.r0 * ω p (some none)) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  rw [bridge_table]
  have e1 : ∀ j : Fin m, (rpoint (bpar K b s m π) m (ω p)).2 (some j)
      * (-((∑ a ∈ outFold K b p.1, (rpoint (bpar K b s m π) m (ω a)).2 (some j)) / (((K - 1) * b : ℕ) : ℝ))) ^ s
      = π.lam * ((√(m : ℝ))⁻¹ * brV K b s (fun q => ω q (some (some j))) p) := by
    intro j
    rw [← bridge_col hK hb hs m hlam]
    show rx (bpar K b s m π) m (ω p) (some j)
      * (-((∑ a ∈ outFold K b p.1, rx (bpar K b s m π) m (ω a) (some j)) / _)) ^ s = _
    simp only [rx_bpar hm hlam]
    rw [← Finset.mul_sum]
  have e2 : ∑ a ∈ outFold K b p.1, (rpoint (bpar K b s m π) m (ω a)).2 none
      = (((K - 1) * b : ℕ) : ℝ) * (π.κ / π.τ) + π.τ * ∑ a ∈ outFold K b p.1, ω a none := by
    show ∑ a ∈ outFold K b p.1, (π.κ / π.τ + π.τ * ω a none) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, card_outFold, nsmul_eq_mul, ← Finset.mul_sum]
  have e3 : (rpoint (bpar K b s m π) m (ω p)).2 none = π.κ / π.τ + π.τ * ω p none := rfl
  have e4 : (rpoint (bpar K b s m π) m (ω p)).1
      = π.θ + (π.κ / π.τ) ^ 2 + π.r0 * ω p (some none) + (π.a + π.κ) * ω p none := rfl
  simp only [e1]
  rw [e2, e3, e4, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold rbase rnuis kernX
  field_simp
  ring

include hτ in
lemma bfold (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) :
    foldRisk (bridge s _) (bpop K b s π m) (fun p => rpoint (bpar K b s m π) m (ω p)) k
      = π.θ - π.κ * ((∑ a ∈ outFold K b k, ω a none) / (((K - 1) * b : ℕ) : ℝ)) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  have sq := rpop_ridgeSq (bpar K b s m π) m
  unfold bpop
  rw [bridge_foldRisk s (sq.y.integrable one_le_two) (fun i => (sq.x i).integrable one_le_two), rpop_ym]
  simp only [rpop_xm, rm, zero_mul, Finset.sum_const_zero, add_zero]
  have e2 : ∑ a ∈ outFold K b k, (rpoint (bpar K b s m π) m (ω a)).2 none
      = (((K - 1) * b : ℕ) : ℝ) * (π.κ / π.τ) + π.τ * ∑ a ∈ outFold K b k, ω a none := by
    show ∑ a ∈ outFold K b k, (π.κ / π.τ + π.τ * ω a none) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, card_outFold, nsmul_eq_mul, ← Finset.mul_sum]
  rw [e2]
  show π.θ + (π.κ / π.τ) ^ 2 + π.κ / π.τ * -_ = _
  field_simp
  ring

include hτ in
lemma bRbar (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    Rbar (bridge s _) (bpop K b s π m) (fun p => rpoint (bpar K b s m π) m (ω p)) = rtarget K b π fun q => ω q none := by
  have hK1 : (((K - 1 : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < K - 1 := by omega
    exact_mod_cast this.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold Rbar rtarget
  simp only [bfold hK hb π hτ]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_outFold]
  push_cast
  field_simp

end Pop

end PriceOfTable
