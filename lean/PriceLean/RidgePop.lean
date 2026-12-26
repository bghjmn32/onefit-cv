import PriceLean.RidgeClt
/-! # A Gaussian population for the ridge-type learner -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

section Std
variable {κ : Type*} [Fintype κ]

lemma stdG_eval (c : κ) : MeasurePreserving (fun g : κ → ℝ => g c) (stdG κ) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : κ => gaussianReal 0 1) c

lemma stdG_memLp (c : κ) : MemLp (fun g : κ → ℝ => g c) 2 (stdG κ) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (stdG_eval c)

lemma stdG_mean (c : κ) : ∫ g, g c ∂stdG κ = 0 := by
  have := integral_map (μ := stdG κ) (stdG_eval c).measurable.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
  rw [(stdG_eval c).map_eq] at this
  rw [← this]; simp

lemma stdG_mul [DecidableEq κ] (c c' : κ) : ∫ g, g c * g c' ∂stdG κ = if c = c' then 1 else 0 := by
  by_cases h : c = c'
  · subst h
    have := integral_map (μ := stdG κ) (stdG_eval c).measurable.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [(stdG_eval c).map_eq, integral_sq_gauss] at this
    simp only [← pow_two, ite_true]
    exact this.symm
  · have ind : IndepFun (fun g : κ → ℝ => g c) (fun g => g c') (stdG κ) :=
      (iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1) (X := fun _ x => x) (fun _ => aemeasurable_id)).indepFun h
    have := ind.integral_mul_eq_mul_integral (stdG_memLp c).aestronglyMeasurable (stdG_memLp c').aestronglyMeasurable
    rw [ite_eq_right h]
    refine this.trans ?_
    rw [stdG_mean, zero_mul]

lemma isGaussian_stdG : IsGaussian (stdG κ) := by
  have h := (hasGaussianLaw_inner (κ := κ)).isGaussian_map
  have e : (fun x : κ → ℝ => fun c => x c) = id := rfl
  rw [e, Measure.map_id] at h
  exact h

lemma opt_one : MeasurePreserving (fun g : Option κ → ℝ => (fun c => g (some c), g none))
    (stdG (Option κ)) ((stdG κ).prod (gaussianReal 0 1)) := by
  have mS : Measurable fun g : Option κ → ℝ => ((fun c => g (some c), g none) : (κ → ℝ) × ℝ) := by fun_prop
  let J : (κ → ℝ) × ℝ → Option κ → ℝ := fun q o => Option.casesOn o q.2 fun c => q.1 c
  have mJ : Measurable J := by
    refine Measurable.of_eval fun o => ?_
    cases o with
    | none => exact measurable_snd
    | some c => exact (measurable_pi_apply c).comp measurable_fst
  have e : ((stdG κ).prod (gaussianReal 0 1)).map J = stdG (Option κ) := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply mJ (.univ_pi hs)]
    have e1 : J ⁻¹' (Set.univ.pi s) = (Set.univ.pi fun c => s (some c)) ×ˢ (s none) := by
      ext q
      simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
      exact ⟨fun h => ⟨fun c => h (some c), h none⟩, fun h o => by
        cases o with
        | none => exact h.2
        | some c => exact h.1 c⟩
    rw [e1, Measure.prod_prod, stdG, Measure.pi_pi, Fintype.prod_option, mul_comm]
  refine ⟨mS, ?_⟩
  rw [← e, Measure.map_map mS mJ]
  exact Measure.map_id

variable (ι κ) [Fintype ι] in
lemma opt_split : MeasurePreserving (fun ω : ι → Option κ → ℝ => (fun p c => ω p (some c), fun p => ω p none))
    (gaussCoord ι (Option κ)) ((gaussCoord ι κ).prod (stdG ι)) := by
  have h1 := measurePreserving_pi (fun _ : ι => stdG (Option κ)) (fun _ => (stdG κ).prod (gaussianReal 0 1))
    (fun _ => opt_one (κ := κ))
  have h2 := measurePreserving_arrowProdEquivProdArrow (κ → ℝ) ℝ ι (fun _ => stdG κ) (fun _ => gaussianReal 0 1)
  exact h2.comp h1

variable (ι κ) [Fintype ι] in
lemma opt_split2 : MeasurePreserving (fun ω : ι → Option (Option κ) → ℝ =>
      (((fun p c => ω p (some (some c))), fun p => ω p (some none)), fun p => ω p none))
    (gaussCoord ι (Option (Option κ))) (((gaussCoord ι κ).prod (stdG ι)).prod (stdG ι)) :=
  ((opt_split (ι := ι) (κ := κ)).prod (MeasurePreserving.id (stdG ι))).comp (opt_split (ι := ι) (κ := Option κ))

end Std

/-- Parameters of the population. -/
structure RPar where
  /-- mean risk -/
  θ : ℝ
  /-- coefficient of the independent noise in the label -/
  r0 : ℝ
  /-- net coefficient of `u` in the label -/
  a : ℝ
  /-- coefficient of `u` in the fold risk -/
  κ : ℝ
  /-- standard deviation of the first feature -/
  τ : ℝ
  /-- total strength of the other features -/
  lam : ℝ

/-- The features. -/
noncomputable def rx (π : RPar) (m : ℕ) (g : Option (Option (Fin m)) → ℝ) : Option (Fin m) → ℝ
  | none => π.κ / π.τ + π.τ * g none
  | some j => √(π.lam / √m) * g (some (some j))

/-- One data point `(y, x)`. -/
noncomputable def rpoint (π : RPar) (m : ℕ) (g : Option (Option (Fin m)) → ℝ) : ℝ × (Option (Fin m) → ℝ) :=
  (π.θ + (π.κ / π.τ) ^ 2 + π.r0 * g (some none) + (π.a + π.κ) * g none, rx π m g)

/-- The population: `rpoint` applied to independent standard normal coordinates. -/
noncomputable def rpop (π : RPar) (m : ℕ) : Measure (ℝ × (Option (Fin m) → ℝ)) :=
  (stdG (Option (Option (Fin m)))).map (rpoint π m)

lemma measurable_rpoint (π : RPar) (m : ℕ) : Measurable (rpoint π m) := by
  refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun o => ?_)
  cases o <;> simp only [rx] <;> fun_prop

instance (π : RPar) (m : ℕ) : IsProbabilityMeasure (rpop π m) := by
  unfold rpop
  exact (Measure.isProbabilityMeasure_map_iff (measurable_rpoint π m).aemeasurable).2 inferInstance

/-- Linear part of `rpoint`. -/
noncomputable def rlin (π : RPar) (m : ℕ) : (Option (Option (Fin m)) → ℝ) →ₗ[ℝ] ℝ × (Option (Fin m) → ℝ) where
  toFun g := (π.r0 * g (some none) + (π.a + π.κ) * g none,
    fun o => Option.casesOn o (π.τ * g none) fun j => √(π.lam / √m) * g (some (some j)))
  map_add' x y := by
    refine Prod.ext ?_ (funext fun o => ?_)
    · simp only [Pi.add_apply, Prod.fst_add]; ring
    · cases o <;> simp only [Pi.add_apply, Prod.snd_add] <;> ring
  map_smul' c x := by
    refine Prod.ext ?_ (funext fun o => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, RingHom.id_apply]; ring
    · cases o <;> simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_snd, RingHom.id_apply] <;> ring

theorem isGaussian_rpop (π : RPar) (m : ℕ) : IsGaussian (rpop π m) := by
  have h0 : IsGaussian (stdG (Option (Option (Fin m)))) := isGaussian_stdG
  have e : rpop π m = ((stdG (Option (Option (Fin m)))).map (LinearMap.toContinuousLinearMap (rlin π m))).map
      (fun z => ((π.θ + (π.κ / π.τ) ^ 2, fun o => Option.casesOn o (π.κ / π.τ) fun _ => 0) :
        ℝ × (Option (Fin m) → ℝ)) + z) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    unfold rpop
    congr 1
    funext g
    refine Prod.ext ?_ (funext fun o => ?_)
    · simp only [rpoint, rlin, Function.comp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_add]; ring
    · cases o <;> simp [rpoint, rx, rlin]
  rw [e]
  infer_instance

section Moments
variable (π : RPar) (m : ℕ)

lemma rpop_tr {f : ℝ × (Option (Fin m) → ℝ) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂rpop π m = ∫ g, f (rpoint π m g) ∂stdG (Option (Option (Fin m))) :=
  integral_map (measurable_rpoint π m).aemeasurable hf.aestronglyMeasurable

lemma rpop_memLp {f : ℝ × (Option (Fin m) → ℝ) → ℝ} (hf : Measurable f)
    (h : MemLp (fun g => f (rpoint π m g)) 2 (stdG (Option (Option (Fin m))))) : MemLp f 2 (rpop π m) :=
  (memLp_map_measure_iff hf.aestronglyMeasurable (measurable_rpoint π m).aemeasurable).2 h

/-- Standard deviation of every feature. -/
noncomputable def rs (π : RPar) (m : ℕ) : Option (Fin m) → ℝ
  | none => π.τ
  | some _ => √(π.lam / √m)

/-- Which normal coordinate every feature uses. -/
def re (m : ℕ) : Option (Fin m) → Option (Option (Fin m))
  | none => none
  | some j => some (some j)

/-- Mean of every feature. -/
noncomputable def rm (π : RPar) (m : ℕ) : Option (Fin m) → ℝ
  | none => π.κ / π.τ
  | some _ => 0

lemma re_inj {o o' : Option (Fin m)} : re m o = re m o' ↔ o = o' := by
  cases o <;> cases o' <;> simp [re]

lemma rx_eq (g : Option (Option (Fin m)) → ℝ) (o : Option (Fin m)) :
    rx π m g o = rm π m o + rs π m o * g (re m o) := by
  cases o <;> simp [rx, rm, rs, re]

lemma rpop_ridgeSq : RidgeSq (rpop π m) where
  y := by
    refine rpop_memLp π m measurable_fst ?_
    exact ((memLp_const (π.θ + (π.κ / π.τ) ^ 2)).add ((stdG_memLp (some none)).const_mul π.r0)).add
      ((stdG_memLp none).const_mul (π.a + π.κ))
  x o := by
    refine rpop_memLp π m ((measurable_pi_apply o).comp measurable_snd) ?_
    show MemLp (fun g => rx π m g o) 2 _
    simp only [rx_eq]
    exact (memLp_const _).add ((stdG_memLp _).const_mul _)

lemma rpop_xm (o : Option (Fin m)) : xm (rpop π m) o = rm π m o := by
  unfold xm
  rw [rpop_tr π m (f := fun z => z.2 o) ((measurable_pi_apply o).comp measurable_snd)]
  show ∫ g, rx π m g o ∂stdG (Option (Option (Fin m))) = _
  simp only [rx_eq]
  rw [integral_add (integrable_const _) (((stdG_memLp _).integrable one_le_two).const_mul _), integral_const_mul,
    stdG_mean]
  simp

lemma rpop_ym : ym (rpop π m) = π.θ + (π.κ / π.τ) ^ 2 := by
  unfold ym
  rw [rpop_tr π m (f := fun z => z.1) measurable_fst]
  have i1 : Integrable (fun g : Option (Option (Fin m)) → ℝ => π.r0 * g (some none)) (stdG _) :=
    ((stdG_memLp _).integrable one_le_two).const_mul _
  have i2 : Integrable (fun g : Option (Option (Fin m)) → ℝ => (π.a + π.κ) * g none) (stdG _) :=
    ((stdG_memLp _).integrable one_le_two).const_mul _
  have i3 : Integrable (fun g : Option (Option (Fin m)) → ℝ =>
      π.θ + (π.κ / π.τ) ^ 2 + π.r0 * g (some none)) (stdG _) := (integrable_const _).add i1
  show ∫ g : Option (Option (Fin m)) → ℝ, (π.θ + (π.κ / π.τ) ^ 2 + π.r0 * g (some none) + (π.a + π.κ) * g none)
    ∂stdG _ = _
  rw [integral_add i3 i2, integral_add (integrable_const _) i1, integral_const_mul, integral_const_mul,
    stdG_mean, stdG_mean]
  simp

lemma rpop_covSq (hm : 1 ≤ m) (hlam : 0 ≤ π.lam) : covSq (rpop π m) = π.τ ^ 4 + π.lam ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ o o' : Option (Fin m), ∫ z, (z.2 o - xm (rpop π m) o) * (z.2 o' - xm (rpop π m) o') ∂rpop π m
      = if o = o' then rs π m o ^ 2 else 0 := by
    intro o o'
    rw [rpop_tr π m (f := fun z => (z.2 o - xm (rpop π m) o) * (z.2 o' - xm (rpop π m) o')) (by fun_prop)]
    have : ∀ g, ((rpoint π m g).2 o - xm (rpop π m) o) * ((rpoint π m g).2 o' - xm (rpop π m) o')
        = (rs π m o * rs π m o') * (g (re m o) * g (re m o')) := by
      intro g
      show (rx π m g o - _) * (rx π m g o' - _) = _
      rw [rx_eq, rx_eq, rpop_xm, rpop_xm]; ring
    simp only [this]
    rw [integral_const_mul, stdG_mul]
    simp only [re_inj]
    split_ifs with h
    · subst h; ring
    · ring
  unfold covSq
  simp only [e]
  have e2 : ∀ o : Option (Fin m), ∑ o', (if o = o' then rs π m o ^ 2 else 0) ^ 2 = rs π m o ^ 4 := by
    intro o
    rw [Finset.sum_eq_single o]
    · simp; ring
    · intro o' _ h; simp [h.symm]
    · intro h; exact absurd (Finset.mem_univ o) h
  rw [Finset.sum_congr rfl fun o _ => e2 o]
  simp only [Fintype.sum_option, rs]
  congr 1
  have s : √(π.lam / √(m : ℝ)) ^ 4 = π.lam ^ 2 / m := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hm'.le]
  rw [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma rpop_A2 (hτ : π.τ ≠ 0) : ∫ z, ridgeA (rpop π m) z ^ 2 ∂rpop π m = π.r0 ^ 2 + π.a ^ 2 := by
  rw [rpop_tr π m (f := fun z => ridgeA (rpop π m) z ^ 2) (by unfold ridgeA; fun_prop)]
  have e : ∀ g, ridgeA (rpop π m) (rpoint π m g) ^ 2
      = π.r0 ^ 2 * (g (some none) * g (some none)) + (2 * π.r0 * π.a) * (g (some none) * g none)
        + π.a ^ 2 * (g none * g none) := by
    intro g
    unfold ridgeA
    have h1 : ∑ i, ((rpoint π m g).2 i - xm (rpop π m) i) * xm (rpop π m) i = π.κ * g none := by
      show ∑ i, (rx π m g i - xm (rpop π m) i) * xm (rpop π m) i = _
      simp only [rpop_xm, Fintype.sum_option, rx, rm, mul_zero, Finset.sum_const_zero, add_zero]
      field_simp
      ring
    rw [h1, rpop_ym]
    simp only [rpoint]; ring
  simp only [e]
  have i : ∀ c c' : Option (Option (Fin m)), Integrable (fun g : Option (Option (Fin m)) → ℝ => g c * g c') (stdG _) :=
    fun c c' => (stdG_memLp c).integrable_mul (stdG_memLp c')
  have i1 : Integrable (fun g : Option (Option (Fin m)) → ℝ => π.r0 ^ 2 * (g (some none) * g (some none))
      + (2 * π.r0 * π.a) * (g (some none) * g none)) (stdG _) := ((i _ _).const_mul _).add ((i _ _).const_mul _)
  rw [integral_add i1 ((i _ _).const_mul _), integral_add ((i _ _).const_mul _) ((i _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, stdG_mul, stdG_mul, stdG_mul]
  simp

theorem rpop_Cn (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) (hlam : 0 ≤ π.lam) :
    Cn K b (ridge _) (rpop π m) = (π.τ ^ 4 + π.lam ^ 2) / (((K - 1) * b : ℕ) : ℝ) := by
  rw [ridge_Cn (rpop_ridgeSq π m) hK hb, rpop_covSq π m hm hlam]

theorem rpop_Dn (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) (hlam : 0 ≤ π.lam) (hτ : π.τ ≠ 0) :
    Dn K b (ridge _) (rpop π m)
      = π.r0 ^ 2 + π.a ^ 2 + (π.τ ^ 4 + π.lam ^ 2) / (((K - 1) * b : ℕ) : ℝ) := by
  rw [ridge_Dn (rpop_ridgeSq π m) hK hb, rpop_covSq π m hm hlam, rpop_A2 π m hτ]

end Moments

lemma sum_outFold (f : Pt K b → ℝ) : ∑ k : Fin K, ∑ a ∈ outFold K b k, f a = ((K - 1 : ℕ) : ℝ) * ∑ a, f a := by
  have h : ∀ k : Fin K, ∑ a ∈ outFold K b k, f a = ∑ a, if a.1 ≠ k then f a else 0 := fun k => by
    unfold outFold; rw [Finset.sum_filter]
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have : (Finset.univ.filter fun k : Fin K => a.1 ≠ k) = Finset.univ.erase a.1 := by
    ext k; simp [eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Main part of the translation, `θ + a u_p - κ·mean_{S} u`. -/
noncomputable def rbase (K b : ℕ) (π : RPar) (u : Pt K b → ℝ) (p : Pt K b) : ℝ :=
  π.θ + π.a * u p - π.κ * ((∑ q ∈ outFold K b p.1, u q) / (((K - 1) * b : ℕ) : ℝ))

/-- Minor part of the translation, `-τ² u_p mean_S u`. -/
noncomputable def rnuis (K b : ℕ) (π : RPar) (u : Pt K b → ℝ) (p : Pt K b) : ℝ :=
  -(π.τ ^ 2 * (u p * ((∑ q ∈ outFold K b p.1, u q) / (((K - 1) * b : ℕ) : ℝ))))

/-- The target `R̄ = θ - κ·mean u`. -/
noncomputable def rtarget (K b : ℕ) (π : RPar) (u : Pt K b → ℝ) : ℝ := π.θ - π.κ * ((∑ p, u p) / ((K : ℝ) * b))

/-- Joint law of (table, target) for the noise law `ν` translated by `s(u)`. -/
noncomputable def mixJoint (π : RPar) (ν : Measure (Pt K b → ℝ)) (s : (Pt K b → ℝ) → Pt K b → ℝ) :
    Measure ((Pt K b → ℝ) × ℝ) :=
  (ν.prod (stdG (Pt K b))).map fun q => (fun p => s q.2 p + q.1 p, rtarget K b π q.2)

lemma measurable_rtarget (π : RPar) : Measurable (rtarget K b π) := by unfold rtarget; fun_prop
lemma measurable_rbase (π : RPar) : Measurable (rbase K b π) := by
  refine Measurable.of_eval fun p => ?_
  unfold rbase; fun_prop
lemma measurable_rnuis (π : RPar) : Measurable (rnuis K b π) := by
  refine Measurable.of_eval fun p => ?_
  unfold rnuis; fun_prop

lemma measurable_mix (π : RPar) {s : (Pt K b → ℝ) → Pt K b → ℝ} (hs : Measurable s) :
    Measurable fun q : (Pt K b → ℝ) × (Pt K b → ℝ) => ((fun p => s q.2 p + q.1 p, rtarget K b π q.2) :
      (Pt K b → ℝ) × ℝ) := by
  have h1 : ∀ p, Measurable fun q : (Pt K b → ℝ) × (Pt K b → ℝ) => s q.2 p := fun p =>
    (measurable_pi_apply p).comp (hs.comp measurable_snd)
  exact (Measurable.of_eval fun p => (h1 p).add (by fun_prop)).prodMk ((measurable_rtarget π).comp measurable_snd)

lemma sampleLaw_rpop (π : RPar) (m : ℕ) : sampleLaw K b (rpop π m)
    = (gaussCoord (Pt K b) (Option (Option (Fin m)))).map fun ω p => rpoint π m (ω p) := by
  have inst : ∀ _ : Pt K b, SigmaFinite ((stdG (Option (Option (Fin m)))).map (rpoint π m)) := fun _ => by
    have : IsProbabilityMeasure (rpop π m) := inferInstance
    unfold rpop at this; infer_instance
  show Measure.pi (fun _ => (stdG (Option (Option (Fin m)))).map (rpoint π m)) = _
  rw [← Measure.pi_map_pi (hμ := inst) fun _ => (measurable_rpoint π m).aemeasurable]
  rfl

lemma rtable (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (m : ℕ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    lossTable (ridge _) (fun p => rpoint π m (ω p)) p
      = (rbase K b π (fun q => ω q none) p + rnuis K b π (fun q => ω q none) p)
        + (π.lam * ((√(m : ℝ))⁻¹ * ∑ j, quadV K b (fun q => ω q (some (some j))) p) + π.r0 * ω p (some none)) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  rw [ridge_table]
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hLdef
  have s : √(π.lam / √(m : ℝ)) * √(π.lam / √(m : ℝ)) = π.lam * (√(m : ℝ))⁻¹ := by
    rw [Real.mul_self_sqrt (by positivity)]; rfl
  have e1 : ∀ a : Pt K b, ∑ i, (rpoint π m (ω p)).2 i * (rpoint π m (ω a)).2 i
      = (π.κ / π.τ + π.τ * ω p none) * (π.κ / π.τ + π.τ * ω a none)
        + π.lam * (√(m : ℝ))⁻¹ * ∑ j, ω p (some (some j)) * ω a (some (some j)) := by
    intro a
    show ∑ i, rx π m (ω p) i * rx π m (ω a) i = _
    rw [Fintype.sum_option]
    simp only [rx]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← s]; ring
  have e2 : ∑ a ∈ outFold K b p.1, (π.κ / π.τ + π.τ * ω p none) * (π.κ / π.τ + π.τ * ω a none)
      = (π.κ / π.τ + π.τ * ω p none) * (L * (π.κ / π.τ) + π.τ * ∑ a ∈ outFold K b p.1, ω a none) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_outFold, nsmul_eq_mul, ← Finset.mul_sum]
  have e3 : ∀ j : Fin m, quadV K b (fun q => ω q (some (some j))) p
      = -((∑ a ∈ outFold K b p.1, ω p (some (some j)) * ω a (some (some j))) / L) := by
    intro j; unfold quadV twoBody; rw [zero_sub]
  simp only [e1, e3]
  rw [Finset.sum_add_distrib, e2, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_neg_distrib, ← Finset.sum_div]
  unfold rbase rnuis
  simp only [rpoint, ← hLdef]
  field_simp
  ring

lemma rRbar (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (hτ : π.τ ≠ 0) (m : ℕ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    Rbar (ridge _) (rpop π m) (fun p => rpoint π m (ω p)) = rtarget K b π fun q => ω q none := by
  have hK1 : (((K - 1 : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < K - 1 := by omega
    exact_mod_cast this.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have e : ∀ k : Fin K, foldRisk (ridge _) (rpop π m) (fun p => rpoint π m (ω p)) k
      = π.θ - π.κ * ((∑ a ∈ outFold K b k, ω a none) / (((K - 1) * b : ℕ) : ℝ)) := by
    intro k
    rw [ridge_foldRisk (rpop_ridgeSq π m), rpop_ym]
    have e1 : ∀ a : Pt K b, ∑ i, xm (rpop π m) i * (rpoint π m (ω a)).2 i
        = (π.κ / π.τ) ^ 2 + π.κ * ω a none := by
      intro a
      show ∑ i, xm (rpop π m) i * rx π m (ω a) i = _
      simp only [rpop_xm, Fintype.sum_option, rm, rx, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_outFold, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    field_simp
    ring
  unfold Rbar rtarget
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_outFold]
  push_cast
  field_simp

theorem rjoint_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (m : ℕ) :
    jointLaw K b (ridge _) (rpop π m)
      = mixJoint π (smear π.r0 (quadLaw K b π.lam m)) fun u p => rbase K b π u p + rnuis K b π u p := by
  have ms : Measurable fun (u : Pt K b → ℝ) p => rbase K b π u p + rnuis K b π u p :=
    (measurable_rbase π).add (measurable_rnuis π)
  have mW := measurable_quadLaw (K := K) (b := b) π.lam m
  have mJ : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      (lossTable (ridge _) x, Rbar (ridge _) (rpop π m) x) :=
    measurable_ridge_table.prodMk (measurable_Rbar_gen hb measurable_ridge_table)
  have mR : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint π m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  have sp := opt_split2 (ι := Pt K b) (κ := Fin m)
  have e1 : smear π.r0 (quadLaw K b π.lam m) = ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))).map
      fun q p => π.lam * ((√(m : ℝ))⁻¹ * ∑ j, quadV K b (fun q' => q.1 q' j) p) + π.r0 * q.2 p := by
    unfold smear quadLaw
    have := Measure.map_prod_map (gaussCoord (Pt K b) (Fin m)) (stdG (Pt K b)) mW measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map (measurable_smear _) (mW.prodMap measurable_id)]
    rfl
  have mN : Measurable fun (q : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ)) p =>
      π.lam * ((√(m : ℝ))⁻¹ * ∑ j, quadV K b (fun q' => q.1 q' j) p) + π.r0 * q.2 p :=
    (measurable_smear π.r0).comp (mW.prodMap measurable_id)
  unfold jointLaw mixJoint
  rw [sampleLaw_rpop, Measure.map_map mJ mR, e1]
  have := Measure.map_prod_map ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) (stdG (Pt K b)) mN measurable_id
  rw [Measure.map_id] at this
  rw [this, Measure.map_map (measurable_mix π ms) (mN.prodMap measurable_id), ← sp.map_eq,
    Measure.map_map ((measurable_mix π ms).comp (mN.prodMap measurable_id)) sp.measurable]
  congr 1
  funext ω
  refine Prod.ext (funext fun p => ?_) ?_
  · exact rtable hK hb π hτ hlam m ω p
  · exact rRbar hK hb π hτ m ω

end PriceOfTable
