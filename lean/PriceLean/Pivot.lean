import PriceLean.Dhat
import PriceLean.Dev
import PriceLean.Inj
/-! # Exact coverage of the textbook interval at every sample size -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- `K × b` independent standard normals. -/
noncomputable def stdTable (K b : ℕ) : Measure (Pt K b → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (stdTable K b) := by unfold stdTable; infer_instance

/-- Reference coverage of the textbook interval, `P(|ξ| ≤ t√(D̂(g)))`, i.e. the two-sided
probability `P(|t_{K(b-1)}| ≤ t)` of the t distribution with `K(b-1)` degrees of freedom. -/
noncomputable def tCover (K b : ℕ) (t : ℝ) : ℝ :=
  ((stdTable K b).prod (gaussianReal 0 1)).real {q | |q.2| ≤ t * √(Dhat q.1)}

/-- Within-fold deviations: every entry minus the average of its fold. -/
noncomputable def wdev (T : Pt K b → ℝ) : Pt K b → ℝ := fun p => T p - (∑ j : Fin b, T (p.1, j)) / b

lemma measurable_wdev : Measurable (wdev (K := K) (b := b)) := by
  refine Measurable.of_eval fun p => ?_
  unfold wdev; fun_prop

/-- `D̂` computed from the within-fold deviations. -/
noncomputable def ofW (w : Pt K b → ℝ) : ℝ := (∑ p, w p ^ 2) / ((K : ℝ) * (b - 1))

lemma measurable_ofW : Measurable (ofW : (Pt K b → ℝ) → ℝ) := by unfold ofW; fun_prop

lemma Dhat_eq_ofW (T : Pt K b → ℝ) : Dhat T = ofW (wdev T) := by
  unfold Dhat ofW wdev; rw [Fintype.sum_prod_type]

lemma Dhat_dev (hb : 1 ≤ b) (T : Pt K b → ℝ) : Dhat (dev T) = Dhat T := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Dhat_eq_ofW, Dhat_eq_ofW]
  congr 1
  funext p
  unfold wdev dev
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma Dhat_scale (s : ℝ) (T : Pt K b → ℝ) : Dhat (fun p => s * T p) = s ^ 2 * Dhat T := by
  rw [Dhat_eq_ofW, Dhat_eq_ofW]
  have : wdev (fun p => s * T p) = fun p => s * wdev T p := by
    funext p; unfold wdev; rw [← Finset.mul_sum]; ring
  rw [this]; unfold ofW
  simp only [mul_pow, ← Finset.mul_sum, mul_div_assoc]

section Vec
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coefficient vector of a within-fold deviation. -/
noncomputable def wV (u : Pt K b → ι → κ → ℝ) (p : Pt K b) : ι → κ → ℝ :=
  u p + (-(b : ℝ)⁻¹) • ∑ j : Fin b, u (p.1, j)

lemma wdev_lin (hb : 1 ≤ b) (θ : ℝ) (u : Pt K b → ι → κ → ℝ) (γ : ι → κ → ℝ) :
    wdev (fun p => θ + lin (u p) γ) = fun p => lin (wV u p) γ := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  funext p
  unfold wdev wV
  simp only [lin_add, lin_smul, lin_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma ip_wV (hb : 1 ≤ b) {u : Pt K b → ι → κ → ℝ} {D : ℝ} {F : Fin K → Fin K → ℝ}
    (h : ∀ p q, ip (u p) (u q) = D * (if p = q then 1 else 0) + F p.1 q.1) (p q : Pt K b) :
    ip (wV u p) (wV u q)
      = D * ((if p = q then 1 else 0) - if p.1 = q.1 then (b : ℝ)⁻¹ else 0) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have s1 : ∀ p q : Pt K b, ∑ j : Fin b, ip (u p) (u (q.1, j))
      = D * (if p.1 = q.1 then 1 else 0) + b * F p.1 q.1 := fun p q => by
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 2
    by_cases hk : p.1 = q.1
    · have : ∀ j : Fin b, (p = (q.1, j)) ↔ p.2 = j := fun j =>
        ⟨fun e => by rw [e], fun e => Prod.ext hk e⟩
      simp [this, hk]
    · have : ∀ j : Fin b, ¬ p = (q.1, j) := fun j e => hk (by rw [e])
      simp [this, hk]
  have s2 : ∀ p q : Pt K b, ∑ i : Fin b, ip (u (p.1, i)) (u q)
      = D * (if p.1 = q.1 then 1 else 0) + b * F p.1 q.1 := fun p q => by
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 2
    by_cases hk : p.1 = q.1
    · have : ∀ i : Fin b, ((p.1, i) = q) ↔ q.2 = i := fun i =>
        ⟨fun e => by rw [← e], fun e => Prod.ext hk e.symm⟩
      simp only [this]; simp [hk]
    · have : ∀ i : Fin b, ¬ (p.1, i) = q := fun i e => hk (by rw [← e])
      simp [this, hk]
  have s3 : ∑ i : Fin b, ∑ j : Fin b, ip (u (p.1, i)) (u (q.1, j))
      = b * (D * (if p.1 = q.1 then 1 else 0) + b * F p.1 q.1) := by
    have s4 : ∀ i : Fin b, ∑ j : Fin b, ip (u (p.1, i)) (u (q.1, j))
        = D * (if p.1 = q.1 then 1 else 0) + b * F p.1 q.1 := fun i => s1 (p.1, i) q
    simp only [s4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold wV
  rw [ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_left, ip_smul_right, ip_smul_right,
    ip_sum_right, ip_sum_left, ip_sum_left]
  simp only [ip_sum_right]
  rw [s1 p q, s2 p q, s3, h p q]
  split_ifs <;> field_simp <;> ring

end Vec

section Cond
variable {π : Par} {D c B A : ℝ}

lemma cond_wdev (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) :
    (condTable π δ₀).map wdev = (stdTable K b).map fun g => wdev fun p => √D * g p := by
  classical
  let u : Pt K b → Unit → Pt K b → ℝ := fun p => √D • unitVec () p
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ)
  obtain ⟨F, hF⟩ : ∃ F : Fin K → Fin K → ℝ, ∀ k l, F k l = if k = l then D * (A / L)
      else D * (c / L + 2 * B / L + A * (((K - 2) * b : ℕ) : ℝ) / L ^ 2) := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ p q, ip (tabV π δ₀ p) (tabV π δ₀ q) = D * (if p = q then 1 else 0) + F p.1 q.1 := fun p q => by
    rw [ip_tabV h₀ hK hb hπ, hF]
    unfold tcov
    by_cases hpq : p = q
    · subst hpq; simp only [ite_true]; ring
    · by_cases hk : p.1 = q.1 <;> simp only [hpq, hk, ite_true, ite_false] <;> ring
  have h2 : ∀ p q, ip (u p) (u q) = D * (if p = q then 1 else 0)
      + (0 : Fin K → Fin K → ℝ) p.1 q.1 := fun p q => by
    simp only [u, ip_smul_left, ip_smul_right, ip_unitVec_left, unitVec, ← mul_assoc,
      Real.mul_self_sqrt hD.le]
    simp
  have E := map_lin_eq_of_ip_eq (wV (tabV π δ₀)) (wV u) fun p q => by
    rw [ip_wV (F := F) hb h1, ip_wV (F := 0) hb h2]
  have mA : Measurable fun (γ : Pt K b → Coord N → ℝ) (p : Pt K b) => π.θ + lin (tabV π δ₀ p) γ :=
    (measurable_addConst π.θ).comp (measurable_linFam (tabV π δ₀))
  have e1 : (condTable π δ₀).map wdev
      = (gaussCoord (Pt K b) (Coord N)).map (fun γ p => lin (wV (tabV π δ₀) p) γ) := by
    unfold condTable
    rw [Measure.map_map measurable_wdev mA]
    congr 1; funext γ; exact wdev_lin hb π.θ _ γ
  have mG : Measurable fun g : Pt K b → ℝ => wdev fun p => √D * g p :=
    measurable_wdev.comp (by fun_prop)
  have law : (gaussCoord Unit (Pt K b)).map (fun γ => γ ()) = stdTable K b :=
    (measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : Pt K b => gaussianReal 0 1) ()).map_eq
  rw [e1, E, ← law, Measure.map_map mG (measurable_pi_apply ())]
  congr 1; funext γ
  have := wdev_lin hb 0 u γ
  simp only [zero_add] at this
  rw [← this]
  show wdev (fun p => lin (u p) γ) = wdev fun p => √D * γ () p
  congr 1; funext p
  simp only [u, lin_smul, lin_unitVec]

lemma cond_Dhat_law (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) :
    (condTable π δ₀).map Dhat = (stdTable K b).map fun g => D * Dhat g := by
  have e1 : (Dhat : (Pt K b → ℝ) → ℝ) = ofW ∘ wdev := funext Dhat_eq_ofW
  have mG : Measurable fun g : Pt K b → ℝ => wdev fun p => √D * g p :=
    measurable_wdev.comp (by fun_prop)
  conv_lhs => rw [e1]
  rw [← Measure.map_map measurable_ofW measurable_wdev, cond_wdev hK hb hπ hD h₀,
    Measure.map_map measurable_ofW mG]
  congr 1; funext g
  show ofW (wdev fun p => √D * g p) = D * Dhat g
  rw [← Dhat_eq_ofW, Dhat_scale, Real.sq_sqrt hD.le]

lemma measurableSet_ival (t r : ℝ) :
    MeasurableSet {q : (Pt K b → ℝ) × ℝ | |q.2| ≤ t * √(Dhat q.1 / r)} := by
  have := measurable_Dhat (K := K) (b := b)
  exact measurableSet_le (by fun_prop) (by fun_prop)

lemma cond_ival (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D) (hc : 0 < 1 + c)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) (t : ℝ) :
    (((condTable π δ₀).map dev).prod
        (gaussianReal 0 (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))))).real
      {q | |q.2| ≤ t * √(Dhat q.1 / ((K : ℝ) * b))} = tCover K b (t / √(1 + c)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set r : ℝ := (K : ℝ) * b with hr
  have hr0 : 0 < r := by positivity
  set v := (1 + c) * D / r with hv
  have hv0 : 0 < v := by positivity
  set S : Set (ℝ × ℝ) := {q | |q.2| ≤ t * √(q.1 / r)} with hS
  have mS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have mD := measurable_Dhat (K := K) (b := b)
  have mDD : Measurable fun g : Pt K b → ℝ => D * Dhat g := mD.const_mul D
  have p1 : IsProbabilityMeasure ((condTable π δ₀).map dev) :=
    (Measure.isProbabilityMeasure_map_iff measurable_dev.aemeasurable).2 inferInstance
  have e1 : (((condTable π δ₀).map dev).prod (gaussianReal 0 (Real.toNNReal v))).real
      {q | |q.2| ≤ t * √(Dhat q.1 / r)}
      = (((condTable π δ₀).map Dhat).prod (gaussianReal 0 (Real.toNNReal v))).real S := by
    have e2 : (condTable π δ₀).map Dhat = ((condTable π δ₀).map dev).map Dhat := by
      rw [Measure.map_map mD measurable_dev]; congr 1; funext T; exact (Dhat_dev hb T).symm
    have h := Measure.map_prod_map ((condTable π δ₀).map dev) (gaussianReal 0 (Real.toNNReal v)) mD
      measurable_id
    rw [Measure.map_id] at h
    rw [e2, h, map_measureReal_apply (mD.prodMap measurable_id) mS]; rfl
  have e3 : gaussianReal 0 (Real.toNNReal v) = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv0.le, hv0.le]
  have h := Measure.map_prod_map (stdTable K b) (gaussianReal 0 1) mDD (measurable_const_mul (√v))
  rw [e1, cond_Dhat_law hK hb hπ hD h₀, e3, h,
    map_measureReal_apply (mDD.prodMap (measurable_const_mul (√v))) mS]
  unfold tCover
  congr 1
  ext q
  show |√v * q.2| ≤ t * √(D * Dhat q.1 / r) ↔ |q.2| ≤ t / √(1 + c) * √(Dhat q.1)
  have s1 : √v = √(1 + c) * √(D / r) := by rw [hv, mul_div_assoc, Real.sqrt_mul hc.le]
  have s2 : √(D * Dhat q.1 / r) = √(D / r) * √(Dhat q.1) := by
    rw [mul_div_right_comm, Real.sqrt_mul (by positivity)]
  have a1 : 0 < √(1 + c) := Real.sqrt_pos.2 hc
  have a2 : 0 < √(D / r) := Real.sqrt_pos.2 (by positivity)
  rw [s1, s2, abs_mul, abs_of_pos (mul_pos a1 a2)]
  have x1 : √(1 + c) * √(D / r) * |q.2| = √(D / r) * (√(1 + c) * |q.2|) := by ring
  have x2 : t * (√(D / r) * √(Dhat q.1)) = √(D / r) * (t * √(Dhat q.1)) := by ring
  rw [x1, x2, mul_le_mul_iff_right₀ a2, div_mul_eq_mul_div, le_div_iff₀ a1, mul_comm |q.2|]

theorem usual_near [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D)
    (hc : 0 < 1 + c) {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) (t : ℝ) :
    |(sampleLaw K b (pop N π)).real {x | |Rhat (lossTable (hashRule K N) x)
        - Rbar (hashRule K N) (pop N π) x| ≤ t * √(Dhat (lossTable (hashRule K N) x) / ((K : ℝ) * b))}
      - tCover K b (t / √(1 + c))| ≤ ((K * b : ℕ) : ℝ) ^ 2 / N := by
  have mT := measurable_lossTable (K := K) (b := b) (N := N)
  have mJ : Measurable fun x : Pt K b → Pnt N => (dev (lossTable (hashRule K N) x),
      Rhat (lossTable (hashRule K N) x) - Rbar (hashRule K N) (pop N π) x) :=
    (measurable_dev.comp mT).prodMk ((measurable_Rhat.comp mT).sub (measurable_Rbar hb π))
  have h := dev_near hK hb hπ h₀ _ (measurableSet_ival t ((K : ℝ) * b))
  rw [cond_ival hK hb hπ hD hc h₀] at h
  unfold devErrLaw at h
  rw [map_measureReal_apply mJ (measurableSet_ival t _)] at h
  have e : (fun x : Pt K b → Pnt N => (dev (lossTable (hashRule K N) x),
      Rhat (lossTable (hashRule K N) x) - Rbar (hashRule K N) (pop N π) x)) ⁻¹'
        {q | |q.2| ≤ t * √(Dhat q.1 / ((K : ℝ) * b))}
      = {x | |Rhat (lossTable (hashRule K N) x) - Rbar (hashRule K N) (pop N π) x|
          ≤ t * √(Dhat (lossTable (hashRule K N) x) / ((K : ℝ) * b))} := by
    ext x
    show |_| ≤ t * √(Dhat (dev _) / _) ↔ _
    rw [Dhat_dev hb]; rfl
  rwa [e] at h

end Cond

lemma gauss_abs_le {r : ℝ} (hr : 0 ≤ r) : (gaussianReal 0 1).real {x | |x| ≤ r} = 2 * Phi r - 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have e : {x : ℝ | |x| ≤ r} = Iic r \ Iio (-r) := by
    ext x; simp only [mem_ofPred_eq, abs_le, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt]; tauto
  have h0 : (gaussianReal 0 1).real (Iio (-r)) = Phi (-r) := measureReal_congr Iio_ae_eq_Iic
  have sub : Iio (-r) ⊆ Iic r := fun x hx => by
    have : x < -r := hx
    exact (by linarith : x ≤ r)
  rw [e, measureReal_sdiff sub measurableSet_Iio, h0, Phi_neg]
  unfold Phi; ring

lemma std_fold_tail (k : Fin K) (s : ℝ) :
    (stdTable K b).real {T | s < |sVar (fun i => T (k, i)) - 1|} = chiTail b s := by
  have mp := mp_comp_inj (gaussianReal 0 1) (e := fun i : Fin b => ((k, i) : Pt K b))
    (fun i j h => congrArg Prod.snd h)
  unfold chiTail
  rw [← mp.measureReal_preimage (measurableSet_sVar_tail s 1).nullMeasurableSet]; rfl

lemma std_Dhat_tail (hK : 1 ≤ K) (s : ℝ) :
    (stdTable K b).real {T | s < |Dhat T - 1|} ≤ K * chiTail b s := by
  refine (measureReal_mono (Dhat_tail_subset hK 1 s)).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
  simp only [std_fold_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma prod_snd_abs (r : ℝ) (hr : 0 ≤ r) : ((stdTable K b).prod (gaussianReal 0 1)).real
    (Prod.snd ⁻¹' {x | |x| ≤ r}) = 2 * Phi r - 1 := by
  have m : MeasurableSet {x : ℝ | |x| ≤ r} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [measurePreserving_snd.measureReal_preimage m.nullMeasurableSet, gauss_abs_le hr]

lemma prod_fst_tail (hK : 1 ≤ K) (s : ℝ) : ((stdTable K b).prod (gaussianReal 0 1)).real
    (Prod.fst ⁻¹' {T | s < |Dhat T - 1|}) ≤ K * chiTail b s := by
  have m : MeasurableSet {T : Pt K b → ℝ | s < |Dhat T - 1|} :=
    measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  rw [measurePreserving_fst.measureReal_preimage m.nullMeasurableSet]
  exact std_Dhat_tail hK s

lemma tCover_le (hK : 1 ≤ K) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    tCover K b t ≤ 2 * Phi (t * √(1 + s)) - 1 + K * chiTail b s := by
  have sub : {q : (Pt K b → ℝ) × ℝ | |q.2| ≤ t * √(Dhat q.1)}
      ⊆ Prod.snd ⁻¹' {x | |x| ≤ t * √(1 + s)} ∪ Prod.fst ⁻¹' {T | s < |Dhat T - 1|} := fun q hq => by
    by_cases h : s < |Dhat q.1 - 1|
    · exact Or.inr h
    · have h' := (abs_le.1 (not_lt.1 h)).2
      have hq' : |q.2| ≤ t * √(Dhat q.1) := hq
      exact Or.inl (hq'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ht))
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [prod_snd_abs _ (by positivity)]
  linarith [prod_fst_tail (b := b) hK s]

lemma le_tCover (hK : 1 ≤ K) {t s : ℝ} (ht : 0 ≤ t) :
    2 * Phi (t * √(1 - s)) - 1 - K * chiTail b s ≤ tCover K b t := by
  have sub : Prod.snd ⁻¹' {x | |x| ≤ t * √(1 - s)}
      ⊆ {q : (Pt K b → ℝ) × ℝ | |q.2| ≤ t * √(Dhat q.1)} ∪ Prod.fst ⁻¹' {T | s < |Dhat T - 1|} :=
    fun q hq => by
    by_cases h : s < |Dhat q.1 - 1|
    · exact Or.inr h
    · have h' := (abs_le.1 (not_lt.1 h)).1
      have hq' : |q.2| ≤ t * √(1 - s) := hq
      exact Or.inl (hq'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ht))
  have h := (measureReal_mono (μ := (stdTable K b).prod (gaussianReal 0 1)) sub).trans
    (measureReal_union_le _ _)
  rw [prod_snd_abs _ (by positivity)] at h
  have := prod_fst_tail (b := b) hK s
  unfold tCover
  linarith

theorem tCover_tendsto_seq (hK : 1 ≤ K) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) {t : ℕ → ℝ} {t' : ℝ}
    (ht : Tendsto t atTop (𝓝 t')) (h0 : ∀ m, 0 ≤ t m) :
    Tendsto (fun m => tCover K (b m) (t m)) atTop (𝓝 (2 * Phi t' - 1)) := by
  have cc : ∀ g : ℝ → ℝ, Continuous g → Continuous fun s : ℝ => 2 * Phi (g s) - 1 := fun g hg =>
    ((Phi_continuous.comp hg).const_mul 2).sub continuous_const
  have tu : Tendsto (fun s : ℝ => 2 * Phi (t' * √(1 + s)) - 1) (𝓝[>] 0) (𝓝 (2 * Phi t' - 1)) := by
    have h := ((cc (fun s => t' * √(1 + s)) (by fun_prop)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [add_zero, Real.sqrt_one, mul_one] using h
  have tl : Tendsto (fun s : ℝ => 2 * Phi (t' * √(1 - s)) - 1) (𝓝[>] 0) (𝓝 (2 * Phi t' - 1)) := by
    have h := ((cc (fun s => t' * √(1 - s)) (by fun_prop)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [sub_zero, Real.sqrt_one, mul_one] using h
  have mu' : ∀ s : ℝ, Tendsto (fun m => 2 * Phi (t m * √(1 + s)) - 1) atTop
      (𝓝 (2 * Phi (t' * √(1 + s)) - 1)) := fun s =>
    ((cc (fun r => r * √(1 + s)) (by fun_prop)).tendsto t').comp ht
  have ml' : ∀ s : ℝ, Tendsto (fun m => 2 * Phi (t m * √(1 - s)) - 1) atTop
      (𝓝 (2 * Phi (t' * √(1 - s)) - 1)) := fun s =>
    ((cc (fun r => r * √(1 - s)) (by fun_prop)).tendsto t').comp ht
  have tail : ∀ s : ℝ, 0 < s → Tendsto (fun m => (K : ℝ) * chiTail (b m) s) atTop (𝓝 0) := fun s hs => by
    simpa using ((chiTail_tendsto hs).comp hb).const_mul (K : ℝ)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hm : (a + (2 * Phi t' - 1)) / 2 < 2 * Phi t' - 1 := by linarith
    obtain ⟨s, h1, h2⟩ := ((tl.eventually (lt_mem_nhds hm)).and self_mem_nhdsWithin).exists
    have hs : (0 : ℝ) < s := h2
    filter_upwards [(ml' s).eventually (lt_mem_nhds h1), (tail s hs).eventually (gt_mem_nhds
      (by linarith : (0 : ℝ) < ((2 * Phi t' - 1) - a) / 2))] with m hm1 hm2
    have := le_tCover (b := b m) hK (s := s) (h0 m)
    linarith
  · have hm : 2 * Phi t' - 1 < (a + (2 * Phi t' - 1)) / 2 := by linarith
    obtain ⟨s, h1, h2⟩ := ((tu.eventually (gt_mem_nhds hm)).and self_mem_nhdsWithin).exists
    have hs : (0 : ℝ) < s := h2
    filter_upwards [(mu' s).eventually (gt_mem_nhds h1), (tail s hs).eventually (gt_mem_nhds
      (by linarith : (0 : ℝ) < (a - (2 * Phi t' - 1)) / 2))] with m hm1 hm2
    have := tCover_le (b := b m) hK (h0 m) hs.le
    linarith

theorem tCover_tendsto (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun b => tCover K b t) atTop (𝓝 (2 * Phi t - 1)) :=
  tCover_tendsto_seq hK tendsto_id tendsto_const_nhds fun _ => ht

end PriceOfTable
