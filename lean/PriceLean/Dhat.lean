import PriceLean.Near
/-! # The estimate `D̂` and its consistency for the extremal rule -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Sample variance (divided by `b-1`). -/
noncomputable def sVar {b : ℕ} (x : Fin b → ℝ) : ℝ :=
  (∑ i, (x i - (∑ j, x j) / b) ^ 2) / ((b : ℝ) - 1)

lemma measurable_sVar {b : ℕ} : Measurable (sVar : (Fin b → ℝ) → ℝ) := by unfold sVar; fun_prop

lemma sVar_affine {b : ℕ} (hb : 1 ≤ b) (a s : ℝ) (x : Fin b → ℝ) :
    sVar (fun i => a + s * x i) = s ^ 2 * sVar x := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : (∑ j : Fin b, (a + s * x j)) / b = a + s * ((∑ j, x j) / b) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have h : ∀ i, (a + s * x i - (a + s * ((∑ j, x j) / b))) ^ 2
      = s ^ 2 * (x i - (∑ j, x j) / b) ^ 2 := fun i => by ring
  unfold sVar
  simp only [e, h, ← Finset.mul_sum, mul_div_assoc]

lemma sVar_eq {b : ℕ} (hb : 1 ≤ b) (x : Fin b → ℝ) :
    sVar x = (b : ℝ) / ((b : ℝ) - 1) * ((∑ i, x i ^ 2) / b - ((∑ i, x i) / b) ^ 2) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  set m := (∑ i, x i) / b with hm
  have hs : ∑ i, x i = b * m := by rw [hm]; field_simp
  have e : ∑ i, (x i - m) ^ 2 = ∑ i, x i ^ 2 - b * m ^ 2 := by
    have : ∀ i, (x i - m) ^ 2 = x i ^ 2 - 2 * m * x i + m ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold sVar
  rw [← hm, e, div_mul_eq_mul_div]
  congr 1
  field_simp

/-- Probability that the sample variance of `b` independent standard normals differs from `1` by
more than `s`. -/
noncomputable def chiTail (b : ℕ) (s : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin b => gaussianReal 0 1).real {x | s < |sVar x - 1|}

lemma measurableSet_sVar_tail {b : ℕ} (s d : ℝ) : MeasurableSet {x : Fin b → ℝ | s < |sVar x - d|} :=
  measurableSet_lt measurable_const (measurable_sVar.sub measurable_const).abs

theorem chiTail_tendsto {s : ℝ} (hs : 0 < s) : Tendsto (fun b => chiTail b s) atTop (𝓝 0) := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  have ind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) μ :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have law : ∀ i : ℕ, μ.map (fun ω : ℕ → ℝ => ω i) = gaussianReal 0 1 := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq
  have mE : ∀ i : ℕ, Measurable fun ω : ℕ → ℝ => ω i := fun i => measurable_pi_apply i
  have idd : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) μ μ := fun i =>
    ⟨(mE i).aemeasurable, (mE 0).aemeasurable, (law i).trans (law 0).symm⟩
  have g1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have g2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have i1 : Integrable (fun ω : ℕ → ℝ => ω 0) μ := by
    have h := g1; rw [← law 0] at h
    exact (integrable_map_measure h.aestronglyMeasurable (mE 0).aemeasurable).1 h
  have i2 : Integrable (fun ω : ℕ → ℝ => ω 0 ^ 2) μ := by
    have h := g2; rw [← law 0] at h
    exact (integrable_map_measure h.aestronglyMeasurable (mE 0).aemeasurable).1 h
  have m1 : ∫ ω, ω 0 ∂μ = 0 := by
    have h : ∫ x, x ∂(μ.map fun ω : ℕ → ℝ => ω 0) = ∫ ω, ω 0 ∂μ :=
      integral_map (mE 0).aemeasurable (by fun_prop)
    rw [← h, law 0, integral_id_gaussianReal]
  have m2 : ∫ ω, ω 0 ^ 2 ∂μ = 1 := by
    have h : ∫ x, x ^ 2 ∂(μ.map fun ω : ℕ → ℝ => ω 0) = ∫ ω, ω 0 ^ 2 ∂μ :=
      integral_map (mE 0).aemeasurable (by fun_prop)
    have hv : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by rw [variance_fun_id_gaussianReal]; simp
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at hv
    rw [← h, law 0]; exact hv
  have s1 := strong_law_ae_real (μ := μ) (fun i ω => ω i) i1 (fun i j h => ind.indepFun h) idd
  have s2 := strong_law_ae_real (μ := μ) (fun i ω => ω i ^ 2) i2
    (fun i j h => (ind.indepFun h).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
      (by fun_prop) (by fun_prop))
    (fun i => (idd i).comp (u := fun x : ℝ => x ^ 2) (by fun_prop))
  rw [m1] at s1
  rw [m2] at s2
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) - 1)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp; ring
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => sVar (fun i : Fin n => ω i)) atTop (𝓝 1) := by
    filter_upwards [s1, s2] with ω h1 h2
    have h := h3.mul (h2.sub (h1.pow 2))
    rw [show (1 : ℝ) * (1 - 0 ^ 2) = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sVar_eq hn, ← Fin.sum_univ_eq_sum_range (fun i => ω i ^ 2) n, ← Fin.sum_univ_eq_sum_range (fun i => ω i) n]
  have mS : ∀ n : ℕ, Measurable fun ω : ℕ → ℝ => sVar (fun i : Fin n => ω i) := fun n =>
    measurable_sVar.comp (Measurable.of_eval fun i => mE i)
  have T := tendstoInMeasure_of_tendsto_ae (μ := μ) (g := fun _ => (1 : ℝ))
    (fun n => (mS n).aestronglyMeasurable) lim
  have T1 := T (ENNReal.ofReal s) (by simpa using hs)
  have T2 : Tendsto (fun n : ℕ => (μ {ω | ENNReal.ofReal s ≤ edist (sVar (fun i : Fin n => ω i)) 1}).toReal)
      atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp T1
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) T2
  have law2 : μ.map (fun (ω : ℕ → ℝ) (i : Fin n) => ω i) = Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    have ind' : iIndepFun (fun (i : Fin n) (ω : ℕ → ℝ) => ω i) μ := ind.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (mE i).aemeasurable).1 ind']
    simp only [law]
  have mR : Measurable fun (ω : ℕ → ℝ) (i : Fin n) => ω i := Measurable.of_eval fun i => mE i
  unfold chiTail
  rw [← law2, map_measureReal_apply mR (measurableSet_sVar_tail s 1), measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  have hω' : s < |sVar (fun i : Fin n => ω i) - 1| := hω
  show ENNReal.ofReal s ≤ edist (sVar (fun i : Fin n => ω i)) 1
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal hω'.le

section Table
variable {K b : ℕ}

/-- The within-fold variance estimate `D̂`: average of the fold sample variances (divided by
`b-1`), computed from the loss table alone. -/
noncomputable def Dhat (T : Pt K b → ℝ) : ℝ :=
  (∑ k : Fin K, ∑ i : Fin b, (T (k, i) - (∑ j : Fin b, T (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))

lemma measurable_Dhat : Measurable (Dhat : (Pt K b → ℝ) → ℝ) := by unfold Dhat; fun_prop

lemma Dhat_nonneg (hb : 1 ≤ b) (T : Pt K b → ℝ) : 0 ≤ Dhat T := by
  have : (0 : ℝ) ≤ (b : ℝ) - 1 := by have : (1 : ℝ) ≤ b := by exact_mod_cast hb
                                     linarith
  unfold Dhat; positivity

lemma Dhat_eq_mean (T : Pt K b → ℝ) : Dhat T = (∑ k : Fin K, sVar fun i => T (k, i)) / K := by
  unfold Dhat sVar
  rw [← Finset.sum_div, div_div, mul_comm]

lemma Dhat_tail_subset (hK : 1 ≤ K) (D r : ℝ) : {T : Pt K b → ℝ | r < |Dhat T - D|}
    ⊆ ⋃ k : Fin K, {T : Pt K b → ℝ | r < |sVar (fun i => T (k, i)) - D|} := by
  intro T hT
  have hT' : r < |Dhat T - D| := hT
  by_contra hno
  have hall : ∀ k : Fin K, |sVar (fun i => T (k, i)) - D| ≤ r := fun k => by
    by_contra hk
    exact hno (mem_iUnion.2 ⟨k, not_le.1 hk⟩)
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have e : Dhat T - D = (∑ k : Fin K, (sVar (fun i => T (k, i)) - D)) / K := by
    rw [Dhat_eq_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div]
    field_simp
  have h1 : |∑ k : Fin K, (sVar (fun i => T (k, i)) - D)| ≤ ∑ _k : Fin K, r :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hall k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [e, abs_div, abs_of_pos hK', lt_div_iff₀ hK'] at hT'
  linarith

variable {N : ℕ} {π : Par} {D c B A : ℝ}

lemma cond_fold_tail (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) (k : Fin K) (s : ℝ) :
    (condTable π δ₀).real {T | s * D < |sVar (fun i => T (k, i)) - D|} = chiTail b s := by
  have hL : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hb
  have hAD : 0 ≤ A * D := by rw [← hπ.hA]; positivity
  set a := A * D / (((K - 1) * b : ℕ) : ℝ) with ha
  have ha0 : 0 ≤ a := div_nonneg hAD hL.le
  let v : Fin b → (Fin b ⊕ Unit) → Unit → ℝ := fun i =>
    √D • unitVec (Sum.inl i) () + √a • unitVec (Sum.inr ()) ()
  have hv : ∀ i j, ip (tabV π δ₀ (k, i)) (tabV π δ₀ (k, j)) = ip (v i) (v j) := fun i j => by
    rw [ip_tabV h₀ hK hb hπ]
    have e1 : ip (v i) (v j) = (if i = j then D else 0) + a := by
      simp only [v, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_unitVec_left, unitVec]
      by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt hD.le, Real.mul_self_sqrt ha0]
      · simp [hij, Real.mul_self_sqrt ha0]
    rw [e1]
    unfold tcov
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [ha]; ring
    · have : (k, i) ≠ (k, j) := fun h => hij (congrArg Prod.snd h)
      simp only [this, hij, ite_true, ite_false]; rw [ha]; ring
  have mS : MeasurableSet {y : Fin b → ℝ | s * D < |sVar (fun i => π.θ + y i) - D|} :=
    measurableSet_lt measurable_const
      ((measurable_sVar.comp (by fun_prop : Measurable fun (y : Fin b → ℝ) (i : Fin b) => π.θ + y i)).sub
        measurable_const).abs
  have mT : MeasurableSet {T : Pt K b → ℝ | s * D < |sVar (fun i => T (k, i)) - D|} :=
    measurableSet_lt measurable_const
      ((measurable_sVar.comp (by fun_prop : Measurable fun (T : Pt K b → ℝ) (i : Fin b) => T (k, i))).sub
        measurable_const).abs
  have mA : Measurable fun (γ : Pt K b → Coord N → ℝ) (p : Pt K b) => π.θ + lin (tabV π δ₀ p) γ :=
    Measurable.of_eval fun p => measurable_const.add (measurable_lin _)
  have mB : Measurable fun (γ : Pt K b → Coord N → ℝ) (i : Fin b) => lin (tabV π δ₀ (k, i)) γ :=
    Measurable.of_eval fun i => measurable_lin _
  have mC : Measurable fun (γ : (Fin b ⊕ Unit) → Unit → ℝ) (i : Fin b) => lin (v i) γ :=
    Measurable.of_eval fun i => measurable_lin _
  have E := map_lin_eq_of_ip_eq (fun i => tabV π δ₀ (k, i)) v hv
  have step1 : (condTable π δ₀).real {T | s * D < |sVar (fun i => T (k, i)) - D|}
      = (gaussCoord (Fin b ⊕ Unit) Unit).real
          {γ | s * D < |sVar (fun i => π.θ + lin (v i) γ) - D|} := by
    unfold condTable
    rw [map_measureReal_apply mA mT]
    have h1 := map_measureReal_apply (μ := gaussCoord (Pt K b) (Coord N)) mB mS
    have h2 := map_measureReal_apply (μ := gaussCoord (Fin b ⊕ Unit) Unit) mC mS
    rw [E, h2] at h1
    exact h1.symm
  let u : Fin b → (Fin b ⊕ Unit) → Unit → ℝ := fun i => unitVec (Sum.inl i) ()
  let w : Fin b → Unit → Fin b → ℝ := fun i => unitVec () i
  have huw : ∀ i j, ip (u i) (u j) = ip (w i) (w j) := fun i j => by
    simp only [u, w, ip_unitVec_left, unitVec]; simp
  have e2 : {γ : (Fin b ⊕ Unit) → Unit → ℝ | s * D < |sVar (fun i => π.θ + lin (v i) γ) - D|}
      = {γ | s < |sVar (fun i => lin (u i) γ) - 1|} := by
    ext γ
    have e3 : (fun i => π.θ + lin (v i) γ)
        = fun i => (π.θ + √a * γ (Sum.inr ()) ()) + √D * lin (u i) γ := by
      funext i
      simp only [v, u, lin_add, lin_smul, lin_unitVec]; ring
    show s * D < |sVar (fun i => π.θ + lin (v i) γ) - D| ↔ s < |sVar (fun i => lin (u i) γ) - 1|
    rw [e3, sVar_affine hb, Real.sq_sqrt hD.le,
      show D * sVar (fun i => lin (u i) γ) - D = D * (sVar (fun i => lin (u i) γ) - 1) by ring, abs_mul,
      abs_of_pos hD, mul_comm s D]
    exact mul_lt_mul_iff_right₀ hD
  have mU : Measurable fun (γ : (Fin b ⊕ Unit) → Unit → ℝ) (i : Fin b) => lin (u i) γ :=
    Measurable.of_eval fun i => measurable_lin _
  have mW : Measurable fun (γ : Unit → Fin b → ℝ) (i : Fin b) => lin (w i) γ :=
    Measurable.of_eval fun i => measurable_lin _
  have E2 := map_lin_eq_of_ip_eq u w huw
  have h1 := map_measureReal_apply (μ := gaussCoord (Fin b ⊕ Unit) Unit) mU (measurableSet_sVar_tail s 1)
  have h2 := map_measureReal_apply (μ := gaussCoord Unit (Fin b)) mW (measurableSet_sVar_tail s 1)
  rw [E2, h2] at h1
  rw [step1, e2]
  refine h1.symm.trans ?_
  have e4 : (fun (γ : Unit → Fin b → ℝ) (i : Fin b) => lin (w i) γ) ⁻¹' {x | s < |sVar x - 1|}
      = (fun γ : Unit → Fin b → ℝ => γ ()) ⁻¹' {x | s < |sVar x - 1|} := by
    ext γ
    have : (fun i => lin (w i) γ) = γ () := funext fun i => lin_unitVec _ _ _
    simp only [mem_preimage, this]
  have law : (gaussCoord Unit (Fin b)).map (fun γ => γ ()) = Measure.pi fun _ : Fin b => gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : Fin b => gaussianReal 0 1) ()).map_eq
  rw [e4, ← map_measureReal_apply (measurable_pi_apply ()) (measurableSet_sVar_tail s 1), law]
  rfl

lemma cond_Dhat_tail (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) (s : ℝ) :
    (condTable π δ₀).real {T | s * D < |Dhat T - D|} ≤ K * chiTail b s := by
  refine (measureReal_mono (Dhat_tail_subset (by omega) D (s * D))).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
  simp only [cond_fold_tail hK hb hπ hD h₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem Dhat_near [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hD : 0 < D)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) (s : ℝ) :
    (sampleLaw K b (pop N π)).real {x | s * D < |Dhat (lossTable (hashRule K N) x) - D|}
      ≤ K * chiTail b s + ((K * b : ℕ) : ℝ) ^ 2 / N := by
  have mS : MeasurableSet {T : Pt K b → ℝ | s * D < |Dhat T - D|} :=
    measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  have h := (abs_le.1 (table_near hK hb hπ h₀ _ mS)).2
  unfold tableLaw at h
  rw [map_measureReal_apply measurable_lossTable mS] at h
  have h1 := cond_Dhat_tail hK hb hπ hD h₀ s
  have h2 : (sampleLaw K b (pop N π)).real {x | s * D < |Dhat (lossTable (hashRule K N) x) - D|}
      = (sampleLaw K b (pop N π)).real (lossTable (hashRule K N) ⁻¹' {T | s * D < |Dhat T - D|}) := rfl
  rw [h2]
  linarith

end Table

end PriceOfTable
