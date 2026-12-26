import PriceLean.MirrorAcc
import PriceLean.BridgeNum
import PriceLean.PairGap
/-! # The price for mirror descent -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma mO_memLp (s m : ℕ) (π : RPar) : MemLp (mO (m := m) s π) 2 (stdG (Option (Option (Fin m)))) := by
  have h := stdG_lin_memLp π.θ (fun c : Option (Option (Fin m)) => match c with
    | none => π.a + π.κ / s
    | some none => π.r0
    | some (some _) => 0)
  have e : mO (m := m) s π = fun g => π.θ + ∑ c : Option (Option (Fin m)), (match c with
    | none => π.a + π.κ / s
    | some none => π.r0
    | some (some _) => 0) * g c := by
    funext g
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [mO, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  rw [e]; exact h

lemma mirror_label (K b : ℕ) {s : ℕ} (hs : s ≠ 0) (l : ℝ) (m : ℕ) {π : RPar} (hκ : π.κ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), LabelNear η (spop l (ρ ^ 3) (mpar K b s m π ρ) m) := by
  set E := ∫ g, mO (m := m) s π g ^ 2 ∂stdG (Option (Option (Fin m))) with hE
  have my := mO_memLp s m π
  have c : Tendsto (fun ρ : ℝ => ρ ^ 12 * E / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ρ : ℝ => ρ ^ 12 * E / η ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [c.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ρ h1 h2
  have h2' : 0 < ρ := h2
  refine ⟨1 / ρ ^ 3, by positivity, ?_⟩
  have mS : MeasurableSet {z : ℝ × (Option (Fin m) → ℝ) | η < |z.1 / (1 / ρ ^ 3) - 1|} :=
    measurableSet_lt measurable_const (by fun_prop)
  unfold spop rpop
  rw [map_measureReal_apply (measurable_sc l _) mS, map_measureReal_apply (measurable_rpoint _ m) (measurable_sc l _ mS)]
  have sub : rpoint (mpar K b s m π ρ) m ⁻¹' (sc l (ρ ^ 3) ⁻¹' {z : ℝ × (Option (Fin m) → ℝ) | η < |z.1 / (1 / ρ ^ 3) - 1|})
      ⊆ {g : Option (Option (Fin m)) → ℝ | η ^ 2 ≤ ρ ^ 12 * mO s π g ^ 2} := fun g hg => by
    have hg' : η < |(1 / ρ ^ 3 + ρ ^ 3 * (rpoint (mpar K b s m π ρ) m g).1) / (1 / ρ ^ 3) - 1| := hg
    rw [mpoint_y hs hκ h2'.ne', show (1 / ρ ^ 3 + ρ ^ 3 * mO s π g) / (1 / ρ ^ 3) - 1 = ρ ^ 6 * mO s π g by
      field_simp; ring] at hg'
    show η ^ 2 ≤ ρ ^ 12 * mO s π g ^ 2
    have := pow_le_pow_left₀ hη.le hg'.le 2
    rw [sq_abs] at this
    calc η ^ 2 ≤ (ρ ^ 6 * mO s π g) ^ 2 := this
      _ = ρ ^ 12 * mO s π g ^ 2 := by ring
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := stdG (Option (Option (Fin m)))) (f := fun g => ρ ^ 12 * mO s π g ^ 2)
    (ae_of_all _ fun g => by positivity) (my.integrable_sq.const_mul _) (η ^ 2)
  rw [integral_const_mul, ← hE] at mk
  have hη2 : 0 < η ^ 2 := by positivity
  have h3 : (stdG (Option (Option (Fin m)))).real {g | η ^ 2 ≤ ρ ^ 12 * mO s π g ^ 2} ≤ ρ ^ 12 * E / η ^ 2 := by
    rw [le_div_iff₀ hη2, mul_comm]; exact mk
  linarith [measureReal_mono (μ := stdG (Option (Option (Fin m)))) sub]

theorem mirror_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), (IsGaussian P₀ ∧ IsGaussian P₁) ∧
      (LabelNear η P₀ ∧ LabelNear η P₁) ∧
      (Accurate K b (fun S => mdFit s h S t) η P₀ ∧ Accurate K b (fun S => mdFit s h S t) η P₁) ∧
      PairQ K b (mdRule (Option (Fin m)) s h t) (brC K s) η P₀ P₁ := by
  obtain ⟨l, hl, hl2⟩ := exists_scale hh ht s
  obtain ⟨m, π₀, π₁, ρ, _, _, G0, G1, H⟩ := pairQ_of_ideal hK hb hs (ℓ := fun m => mdRule (Option (Fin m)) s h t)
    (P := fun m π ρ => spop l (ρ ^ 3) (mpar K b s m π ρ) m) (Φ := fun m π ρ => sqPt (mpar K b s m π ρ) m l (ρ ^ 3)) (c := mc)
    (T := fun _ π => mT s t π) (R := fun _ π => mRk s t π) (fun _ _ hlam => mirror_near t hK hb hs hlam ht)
    (fun _ _ hlam hκ _ h0 _ => mirror_repr t hK hb hs.pos.ne' hκ hlam ht hl hl2 h0.ne')
    (G := fun m π ρ => LabelNear η (spop l (ρ ^ 3) (mpar K b s m π ρ) m) ∧
      Accurate K b (fun S => mdFit s h S t) η (spop l (ρ ^ 3) (mpar K b s m π ρ) m))
    (fun m _ hlam hκ => (mirror_label K b hs.pos.ne' l m hκ hη).and
      (mirror_accurate t hK hb hs.pos.ne' hκ hlam ht hl hl2 hη)) hη
  exact ⟨m, _, _, ⟨isGaussian_spop _ _ _ _, isGaussian_spop _ _ _ _⟩, ⟨G0.1, G1.1⟩, ⟨G0.2, G1.2⟩, H⟩

section Flip
variable {ι : Type*} [Fintype ι]

variable {ℓ : Rule (ℝ × (ι → ℝ))}

theorem PairQ.twoClass (h : SignInv ℓ) (mz : ∀ S, Measurable (ℓ S)) (hb : 1 ≤ b) {q η : ℝ} {P₀ P₁ : Measure (ℝ × (ι → ℝ))}
    (H : PairQ K b ℓ q η P₀ P₁) : PairQ K b ℓ q η (PriceOfTable.twoClass P₀) (PriceOfTable.twoClass P₁) := by
  have := H.prob₀
  have := H.prob₁
  have mT := H.meas
  exact
    { prob₀ := inferInstance
      prob₁ := inferInstance
      meas := mT
      sq₀ := fun p => twoClass_memLp h mT P₀ p (H.sq₀ p)
      sq₁ := fun p => twoClass_memLp h mT P₁ p (H.sq₁ p)
      D₀ := by rw [twoClass_Dn h mz mT hb]; exact H.D₀
      D₁ := by rw [twoClass_Dn h mz mT hb]; exact H.D₁
      C₀ := by rw [twoClass_Cn h mz mT hb]; exact H.C₀
      C₁ := by rw [twoClass_Cn h mz mT hb]; exact H.C₁
      table := by rw [twoClass_table h mT, twoClass_table h mT]; exact H.table
      err₀ := by rw [twoClass_err h mz mT hb]; exact H.err₀
      err₁ := by rw [twoClass_err h mz mT hb]; exact H.err₁
      hard := by rw [twoClass_joint h mz mT hb, twoClass_table h mT]; exact H.hard
      dhat₀ := fun s => by rw [twoClass_dhat h mT]; exact H.dhat₀ s
      dhat₁ := fun s => by rw [twoClass_dhat h mT]; exact H.dhat₁ s }

end Flip

theorem mirror_twoClass_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) {η : ℝ}
    (hη : 0 < η) : ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), (IsGaussian P₀ ∧ IsGaussian P₁) ∧
      (LabelPM η (twoClass P₀) ∧ LabelPM η (twoClass P₁)) ∧
      (Accurate K b (fun S => mdFit s h S t) η (twoClass P₀) ∧ Accurate K b (fun S => mdFit s h S t) η (twoClass P₁)) ∧
      PairQ K b (mdRule (Option (Fin m)) s h t) (brC K s) η (twoClass P₀) (twoClass P₁) := by
  obtain ⟨m, P₀, P₁, G, ⟨L0, L1⟩, ⟨A0, A1⟩, H⟩ := mirror_pair hK hb hs hh ht hη
  have := H.prob₀
  have := H.prob₁
  exact ⟨m, P₀, P₁, G, ⟨L0.twoClass, L1.twoClass⟩, ⟨A0.twoClass, A1.twoClass⟩, H.twoClass (signInv_md s h t) (measurable_mdRule s h t) hb⟩

theorem PairQ.width {Z : Type*} [MeasurableSpace Z] {ℓ : Rule Z} {q η : ℝ} {P₀ P₁ : Measure Z}
    (h : PairQ K b ℓ q η P₀ P₁) (hq : 0 ≤ q) (hK : 1 ≤ K) (hb : 1 ≤ b) {α : ℝ} {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ ν C) :
    ENNReal.ofReal (2 * zq (α / 2 + η) * √((1 + q) / ((K : ℝ) * b))) ≤ meanWidth K b ℓ P₀ ν C := by
  have := h.prob₀
  have := h.prob₁
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have k := corollary2_width ℓ P₀ P₁ h.meas (measurable_Rbar_gen hb h.meas) (cs := q) (D := 1) (n := (K : ℝ) * b)
    (by linarith) one_pos hn (α := α) (ε := η) h.table (by rw [mul_one]; exact h.hard) ν hC hcov
  unfold priceWidth at k
  rwa [mul_one] at k

/-- All conclusions for a pair of populations in terms of confidence intervals; under `P₁`, `C_n
≈ q`, and the price is `√(1+q)`. -/
structure GapQ (K b : ℕ) {Z : Type*} [MeasurableSpace Z] (ℓ : Rule Z) (α q η : ℝ) (P₀ P₁ : Measure Z) : Prop where
  prob₀ : IsProbabilityMeasure P₀
  prob₁ : IsProbabilityMeasure P₁
  meas : Measurable (lossTable (K := K) (b := b) ℓ)
  sq₀ : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P₀)
  sq₁ : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P₁)
  D₀ : |Dn K b ℓ P₀ - 1| ≤ η
  D₁ : |Dn K b ℓ P₁ - 1| ≤ η
  C₀ : |Cn K b ℓ P₀| ≤ η
  C₁ : |Cn K b ℓ P₁ - q| ≤ η
  /-- the loss table does not separate the two sides -/
  table : TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η
  /-- the textbook interval (with the true `D_n`) is valid under `P₀` -/
  usual₀ : 1 - α - η ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x|
    ≤ zq (α / 2) * √(Dn K b ℓ P₀ / ((K : ℝ) * b))}
  /-- the same interval undercovers under `P₁` -/
  usual₁ : (sampleLaw K b P₁).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₁ x|
    ≤ zq (α / 2) * √(Dn K b ℓ P₁ / ((K : ℝ) * b))} ≤ 2 * Phi (zq (α / 2) / √(1 + q)) - 1 + η
  /-- the price: a confidence set that reads only the table and covers well enough under `P₁` has
  expected width at least `√(1+q) - η` times the textbook width under `P₀` -/
  width : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b ℓ P₁ ν C →
      ENNReal.ofReal ((√(1 + q) - η) * plainWidth ((K : ℝ) * b) α (Dn K b ℓ P₀)) ≤ meanWidth K b ℓ P₀ ν C

theorem gapQ_of_pair {α q η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hq : 0 ≤ q) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e ≤ η ∧ ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b → ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P₀ P₁ : Measure Z),
      PairQ K b ℓ q e P₀ P₁ → GapQ K b ℓ α q η P₀ P₁ := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  set z := zq (α / 2) with hzdef
  have q1 : (0 : ℝ) < 1 + q := by linarith
  set r := √(1 + q) with hr
  have s2 : 0 < r := Real.sqrt_pos.2 q1
  have t1 : Tendsto (fun e : ℝ => 2 * Phi (z * √(1 - e)) - 1 - e) (𝓝[>] 0) (𝓝 (1 - α)) := by
    have c : Continuous fun e : ℝ => 2 * Phi (z * √(1 - e)) - 1 - e :=
      ((continuous_const.mul (Phi_continuous.comp (by fun_prop))).sub continuous_const).sub continuous_id
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [sub_zero, Real.sqrt_one, mul_one, hPz] at h
    rwa [show 2 * (1 - α / 2) - 1 = 1 - α by ring] at h
  have t2 : Tendsto (fun e : ℝ => 2 * Phi (z * √(1 + e) / r) - 1 + e) (𝓝[>] 0) (𝓝 (2 * Phi (z / r) - 1)) := by
    have c : Continuous fun e : ℝ => 2 * Phi (z * √(1 + e) / r) - 1 + e :=
      ((continuous_const.mul (Phi_continuous.comp (by fun_prop))).sub continuous_const).add continuous_id
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [add_zero, Real.sqrt_one, mul_one] using h
  have t3 : Tendsto (fun e : ℝ => r * zq (α / 2 + e) - (r - η) * z * √(1 + e)) (𝓝[>] 0) (𝓝 (η * z)) := by
    have c1 : ContinuousAt (fun e : ℝ => zq (α / 2 + e)) 0 := by
      have k : ContinuousAt zq (α / 2 + 0) := by rw [add_zero]; exact zq_continuousAt (by linarith) (by linarith)
      exact ContinuousAt.comp (f := fun e : ℝ => α / 2 + e) k (by fun_prop)
    have c : ContinuousAt (fun e : ℝ => r * zq (α / 2 + e) - (r - η) * z * √(1 + e)) 0 :=
      (continuousAt_const.mul c1).sub (by fun_prop)
    have h := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [add_zero, Real.sqrt_one, mul_one, ← hzdef] at h
    rwa [show r * z - (r - η) * z = η * z by ring] at h
  obtain ⟨e, h1, h2, h3, he0, he1⟩ := ((t1.eventually (lt_mem_nhds (by linarith : 1 - α - η < 1 - α))).and
    ((t2.eventually (gt_mem_nhds (by linarith : 2 * Phi (z / r) - 1 < 2 * Phi (z / r) - 1 + η))).and
    ((t3.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < η * z))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min η (min (1 / 2) ((1 - α) / 2)) by
        exact lt_min hη (lt_min (by norm_num) (by linarith))))))).exists
  have eη : e < η := he1.trans_le (min_le_left _ _)
  have e2 : e < 1 / 2 := he1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : e < (1 - α) / 2 := he1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e, he0, eη.le, fun K b hK hb Z _ ℓ P₀ P₁ H => ?_⟩
  have := H.prob₀
  have := H.prob₁
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have mE : ∀ P : Measure Z, IsProbabilityMeasure P → Measurable fun x : Pt K b → Z => Rhat (lossTable ℓ x) - Rbar ℓ P x :=
    fun P _ => (measurable_Rhat.comp H.meas).sub (measurable_Rbar_gen hb H.meas)
  have mS : ∀ r : ℝ, MeasurableSet {x : ℝ | |x| ≤ r} := fun r => measurableSet_le (by fun_prop) measurable_const
  have D0 := abs_le.1 H.D₀
  have D1 := abs_le.1 H.D₁
  have sD : ∀ D : ℝ, 0 ≤ D → √(D / ((K : ℝ) * b)) = √D * √(1 / ((K : ℝ) * b)) := fun D hD => by
    rw [← Real.sqrt_mul hD, mul_one_div]
  have calc0 : ∀ (P : Measure Z) (_ : IsProbabilityMeasure P) (v : ℝ), 0 < v → TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x)
      (gaussianReal 0 (Real.toNNReal v)) e → ∀ r : ℝ, 0 ≤ r →
      |(sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ r * √v} - (2 * Phi r - 1)| ≤ e := by
    intro P _ v hv h r hr
    have k := h _ (mS (r * √v))
    rw [map_measureReal_apply (mE P inferInstance) (mS _)] at k
    have g := gauss_abs_scale (v := Real.toNNReal v) (by simpa using hv) hr
    rw [Real.coe_toNNReal _ hv.le] at g
    rw [g] at k
    exact k
  refine
    { prob₀ := H.prob₀
      prob₁ := H.prob₁
      meas := H.meas
      sq₀ := H.sq₀
      sq₁ := H.sq₁
      D₀ := H.D₀.trans eη.le
      D₁ := H.D₁.trans eη.le
      C₀ := H.C₀.trans eη.le
      C₁ := H.C₁.trans eη.le
      table := H.table.symm.mono eη.le
      usual₀ := ?_
      usual₁ := ?_
      width := ?_ }
  · have k := calc0 P₀ inferInstance (1 / ((K : ℝ) * b)) (by positivity) H.err₀ (z * √(Dn K b ℓ P₀)) (by positivity)
    rw [mul_assoc, ← sD _ (by linarith [D0.1])] at k
    have m : Phi (z * √(1 - e)) ≤ Phi (z * √(Dn K b ℓ P₀)) :=
      Phi_strictMono.monotone (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [D0.1])) hz.le)
    linarith [(abs_le.1 k).1]
  · have k := calc0 P₁ inferInstance ((1 + q) / ((K : ℝ) * b)) (by positivity) H.err₁ (z * √(Dn K b ℓ P₁) / r) (by positivity)
    have e4 : z * √(Dn K b ℓ P₁) / r * √((1 + q) / ((K : ℝ) * b)) = z * √(Dn K b ℓ P₁ / ((K : ℝ) * b)) := by
      rw [sD (1 + q) q1.le, sD (Dn K b ℓ P₁) (by linarith [D1.1]), ← hr]; field_simp
    rw [e4] at k
    have m : Phi (z * √(Dn K b ℓ P₁) / r) ≤ Phi (z * √(1 + e) / r) :=
      Phi_strictMono.monotone (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [D1.2])) hz.le) s2.le)
    linarith [(abs_le.1 k).2]
  · intro 𝒰 m𝒰 ν hν C hC hcov
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (H.width hq (by omega) hb ν hC hcov)
    have q0 : 0 < zq (α / 2 + e) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    unfold plainWidth
    rw [← hzdef, sD (1 + q) q1.le, sD _ (by linarith [D0.1]), ← hr]
    set s := √(1 / ((K : ℝ) * b)) with hs
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have key : (r - η) * z * √(Dn K b ℓ P₀) ≤ r * zq (α / 2 + e) := by
      rcases le_or_gt 0 (r - η) with h | h
      · have : (r - η) * z * √(Dn K b ℓ P₀) ≤ (r - η) * z * √(1 + e) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [D0.2])) (mul_nonneg h hz.le)
        linarith
      · have a1 : (r - η) * z * √(Dn K b ℓ P₀) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le hz.le) (Real.sqrt_nonneg _)
        have a2 : 0 < r * zq (α / 2 + e) := mul_pos s2 q0
        linarith
    calc (r - η) * (2 * z * (√(Dn K b ℓ P₀) * s)) = 2 * ((r - η) * z * √(Dn K b ℓ P₀)) * s := by ring
      _ ≤ 2 * (r * zq (α / 2 + e)) * s := mul_le_mul_of_nonneg_right (by linarith) s0
      _ = 2 * zq (α / 2 + e) * (r * s) := by ring

theorem mirror_price (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) {α η : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) : ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))),
      mixPop η _ P₀ ∧ mixPop η _ P₁ ∧
      Accurate K b (fun S => mdFit s h S t) η P₀ ∧ Accurate K b (fun S => mdFit s h S t) η P₁ ∧ GapQ K b (mdRule (Option (Fin m)) s h t) α (brC K s) η P₀ P₁ := by
  obtain ⟨e, he, heη, G⟩ := gapQ_of_pair hα hα1 (brC_pos hK hs).le hη
  obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, ⟨A0, A1⟩, H⟩ := mirror_twoClass_pair hK hb hs hh ht he
  exact ⟨m, _, _, mixPop_mono _ _ _ _ _ heη ⟨⟨P₀, G0, rfl⟩, L0⟩, mixPop_mono _ _ _ _ _ heη ⟨⟨P₁, G1, rfl⟩, L1⟩,
    A0.mono heη, A1.mono heη,
    G K b hK hb _ _ _ _ _ H⟩

end PriceOfTable
