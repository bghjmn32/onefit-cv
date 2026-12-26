import PriceLean.Ideal
import PriceLean.BridgeDhat
/-! # Perturbations of ideal models -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

/-- All finite-sample conclusions, with errors at most `η`, for an arbitrary learning rule; under
`P₁`, `C_n ≈ q`. -/
structure PairQ (K b : ℕ) {Z : Type*} [MeasurableSpace Z] (ℓ : Rule Z) (q η : ℝ) (P₀ P₁ : Measure Z) : Prop where
  prob₀ : IsProbabilityMeasure P₀
  prob₁ : IsProbabilityMeasure P₁
  meas : Measurable (lossTable (K := K) (b := b) ℓ)
  /-- the loss is square integrable, so the integrals in `D_n` and `C_n` are genuine -/
  sq₀ : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P₀)
  sq₁ : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P₁)
  D₀ : |Dn K b ℓ P₀ - 1| ≤ η
  D₁ : |Dn K b ℓ P₁ - 1| ≤ η
  C₀ : |Cn K b ℓ P₀| ≤ η
  C₁ : |Cn K b ℓ P₁ - q| ≤ η
  table : TVLe (tableLaw K b ℓ P₁) (tableLaw K b ℓ P₀) η
  err₀ : TVLe ((sampleLaw K b P₀).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)
    (gaussianReal 0 (Real.toNNReal (1 / ((K : ℝ) * b)))) η
  err₁ : TVLe ((sampleLaw K b P₁).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P₁ x)
    (gaussianReal 0 (Real.toNNReal ((1 + q) / ((K : ℝ) * b)))) η
  /-- under `P₁` the pair (loss table, target) is almost (loss table, `R̂` plus an `N(0,(1+q)/n)`
  independent of the whole table) -/
  hard : TVLe (jointLaw K b ℓ P₁) (gaussTarget (tableLaw K b ℓ P₁) Rhat (Real.toNNReal ((1 + q) / ((K : ℝ) * b)))) η
  /-- `D̂` is close to 1 on both sides; its tail probability is that of the sample variance of a
  standard normal sample -/
  dhat₀ : ∀ s : ℝ, (sampleLaw K b P₀).real {x | s < |Dhat (lossTable ℓ x) - 1|} ≤ K * chiTail b (s - η) + η
  dhat₁ : ∀ s : ℝ, (sampleLaw K b P₁).real {x | s < |Dhat (lossTable ℓ x) - 1|} ≤ K * chiTail b (s - η) + η

lemma ideal_par (hK : 2 ≤ K) (hb : 1 ≤ b) {c cs : ℝ} (hc : 0 < c) (h0 : 0 ≤ cs) (h1 : cs < c) : ∃ π₀ π₁ : RPar,
    (0 < π₀.r0 ∧ 0 < π₁.r0) ∧ (0 ≤ π₀.lam ∧ 0 ≤ π₁.lam) ∧ π₀.κ ≠ 0 ∧ π₀.θ = π₁.θ ∧ π₀.κ = π₁.κ ∧
      π₀.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = 0 ∧ π₁.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = cs / c ∧
      π₀.r0 ^ 2 + π₀.a ^ 2 = 1 ∧ π₁.r0 ^ 2 + π₁.a ^ 2 = 1 - cs / c ∧ 2 * π₀.a * π₀.κ = 2 + cs ∧ π₁.a * π₁.κ = 1 + cs := by
  have L0 := bL_pos hK hb
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have rr : cs / c < 1 := (div_lt_one hc).2 h1
  have rr0 : 0 ≤ cs / c := div_nonneg h0 hc.le
  set s := 1 - cs / c with hs
  have s0 : 0 < s := by linarith
  have s1 : s ≤ 1 := by linarith
  have qs : 0 < √s := Real.sqrt_pos.2 s0
  have ss : √s ^ 2 = s := Real.sq_sqrt s0.le
  have k0 : (0 : ℝ) < 1 + cs := by linarith
  have a1 : (√s / 2) ^ 2 = s / 4 := by rw [div_pow, ss]; norm_num
  have a0 : ((2 + cs) * √s / (4 * (1 + cs))) ^ 2 ≤ s / 4 := by
    rw [← a1]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨⟨0, √(1 - ((2 + cs) * √s / (4 * (1 + cs))) ^ 2), (2 + cs) * √s / (4 * (1 + cs)), 2 * (1 + cs) / √s, 0, 0⟩,
    ⟨0, √(s - (√s / 2) ^ 2), √s / 2, 2 * (1 + cs) / √s, 0, √(cs / c * L)⟩,
    ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_pos.2 (by rw [a1]; linarith)⟩, ⟨le_rfl, Real.sqrt_nonneg _⟩,
    (by positivity : (0 : ℝ) < 2 * (1 + cs) / √s).ne', rfl, rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ L0.ne']
  · simp only
    rw [Real.sq_sqrt (by linarith)]; ring
  · simp only
    rw [Real.sq_sqrt (by rw [a1]; linarith)]; ring
  · simp only
    field_simp; ring
  · simp only
    field_simp

theorem ideal_near {V : (Pt K b → ℝ) → Pt K b → ℝ} {S : Pt K b → Pt K b → ℝ} {κ : Type*} [Fintype κ]
    {gv : Pt K b → Pt K b → κ → ℝ} (h : Kern V S) (hg : ∀ p q, ip (gv p) (gv q) = S p q) (π : RPar) (hr : 0 < π.r0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
      TVLe (mixJoint π (smear π.r0 (genLaw V π.lam m)) (rbase K b π)) (gref gv π) ε := by
  filter_upwards [smear_tendsto hr (gen_clt h hg π.lam) hε] with m hm
  have hm' : TVLe (smear π.r0 (genLaw V π.lam m)) (smear π.r0 (genLim gv π.lam)) ε := hm
  have i := isProb_genLaw h.meas π.lam m
  exact mix_noise π hm' (measurable_rbase π)

theorem pairQ_of_ideal (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) {Z : ℕ → Type*} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, RPar → ℝ → Measure (Z m)}
    {Φ : ∀ m, RPar → ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → Z m} {c : ℝ → ℝ}
    {T : ∀ m, RPar → ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ}
    {R : ∀ m, RPar → ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ}
    (hN : ∀ m π, 0 ≤ π.lam → NearId s π (T m π) (R m π))
    (hR : ∀ m π, 0 ≤ π.lam → π.κ ≠ 0 → ∀ ε, 0 < ε → ε < 1 →
      Repr (ℓ m) (P m π ε) (Φ m π ε) (c ε) (T m π ε) (R m π ε))
    {G : ∀ _ : ℕ, RPar → ℝ → Prop} (hG : ∀ m π, 0 ≤ π.lam → π.κ ≠ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), G m π ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (π₀ π₁ : RPar) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ G m π₀ ε ∧ G m π₁ ε ∧
      PairQ K b (ℓ m) (brC K s) η (P m π₀ ε) (P m π₁ ε) := by
  have hc := brC_pos hK hs
  set q := brC K s with hq
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  obtain ⟨cs, hcs0, hcs1, hcsη, Hcs⟩ : ∃ cs : ℝ, 0 ≤ cs ∧ cs < q ∧ q - η / 4 ≤ cs ∧ ∀ n : ℝ, 0 < n →
      TVLe (gaussianReal 0 (Real.toNNReal ((1 + cs) / n))) (gaussianReal 0 (Real.toNNReal ((1 + q) / n))) (η / 4) := by
    have c : Tendsto (fun cs : ℝ => 1 + cs) (𝓝[<] q) (𝓝 (1 + q)) := by
      have : Continuous fun cs : ℝ => 1 + cs := by fun_prop
      exact (this.tendsto q).mono_left (nhdsWithin_le_nhds (s := Iio q))
    have h1 := c.eventually (gauss_var_near (by linarith : 0 < 1 + q) (show 0 < η / 4 by linarith))
    have h2 : ∀ᶠ cs in 𝓝[<] q, cs ∈ Ioo (max 0 (q - η / 4)) q := Ioo_mem_nhdsLT (max_lt hc (by linarith))
    obtain ⟨cs, h1, h2⟩ := (h1.and h2).exists
    exact ⟨cs, ((le_max_left _ _).trans_lt h2.1).le, h2.2, ((le_max_right _ _).trans_lt h2.1).le, h1⟩
  obtain ⟨d, gv, hg⟩ := (kern_brV hK hb s).exists_gv (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : Pt K b)
  rw [← hq] at hg
  obtain ⟨π₀, π₁, ⟨r00, r01⟩, ⟨l00, l01⟩, κ0, hθ, hκ, lam0, lam1, v0, v1, k0, k1⟩ := ideal_par hK hb hc hcs0 hcs1
  have κ1 : π₁.κ ≠ 0 := by rw [← hκ]; exact κ0
  set e := η / 16 with he
  have e0 : 0 < e := by positivity
  obtain ⟨m, hm1, M0, M1⟩ := ((eventually_ge_atTop 1).and
    ((ideal_near (kern_brV hK hb s) hg π₀ r00 e0).and (ideal_near (kern_brV hK hb s) hg π₁ r01 e0))).exists
  have n0 := hN m π₀ l00
  have n1 := hN m π₁ l01
  rw [← id_law n0 hK hb] at M0
  rw [← id_law n1 hK hb] at M1
  have same : kTable gv π₀ = kTable gv π₁ := by
    refine kTable_same hg hθ hκ ?_ ?_
    · rw [lam0, lam1]; linarith
    · rw [lam0, lam1, mul_div_cancel₀ _ hc.ne']
      have a1 : -2 * π₁.a * π₁.κ = -2 * (π₁.a * π₁.κ) := by ring
      have a0 : -2 * π₀.a * π₀.κ = -(2 * π₀.a * π₀.κ) := by ring
      rw [a1, a0, k0, k1]; ring
  have hard := gref_hard hK hb hg π₁ (by rw [lam1, k1, v1]; field_simp; ring)
  rw [k1] at hard
  have N0 := (n0.law_near hK hb r00.ne' κ0 e0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have N1 := (n1.law_near hK hb r01.ne' κ1 e0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have tD0 := idlim_Dn n0 (hR m π₀ l00 κ0) hK hb hm1
  have tD1 := idlim_Dn n1 (hR m π₁ l01 κ1) hK hb hm1
  have tC0 := idlim_Cn n0 (hR m π₀ l00 κ0) hK hb hm1
  have tC1 := idlim_Cn n1 (hR m π₁ l01 κ1) hK hb hm1
  rw [lam0, zero_add, v0] at tD0
  rw [lam1, add_assoc, v1, add_sub_cancel] at tD1
  rw [lam0, mul_zero] at tC0
  rw [lam1, ← hq, mul_div_cancel₀ _ hc.ne'] at tC1
  have v1' := tD0.eventually (Ioo_mem_nhds (show 1 - η < 1 by linarith) (show (1 : ℝ) < 1 + η by linarith))
  have v2 := tD1.eventually (Ioo_mem_nhds (show 1 - η < 1 by linarith) (show (1 : ℝ) < 1 + η by linarith))
  have v3 := tC0.eventually (Ioo_mem_nhds (show -(η / 8) < 0 by linarith) (show (0 : ℝ) < η / 8 by linarith))
  have v4 := tC1.eventually (Ioo_mem_nhds (show cs - η / 8 < cs by linarith) (show cs < cs + η / 8 by linarith))
  have v5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hN0, hN1, hD0, hD1, hC0, hC1, hG0, hG1, hε01⟩ :=
    (N0.and (N1.and (v1'.and (v2.and (v3.and (v4.and ((hG m π₀ l00 κ0).and ((hG m π₁ l01 κ1).and v5)))))))).exists
  have hε1 : |ε| ≤ 1 := by rw [abs_of_pos hε01.1]; exact hε01.2.le
  have r0 := hR m π₀ l00 κ0 ε hε01.1 hε01.2
  have r1 := hR m π₁ l01 κ1 ε hε01.1 hε01.2
  set c' := c ε with hc'
  set ℓ' := ℓ m with hℓ
  set P₀ := P m π₀ ε with hP₀
  set P₁ := P m π₁ ε with hP₁
  have p0 := r0.prob
  have p1 := r1.prob
  have mT : Measurable (lossTable (K := K) (b := b) ℓ') := r0.meas
  have mR : ∀ P : Measure (Z m), IsProbabilityMeasure P →
      Measurable (Rbar (K := K) (b := b) ℓ' P) := fun P _ => measurable_Rbar_gen hb mT
  have ms : Measurable fun (T : Pt K b → ℝ) p => c' + T p := by fun_prop
  have msB : Measurable (shiftBoth (K := K) (b := b) c') := measurable_shiftBoth c'
  have A0 := (hN0.trans M0).map msB
  have A1 := (hN1.trans M1).map msB
  rw [show (lawOf (T m π₀) (R m π₀) ε).map (shiftBoth c') = jointLaw K b ℓ' P₀ from
    (r0.joint (by omega) hb (n0.measurable_pair ε)).symm] at A0
  rw [show (lawOf (T m π₁) (R m π₁) ε).map (shiftBoth c') = jointLaw K b ℓ' P₁ from
    (r1.joint (by omega) hb (n1.measurable_pair ε)).symm] at A1
  have fstsh : ∀ π : RPar, ((gref gv π).map (shiftBoth c')).map Prod.fst = (kTable gv π).map fun T p => c' + T p := by
    intro π
    rw [← gref_fst, Measure.map_map measurable_fst msB, Measure.map_map ms measurable_fst]
    rfl
  have B0 := A0.map measurable_fst
  have B1 := A1.map measurable_fst
  rw [jointLaw_fst mT (mR _ inferInstance), fstsh] at B0 B1
  rw [same] at B0
  have pQ1 : IsProbabilityMeasure ((kTable gv π₁).map fun T p => c' + T p) :=
    (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  have pP : IsProbabilityMeasure (tableLaw K b ℓ' P₁) := isProb_tableLaw mT _
  rw [hard, gaussTarget_shift hn.ne' c'] at A1
  have J3 : TVLe (gaussTarget (tableLaw K b ℓ' P₁) Rhat (Real.toNNReal ((1 + cs) / ((K : ℝ) * b))))
      (gaussTarget (tableLaw K b ℓ' P₁) Rhat (Real.toNNReal ((1 + q) / ((K : ℝ) * b)))) (η / 4) :=
    ((Hcs _ hn).prod_left (tableLaw K b ℓ' P₁)).map (measurable_gaussShift measurable_Rhat)
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  have errsh : (fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2) ∘ shiftBoth c' = fun q => Rhat q.1 - q.2 := by
    funext q
    simp only [Function.comp, shiftBoth, Rhat_add_const hn.ne']
    ring
  have F0 := ((hN0.trans M0).map msB).map mE
  have F1 := ((hN1.trans M1).map msB).map mE
  rw [show (lawOf (T m π₀) (R m π₀) ε).map (shiftBoth c') = jointLaw K b ℓ' P₀ from
    (r0.joint (by omega) hb (n0.measurable_pair ε)).symm, jointLaw_err mT (mR _ inferInstance), Measure.map_map mE msB, errsh,
    gref_err hK hb hg, lam0, v0, mul_zero, add_zero] at F0
  rw [show (lawOf (T m π₁) (R m π₁) ε).map (shiftBoth c') = jointLaw K b ℓ' P₁ from
    (r1.joint (by omega) hb (n1.measurable_pair ε)).symm, jointLaw_err mT (mR _ inferInstance), Measure.map_map mE msB, errsh,
    gref_err hK hb hg, lam1, v1, show 1 - cs / q + (1 + q) * (cs / q) = 1 + cs by field_simp; ring] at F1
  have mDs : ∀ s : ℝ, MeasurableSet {T : Pt K b → ℝ | s < |Dhat T - 1|} := fun s =>
    measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  have QD : (kTable gv π₁).map Dhat = (stdTable K b).map fun g => (1 - 0) * Dhat g := by
    rw [sub_zero]
    refine gref_Dhat_law hb hg π₁ one_pos ?_
    rw [lam1, v1]; ring
  have dh : ∀ P : Measure (Z m), IsProbabilityMeasure P →
      TVLe (tableLaw K b ℓ' P) ((kTable gv π₁).map fun T p => c' + T p) (e + e) → ∀ s : ℝ,
      (sampleLaw K b P).real {x | s < |Dhat (lossTable ℓ' x) - 1|} ≤ K * chiTail b (s - η) + η := by
    intro P _ h1 s
    have a1 := (abs_le.1 (h1 _ (mDs s))).2
    unfold tableLaw at a1
    rw [map_measureReal_apply mT (mDs s), map_measureReal_apply ms (mDs s)] at a1
    have a3 : (fun (T : Pt K b → ℝ) p => c' + T p) ⁻¹' {T | s < |Dhat T - 1|} = {T | s < |Dhat T - 1|} := by
      ext T
      simp only [mem_preimage, mem_ofPred_eq, Dhat_addc hb]
    rw [a3] at a1
    have a4 := ref_Dhat_tail hK le_rfl one_pos QD s
    have a5 : (K : ℝ) * chiTail b (s - 0) ≤ K * chiTail b (s - η) :=
      mul_le_mul_of_nonneg_left (chiTail_anti (by linarith)) (Nat.cast_nonneg _)
    have a6 : (sampleLaw K b P).real {x | s < |Dhat (lossTable ℓ' x) - 1|}
        = (sampleLaw K b P).real (lossTable ℓ' ⁻¹' {T | s < |Dhat T - 1|}) := rfl
    rw [a6]
    linarith
  refine ⟨m, π₀, π₁, ε, hε01.1, hε01.2, hG0, hG1, ?_⟩
  exact
    { prob₀ := p0
      prob₁ := p1
      meas := mT
      sq₀ := fun p => r0.memLp p ((n0.tab p).memLp_two hε1)
      sq₁ := fun p => r1.memLp p ((n1.tab p).memLp_two hε1)
      D₀ := by rw [abs_le]; exact ⟨by linarith [hD0.1], by linarith [hD0.2]⟩
      D₁ := by rw [abs_le]; exact ⟨by linarith [hD1.1], by linarith [hD1.2]⟩
      C₀ := by rw [abs_le]; exact ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
      C₁ := by rw [abs_le]; exact ⟨by linarith [hC1.1], by linarith [hC1.2]⟩
      table := (B1.trans B0.symm).mono (by linarith)
      err₀ := F0.mono (by linarith)
      err₁ := (F1.trans (Hcs _ hn)).mono (by linarith)
      hard := ((A1.trans (B1.symm.gaussTarget measurable_Rhat _)).trans J3).mono (by linarith)
      dhat₀ := dh P₀ inferInstance B0
      dhat₁ := dh P₁ inferInstance B1 }

end PriceOfTable
