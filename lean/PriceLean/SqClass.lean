import PriceLean.SqPrice
import PriceLean.Silent
/-! # A pair of populations for ridge regression at every sample size -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

/-- All finite-sample conclusions, with errors at most `η`. -/
structure RidgePair (K b : ℕ) (lam η : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (P₀ P₁ : Measure (ℝ × (ι → ℝ))) :
    Prop where
  gauss₀ : IsGaussian P₀
  gauss₁ : IsGaussian P₁
  /-- the loss is square integrable, so the integrals in `D_n` and `C_n` are genuine -/
  sq₀ : ∀ p : Pt K b, MemLp (fun x => lossTable (sqRidge ι lam) x p) 2 (sampleLaw K b P₀)
  sq₁ : ∀ p : Pt K b, MemLp (fun x => lossTable (sqRidge ι lam) x p) 2 (sampleLaw K b P₁)
  D₀ : |Dn K b (sqRidge ι lam) P₀ - 1| ≤ η
  D₁ : |Dn K b (sqRidge ι lam) P₁ - 1| ≤ η
  C₀ : |Cn K b (sqRidge ι lam) P₀| ≤ η
  C₁ : |Cn K b (sqRidge ι lam) P₁ - 1| ≤ η
  table : TVLe (tableLaw K b (sqRidge ι lam) P₁) (tableLaw K b (sqRidge ι lam) P₀) η
  /-- under `P₀` the error is almost `N(0, 1/n)`: the textbook variance is right -/
  err₀ : TVLe ((sampleLaw K b P₀).map fun x => Rhat (lossTable (sqRidge ι lam) x) - Rbar (sqRidge ι lam) P₀ x)
    (gaussianReal 0 (Real.toNNReal (1 / ((K : ℝ) * b)))) η
  /-- under `P₁` the error is almost `N(0, 2/n)`: the true variance is twice the textbook one -/
  err₁ : TVLe ((sampleLaw K b P₁).map fun x => Rhat (lossTable (sqRidge ι lam) x) - Rbar (sqRidge ι lam) P₁ x)
    (gaussianReal 0 (Real.toNNReal (2 / ((K : ℝ) * b)))) η
  /-- under `P₁` the pair (loss table, target) is almost (loss table, `R̂` plus an `N(0,2/n)`
  independent of the whole table) -/
  hard : TVLe (jointLaw K b (sqRidge ι lam) P₁)
    (gaussTarget (tableLaw K b (sqRidge ι lam) P₁) Rhat (Real.toNNReal (2 / ((K : ℝ) * b)))) η
  dhat₀ : ∀ s : ℝ, (sampleLaw K b P₀).real {x | s < |Dhat (lossTable (sqRidge ι lam) x) - 1|} ≤ K * chiTail b (s - η) + η
  dhat₁ : ∀ s : ℝ, (sampleLaw K b P₁).real {x | s < |Dhat (lossTable (sqRidge ι lam) x) - 1|} ≤ K * chiTail b (s - η) + η

lemma chiTail_anti {b : ℕ} {s s' : ℝ} (h : s ≤ s') : chiTail b s' ≤ chiTail b s := by
  unfold chiTail
  exact measureReal_mono fun x (hx : s' < |sVar x - 1|) => (lt_of_le_of_lt h hx : s < |sVar x - 1|)

lemma Dhat_addc (hb : 1 ≤ b) (c : ℝ) (T : Pt K b → ℝ) : Dhat (fun p => c + T p) = Dhat T := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Dhat_eq_ofW, Dhat_eq_ofW]
  congr 1
  funext p
  unfold wdev
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem sq_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), RidgePair K b lam η P₀ P₁ := by
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  obtain ⟨r, hr, Hr⟩ := Metric.eventually_nhds_iff.1 (gauss_var_near one_pos (show 0 < η / 4 by linarith))
  obtain ⟨cs, hcs0, hcs1, hcsη, Hcs⟩ : ∃ cs : ℝ, 0 ≤ cs ∧ cs < 1 ∧ 1 - η / 4 ≤ cs ∧ ∀ n : ℝ, 0 < n →
      TVLe (gaussianReal 0 (Real.toNNReal ((1 + cs) / n))) (gaussianReal 0 (Real.toNNReal (2 / n))) (η / 4) := by
    have c : Tendsto (fun cs : ℝ => 1 + cs) (𝓝[<] 1) (𝓝 2) := by
      have : Continuous fun cs : ℝ => 1 + cs := by fun_prop
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
    have h1 := c.eventually (gauss_var_near two_pos (show 0 < η / 4 by linarith))
    have h2 : ∀ᶠ cs in 𝓝[<] (1 : ℝ), cs ∈ Ioo (max 0 (1 - η / 4)) 1 :=
      Ioo_mem_nhdsLT (max_lt one_pos (by linarith))
    obtain ⟨cs, h1, h2⟩ := (h1.and h2).exists
    exact ⟨cs, ((le_max_left _ _).trans_lt h2.1).le, h2.2, ((le_max_right _ _).trans_lt h2.1).le, h1⟩
  set e := η / 16 with he
  have e0 : 0 < e := by positivity
  obtain ⟨m, π₀, π₁, δ, δ0, δt, δ1, ⟨hτ0, hl0, hr0, hκ0⟩, ⟨hτ1, hl1, hr1, hκ1⟩, D0, D1, C0, C1, T10, J1, E0, E1,
    Q, pQ, Q0, Q1, QD⟩ := ridge_core hK hb hcs0 hcs1 e0 (t' := min (η / 16) (r / 2)) (lt_min (by linarith) (by linarith))
  have δη : δ ≤ η / 16 := δt.trans (min_le_left _ _)
  have δr : δ < r := lt_of_le_of_lt (δt.trans (min_le_right _ _)) (by linarith)
  have V0 := Hr (y := 1 - δ) (by rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos δ0]; exact δr)
  have N0 := (sq_near (m := m) hK hb hτ0 hl0 hr0 hκ0 e0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have N1 := (sq_near (m := m) hK hb hτ1 hl1 hr1 hκ1 e0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have tD0 := sq_Dn (K := K) π₀ m hb hl
  have tD1 := sq_Dn (K := K) π₁ m hb hl
  have tC0 := sq_Cn (K := K) π₀ m hb hl
  have tC1 := sq_Cn (K := K) π₁ m hb hl
  rw [D0] at tD0
  rw [D1] at tD1
  rw [C0] at tC0
  rw [C1] at tC1
  have v1 := tD0.eventually (Ioo_mem_nhds (show 1 - η < 1 by linarith) (show (1 : ℝ) < 1 + η by linarith))
  have v2 := tD1.eventually (Ioo_mem_nhds (show 1 - η < 1 by linarith) (show (1 : ℝ) < 1 + η by linarith))
  have v3 := tC0.eventually (Ioo_mem_nhds (show δ - η / 8 < δ by linarith) (show δ < δ + η / 8 by linarith))
  have v4 := tC1.eventually (Ioo_mem_nhds (show cs + 2 * δ - η / 8 < cs + 2 * δ by linarith)
    (show cs + 2 * δ < cs + 2 * δ + η / 8 by linarith))
  have v5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hN0, hN1, hD0, hD1, hC0, hC1, hε01⟩ :=
    (N0.and (N1.and (v1.and (v2.and (v3.and (v4.and v5)))))).exists
  have hε : ε ≠ 0 := ne_of_gt hε01.1
  have hε1 : |ε| ≤ 1 := by rw [abs_of_pos hε01.1]; exact hε01.2.le
  set c := 1 / (2 * ε ^ 2) with hc
  set ℓ : Rule (ℝ × (Option (Fin m) → ℝ)) := sqRidge _ lam with hℓ
  set P₀ := spop lam ε π₀ m with hP₀
  set P₁ := spop lam ε π₁ m with hP₁
  have mT : Measurable (lossTable (K := K) (b := b) ℓ) := measurable_sq_table hl
  have mR : ∀ P : Measure (ℝ × (Option (Fin m) → ℝ)), IsProbabilityMeasure P →
      Measurable (Rbar (K := K) (b := b) ℓ P) := fun P _ => measurable_Rbar_gen hb mT
  have mT' : Measurable (lossTable (K := K) (b := b) (ridge (Option (Fin m)))) := measurable_ridge_table
  have mR' : ∀ π : RPar, Measurable (Rbar (K := K) (b := b) (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    measurable_Rbar_gen hb mT'
  have pT : ∀ π : RPar, IsProbabilityMeasure (tableLaw K b (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    isProb_tableLaw mT' _
  have ms : Measurable fun (T : Pt K b → ℝ) p => c + T p := by fun_prop
  have msB : Measurable (shiftBoth (K := K) (b := b) c) := measurable_shiftBoth c
  have A0 := hN0.map msB
  have A1 := hN1.map msB
  rw [← sq_joint π₀ m (by omega) hb hl hε] at A0
  rw [← sq_joint π₁ m (by omega) hb hl hε] at A1
  have fstsh : ∀ π : RPar, ((jointLaw K b (ridge (Option (Fin m))) (rpop π m)).map (shiftBoth c)).map Prod.fst
      = (tableLaw K b (ridge (Option (Fin m))) (rpop π m)).map fun T p => c + T p := by
    intro π
    rw [← jointLaw_fst mT' (mR' π), Measure.map_map measurable_fst msB, Measure.map_map ms measurable_fst]
    rfl
  have B0 := A0.map measurable_fst
  have B1 := A1.map measurable_fst
  rw [jointLaw_fst mT (mR _ inferInstance), fstsh] at B0 B1
  have pQ1 : IsProbabilityMeasure ((tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)).map fun T p => c + T p) :=
    (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  have pP : IsProbabilityMeasure (tableLaw K b ℓ P₁) := isProb_tableLaw mT _
  have J2 := J1.map msB
  rw [gaussTarget_shift hn.ne' c, mul_one] at J2
  have J3 : TVLe (gaussTarget (tableLaw K b ℓ P₁) Rhat (Real.toNNReal ((1 + cs) / ((K : ℝ) * b))))
      (gaussTarget (tableLaw K b ℓ P₁) Rhat (Real.toNNReal (2 / ((K : ℝ) * b)))) (η / 4) :=
    ((Hcs _ hn).prod_left (tableLaw K b ℓ P₁)).map (measurable_gaussShift measurable_Rhat)
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  have errsh : (fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2) ∘ shiftBoth c = fun q => Rhat q.1 - q.2 := by
    funext q
    simp only [Function.comp, shiftBoth, Rhat_add_const hn.ne']
    ring
  have F0 := A0.map mE
  have F1 := A1.map mE
  rw [jointLaw_err mT (mR _ inferInstance), Measure.map_map mE msB, errsh] at F0 F1
  have mDs : ∀ s : ℝ, MeasurableSet {T : Pt K b → ℝ | s < |Dhat T - 1|} := fun s =>
    measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  have dh : ∀ (P : Measure (ℝ × (Option (Fin m) → ℝ))) (R : Measure (Pt K b → ℝ)), IsProbabilityMeasure P →
      TVLe (tableLaw K b ℓ P) (R.map fun T p => c + T p) e → TVLe R Q e → ∀ s : ℝ,
      (sampleLaw K b P).real {x | s < |Dhat (lossTable ℓ x) - 1|} ≤ K * chiTail b (s - η) + η := by
    intro P R _ h1 h2 s
    have a1 := (abs_le.1 (h1 _ (mDs s))).2
    have a2 := (abs_le.1 (h2 _ (mDs s))).2
    unfold tableLaw at a1
    rw [map_measureReal_apply mT (mDs s), map_measureReal_apply ms (mDs s)] at a1
    have a3 : (fun (T : Pt K b → ℝ) p => c + T p) ⁻¹' {T | s < |Dhat T - 1|} = {T | s < |Dhat T - 1|} := by
      ext T
      simp only [mem_preimage, mem_ofPred_eq, Dhat_addc hb]
    rw [a3] at a1
    have a4 := ref_Dhat_tail hK δ0.le δ1 QD s
    have a5 : (K : ℝ) * chiTail b (s - δ) ≤ K * chiTail b (s - η) :=
      mul_le_mul_of_nonneg_left (chiTail_anti (by linarith)) (Nat.cast_nonneg _)
    have a6 : (sampleLaw K b P).real {x | s < |Dhat (lossTable ℓ x) - 1|}
        = (sampleLaw K b P).real (lossTable ℓ ⁻¹' {T | s < |Dhat T - 1|}) := rfl
    rw [a6]
    linarith
  refine ⟨m, P₀, P₁, ?_⟩
  exact
    { gauss₀ := isGaussian_spop _ _ _ _
      gauss₁ := isGaussian_spop _ _ _ _
      sq₀ := fun p => sq_loss_memLp π₀ m hl hε hε1 p
      sq₁ := fun p => sq_loss_memLp π₁ m hl hε hε1 p
      D₀ := by rw [abs_le]; exact ⟨by linarith [hD0.1], by linarith [hD0.2]⟩
      D₁ := by rw [abs_le]; exact ⟨by linarith [hD1.1], by linarith [hD1.2]⟩
      C₀ := by rw [abs_le]; exact ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
      C₁ := by rw [abs_le]; exact ⟨by linarith [hC1.1], by linarith [hC1.2]⟩
      table := ((B1.trans (T10.map ms)).trans B0.symm).mono (by linarith)
      err₀ := ((F0.trans E0).trans (V0 _ hn)).mono (by linarith)
      err₁ := ((F1.trans E1).trans (Hcs _ hn)).mono (by linarith)
      hard := (((A1.trans J2).trans (B1.symm.gaussTarget measurable_Rhat _)).trans J3).mono (by linarith)
      dhat₀ := dh P₀ _ inferInstance B0 Q0
      dhat₁ := dh P₁ _ inferInstance B1 Q1 }

end PriceOfTable
