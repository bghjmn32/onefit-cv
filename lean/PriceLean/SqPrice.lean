import PriceLean.SqOut
import PriceLean.RidgePrice
import PriceLean.RefDhat
/-! # The price for ridge regression is at least `√2` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

theorem ridge_core (hK : 2 ≤ K) (hb : 1 ≤ b) {cs e t' : ℝ} (hcs0 : 0 ≤ cs) (hcs1 : cs < 1) (e0 : 0 < e) (ht' : 0 < t') :
    ∃ (m : ℕ) (π₀ π₁ : RPar) (δ : ℝ), 0 < δ ∧ δ ≤ t' ∧ δ < 1 ∧
      (π₀.τ ≠ 0 ∧ 0 ≤ π₀.lam ∧ π₀.r0 ≠ 0 ∧ π₀.κ ≠ 0) ∧ (π₁.τ ≠ 0 ∧ 0 ≤ π₁.lam ∧ π₁.r0 ≠ 0 ∧ π₁.κ ≠ 0) ∧
      Dn K b (ridge (Option (Fin m))) (rpop π₀ m) = 1 ∧ Dn K b (ridge (Option (Fin m))) (rpop π₁ m) = 1 ∧
      Cn K b (ridge (Option (Fin m))) (rpop π₀ m) = δ ∧ Cn K b (ridge (Option (Fin m))) (rpop π₁ m) = cs + 2 * δ ∧
      TVLe (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)) (tableLaw K b (ridge (Option (Fin m))) (rpop π₀ m)) e ∧
      TVLe (jointLaw K b (ridge (Option (Fin m))) (rpop π₁ m))
        (gaussTarget (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)) Rhat
          (Real.toNNReal ((1 + cs) * 1 / ((K : ℝ) * b)))) e ∧
      TVLe ((jointLaw K b (ridge (Option (Fin m))) (rpop π₀ m)).map fun q => Rhat q.1 - q.2)
        (gaussianReal 0 (Real.toNNReal ((1 - δ) / ((K : ℝ) * b)))) e ∧
      TVLe ((jointLaw K b (ridge (Option (Fin m))) (rpop π₁ m)).map fun q => Rhat q.1 - q.2)
        (gaussianReal 0 (Real.toNNReal ((1 + cs) / ((K : ℝ) * b)))) e ∧
      ∃ Q : Measure (Pt K b → ℝ), IsProbabilityMeasure Q ∧
        TVLe (tableLaw K b (ridge (Option (Fin m))) (rpop π₀ m)) Q e ∧
        TVLe (tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)) Q e ∧
        Q.map Dhat = (stdTable K b).map fun g => (1 - δ) * Dhat g := by
  set M := nuisM K b
  have M0 : 0 ≤ M := nuisM_nonneg
  set c := √((1 - cs) / 2) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  set t := min (min 1 ((1 - cs) / 8)) (min t' (e * c / (4 * (M + 1)))) with ht
  have t0 : 0 < t := lt_min (lt_min one_pos (by linarith)) (lt_min ht' (by positivity))
  have t1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ (1 - cs) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ t' := (min_le_right _ _).trans (min_le_left _ _)
  have t4 : t ≤ e * c / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have tM : t * M ≤ e / 4 * c := by
    calc t * M ≤ e * c / (4 * (M + 1)) * M := mul_le_mul_of_nonneg_right t4 M0
      _ = e / 4 * c * (M / (M + 1)) := by
        have : M + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ e / 4 * c * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _
  obtain ⟨π₀, π₁, δ, _, δt, ⟨hτ0, hτ1⟩, ⟨hs0, hs1⟩, ⟨hl0, hl1⟩, ⟨hr0, hr1⟩, hθ, hκ, d0, d1, l0, l1, q0, q1, k0, k1⟩ :=
    ridge_pair hK hb hcs0 hcs1 t0 t1 t2
  have L0 : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have δ0 : 0 < δ := by rw [← d0]; positivity
  have κ1 : π₁.κ ≠ 0 := by
    intro h; rw [h, mul_zero] at k1; linarith
  have near : ∀ π : RPar, π.τ ≠ 0 → 0 ≤ π.lam → c ≤ π.r0 → π.τ ^ 2 = t → ∀ᶠ m in atTop,
      TVLe (jointLaw K b (ridge _) (rpop π m)) (refJ K b π) (e / 2) := by
    intro π h1 h2 h3 h4
    filter_upwards [ridge_near hK hb π h1 h2 (c0.trans_le h3) (ε := e / 4) (by linarith)] with m hm
    refine hm.mono ?_
    have : π.τ ^ 2 * nuisM K b / π.r0 ≤ e / 4 := by
      rw [h4, div_le_iff₀ (c0.trans_le h3)]
      exact tM.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    linarith
  obtain ⟨m, hm1, N0, N1⟩ := ((eventually_ge_atTop 1).and
    ((near π₀ hτ0 hl0 hr0 hs0).and (near π₁ hτ1 hl1 hr1 hs1))).exists
  have mT : Measurable (lossTable (K := K) (b := b) (ridge (Option (Fin m)))) := measurable_ridge_table
  have mR : ∀ π : RPar, Measurable (Rbar (K := K) (b := b) (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    measurable_Rbar_gen hb mT
  have pT : ∀ π : RPar, IsProbabilityMeasure (tableLaw K b (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    isProb_tableLaw mT _
  have T0 := N0.map measurable_fst
  have T1 := N1.map measurable_fst
  rw [jointLaw_fst mT (mR _), refJ_fst] at T0 T1
  have same : refTable K b π₀ = refTable K b π₁ := by
    refine refTable_same hK hb hθ hκ ?_ ?_
    · rw [l0, l1]; linarith
    · rw [l0, l1]
      have h1 : -2 * π₁.a * π₁.κ = -2 * (π₁.a * π₁.κ) := by ring
      have h2 : -2 * π₀.a * π₀.κ = -(2 * π₀.a * π₀.κ) := by ring
      rw [h1, h2, k0, k1]; ring
  rw [same] at T0
  have hard := refJ_hard hK hb π₁ (by rw [l1, k1]; linarith)
  rw [k1] at hard
  have pR : IsProbabilityMeasure (refTable K b π₁) := by
    unfold refTable
    refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (Measurable.of_eval fun p => ?_))).2 inferInstance
    exact measurable_const.add (measurable_lin _)
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  have E0 := N0.map mE
  have E1 := N1.map mE
  rw [refJ_err hK hb] at E0 E1
  rw [l0, q0, mul_zero, add_zero] at E0
  rw [l1, q1, show 1 - 2 * δ - cs + 2 * (cs + δ) = 1 + cs by ring] at E1
  refine ⟨m, π₀, π₁, δ, δ0, δt.trans t3, by linarith, ⟨hτ0, hl0, (c0.trans_le hr0).ne', hκ ▸ κ1⟩,
    ⟨hτ1, hl1, (c0.trans_le hr1).ne', κ1⟩, ?_, ?_, ?_, ?_, (T1.trans T0.symm).mono (by linarith), ?_,
    E0.mono (by linarith), E1.mono (by linarith), refTable K b π₁, pR, T0.mono (by linarith), T1.mono (by linarith),
    ref_Dhat_law hK hb π₁ (by linarith) (by rw [l1, q1]; ring)⟩
  · rw [rpop_Dn π₀ m hK hb hm1 hl0 hτ0, add_div, d0, l0, q0]; ring
  · rw [rpop_Dn π₁ m hK hb hm1 hl1 hτ1, add_div, d1, l1, q1]; ring
  · rw [rpop_Cn π₀ m hK hb hm1 hl0, add_div, d0, l0, add_zero]
  · rw [rpop_Cn π₁ m hK hb hm1 hl1, add_div, d1, l1]; ring
  · rw [mul_one]
    rw [hard] at N1
    exact (N1.trans (T1.symm.gaussTarget measurable_Rhat _)).mono (by linarith)

lemma Rhat_add_const (hn : (K : ℝ) * b ≠ 0) (c : ℝ) (T : Pt K b → ℝ) : Rhat (fun p => c + T p) = c + Rhat T := by
  unfold Rhat
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, add_div]
  push_cast
  rw [mul_div_cancel_left₀ _ hn]

lemma gaussTarget_shift (hn : (K : ℝ) * b ≠ 0) (c : ℝ) (Q : Measure (Pt K b → ℝ)) [IsProbabilityMeasure Q] (v : ℝ≥0) :
    (gaussTarget Q Rhat v).map (shiftBoth c) = gaussTarget (Q.map fun T p => c + T p) Rhat v := by
  have ms : Measurable fun (T : Pt K b → ℝ) p => c + T p := by fun_prop
  have mg : Measurable fun q : (Pt K b → ℝ) × ℝ => (q.1, Rhat q.1 + q.2) :=
    measurable_fst.prodMk ((measurable_Rhat.comp measurable_fst).add measurable_snd)
  have e := Measure.map_prod_map Q (gaussianReal 0 v) ms measurable_id
  rw [Measure.map_id] at e
  unfold gaussTarget
  rw [e, Measure.map_map (measurable_shiftBoth c) mg, Measure.map_map mg (ms.prodMap measurable_id)]
  congr 1
  funext q
  refine Prod.ext rfl ?_
  simp only [Function.comp, shiftBoth, Prod.map, id, Rhat_add_const hn]
  ring

lemma Tame.memLp_two {ι κ : Type*} [Fintype ι] [Fintype κ] {F : ℝ → (ι → κ → ℝ) → ℝ} (hF : Tame F) {ε : ℝ}
    (hε : |ε| ≤ 1) : MemLp (F ε) 2 (gaussCoord ι κ) := by
  obtain ⟨H, h1, h2⟩ := hF.dom
  exact h1.two.mono' (hF.continuous ε).measurable.aestronglyMeasurable (ae_of_all _ fun ω => h2 ε hε ω)

lemma sq_loss_memLp (π : RPar) (m : ℕ) {lam ε : ℝ} (hl : 0 < lam) (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) (p : Pt K b) :
    MemLp (fun x => lossTable (sqRidge _ lam) x p) 2 (sampleLaw K b (spop lam ε π m)) := by
  have mT : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) => lossTable (sqRidge _ lam) x p :=
    (measurable_pi_apply p).comp (measurable_sq_table (K := K) (b := b) (ι := Option (Fin m)) hl)
  rw [sampleLaw_spop, memLp_map_measure_iff mT.aestronglyMeasurable (measurable_sqPt π m lam ε).aemeasurable]
  have e : (fun x => lossTable (sqRidge _ lam) x p) ∘ sqPt π m lam ε
      = fun ω : Pt K b → Option (Option (Fin m)) → ℝ => 1 / (2 * ε ^ 2) + sqTab π m ε ω p := by
    funext ω; exact sq_table π m hl hε ω p
  have h := (memLp_const (1 / (2 * ε ^ 2))).add ((tame_tab (K := K) (b := b) π m p).memLp_two hε1)
  rw [e]
  exact h

/-- The conclusions of the main theorem, item by item, for ridge regression with penalty `lam`,
squared loss and `n = K·b`. -/
structure SqGap (K b : ℕ) (lam α η : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (P₀ P₁ : Measure (ℝ × (ι → ℝ))) :
    Prop where
  /-- both populations are Gaussian -/
  gauss₀ : IsGaussian P₀
  gauss₁ : IsGaussian P₁
  /-- the loss is square integrable, so the integrals in `D_n` and `C_n` are genuine -/
  sq₀ : ∀ p : Pt K b, MemLp (fun x => lossTable (sqRidge ι lam) x p) 2 (sampleLaw K b P₀)
  sq₁ : ∀ p : Pt K b, MemLp (fun x => lossTable (sqRidge ι lam) x p) 2 (sampleLaw K b P₁)
  /-- both within-fold variances are almost 1 -/
  D₀ : |Dn K b (sqRidge ι lam) P₀ - 1| ≤ η
  D₁ : |Dn K b (sqRidge ι lam) P₁ - 1| ≤ η
  /-- almost no cross-fold covariance under `P₀` -/
  C₀ : |Cn K b (sqRidge ι lam) P₀| ≤ η
  /-- under `P₁` the cross-fold covariance is almost as large as the within-fold variance -/
  C₁ : |Cn K b (sqRidge ι lam) P₁ - 1| ≤ η
  /-- the loss table does not separate the two sides -/
  table : TVLe (tableLaw K b (sqRidge ι lam) P₀) (tableLaw K b (sqRidge ι lam) P₁) η
  /-- the textbook interval (with the true `D_n`) is valid under `P₀` -/
  usual₀ : 1 - α - η ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable (sqRidge ι lam) x) - Rbar (sqRidge ι lam) P₀ x|
    ≤ zq (α / 2) * √(Dn K b (sqRidge ι lam) P₀ / ((K : ℝ) * b))}
  /-- the same interval undercovers under `P₁` -/
  usual₁ : (sampleLaw K b P₁).real {x | |Rhat (lossTable (sqRidge ι lam) x) - Rbar (sqRidge ι lam) P₁ x|
    ≤ zq (α / 2) * √(Dn K b (sqRidge ι lam) P₁ / ((K : ℝ) * b))} ≤ 2 * Phi (zq (α / 2) / √2) - 1 + η
  /-- `C_n` cannot be estimated from the loss table alone -/
  noest : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ est : (Pt K b → ℝ) × 𝒰 → ℝ, Measurable est →
      (1 - η) / 2 ≤ ((sampleLaw K b P₀).prod ν).real
        {q | 1 / 2 - η ≤ |est (lossTable (sqRidge ι lam) q.1, q.2) - Cn K b (sqRidge ι lam) P₀|} ∨
      (1 - η) / 2 ≤ ((sampleLaw K b P₁).prod ν).real
        {q | 1 / 2 - η ≤ |est (lossTable (sqRidge ι lam) q.1, q.2) - Cn K b (sqRidge ι lam) P₁|}
  /-- the price: a confidence set that reads only the table and covers well enough under `P₁` has
  expected width at least `√2 - η` times the textbook width under `P₀` -/
  width : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b (sqRidge ι lam) P₁ ν C →
      ENNReal.ofReal ((√2 - η) * plainWidth ((K : ℝ) * b) α (Dn K b (sqRidge ι lam) P₀))
        ≤ meanWidth K b (sqRidge ι lam) P₀ ν C

theorem price_sqRidge (hK : 2 ≤ K) (hb : 1 ≤ b) {lam α η : ℝ} (hl : 0 < lam) (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), SqGap K b lam α η P₀ P₁ := by
  obtain ⟨ε₀, cs, hε₀, hcs0, hcsη, hcs1, hΦ, hw⟩ := ratio_near_two hα hα1 (η := η / 4) (by linarith)
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  set n : ℝ := (K : ℝ) * b with hndef
  set e := min ε₀ η / 8 with he
  have e0 : 0 < e := div_pos (lt_min hε₀ hη) (by norm_num)
  have eε : 3 * e ≤ ε₀ := by have := min_le_left ε₀ η; linarith
  have eη : e ≤ η / 8 := by have := min_le_right ε₀ η; linarith
  obtain ⟨m, π₀, π₁, δ, δ0, δη, δ1, ⟨hτ0, hl0, hr0, hκ0⟩, ⟨hτ1, hl1, hr1, hκ1⟩, D0, D1, C0, C1, T10, J1, E0, E1, -⟩ :=
    ridge_core hK hb hcs0 hcs1 e0 (t' := η / 8) (by linarith)
  have hz : 0 ≤ zq (α / 2) := (zq_pos_iff.2 ⟨by linarith, by linarith⟩).le
  have q1 : 0 < √(1 + cs) := Real.sqrt_pos.2 (by linarith)
  have pw : 0 < plainWidth n α 1 := plainWidth_pos hn one_pos hα hα1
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
  have v1 := tD0.eventually (Ioo_mem_nhds (show 1 - min δ η < 1 by have := lt_min δ0 hη; linarith)
    (show (1 : ℝ) < 1 + η by linarith))
  have v2 := tD1.eventually (Ioo_mem_nhds (show 1 - η < 1 by linarith) (show (1 : ℝ) < 1 + η by linarith))
  have v3 := tC0.eventually (Ioo_mem_nhds (show δ - η / 8 < δ by linarith) (show δ < δ + η / 8 by linarith))
  have v4 := tC1.eventually (Ioo_mem_nhds (show cs + 2 * δ - η / 8 < cs + 2 * δ by linarith)
    (show cs + 2 * δ < cs + 2 * δ + η / 8 by linarith))
  have v5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (√2 - η) * plainWidth n α (Dn K b (sqRidge _ lam) (spop lam ε π₀ m))
      < (√2 - η / 4) * plainWidth n α 1 := by
    have c : Continuous fun D : ℝ => (√2 - η) * plainWidth n α D := by unfold plainWidth; fun_prop
    refine ((c.tendsto 1).comp tD0).eventually (gt_mem_nhds ?_)
    exact mul_lt_mul_of_pos_right (by linarith) pw
  have v6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Phi (zq (α / 2) * √(Dn K b (sqRidge _ lam) (spop lam ε π₁ m)) / √(1 + cs))
      < Phi (zq (α / 2) / √(1 + cs)) + η / 16 := by
    have c : Continuous fun D : ℝ => Phi (zq (α / 2) * √D / √(1 + cs)) := Phi_continuous.comp (by fun_prop)
    refine ((c.tendsto 1).comp tD1).eventually (gt_mem_nhds ?_)
    rw [Real.sqrt_one, mul_one]; linarith
  have v7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hN0, hN1, hD0, hD1, hC0, hC1, hw5, hΦ6, hε01⟩ :=
    (N0.and (N1.and (v1.and (v2.and (v3.and (v4.and (v5.and (v6.and v7)))))))).exists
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
  have pS : ∀ P : Measure (ℝ × (Option (Fin m) → ℝ)), IsProbabilityMeasure P → IsProbabilityMeasure (tableLaw K b ℓ P) :=
    fun P _ => isProb_tableLaw mT _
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
  have S10 : TVLe (tableLaw K b ℓ P₁) (tableLaw K b ℓ P₀) (3 * e) :=
    ((B1.trans (T10.map ms)).trans B0.symm).mono (by linarith)
  have pQ : IsProbabilityMeasure ((tableLaw K b (ridge (Option (Fin m))) (rpop π₁ m)).map fun T p => c + T p) :=
    (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  have pP : IsProbabilityMeasure (tableLaw K b ℓ P₁) := pS _ inferInstance
  have J2 := J1.map msB
  rw [gaussTarget_shift hn.ne' c] at J2
  have S1 : TVLe (jointLaw K b ℓ P₁) (gaussTarget (tableLaw K b ℓ P₁) Rhat (Real.toNNReal ((1 + cs) * 1 / n))) (3 * e) :=
    ((A1.trans J2).trans (B1.symm.gaussTarget measurable_Rhat _)).mono (by linarith)
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  have errsh : (fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2) ∘ shiftBoth c = fun q => Rhat q.1 - q.2 := by
    funext q
    simp only [Function.comp, shiftBoth, Rhat_add_const hn.ne']
    ring
  have F0 := A0.map mE
  have F1 := A1.map mE
  rw [jointLaw_err mT (mR _ inferInstance), Measure.map_map mE msB, errsh] at F0 F1
  have G0 := F0.trans E0
  have G1 := F1.trans E1
  have hmin : 1 - δ ≤ Dn K b ℓ P₀ := by
    have h1 := hD0.1
    have h2 := min_le_left δ η
    linarith
  have hmin' : 1 - η < Dn K b ℓ P₀ := by
    have h1 := hD0.1
    have h2 := min_le_right δ η
    linarith
  refine ⟨m, P₀, P₁, ?_⟩
  exact
    { gauss₀ := isGaussian_spop _ _ _ _
      gauss₁ := isGaussian_spop _ _ _ _
      sq₀ := fun p => sq_loss_memLp π₀ m hl hε hε1 p
      sq₁ := fun p => sq_loss_memLp π₁ m hl hε hε1 p
      D₀ := by rw [abs_le]; exact ⟨by linarith, by linarith [hD0.2]⟩
      D₁ := by rw [abs_le]; exact ⟨by linarith [hD1.1], by linarith [hD1.2]⟩
      C₀ := by rw [abs_le]; exact ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
      C₁ := by rw [abs_le]; exact ⟨by linarith [hC1.1], by linarith [hC1.2]⟩
      table := (S10.mono (by linarith)).symm
      usual₀ := by
        have v0 : 0 < (1 - δ) / n := div_pos (by linarith) hn
        have := cover_of_err_near mT (mR P₀ inferInstance) (v := Real.toNNReal ((1 - δ) / n)) (by simpa using v0) hα hα1
          (w := zq (α / 2) * √(Dn K b ℓ P₀ / n)) (by
            rw [Real.coe_toNNReal _ v0.le, mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) hz) G0
        linarith
      usual₁ := by
        have v1 : 0 < (1 + cs) / n := div_pos (by linarith) hn
        have hv : Real.toNNReal ((1 + cs) / n) ≠ 0 := by simpa using v1
        have D1p : 0 ≤ √(Dn K b ℓ P₁) := Real.sqrt_nonneg _
        have g := gauss_abs_scale hv (r := zq (α / 2) * √(Dn K b ℓ P₁) / √(1 + cs)) (by positivity)
        have mS : MeasurableSet {x : ℝ | |x| ≤ zq (α / 2) * √(Dn K b ℓ P₁ / n)} :=
          measurableSet_le (by fun_prop) measurable_const
        have es : zq (α / 2) * √(Dn K b ℓ P₁) / √(1 + cs) * √((Real.toNNReal ((1 + cs) / n) : ℝ≥0) : ℝ)
            = zq (α / 2) * √(Dn K b ℓ P₁ / n) := by
          rw [Real.coe_toNNReal _ v1.le, Real.sqrt_div (by linarith), Real.sqrt_div' _ hn.le]
          field_simp
        rw [es] at g
        have h := (abs_le.1 (G1 _ mS)).2
        have mErr : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
            Rhat (lossTable ℓ x) - Rbar ℓ P₁ x := (measurable_Rhat.comp mT).sub (mR P₁ inferInstance)
        rw [map_measureReal_apply mErr mS, g] at h
        have h' : (sampleLaw K b P₁).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₁ x| ≤ zq (α / 2) * √(Dn K b ℓ P₁ / n)}
            - (2 * Phi (zq (α / 2) * √(Dn K b ℓ P₁) / √(1 + cs)) - 1) ≤ e + e := h
        linarith
      noest := by
        intro 𝒰 _ ν _ est hest
        have h := two_point_floor mT S10.symm ν hest (t₀ := Cn K b ℓ P₀) (t₁ := Cn K b ℓ P₁) (r := 1 / 2 - η)
          (by linarith [hC0.2, hC1.1])
        rcases h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      width := by
        intro 𝒰 _ ν _ C hC hcov
        have h := corollary2_width ℓ P₀ P₁ mT (mR P₁ inferInstance) (cs := cs) (D := 1) (n := n) (by linarith) one_pos hn
          (α := α) (ε := ε₀) (S10.mono eε) (S1.mono eε) ν hC hcov
        exact le_trans (ENNReal.ofReal_le_ofReal (hw5.le.trans (hw n 1 hn one_pos))) h }

end PriceOfTable
