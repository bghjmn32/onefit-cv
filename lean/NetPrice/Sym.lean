import NetPrice.Headline
import PriceLean.Sharp
import PriceLean.MuShape
/-! # Training that is symmetric in the training points: `√(1+μ_{K,b})` suffices for any number
of steps -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v
variable {κ : Const}

section mrun
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ} (S : GDSpec Z Θ E K b)

/-- Training trajectory on the multiset `M` from `θ₀` with all weights equal to one (the
denominator is always `(K-1) b`). -/
noncomputable def mrun (θ₀ : Θ) (M : Multiset Z) : ℕ → Θ × Θ
  | 0 => (θ₀, 0)
  | t + 1 =>
    let θ := (mrun θ₀ M t).1
    let g := (((K : ℝ) - 1) * b)⁻¹ •
      (M.map fun z => (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z θ))).sum
    let m := S.mom t • (mrun θ₀ M t).2 + g
    (S.keep t • θ - S.lr t • m - S.ext t • g, m)

theorem gsum_eq (hw : ∀ k t s, S.wt k t s = 1) (x : Pt K b → Z) (k : Fin K) (t : ℕ) (θ : Θ) :
    S.gsum x k ∅ t θ = (((K : ℝ) - 1) * b)⁻¹ • ((PriceOfTable.trainSet x k).map fun z =>
      (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z θ))).sum := by
  have e : GDSpec.trainPts k (∅ : Finset (Pt K b)) = PriceOfTable.outFold K b k := by
    ext p; simp [GDSpec.trainPts, PriceOfTable.outFold]
  unfold GDSpec.gsum PriceOfTable.trainSet
  rw [e, Multiset.map_map]
  simp only [hw, one_smul]
  rfl

theorem run_eq (hw : ∀ k t s, S.wt k t s = 1) (x : Pt K b → Z) (k : Fin K) (t : ℕ) :
    S.run x k ∅ t = mrun S (S.init k) (PriceOfTable.trainSet x k) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [GDSpec.run, mrun, ih, gsum_eq S hw]

/-- The learning rule given by a training rule, with the training sample as a multiset. -/
noncomputable def mrule (θ₀ : Θ) (T : ℕ) : PriceOfTable.Rule Z :=
  fun M z => S.score z (S.read z (mrun S θ₀ M T).1)

theorem phi_eq (hi : ∀ k k', S.init k = S.init k') (hw : ∀ k t s, S.wt k t s = 1) (T : ℕ) (k₀ : Fin K)
    (x : Pt K b → Z) (k : Fin K) (ζ : Z) :
    S.phi T x k ∅ ζ = mrule S (S.init k₀) T (PriceOfTable.trainSet x k) ζ := by
  unfold GDSpec.phi GDSpec.par mrule
  rw [run_eq S hw, hi k k₀]

end mrun

section transfer
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) {ℓ : PriceOfTable.Rule Z}
  (hℓ : ∀ x k ζ, A.φ x k ∅ ζ = ℓ (PriceOfTable.trainSet x k) ζ)

include hℓ

omit [IsProbabilityMeasure P] in
theorem resid_eq (x : Pt K b → Z) (p : Pt K b) : PriceOfTable.resid ℓ P x p = A.J P x p ∅ := by
  have e : ∀ ζ, ℓ (PriceOfTable.trainSet x p.1) ζ = A.φ x p.1 ∅ ζ := fun ζ => (hℓ x p.1 ζ).symm
  unfold PriceOfTable.resid PriceOfTable.lossTable PriceOfTable.foldRisk
  simp only [e]
  rfl

include hM

theorem Dn_transfer (hb : 1 ≤ b) : PriceOfTable.Dn K b ℓ P = A.Dn P := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : ∀ p : Pt K b, ∫ x, PriceOfTable.resid ℓ P x p ^ 2 ∂PriceOfTable.sampleLaw K b P
      = ∫ x, A.condVar P x p.1 ∅ ∂sampleLaw K b P := by
    intro p
    rw [← A.integral_J_sq P hM p ∅]
    simp only [resid_eq A P hℓ]
    rfl
  unfold PriceOfTable.Dn CVArray.Dn
  simp only [e]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; simp
  · have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem Cn_transfer : PriceOfTable.Cn K b ℓ P = A.Cn P := by
  rw [A.Cn_eq P hM]
  unfold PriceOfTable.Cn
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [← A.integral_J_mul_diff P hM h]
    simp only [resid_eq A P hℓ]
    rfl

theorem Cn_le_mu_mul (hK : 2 ≤ K) (hb : 1 ≤ b) : A.Cn P ≤ PriceOfTable.mu K b * A.Dn P := by
  have e : ∀ x p, PriceOfTable.lossTable ℓ x p = A.loss x p ∅ := fun x p => (hℓ x p.1 (x p)).symm
  have h1 : Measurable (PriceOfTable.lossTable (K := K) (b := b) ℓ) := by
    refine Measurable.of_eval fun p => ?_
    simp only [e]; exact A.measurable_loss p ∅
  have h2 : ∀ p : Pt K b, MemLp (fun x => PriceOfTable.lossTable ℓ x p) 2 (PriceOfTable.sampleLaw K b P) := by
    intro p
    simp only [e]
    exact BM.memLp (⟨A.measurable_loss p ∅, M, fun x => hM x p.1 ∅ (x p)⟩ : BM fun x => A.loss x p ∅)
      (μ := PriceOfTable.sampleLaw K b P) 2
  have h := (PriceOfTable.Cn_le_mu hK hb h1 h2).2
  rwa [Cn_transfer A P hM hℓ, Dn_transfer A P hM hℓ hb] at h

end transfer

theorem mu_le {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) : PriceOfTable.mu K b ≤ (K : ℝ) - 1 := by
  rcases hK.eq_or_lt with h | h
  · subst h; rw [PriceOfTable.mu_two hb]; norm_num
  · rw [← PriceOfTable.mu_one hK]
    exact (PriceOfTable.mu_strictAntiOn h).antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hb) hb

theorem muLim_two : PriceOfTable.muLim 2 = 1 := by unfold PriceOfTable.muLim; norm_num
theorem muLim_three : PriceOfTable.muLim 3 = 1 := by unfold PriceOfTable.muLim; norm_num

/-- Instances symmetric under permutations of the training points: one initial value for all
folds, all weights equal to one. -/
def Sym (I : Inst.{u} κ) : Prop := (∀ k k', I.S.init k = I.S.init k') ∧ ∀ k t s, I.S.wt k t s = 1

theorem sym_cn (I : Inst.{u} κ) (h : Sym I) :
    I.cv.Cn I.P ≤ PriceOfTable.mu κ.K I.b * I.cv.Dn I.P ∧
      I.cv.s2 I.P ≤ (1 + PriceOfTable.mu κ.K I.b) * I.cv.Dn I.P := by
  have hb : 1 ≤ I.b := Nat.le_of_succ_le I.two_le_b
  have k₀ : Fin κ.K := ⟨0, Nat.lt_of_lt_of_le Nat.two_pos κ.two_le_K⟩
  have h1 := Cn_le_mu_mul I.cv I.P (cond_bdd κ I) (ℓ := mrule I.S (I.S.init k₀) κ.T)
    (fun x k ζ => phi_eq I.S h.1 h.2 κ.T k₀ x k ζ) κ.two_le_K hb
  have h2 := (s2_decomp κ.two_le_K hb I.P I.cv (cond_bdd κ I)).1
  exact ⟨h1, by linarith⟩

theorem price_upper_sym (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → Sym I → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        (1 - α - η ≤ tableCover I ν (loT (PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
              (hiT (PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b)) ∧
          tableWidth I ν (loT (PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
              (hiT (PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
            ≤ ENNReal.ofReal ((1 + η) * √(1 + PriceOfTable.mu κ.K I.b)
              * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))) ∧
        (1 - α ≤ tableCover I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
              (hiT ((1 + η) * PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b)) ∧
          tableWidth I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
              (hiT ((1 + η) * PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
            ≤ ENNReal.ofReal ((1 + η) ^ 2 * √(1 + PriceOfTable.mu κ.K I.b)
              * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))) := by
  have hz := twoSided_zq h0 h1
  have hmb : (0 : ℝ) ≤ κ.K := Nat.cast_nonneg _
  obtain ⟨r₁, hr₁, N₁, H₁⟩ := cover_factor.{u} κ hσ hz hmb hη
  obtain ⟨N₂, H₂⟩ := width_factor.{u, v} κ hσ hη
  obtain ⟨r₃, hr₃, N₃, H₃⟩ := table_interval.{u, v} κ hσ h0 h1 hmb hη
  refine ⟨max N₁ (max N₂ N₃), fun I hNb hI hs2 𝒰 _ ν _ => ?_⟩
  have hb : 1 ≤ I.b := Nat.le_of_succ_le I.two_le_b
  have hμ0 := PriceOfTable.mu_pos κ.two_le_K hb
  have hμ1 := mu_le κ.two_le_K hb
  have hle := (sym_cn I hI).2
  have hm0 : 0 ≤ 1 + PriceOfTable.mu κ.K I.b := by linarith
  have hm1 : 1 + PriceOfTable.mu κ.K I.b ≤ κ.K := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [cover_rule I ν]
    exact H₁ I ((le_max_left _ _).trans hNb) hs2 _ hm0 hm1 (by linarith)
  · exact H₂ I (((le_max_left _ _).trans (le_max_right _ _)).trans hNb) hs2 _ hm0 _ hz.1.le 𝒰 ν
  · exact H₃ I (((le_max_right _ _).trans (le_max_right _ _)).trans hNb) hs2 _ hm0 hm1 (by linarith) 𝒰 ν

/-- `PriceOK` required on the symmetric instances only (one initial value for all folds, all
weights equal to one). -/
def PriceOKs (κ : Const) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (A B : (b : ℕ) → (Pt κ.K b → ℝ) × 𝒰 → ℝ), (∀ b, Measurable (A b)) ∧ (∀ b, Measurable (B b)) ∧
      ∀ I : Inst.{0} κ, I.b = b → Sym I → σ ^ 2 ≤ I.cv.s2 I.P →
        1 - α ≤ tableCover I ν (A I.b) (B I.b) ∧
        tableWidth I ν (A I.b) (B I.b)
          ≤ ENNReal.ofReal (ρ * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))

theorem priceOKs_of (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ}
    (hρ : √(1 + PriceOfTable.muLim κ.K) < ρ) : ∃ N : ℕ, ∀ b, N ≤ b → PriceOKs κ σ α ρ b := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun b => √(1 + PriceOfTable.mu κ.K b)) atTop (𝓝 √(1 + PriceOfTable.muLim κ.K)) :=
    ((PriceOfTable.mu_tendsto κ.two_le_K).const_add 1).sqrt
  obtain ⟨ρ', h2, h3⟩ := exists_between hρ
  obtain ⟨N₁, H₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds h2))
  have hρ0 : 0 < ρ' := lt_of_le_of_lt (Real.sqrt_nonneg _) h2
  obtain ⟨η, hη, hη2⟩ := exists_eta (m := ρ' ^ 2) (ρ := ρ) (by positivity) (by rwa [Real.sqrt_sq hρ0.le])
  rw [Real.sqrt_sq hρ0.le] at hη2
  obtain ⟨N₂, H₂⟩ := price_upper_sym.{0, 0} κ hσ h0 h1 hη
  refine ⟨max N₁ N₂, fun b hb => ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    fun b => loT ((1 + η) * PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K b),
    fun b => hiT ((1 + η) * PriceOfTable.zq (α / 2)) (1 + PriceOfTable.mu κ.K b),
    fun b => measurable_loT _ _, fun b => measurable_hiT _ _, fun I hI hs hs2 => ?_⟩⟩
  have hNb : max N₁ N₂ ≤ I.b := by rw [hI]; exact hb
  obtain ⟨a1, a2⟩ := (H₂ I ((le_max_right _ _).trans hNb) hs hs2 Unit (Measure.dirac ())).2
  refine ⟨a1, a2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h4 := (H₁ I.b ((le_max_left _ _).trans hNb)).le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans hη2

theorem not_priceOKs (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ}
    (hρ : ρ < √2) : ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ b, N ≤ b → ¬ PriceOKs κ σ α ρ b := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h2 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ρ < √2 - e :=
    ⟨min 1 ((√2 - ρ) / 2), lt_min one_pos (by linarith), min_le_left _ _, by
      have := min_le_right 1 ((√2 - ρ) / 2); linarith⟩
  obtain ⟨κ, hκK, hκT, σ, hσ, b₀, H⟩ := one_step_price_lower.{0} K hK T hT h0 h1 he
  refine ⟨κ, hκK, hκT, σ, hσ, b₀, fun b hb => ?_⟩
  rintro ⟨𝒰, _, ν, _, A, B, mA, mB, hAB⟩
  obtain ⟨p, hpb, i1, i2, s1, s2, -, hw⟩ := H b hb
  have c1 := (hAB p.hard hpb ⟨i1, i2⟩ s2).1
  have c2 := (hAB p.easy hpb ⟨i1, i2⟩ s1).2
  have c3 := (hw 𝒰 ν (A p.easy.b) (B p.easy.b) (mA _) (mB _) c1).trans c2
  have hn := p.easy.n_pos
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hsd := (s2_decomp κ.two_le_K (Nat.le_of_succ_le p.easy.two_le_b) p.easy.P p.easy.cv (cond_bdd κ p.easy)).2
  have hD : 0 < p.easy.cv.Dn p.easy.P := by
    have : 0 < (κ.K : ℝ) * p.easy.cv.Dn p.easy.P := lt_of_lt_of_le (by positivity) (s1.trans hsd)
    exact (mul_pos_iff_of_pos_left hK0).1 this
  have hW : 0 < 2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n) := by
    have := Real.sqrt_pos.2 (div_pos hD hn); positivity
  rcases (ENNReal.ofReal_le_ofReal_iff').1 c3 with h | h
  · exact absurd (le_of_mul_le_mul_right h hW) (not_le.2 he2)
  · have : 0 < (√2 - e) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)) :=
      mul_pos (by linarith) hW
    linarith

theorem three_fold_price_exact {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (∀ κ : Const, κ.K = 3 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, √2 < ρ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOKs κ σ α ρ b) ∧
    (∀ T : ℕ, 1 ≤ T → ∀ ρ : ℝ, ρ < √2 → ∃ κ : Const, κ.K = 3 ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧
      ∃ N : ℕ, ∀ b, N ≤ b → ¬ PriceOKs κ σ α ρ b) := by
  refine ⟨fun κ hK σ hσ ρ hρ => priceOKs_of κ hσ h0 h1 ?_, fun T hT ρ hρ => not_priceOKs 3 (by norm_num) T hT h0 h1 hρ⟩
  rw [hK, muLim_three]
  have : (1 : ℝ) + 1 = 2 := by norm_num
  rw [this]; exact hρ

theorem sym_price_bounds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (∀ κ : Const, ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, √(1 + PriceOfTable.muLim κ.K) < ρ →
      ∃ N : ℕ, ∀ b, N ≤ b → PriceOKs κ σ α ρ b) ∧
    (∀ K : ℕ, 2 ≤ K → ∀ T : ℕ, 1 ≤ T → ∀ ρ : ℝ, ρ < √2 → ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧
      ∃ N : ℕ, ∀ b, N ≤ b → ¬ PriceOKs κ σ α ρ b) :=
  ⟨fun κ _ hσ _ hρ => priceOKs_of κ hσ h0 h1 hρ, fun K hK T hT _ hρ => not_priceOKs K hK T hT h0 h1 hρ⟩

end NetPrice
