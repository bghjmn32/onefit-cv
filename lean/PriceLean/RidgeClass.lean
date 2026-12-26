import PriceLean.SqClass
import PriceLean.Worst
/-! # The asymptotic price within ridge regression -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

theorem usual_tendsto {K : ℕ} (hK : 1 ≤ K) {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)} (h : InClass K b ℓ P) {v : ℝ} (hv : 0 < v)
    (lim : Tendsto (fun m => (Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)) / Dn K (b m) (ℓ m) (P m))
      atTop (𝓝 v)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => usualCover K (b m) (ℓ m) (P m) t) atTop (𝓝 (2 * Phi (t / √v) - 1)) := by
  have hL : 0 < √v := Real.sqrt_pos.2 hv
  set t₀ := t / √v with ht₀
  have ht₀' : 0 < t₀ := div_pos ht hL
  set D := fun m => Dn K (b m) (ℓ m) (P m) with hD
  set S := fun m => Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m) with hS
  have D0 : ∀ m, 0 < D m := h.posD
  have S0 : ∀ m, 0 < S m := h.posS
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have b0 : ∀ m, (0 : ℝ) < b m := fun m => by have := h.two m; exact_mod_cast (by omega : 0 < b m)
  have n0 : ∀ m, (0 : ℝ) < (K : ℝ) * b m := fun m => mul_pos hK' (b0 m)
  let σ : ℕ → ℝ := fun m => √(S m / ((K : ℝ) * b m))
  have σ0 : ∀ m, 0 < σ m := fun m => Real.sqrt_pos.2 (div_pos (S0 m) (n0 m))
  let r : ℕ → ℝ := fun m => √(D m / S m)
  have hr : Tendsto r atTop (𝓝 (√v)⁻¹) := by
    have h1 : Tendsto (fun m => (S m / D m)⁻¹) atTop (𝓝 v⁻¹) := lim.inv₀ hv.ne'
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    rw [Real.sqrt_inv] at h2
    refine h2.congr fun m => ?_
    show √(S m / D m)⁻¹ = √(D m / S m)
    rw [inv_div]
  have hrσ : ∀ m, √(D m / ((K : ℝ) * b m)) = r m * σ m := fun m => by
    show _ = √(D m / S m) * √(S m / ((K : ℝ) * b m))
    rw [← Real.sqrt_mul (div_nonneg (D0 m).le (S0 m).le)]
    congr 1
    have := (S0 m).ne'
    have := (n0 m).ne'
    field_simp
  let err : ∀ m, (Pt K (b m) → Z m) → ℝ := fun m x => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x
  have mE : ∀ m, Measurable (err m) := fun m => by
    have := h.prob m
    exact (measurable_Rhat.comp (h.meas m)).sub (measurable_Rbar_gen (by have := h.two m; omega) (h.meas m))
  let G : ∀ m, Set (Pt K (b m) → Z m) := fun m =>
    {x | |err m x| ≤ t * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m))}
  let B : ℝ → ∀ m, Set (Pt K (b m) → Z m) := fun s m => {x | s * D m < |Dhat (lossTable (ℓ m) x) - D m|}
  have goal : ∀ m, usualCover K (b m) (ℓ m) (P m) t = (sampleLaw K (b m) (P m)).real (G m) := fun m => rfl
  have cdf : ∀ u : ℝ, Tendsto (fun m => (sampleLaw K (b m) (P m)).real {x | err m x ≤ u * σ m}) atTop (𝓝 (Phi u)) :=
    h.normal
  have cB : ∀ s : ℝ, 0 < s → Tendsto (fun m => (sampleLaw K (b m) (P m)).real (B s m)) atTop (𝓝 0) := h.consistent
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  ·
    set η := (2 * Phi t₀ - 1 - a) with hη
    have η0 : 0 < η := by linarith
    obtain ⟨u, h1, hu0, hu1⟩ := (((Phi_continuous.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Iio t₀))).eventually
      (lt_mem_nhds (by linarith : Phi t₀ - η / 8 < Phi t₀)) |>.and (Ioo_mem_nhdsLT ht₀')).exists
    have hc : Tendsto (fun s : ℝ => t * √(1 - s) * (√v)⁻¹) (𝓝[>] 0) (𝓝 t₀) := by
      have : Continuous fun s : ℝ => t * √(1 - s) * (√v)⁻¹ := by fun_prop
      simpa [ht₀, div_eq_mul_inv] using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨s, h3, hs0, hs1⟩ := ((hc.eventually (lt_mem_nhds hu1)).and (Ioo_mem_nhdsGT one_pos)).exists
    have hneg : Phi (-u) = 1 - Phi u := Phi_neg u
    have e1 := (cdf u).eventually (lt_mem_nhds (by linarith : Phi u - η / 8 < Phi u))
    have e2 := (cdf (-u)).eventually (gt_mem_nhds (by linarith : Phi (-u) < Phi (-u) + η / 8))
    have e3 := (cB s hs0).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))
    filter_upwards [e1, e2, e3, (hr.const_mul (t * √(1 - s))).eventually (lt_mem_nhds h3)] with m a1 a2 a3 a4
    have := h.prob m
    rw [goal]
    have step : ∀ x, |err m x| ≤ u * σ m → x ∉ B s m → x ∈ G m := fun x hx hB => by
      have b1 : (1 - s) * D m ≤ Dhat (lossTable (ℓ m) x) := by
        have hB' : ¬ s * D m < |Dhat (lossTable (ℓ m) x) - D m| := hB
        have := (abs_le.1 (not_lt.1 hB')).1; linarith
      show |err m x| ≤ t * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m))
      calc |err m x| ≤ u * σ m := hx
        _ ≤ t * √(1 - s) * r m * σ m := mul_le_mul_of_nonneg_right a4.le (σ0 m).le
        _ = t * (√(1 - s) * √(D m / ((K : ℝ) * b m))) := by rw [hrσ]; ring
        _ = t * √((1 - s) * D m / ((K : ℝ) * b m)) := by
          rw [← Real.sqrt_mul (by linarith), ← mul_div_assoc]
        _ ≤ t * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right b1 (n0 m).le)) ht.le
    have sub : {x | err m x ≤ u * σ m} ⊆ (G m ∪ B s m) ∪ {x | err m x ≤ -u * σ m} := fun x hx => by
      by_contra hno
      have hx' : err m x ≤ u * σ m := hx
      have n1 : x ∉ G m := fun hh => hno (Or.inl (Or.inl hh))
      have n2 : x ∉ B s m := fun hh => hno (Or.inl (Or.inr hh))
      have n3 : ¬ err m x ≤ -u * σ m := fun hh => hno (Or.inr hh)
      refine n1 (step x (abs_le.2 ⟨?_, hx'⟩) n2)
      have := not_le.1 n3
      rw [neg_mul] at this
      exact this.le
    have u1 := (measureReal_mono (μ := sampleLaw K (b m) (P m)) sub).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    linarith
  ·
    set η := (a - (2 * Phi t₀ - 1)) with hη
    have η0 : 0 < η := by linarith
    obtain ⟨u, h1, hu1⟩ := (((Phi_continuous.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Ioi t₀))).eventually
      (gt_mem_nhds (by linarith : Phi t₀ < Phi t₀ + η / 8)) |>.and self_mem_nhdsWithin).exists
    have hu1' : t₀ < u := hu1
    have hu0 : 0 < u := ht₀'.trans hu1'
    have hc : Tendsto (fun s : ℝ => t * √(1 + s) * (√v)⁻¹) (𝓝[>] 0) (𝓝 t₀) := by
      have : Continuous fun s : ℝ => t * √(1 + s) * (√v)⁻¹ := by fun_prop
      simpa [ht₀, div_eq_mul_inv] using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨s, h3, hs0, hs1⟩ := ((hc.eventually (gt_mem_nhds hu1')).and (Ioo_mem_nhdsGT one_pos)).exists
    have hneg : Phi (-u) = 1 - Phi u := Phi_neg u
    have e1 := (cdf u).eventually (gt_mem_nhds (by linarith : Phi u < Phi u + η / 8))
    have e2 := (cdf (-u)).eventually (lt_mem_nhds (by linarith : Phi (-u) - η / 8 < Phi (-u)))
    have e3 := (cB s hs0).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))
    filter_upwards [e1, e2, e3, (hr.const_mul (t * √(1 + s))).eventually (gt_mem_nhds h3)] with m a1 a2 a3 a4
    have := h.prob m
    rw [goal]
    have step : ∀ x, x ∈ G m → x ∉ B s m → |err m x| < u * σ m := fun x hx hB => by
      have b1 : Dhat (lossTable (ℓ m) x) ≤ (1 + s) * D m := by
        have hB' : ¬ s * D m < |Dhat (lossTable (ℓ m) x) - D m| := hB
        have := (abs_le.1 (not_lt.1 hB')).2; linarith
      have hx' : |err m x| ≤ t * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m)) := hx
      calc |err m x| ≤ t * √(Dhat (lossTable (ℓ m) x) / ((K : ℝ) * b m)) := hx'
        _ ≤ t * √((1 + s) * D m / ((K : ℝ) * b m)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right b1 (n0 m).le)) ht.le
        _ = t * (√(1 + s) * √(D m / ((K : ℝ) * b m))) := by
          rw [← Real.sqrt_mul (by linarith), ← mul_div_assoc]
        _ = t * √(1 + s) * r m * σ m := by rw [hrσ]; ring
        _ < u * σ m := mul_lt_mul_of_pos_right a4 (σ0 m)
    have mm : MeasurableSet {x | err m x ≤ -u * σ m} := measurableSet_le (mE m) measurable_const
    have hsub : {x | err m x ≤ -u * σ m} ⊆ {x | err m x ≤ u * σ m} := fun x (hx : err m x ≤ -u * σ m) => by
      have := mul_pos hu0 (σ0 m)
      show err m x ≤ u * σ m
      linarith [neg_mul u (σ m)]
    have sub : G m ⊆ ({x | err m x ≤ u * σ m} \ {x | err m x ≤ -u * σ m}) ∪ B s m := fun x hx => by
      by_cases hB : x ∈ B s m
      · exact Or.inr hB
      · have h5 := abs_lt.1 (step x hx hB)
        refine Or.inl ⟨h5.2.le, fun h6 => ?_⟩
        have h7 : err m x ≤ -u * σ m := h6
        rw [neg_mul] at h7
        linarith [h5.1]
    have u1 := (measureReal_mono (μ := sampleLaw K (b m) (P m)) sub).trans (measureReal_union_le _ _)
    rw [measureReal_sdiff hsub mm] at u1
    linarith

lemma tendsto_of_near {f η : ℕ → ℝ} {a : ℝ} (h : ∀ m, |f m - a| ≤ η m) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) := by
  have := squeeze_zero_norm (f := fun m => f m - a) h hη
  simpa using this.add_const a

lemma inClass_of_close {K : ℕ} (hK : 1 ≤ K) {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)} (prob : ∀ m, IsProbabilityMeasure (P m))
    (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m)
    (meas : ∀ m, Measurable (lossTable (K := K) (b := b m) (ℓ m)))
    (sq : ∀ m (p : Pt K (b m)), MemLp (fun x => lossTable (ℓ m) x p) 2 (sampleLaw K (b m) (P m)))
    {c : ℝ} (hc : 0 ≤ c) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (η1 : ∀ m, η m ≤ 1 / 4)
    (hD : ∀ m, |Dn K (b m) (ℓ m) (P m) - 1| ≤ η m) (hC : ∀ m, |Cn K (b m) (ℓ m) (P m) - c| ≤ η m)
    (err : ∀ m, TVLe ((sampleLaw K (b m) (P m)).map
        fun x => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x)
      (gaussianReal 0 (Real.toNNReal ((1 + c) / ((K : ℝ) * b m)))) (η m))
    (dh : ∀ m (s : ℝ), (sampleLaw K (b m) (P m)).real
      {x | s < |Dhat (lossTable (ℓ m) x) - 1|} ≤ K * chiTail (b m) (s - η m) + η m) :
    InClass K b ℓ P := by
  have pD : ∀ m, 0 < Dn K (b m) (ℓ m) (P m) := fun m => by
    have := (abs_le.1 (hD m)).1; have := η1 m; linarith
  have pS : ∀ m, 0 < Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m) := fun m => by
    have := (abs_le.1 (hD m)).1; have := (abs_le.1 (hC m)).1; have := η1 m; linarith
  refine ⟨prob, size, two, meas, sq, pD, pS, fun s hs => ?_, fun t => ?_⟩
  · have T : Tendsto (fun m => (K : ℝ) * chiTail (b m) (s / 2) + η m) atTop (𝓝 0) := by
      simpa using (((chiTail_tendsto (half_pos hs)).comp size).const_mul (K : ℝ)).add hη
    refine squeeze_zero' (Eventually.of_forall fun m => measureReal_nonneg) ?_ T
    filter_upwards [hη.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < s / 8))] with m hm
    have := prob m
    have h1 := hD m
    have h2 := η1 m
    have h3 := dh m (5 * s / 8)
    have hsub : {x : Pt K (b m) → Z m | s * Dn K (b m) (ℓ m) (P m)
          < |Dhat (lossTable (ℓ m) x) - Dn K (b m) (ℓ m) (P m)|}
        ⊆ {x : Pt K (b m) → Z m | 5 * s / 8 < |Dhat (lossTable (ℓ m) x) - 1|} := fun x hx => by
      have hx' : s * Dn K (b m) (ℓ m) (P m) < |Dhat (lossTable (ℓ m) x) - Dn K (b m) (ℓ m) (P m)| := hx
      have h4 := abs_sub_le (Dhat (lossTable (ℓ m) x)) 1 (Dn K (b m) (ℓ m) (P m))
      rw [abs_sub_comm 1 (Dn K (b m) (ℓ m) (P m))] at h4
      have h5 : s * (3 / 4) ≤ s * Dn K (b m) (ℓ m) (P m) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h1).1]) hs.le
      show 5 * s / 8 < |Dhat (lossTable (ℓ m) x) - 1|
      linarith
    have h6 : (K : ℝ) * chiTail (b m) (5 * s / 8 - η m) ≤ K * chiTail (b m) (s / 2) :=
      mul_le_mul_of_nonneg_left (chiTail_anti (by linarith)) (Nat.cast_nonneg _)
    have h7 := measureReal_mono (μ := sampleLaw K (b m) (P m)) hsub
    linarith
  · have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h1c : 0 < 1 + c := by linarith
    have tS := (tendsto_of_near hD hη).add (tendsto_of_near hC hη)
    have T : Tendsto (fun m => Phi (t * √((Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)) / (1 + c)))) atTop
        (𝓝 (Phi t)) := by
      have h := ((Real.continuous_sqrt.tendsto _).comp (tS.div_const (1 + c))).const_mul t
      rw [div_self h1c.ne', Real.sqrt_one, mul_one] at h
      exact (Phi_continuous.tendsto t).comp h
    have E : Tendsto (fun m => (sampleLaw K (b m) (P m)).real
        {x | Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x
          ≤ t * √((Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)) / ((K : ℝ) * b m))}
        - Phi (t * √((Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)) / (1 + c)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) hη
      have := prob m
      have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := two m; omega : 0 < b m)
      have hn : (0 : ℝ) < (K : ℝ) * b m := mul_pos hK' hb'
      have hv : 0 < (1 + c) / ((K : ℝ) * b m) := div_pos h1c hn
      set S := Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m) with hS
      have mE : Measurable fun x : Pt K (b m) → Z m => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x :=
        (measurable_Rhat.comp (meas m)).sub (measurable_Rbar_gen (by have := two m; omega) (meas m))
      have h := err m (Iic (t * √(S / ((K : ℝ) * b m)))) measurableSet_Iic
      rw [map_measureReal_apply mE measurableSet_Iic] at h
      have g := gauss_Iic_scale (v := Real.toNNReal ((1 + c) / ((K : ℝ) * b m))) (by simpa using hv)
        (t * √(S / (1 + c)))
      rw [Real.coe_toNNReal _ hv.le, mul_assoc, ← Real.sqrt_mul (div_nonneg (pS m).le h1c.le),
        show S / (1 + c) * ((1 + c) / ((K : ℝ) * b m)) = S / ((K : ℝ) * b m) by field_simp] at g
      rw [g] at h
      exact h
    simpa using E.add T

theorem ridge_sequences {K : ℕ} (hK : 2 ≤ K) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) :
    ∃ (d : ℕ → ℕ) (P₀ P₁ : ∀ m, Measure (ℝ × (Option (Fin (d m)) → ℝ))),
      (∀ m, IsGaussian (P₀ m)) ∧ (∀ m, IsGaussian (P₁ m)) ∧
      InClass K (fun m => m + 2) (fun m => sqRidge (Option (Fin (d m))) (lam (m + 2))) P₀ ∧
      InClass K (fun m => m + 2) (fun m => sqRidge (Option (Fin (d m))) (lam (m + 2))) P₁ ∧
      Tendsto (fun m => Dn K (m + 2) (sqRidge _ (lam (m + 2))) (P₀ m)) atTop (𝓝 1) ∧
      Tendsto (fun m => Dn K (m + 2) (sqRidge _ (lam (m + 2))) (P₁ m)) atTop (𝓝 1) ∧
      Tendsto (fun m => Cn K (m + 2) (sqRidge _ (lam (m + 2))) (P₀ m)) atTop (𝓝 0) ∧
      Tendsto (fun m => Cn K (m + 2) (sqRidge _ (lam (m + 2))) (P₁ m)) atTop (𝓝 1) ∧
      (∀ m : ℕ, TVLe (tableLaw K (m + 2) (sqRidge _ (lam (m + 2))) (P₁ m)) (tableLaw K (m + 2) (sqRidge _ (lam (m + 2))) (P₀ m))
        (1 / ((m : ℝ) + 4))) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun m => usualCover K (m + 2) (sqRidge _ (lam (m + 2))) (P₀ m) t) atTop (𝓝 (2 * Phi t - 1)) ∧
        Tendsto (fun m => usualCover K (m + 2) (sqRidge _ (lam (m + 2))) (P₁ m) t) atTop (𝓝 (2 * Phi (t / √2) - 1))) ∧
      ∀ (α : ℝ) (m : ℕ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
        ∀ C : Set (((Pt K (m + 2) → ℝ) × 𝒰) × ℝ), MeasurableSet C →
          1 - α ≤ coverage K (m + 2) (sqRidge _ (lam (m + 2))) (P₁ m) ν C →
          ENNReal.ofReal (priceWidth ((K : ℝ) * (m + 2 : ℕ)) α (1 / ((m : ℝ) + 4)) 1 1)
            ≤ meanWidth K (m + 2) (sqRidge _ (lam (m + 2))) (P₀ m) ν C := by
  set η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4) with hη
  have η0 : ∀ m, 0 < η m := fun m => by simp only [hη]; positivity
  have η1 : ∀ m, η m ≤ 1 / 4 := fun m =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have lim : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun m => (η0 m).le)
      (fun m => one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have size : Tendsto (fun m : ℕ => m + 2) atTop atTop := tendsto_add_atTop_nat 2
  choose d P₀ P₁ H using fun m : ℕ => sq_pair (K := K) (b := m + 2) hK (by omega) (hl (m + 2) (by omega)) (η0 m)
  have p0 : ∀ m, IsProbabilityMeasure (P₀ m) := fun m => by have := (H m).gauss₀; infer_instance
  have p1 : ∀ m, IsProbabilityMeasure (P₁ m) := fun m => by have := (H m).gauss₁; infer_instance
  have mT : ∀ m, Measurable (lossTable (K := K) (b := m + 2) (sqRidge (Option (Fin (d m))) (lam (m + 2)))) := fun m =>
    measurable_sq_table (hl (m + 2) (by omega))
  have c0 : InClass K (fun m => m + 2) (fun m => sqRidge (Option (Fin (d m))) (lam (m + 2))) P₀ :=
    inClass_of_close (by omega) p0 size (fun m => by omega) mT (fun m => (H m).sq₀) (c := 0) le_rfl lim η1
      (fun m => (H m).D₀) (fun m => by rw [sub_zero]; exact (H m).C₀)
      (fun m => by rw [add_zero]; exact (H m).err₀) (fun m => (H m).dhat₀)
  have c1 : InClass K (fun m => m + 2) (fun m => sqRidge (Option (Fin (d m))) (lam (m + 2))) P₁ :=
    inClass_of_close (by omega) p1 size (fun m => by omega) mT (fun m => (H m).sq₁) (c := 1) zero_le_one lim η1
      (fun m => (H m).D₁) (fun m => (H m).C₁)
      (fun m => by rw [one_add_one_eq_two]; exact (H m).err₁) (fun m => (H m).dhat₁)
  have tD0 := tendsto_of_near (fun m => (H m).D₀) lim
  have tD1 := tendsto_of_near (fun m => (H m).D₁) lim
  have tC0 : Tendsto (fun m => Cn K (m + 2) (sqRidge (Option (Fin (d m))) (lam (m + 2))) (P₀ m)) atTop (𝓝 0) :=
    tendsto_of_near (fun m => by rw [sub_zero]; exact (H m).C₀) lim
  have tC1 := tendsto_of_near (fun m => (H m).C₁) lim
  refine ⟨d, P₀, P₁, fun m => (H m).gauss₀, fun m => (H m).gauss₁, c0, c1, tD0, tD1, tC0, tC1,
    fun m => (H m).table, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · have v := (tD0.add tC0).div tD0 one_ne_zero
    rw [add_zero, div_one] at v
    simpa using usual_tendsto (by omega) c0 one_pos v ht
  · have v := (tD1.add tC1).div tD1 one_ne_zero
    rw [one_add_one_eq_two, div_one] at v
    exact usual_tendsto (by omega) c1 two_pos v ht
  · intro α m 𝒰 m𝒰 ν hν C hC hcov
    have := p0 m
    have := p1 m
    have hn : (0 : ℝ) < (K : ℝ) * (m + 2 : ℕ) := by
      have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    refine corollary2_width (sqRidge _ (lam (m + 2))) (P₀ m) (P₁ m) (mT m) (measurable_Rbar_gen (by omega) (mT m))
      (by norm_num) one_pos hn (H m).table ?_ ν hC hcov
    rw [one_add_one_eq_two, mul_one]
    exact (H m).hard

/-- Asymptotic validity on the subclass "ridge regression with penalty `lam b` at fold size `b`,
squared loss, Gaussian data": for every sequence of problems in it the lower limit of the
coverage is at least `1-α`. Fold size, feature index set and population may vary with `m`. -/
def TableOnly.ValidRidge {K : ℕ} (M : TableOnly K) (lam : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (_ : ∀ m, DecidableEq (ι m))
    (P : ∀ m, Measure (ℝ × (ι m → ℝ))), (∀ m, IsGaussian (P m)) →
    InClass K b (fun m => sqRidge (ι m) (lam (b m))) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverage K (b m) (sqRidge (ι m) (lam (b m))) (P m) (M.law (b m)) (M.region (b m))

/-- For every sequence of problems in the ridge subclass, the upper limit of expected width
divided by the textbook width `2z_{α/2}√(D_n/n)` is at most `Λ`. -/
def TableOnly.CostLeRidge {K : ℕ} (M : TableOnly K) (lam : ℕ → ℝ) (α Λ : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (_ : ∀ m, DecidableEq (ι m))
    (P : ∀ m, Measure (ℝ × (ι m → ℝ))), (∀ m, IsGaussian (P m)) →
    InClass K b (fun m => sqRidge (ι m) (lam (b m))) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (sqRidge (ι m) (lam (b m))) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((Λ + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (sqRidge (ι m) (lam (b m))) (P m)))

lemma TableOnly.Valid.ridge {K : ℕ} {M : TableOnly K} {α : ℝ} (h : M.Valid α) (lam : ℕ → ℝ) : M.ValidRidge lam α :=
  fun b ι _ _ P _ hc => h b (fun m => ℝ × (ι m → ℝ)) (fun _ => inferInstance) (fun m => sqRidge (ι m) (lam (b m))) P hc

lemma TableOnly.CostLe.ridge {K : ℕ} {M : TableOnly K} {α Λ : ℝ} (h : M.CostLe α Λ) (lam : ℕ → ℝ) :
    M.CostLeRidge lam α Λ :=
  fun b ι _ _ P _ hc => h b (fun m => ℝ × (ι m → ℝ)) (fun _ => inferInstance) (fun m => sqRidge (ι m) (lam (b m))) P hc

lemma plainWidth_sqrt {n α D : ℝ} (hD : 0 ≤ D) : plainWidth n α D = √D * plainWidth n α 1 := by
  unfold plainWidth
  rw [show D / n = D * (1 / n) by ring, Real.sqrt_mul hD]
  ring

theorem ridge_class_lower {K : ℕ} (hK : 2 ≤ K) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (M : TableOnly K) {Λ : ℝ} (hV : M.ValidRidge lam α) (hC : M.CostLeRidge lam α Λ) : √2 ≤ Λ := by
  by_contra hlt
  have hlt' : Λ < √2 := not_le.1 hlt
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  set g := min ((√2 - Λ) / 4) (√2 / 2) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  have hg1 : g ≤ (√2 - Λ) / 4 := min_le_left _ _
  have hg2 : g ≤ √2 / 2 := min_le_right _ _
  obtain ⟨ε, cs, hε, hε1, hcs₀, hcs, hratio⟩ := ratio_approach (μ := 1) one_pos hα hα1 hg0
  rw [one_add_one_eq_two] at hratio
  obtain ⟨d, P₀, P₁, G0, G1, c0, c1, tD0, -, -, -, -, -, W⟩ := ridge_sequences hK hl
  have ev1 := hV _ _ (fun _ => inferInstance) (fun _ => inferInstance) P₁ G1 c1 ε hε
  have ev2 := hC _ _ (fun _ => inferInstance) (fun _ => inferInstance) P₀ G0 c0 g hg0
  have ev3 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 4) < ε / 2 :=
    (squeeze_zero (fun m : ℕ => by positivity)
      (fun m : ℕ => one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
      tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds (by linarith))
  have ev4 : ∀ᶠ m : ℕ in atTop, (Λ + g) * √(Dn K (m + 2) (sqRidge (Option (Fin (d m))) (lam (m + 2))) (P₀ m)) < √2 - g := by
    have h := ((Real.continuous_sqrt.tendsto _).comp tD0).const_mul (Λ + g)
    rw [Real.sqrt_one, mul_one] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, a1, a2, a3, a4⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn : (0 : ℝ) < (K : ℝ) * (m + 2 : ℕ) := by positivity
  have hm : 0 < 1 / ((m : ℝ) + 4) := by positivity
  have low := W (α + ε) m (M.seed (m + 2)) (M.mSeed _) (M.law (m + 2)) (M.probLaw _) (M.region (m + 2)) (M.meas _)
    (by linarith)
  have up := low.trans a2
  have hW := plainWidth_pos (α := α) hn one_pos hα hα1
  have b1 := hratio _ 1 hn one_pos
  have b2 : priceWidth ((K : ℝ) * (m + 2 : ℕ)) α ε cs 1
      ≤ priceWidth ((K : ℝ) * (m + 2 : ℕ)) (α + ε) (1 / ((m : ℝ) + 4)) 1 1 := by
    unfold priceWidth
    have hq : zq (α / 2 + ε) ≤ zq ((α + ε) / 2 + 1 / ((m : ℝ) + 4)) :=
      (zq_strictAnti (by linarith) (by linarith : (α + ε) / 2 + 1 / ((m : ℝ) + 4) < α / 2 + ε)
        (by linarith)).le
    have hq0 : 0 < zq (α / 2 + ε) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    refine mul_le_mul (mul_le_mul_of_nonneg_left hq two_pos.le) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  have b3 : 0 < (√2 - g) * plainWidth ((K : ℝ) * (m + 2 : ℕ)) α 1 := mul_pos (by linarith) hW
  have b4 := mul_lt_mul_of_pos_right a4 hW
  rw [plainWidth_sqrt (c0.posD m).le, ← mul_assoc] at up
  rcases ENNReal.ofReal_le_ofReal_iff'.1 up with h6 | h6 <;> linarith

lemma muLim_two : muLim 2 = 1 := by unfold muLim; norm_num
lemma muLim_three : muLim 3 = 1 := by unfold muLim; norm_num

theorem ridge_class_price {K : ℕ} (hK : 2 ≤ K) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ((widened K α).ValidRidge lam α ∧ (widened K α).CostLeRidge lam α √(1 + muLim K)) ∧
    ∀ (M : TableOnly K) (Λ : ℝ), M.ValidRidge lam α → M.CostLeRidge lam α Λ → √2 ≤ Λ :=
  ⟨⟨(widened_valid hK hα hα1).ridge lam, (widened_cost hK hα hα1).ridge lam⟩,
    fun M _ hV hC => ridge_class_lower hK hl hα hα1 M hV hC⟩

theorem ridge_class_exact {K : ℕ} (hK : K = 2 ∨ K = 3) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {Λ : ℝ | ∃ M : TableOnly K, M.ValidRidge lam α ∧ M.CostLeRidge lam α Λ} √2 := by
  have hK2 : 2 ≤ K := by omega
  have e : √(1 + muLim K) = √2 := by
    rcases hK with rfl | rfl
    · rw [muLim_two, one_add_one_eq_two]
    · rw [muLim_three, one_add_one_eq_two]
  have h := ridge_class_price hK2 hl hα hα1
  rw [e] at h
  exact ⟨⟨_, h.1.1, h.1.2⟩, fun Λ ⟨M, hV, hC⟩ => h.2 M Λ hV hC⟩

theorem ridge_usual_worst {K : ℕ} (hK : K = 2 ∨ K = 3) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (_ : ∀ m, DecidableEq (ι m))
      (P : ∀ m, Measure (ℝ × (ι m → ℝ))), InClass K b (fun m => sqRidge (ι m) (lam (b m))) P →
      ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
        2 * Phi (zq (α / 2) / √2) - 1 - η ≤ usualCover K (b m) (sqRidge (ι m) (lam (b m))) (P m) (zq (α / 2))) ∧
    ∃ (d : ℕ → ℕ) (P : ∀ m, Measure (ℝ × (Option (Fin (d m)) → ℝ))), (∀ m, IsGaussian (P m)) ∧
      InClass K (fun m => m + 2) (fun m => sqRidge (Option (Fin (d m))) (lam (m + 2))) P ∧
      Tendsto (fun m => usualCover K (m + 2) (sqRidge _ (lam (m + 2))) (P m) (zq (α / 2))) atTop
        (𝓝 (2 * Phi (zq (α / 2) / √2) - 1)) := by
  have hK2 : 2 ≤ K := by omega
  have e : √(1 + muLim K) = √2 := by
    rcases hK with rfl | rfl
    · rw [muLim_two, one_add_one_eq_two]
    · rw [muLim_three, one_add_one_eq_two]
  constructor
  · intro b ι _ _ P hc η hη
    have h := (usual_worst hK2 hα hα1).1 b (fun m => ℝ × (ι m → ℝ)) (fun _ => inferInstance)
      (fun m => sqRidge (ι m) (lam (b m))) P hc η hη
    rwa [e] at h
  · obtain ⟨d, P₀, P₁, -, G1, -, c1, -, -, -, -, -, U, -⟩ := ridge_sequences hK2 hl
    exact ⟨d, P₁, G1, c1, (U _ (zq_pos_iff.2 ⟨by linarith, by linarith⟩)).2⟩

end PriceOfTable
