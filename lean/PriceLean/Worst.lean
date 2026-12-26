import PriceLean.BlindClass
import PriceLean.Silent
/-! # The worst asymptotic coverage of the textbook interval -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

theorem usual_lower_abs {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {b : ℕ → ℕ}
    (hb : ∀ m, 1 ≤ b m) (size : Tendsto b atTop atTop) {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {μ : ∀ m, Measure (Ω m)} (prob : ∀ m, IsProbabilityMeasure (μ m)) {T : ∀ m, Ω m → Pt K (b m) → ℝ}
    {R : ∀ m, Ω m → ℝ} {D S : ℕ → ℝ} (cap : ∀ m, S m ≤ (1 + mu K (b m)) * D m)
    (consistent : ∀ s : ℝ, 0 < s →
      Tendsto (fun m => (μ m).real {x | s * D m < |Dhat (T m x) - D m|}) atTop (𝓝 0))
    (normal : ∀ t : ℝ, Tendsto (fun m => (μ m).real
      {x | Rhat (T m x) - R m x ≤ t * √(S m / ((K : ℝ) * b m))}) atTop (𝓝 (Phi t))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, 2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1 - η
      ≤ (μ m).real {x | |Rhat (T m x) - R m x| ≤ zq (α / 2) * √(Dhat (T m x) / ((K : ℝ) * b m))} := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hμ := muLim_pos hK
  have hL : 0 < √(1 + muLim K) := Real.sqrt_pos.2 (by linarith)
  set t₀ := zq (α / 2) / √(1 + muLim K) with ht₀
  have ht₀' : 0 < t₀ := div_pos hz hL
  obtain ⟨t, h1, ht0, ht1⟩ := (((Phi_continuous.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Iio t₀))).eventually
    (lt_mem_nhds (by linarith : Phi t₀ - η / 8 < Phi t₀)) |>.and (Ioo_mem_nhdsLT ht₀')).exists
  have h2 : t * √(1 + muLim K) < zq (α / 2) := by rwa [ht₀, lt_div_iff₀ hL] at ht1
  have hc : Tendsto (fun s : ℝ => zq (α / 2) * √(1 - s)) (𝓝[>] 0) (𝓝 (zq (α / 2))) := by
    have : Continuous fun s : ℝ => zq (α / 2) * √(1 - s) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨s, h3, hs0, hs1⟩ := ((hc.eventually (lt_mem_nhds h2)).and (Ioo_mem_nhdsGT one_pos)).exists
  have lim : Tendsto (fun m => t * √(1 + mu K (b m))) atTop (𝓝 (t * √(1 + muLim K))) :=
    ((Real.continuous_sqrt.tendsto _).comp (((mu_tendsto hK).comp size).const_add 1)).const_mul t
  have hneg : Phi (-t) = 1 - Phi t := Phi_neg t
  have e1 := (normal t).eventually (lt_mem_nhds (by linarith : Phi t - η / 8 < Phi t))
  have e2 := (normal (-t)).eventually (gt_mem_nhds (by linarith : Phi (-t) < Phi (-t) + η / 8))
  have e3 := (consistent s hs0).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))
  filter_upwards [e1, e2, e3, lim.eventually (gt_mem_nhds h3)] with m a1 a2 a3 a4
  have := prob m
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b m := by exact_mod_cast hb m
  have hn : (0 : ℝ) < (K : ℝ) * b m := by positivity
  have hμb := mu_pos hK (hb m)
  set n := (K : ℝ) * b m with hn'
  set σ := √(S m / n) with hσ
  let err : Ω m → ℝ := fun x => Rhat (T m x) - R m x
  let G : Set (Ω m) := {x | |err x| ≤ zq (α / 2) * √(Dhat (T m x) / n)}
  let B : Set (Ω m) := {x | s * D m < |Dhat (T m x) - D m|}
  have step : ∀ x, |err x| ≤ t * σ → ¬ s * D m < |Dhat (T m x) - D m| → x ∈ G := fun x hx hB => by
    have b1 : (1 - s) * D m ≤ Dhat (T m x) := by
      have := (abs_le.1 (not_lt.1 hB)).1; linarith
    have b2 : σ ≤ √(1 + mu K (b m)) * √(D m / n) := by
      rw [hσ, ← Real.sqrt_mul (by linarith)]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (cap m) hn.le
    have b3 : √(1 - s) * √(D m / n) ≤ √(Dhat (T m x) / n) := by
      rw [← Real.sqrt_mul (by linarith), ← mul_div_assoc]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right b1 hn.le)
    calc |err x| ≤ t * σ := hx
      _ ≤ t * (√(1 + mu K (b m)) * √(D m / n)) := mul_le_mul_of_nonneg_left b2 ht0.le
      _ = (t * √(1 + mu K (b m))) * √(D m / n) := by ring
      _ ≤ (zq (α / 2) * √(1 - s)) * √(D m / n) := mul_le_mul_of_nonneg_right a4.le (Real.sqrt_nonneg _)
      _ = zq (α / 2) * (√(1 - s) * √(D m / n)) := by ring
      _ ≤ zq (α / 2) * √(Dhat (T m x) / n) := mul_le_mul_of_nonneg_left b3 hz.le
  have sub : {x | err x ≤ t * σ} ⊆ (G ∪ B) ∪ {x | err x ≤ -t * σ} := fun x hx => by
    by_contra hno
    have hx' : err x ≤ t * σ := hx
    have n1 : x ∉ G := fun hh => hno (Or.inl (Or.inl hh))
    have n2 : ¬ s * D m < |Dhat (T m x) - D m| := fun hh => hno (Or.inl (Or.inr hh))
    have n3 : ¬ err x ≤ -t * σ := fun hh => hno (Or.inr hh)
    refine n1 (step x (abs_le.2 ⟨?_, hx'⟩) n2)
    have := not_le.1 n3
    rw [neg_mul] at this
    exact this.le
  have u1 : (μ m).real {x | err x ≤ t * σ} ≤ (μ m).real G + (μ m).real B + (μ m).real {x | err x ≤ -t * σ} :=
    (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
  have b1 : Phi t - η / 8 < (μ m).real {x | err x ≤ t * σ} := a1
  have b2 : (μ m).real {x | err x ≤ -t * σ} < Phi (-t) + η / 8 := a2
  have b3 : (μ m).real B < η / 8 := a3
  show 2 * Phi t₀ - 1 - η ≤ (μ m).real G
  have h1' : Phi t₀ - η / 8 < Phi t := h1
  linarith

theorem usual_hard_pair {K : ℕ} (hK : 2 ≤ K) :
    ∃ (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m)) (P₀ P₁ : ∀ m, Measure (Z m)),
      InClass K (fun m => m + 2) ℓ P₀ ∧ InClass K (fun m => m + 2) ℓ P₁ ∧
      (∀ m, Dn K (m + 2) (ℓ m) (P₀ m) = 1) ∧ (∀ m, Dn K (m + 2) (ℓ m) (P₁ m) = 1) ∧
      (∀ m, Cn K (m + 2) (ℓ m) (P₀ m) = 0) ∧
      (∀ m, TVLe (tableLaw K (m + 2) (ℓ m) (P₀ m)) (tableLaw K (m + 2) (ℓ m) (P₁ m)) (1 / ((m : ℝ) + 1))) ∧
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun m => usualCover K (m + 2) (ℓ m) (P₀ m) t) atTop (𝓝 (2 * Phi t - 1)) ∧
        Tendsto (fun m => usualCover K (m + 2) (ℓ m) (P₁ m) t) atTop
          (𝓝 (2 * Phi (t / √(1 + muLim K)) - 1)) := by
  have hμ := muLim_pos hK
  have hε : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hε1 : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have size : Tendsto (fun m : ℕ => m + 2) atTop atTop := tendsto_add_atTop_nat 2
  -- c*_m = μ_K (1 - 1/(m+1)) ↑ μ_K
  set cs : ℕ → ℝ := fun m => muLim K * (1 - 1 / ((m : ℝ) + 1)) with hcs
  have h0 : ∀ m, 0 ≤ cs m := fun m => mul_nonneg hμ.le (by linarith [hε1 m])
  have h1 : ∀ m, cs m < muLim K := fun m => by
    have := mul_pos hμ (hε m); simp only [hcs]; linarith
  have hlim : Tendsto cs atTop (𝓝 (muLim K)) := by
    have := (lim.const_sub 1).const_mul (muLim K)
    simpa [hcs] using this
  choose Z mZ ℓ hℓ H using fun m : ℕ =>
    price_of_table_only (K := K) (b := m + 2) hK (by omega) (hε m)
  choose P hP HP using fun m : ℕ => H m 0 (cs m) 1 (by norm_num) le_rfl (h0 m)
    ((h1 m).trans_le (muLim_le_mu hK (by omega))) one_pos
  have i0 : ∀ m, (0 : ℝ) ∈ Icc 0 (cs m) := fun m => ⟨le_rfl, h0 m⟩
  have i1 : ∀ m, cs m ∈ Icc 0 (cs m) := fun m => ⟨h0 m, le_rfl⟩
  have mem : ∀ c : ℕ → ℝ, (∀ m, c m ∈ Icc 0 (cs m)) →
      InClass K (fun m => m + 2) ℓ (fun m => P m (c m) 0) := fun c hc => by
    refine inClass_of_near (by omega) (fun m => hP m (c m) 0) size (fun m => by omega) hℓ (c := c)
      (fun m => by linarith [(hc m).1]) lim (fun m => ((HP m 0).1 _ (hc m)).1)
      (fun m => ((HP m 0).1 _ (hc m)).2.1)
      (fun m => by have := ((HP m 0).1 _ (hc m)).2.2.1; rwa [mul_one] at this) (fun m => ?_)
      (fun m s => (HP m 0).2.2.2.2.2.2.1 _ (hc m) s)
    have := hP m (c m) 0
    exact err_near (hℓ m) ((HP m 0).1 _ (hc m)).1.target ((HP m 0).2.2.1 _ (hc m))
  have near : ∀ c : ℕ → ℝ, (∀ m, c m ∈ Icc 0 (cs m)) → ∀ (t c' : ℝ), 0 ≤ t → 0 ≤ c' →
      Tendsto c atTop (𝓝 c') → Tendsto (fun m => usualCover K (m + 2) (ℓ m) (P m (c m) 0) t) atTop
        (𝓝 (2 * Phi (t / √(1 + c')) - 1)) := fun c hc t c' ht hc' hcl => by
    have T1 : Tendsto (fun m => t / √(1 + c m)) atTop (𝓝 (t / √(1 + c'))) := by
      refine Tendsto.div tendsto_const_nhds ?_ (Real.sqrt_pos.2 (by linarith)).ne'
      exact (Real.continuous_sqrt.tendsto _).comp (hcl.const_add 1)
    have T2 := tCover_tendsto_seq (K := K) (by omega) size T1 fun m => div_nonneg ht (Real.sqrt_nonneg _)
    have T3 : Tendsto (fun m => usualCover K (m + 2) (ℓ m) (P m (c m) 0) t
        - tCover K (m + 2) (t / √(1 + c m))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => (HP m 0).2.2.2.2.2.2.2 _ (hc m) t) lim
    simpa using T3.add T2
  refine ⟨Z, mZ, ℓ, fun m => P m 0 0, fun m => P m (cs m) 0, mem (fun _ => 0) i0, mem cs i1,
    fun m => ((HP m 0).1 0 (i0 m)).2.1, fun m => ((HP m 0).1 _ (i1 m)).2.1,
    fun m => by have := ((HP m 0).1 0 (i0 m)).2.2.1; rwa [zero_mul] at this,
    fun m => (HP m 0).2.1 0 (i0 m) _ (i1 m), fun t ht => ⟨?_, near cs i1 t _ ht hμ.le hlim⟩⟩
  simpa using near (fun _ => 0) i0 t 0 ht le_rfl tendsto_const_nhds

theorem usual_worst {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
      (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
        2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1 - η ≤ usualCover K (b m) (ℓ m) (P m) (zq (α / 2))) ∧
    ∃ (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m)) (P₀ P₁ : ∀ m, Measure (Z m)),
      InClass K (fun m => m + 2) ℓ P₀ ∧ InClass K (fun m => m + 2) ℓ P₁ ∧
      (∀ m, Dn K (m + 2) (ℓ m) (P₀ m) = 1) ∧ (∀ m, Dn K (m + 2) (ℓ m) (P₁ m) = 1) ∧
      (∀ m, Cn K (m + 2) (ℓ m) (P₀ m) = 0) ∧
      (∀ m, TVLe (tableLaw K (m + 2) (ℓ m) (P₀ m)) (tableLaw K (m + 2) (ℓ m) (P₁ m)) (1 / ((m : ℝ) + 1))) ∧
      Tendsto (fun m => usualCover K (m + 2) (ℓ m) (P₀ m) (zq (α / 2))) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun m => usualCover K (m + 2) (ℓ m) (P₁ m) (zq (α / 2))) atTop
        (𝓝 (2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1)) := by
  constructor
  · intro b Z mZ ℓ P h η hη
    have hb : ∀ m, 1 ≤ b m := fun m => by have := h.two m; omega
    have := h.prob
    refine usual_lower_abs hK hα hα1 hb h.size (μ := fun m => sampleLaw K (b m) (P m))
      (fun m => inferInstance) (T := fun m => lossTable (ℓ m)) (R := fun m => Rbar (ℓ m) (P m))
      (fun m => ?_) h.consistent h.normal hη
    have := (Cn_le_mu hK (hb m) (h.meas m) (h.sq m)).2
    linarith
  · obtain ⟨Z, mZ, ℓ, P₀, P₁, c0, c1, d0, d1, e0, tv, W⟩ := usual_hard_pair hK
    have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
    obtain ⟨w0, w1⟩ := W _ hz.le
    refine ⟨Z, mZ, ℓ, P₀, P₁, c0, c1, d0, d1, e0, tv, ?_, w1⟩
    rwa [hPz, show 2 * (1 - α / 2) - 1 = 1 - α by ring] at w0

theorem usual_lower_blind {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {b : ℕ → ℕ}
    {𝒲 Z : ℕ → Type} [∀ m, MeasurableSpace (𝒲 m)] [∀ m, MeasurableSpace (Z m)]
    {ω : ∀ m, Measure (𝒲 m)} {P : ∀ m, Measure (Z m)} {g : ∀ m, Learner (𝒲 m) (Z m) K (b m)}
    (h : InBlindClass K b ω P g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, 2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1 - η
      ≤ ((ω m).prod (sampleLaw K (b m) (P m))).real
        {u | |Rhat (gTable (g m) u.1 u.2) - gRbar (g m) (P m) u.1 u.2|
          ≤ zq (α / 2) * √(Dhat (gTable (g m) u.1 u.2) / ((K : ℝ) * b m))} := by
  have := h.prob
  have := h.probW
  have hb : ∀ m, 1 ≤ b m := fun m => by have := h.two m; omega
  refine usual_lower_abs hK hα hα1 hb h.size (μ := fun m => (ω m).prod (sampleLaw K (b m) (P m)))
    (fun m => inferInstance) (T := fun m u => gTable (g m) u.1 u.2) (R := fun m u => gRbar (g m) (P m) u.1 u.2)
    (fun m => ?_) h.consistent h.normal hη
  have := gC_le_mu hK (hb m) (h.held m) (h.blind m)
  linarith

/-- Probability that the textbook interval `R̂ ± t√(D̂/n)` covers `R̄` for a learner with
exogenous randomness. -/
noncomputable def usualCoverB {𝒲 Z : Type*} [MeasurableSpace 𝒲] [MeasurableSpace Z] {K b : ℕ} (ω : Measure 𝒲)
    (P : Measure Z) (g : Learner 𝒲 Z K b) (t : ℝ) : ℝ :=
  (ω.prod (sampleLaw K b P)).real {u | |Rhat (gTable g u.1 u.2) - gRbar g P u.1 u.2|
    ≤ t * √(Dhat (gTable g u.1 u.2) / ((K : ℝ) * b))}

lemma usualCoverB_det {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (ℓ : Rule Z) (P : Measure Z)
    [IsProbabilityMeasure P] (t : ℝ) :
    usualCoverB (Measure.dirac ()) P (detL (K := K) b ℓ) t = usualCover K b ℓ P t :=
  real_unit (sampleLaw K b P) {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x|
    ≤ t * √(Dhat (lossTable ℓ x) / ((K : ℝ) * b))}

theorem usual_worst_blind {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ (b : ℕ → ℕ) (𝒲 Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (𝒲 m)) (_ : ∀ m, MeasurableSpace (Z m))
      (ω : ∀ m, Measure (𝒲 m)) (P : ∀ m, Measure (Z m)) (g : ∀ m, Learner (𝒲 m) (Z m) K (b m)),
      InBlindClass K b ω P g → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
        2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1 - η ≤ usualCoverB (ω m) (P m) (g m) (zq (α / 2))) ∧
    ∃ (𝒲 Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (𝒲 m)) (_ : ∀ m, MeasurableSpace (Z m))
      (ω : ∀ m, Measure (𝒲 m)) (P : ∀ m, Measure (Z m)) (g : ∀ m, Learner (𝒲 m) (Z m) K (m + 2)),
      InBlindClass K (fun m => m + 2) ω P g ∧
      Tendsto (fun m => usualCoverB (ω m) (P m) (g m) (zq (α / 2))) atTop
        (𝓝 (2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1)) := by
  refine ⟨fun b 𝒲 Z m𝒲 mZ ω P g h η hη => usual_lower_blind hK hα hα1 h hη, ?_⟩
  obtain ⟨Z, mZ, ℓ, -, P₁, -, c1, -, -, -, -, -, w1⟩ := (usual_worst hK hα hα1).2
  have := c1.prob
  refine ⟨fun _ => Unit, Z, fun _ => inferInstance, mZ, fun _ => Measure.dirac (), P₁,
    fun m => detL (m + 2) (ℓ m), c1.toBlind, ?_⟩
  exact w1.congr fun m => (usualCoverB_det (ℓ m) (P₁ m) _).symm

end PriceOfTable
