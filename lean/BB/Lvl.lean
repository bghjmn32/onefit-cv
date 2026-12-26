import BB.Level
import BB.Bounded
/-! # Members of one layer at a given scale -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section AffTable
variable {K b : ℕ}

lemma Rhat_affine (hK : 1 ≤ K) (hb : 1 ≤ b) {T T' : Pt K b → ℝ} {a c : ℝ} (h : ∀ p, T' p = a * T p + c) :
    Rhat T' = a * Rhat T + c := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hcard : ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b := by simp
  unfold Rhat
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp

lemma Dhat_affine (hb : 1 ≤ b) {T T' : Pt K b → ℝ} {a c : ℝ} (h : ∀ p, T' p = a * T p + c) :
    Dhat T' = a ^ 2 * Dhat T := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : ∀ k : Fin K, ∀ i : Fin b, (T' (k, i) - (∑ j : Fin b, T' (k, j)) / b) ^ 2
      = a ^ 2 * (T (k, i) - (∑ j : Fin b, T (k, j)) / b) ^ 2 := fun k i => by
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have e2 : (a * ∑ j, T (k, j) + b * c) / b = a * ((∑ j, T (k, j)) / b) + c := by field_simp
    rw [e2]; ring
  unfold Dhat
  simp only [e, ← Finset.mul_sum]
  ring
end AffTable

/-- A member of a layer that meets all requirements at scale `σ`: regular, with square integrable
losses; `D ≈ σ²`, `C ≈ cσ²`; the distribution function of the error `R̂ - R̄` is close to that of
`N(0, (1+c)σ²/n)` at the first `J` points of a dense sequence; the tail probability of `D̂`
around `σ²` hardly exceeds the ideal value. -/
structure Lvl {N : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] (K b : ℕ) (ev : O → Y → ℝ)
    (σ c ρ : ℝ) (J : ℕ) (M : BBRule (Fin N) Y O × Measure (Fin N × Y)) : Prop where
  reg : Regular K b ev M.1 M.2
  sq : ∀ p : Pt K b, MemLp (fun x => lossTable (lossOf M.1 ev) x p) 2 (sampleLaw K b M.2)
  D : |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ ρ * σ ^ 2
  C : |Cn K b (lossOf M.1 ev) M.2 - c * σ ^ 2| ≤ ρ * σ ^ 2
  cdf : ∀ j < J, |(sampleLaw K b M.2).real {x | Rhat (lossTable (lossOf M.1 ev) x)
    - Rbar (lossOf M.1 ev) M.2 x ≤ denseSeq ℝ j * (σ * √((1 + c) / ((K : ℝ) * b)))}
      - Phi (denseSeq ℝ j)| ≤ ρ
  dh : ∀ j < J, (sampleLaw K b M.2).real {x | 1 / ((j : ℝ) + 1) * σ ^ 2
    < |Dhat (lossTable (lossOf M.1 ev) x) - σ ^ 2|} ≤ K * chiTail b (1 / ((j : ℝ) + 1)) + ρ

lemma lvl_of_good {N K b : ℕ} [NeZero N] {π : HPar} {c ρ H : ℝ} {J : ℕ} (hc : π.a1 ^ 2 * mu K b = c)
    (hμ : 0 < mu K b) {ω : Hid N UnitAddCircle} (h : Good K b π (π.a1 ^ 2 * mu K b) ρ J H ω) :
    Lvl K b (evLoss decC) 1 c ρ J (memR K encC 0 π ω, memP ω) where
  reg := regular_mem measurable_decC decC_encC 0 π ω
  sq p := by
    have m1 : Measurable fun x : Pt K b → Fin N × Lab N UnitAddCircle =>
        lossTable (lossOf (memR K encC 0 π ω) (evLoss decC)) x p :=
      (measurable_pi_apply p).comp ((measurable_tblOf (X := Fin N)
        (measurable_evLoss (N := N) measurable_decC)).comp
        (measurable_obs_pad encC 0 (lam K 0 π ω.1) ω.2))
    exact (memLp_two_iff_integrable_sq m1.aestronglyMeasurable).2 (integrable_mem ω (m1.pow_const 2))
  D := by simpa using h.D
  C := by have := h.C; rw [hc] at this; simpa using this
  cdf j hj := by
    have h1 := h.cdf j hj
    have e : √(idv π K b : ℝ) = 1 * √((1 + c) / ((K : ℝ) * b)) := by
      rw [one_mul, ← hc]; unfold idv; rw [Real.coe_toNNReal _ (by positivity)]
    rw [e] at h1
    exact h1
  dh j hj := by
    have h1 := h.dh j hj
    simp only [one_pow, mul_one]
    exact h1

lemma Lvl.aff {N : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] {K b : ℕ} (hK : 1 ≤ K)
    (hb : 1 ≤ b) {ev ev' : O → Y → ℝ} {c ρ : ℝ} {J : ℕ} {M : BBRule (Fin N) Y O × Measure (Fin N × Y)}
    {a d : ℝ} (ha : 0 < a) (h : Lvl K b ev 1 c ρ J M) (af : AffOn ev ev' M.1 M.2 a d) :
    Lvl K b ev' a c ρ J M := by
  have R := h.reg
  have := R.prob
  have ha2 : 0 < a ^ 2 := by positivity
  have T := table_aff (K := K) (b := b) af R.prob
  have scale : ∀ x c : ℝ, |x - c * 1 ^ 2| ≤ ρ * 1 ^ 2 → |a ^ 2 * x - c * a ^ 2| ≤ ρ * a ^ 2 := fun x c hx => by
    rw [one_pow, mul_one, mul_one] at hx
    rw [show a ^ 2 * x - c * a ^ 2 = a ^ 2 * (x - c) by ring, abs_mul, abs_of_pos ha2, mul_comm]
    exact mul_le_mul_of_nonneg_right hx ha2.le
  refine ⟨R.aff hK af, fun p => ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have e : (fun x => a * lossTable (lossOf M.1 ev) x p + d) =ᵐ[sampleLaw K b M.2]
        fun x => lossTable (lossOf M.1 ev') x p := T.mono fun x hx => (hx p).symm
    exact (((h.sq p).const_mul a).add (memLp_const d)).ae_eq e
  · rw [Dn_aff af R]; simpa using scale _ 1 (by simpa using h.D)
  · rw [Cn_aff af R]; exact scale _ _ h.C
  · have h1 := h.cdf j hj
    have e : (sampleLaw K b M.2).real {x | Rhat (lossTable (lossOf M.1 ev') x)
          - Rbar (lossOf M.1 ev') M.2 x ≤ denseSeq ℝ j * (a * √((1 + c) / ((K : ℝ) * b)))}
        = (sampleLaw K b M.2).real {x | Rhat (lossTable (lossOf M.1 ev) x)
          - Rbar (lossOf M.1 ev) M.2 x ≤ denseSeq ℝ j * (1 * √((1 + c) / ((K : ℝ) * b)))} := by
      refine measureReal_congr (T.mono fun x hx => ?_)
      show Rhat (lossTable (lossOf M.1 ev') x) - Rbar (lossOf M.1 ev') M.2 x
          ≤ denseSeq ℝ j * (a * √((1 + c) / ((K : ℝ) * b)))
        ↔ Rhat (lossTable (lossOf M.1 ev) x) - Rbar (lossOf M.1 ev) M.2 x
          ≤ denseSeq ℝ j * (1 * √((1 + c) / ((K : ℝ) * b)))
      rw [Rhat_affine hK hb hx, Rbar_aff hK af R,
        show a * Rhat (lossTable (lossOf M.1 ev) x) + d - (a * Rbar (lossOf M.1 ev) M.2 x + d)
          = a * (Rhat (lossTable (lossOf M.1 ev) x) - Rbar (lossOf M.1 ev) M.2 x) by ring,
        show denseSeq ℝ j * (a * √((1 + c) / ((K : ℝ) * b)))
          = a * (denseSeq ℝ j * (1 * √((1 + c) / ((K : ℝ) * b)))) by ring, mul_le_mul_iff_right₀ ha]
    rw [e]; exact h1
  · have h1 := h.dh j hj
    have e : (sampleLaw K b M.2).real {x | 1 / ((j : ℝ) + 1) * a ^ 2
          < |Dhat (lossTable (lossOf M.1 ev') x) - a ^ 2|}
        = (sampleLaw K b M.2).real {x | 1 / ((j : ℝ) + 1) * 1 ^ 2
          < |Dhat (lossTable (lossOf M.1 ev) x) - 1 ^ 2|} := by
      refine measureReal_congr (T.mono fun x hx => ?_)
      show 1 / ((j : ℝ) + 1) * a ^ 2 < |Dhat (lossTable (lossOf M.1 ev') x) - a ^ 2|
        ↔ 1 / ((j : ℝ) + 1) * 1 ^ 2 < |Dhat (lossTable (lossOf M.1 ev) x) - 1 ^ 2|
      rw [Dhat_affine hb hx,
        show a ^ 2 * Dhat (lossTable (lossOf M.1 ev) x) - a ^ 2
          = a ^ 2 * (Dhat (lossTable (lossOf M.1 ev) x) - 1 ^ 2) by ring, abs_mul, abs_of_pos ha2,
        show 1 / ((j : ℝ) + 1) * a ^ 2 = a ^ 2 * (1 / ((j : ℝ) + 1) * 1 ^ 2) by ring,
        mul_lt_mul_iff_right₀ ha2]
    rw [e]; exact h1

lemma exists_dense_lt {t a : ℝ} (ha : a < Phi t) : ∃ j, denseSeq ℝ j < t ∧ a < Phi (denseSeq ℝ j) := by
  have ho : IsOpen {x : ℝ | x < t ∧ a < Phi x} :=
    (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const Phi_continuous)
  have hne : {x : ℝ | x < t ∧ a < Phi x}.Nonempty := by
    have h1 : ∀ᶠ x in 𝓝[<] t, a < Phi x :=
      nhdsWithin_le_nhds (Phi_continuous.continuousAt.eventually (lt_mem_nhds ha))
    have h2 : ∀ᶠ x in 𝓝[<] t, x < t := self_mem_nhdsWithin
    exact (h2.and h1).exists
  exact (denseRange_denseSeq ℝ).exists_mem_open ho hne

lemma exists_dense_gt {t a : ℝ} (ha : Phi t < a) : ∃ j, t < denseSeq ℝ j ∧ Phi (denseSeq ℝ j) < a := by
  have ho : IsOpen {x : ℝ | t < x ∧ Phi x < a} :=
    (isOpen_lt continuous_const continuous_id).inter (isOpen_lt Phi_continuous continuous_const)
  have hne : {x : ℝ | t < x ∧ Phi x < a}.Nonempty := by
    have h1 : ∀ᶠ x in 𝓝[>] t, Phi x < a :=
      nhdsWithin_le_nhds (Phi_continuous.continuousAt.eventually (gt_mem_nhds ha))
    have h2 : ∀ᶠ x in 𝓝[>] t, t < x := self_mem_nhdsWithin
    exact (h2.and h1).exists
  exact (denseRange_denseSeq ℝ).exists_mem_open ho hne

theorem inClass_of_lvl {K : ℕ} (hK : 1 ≤ K) {b N : ℕ → ℕ} {Y O : ℕ → Type} [∀ m, MeasurableSpace (Y m)]
    [∀ m, MeasurableSpace (O m)] {ev : ∀ m, O m → Y m → ℝ}
    (hev : ∀ m, Measurable (Function.uncurry (ev m))) (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m)
    {σ c ρ : ℕ → ℝ} {J : ℕ → ℕ} (hσ : ∀ m, 0 < σ m) (hc : ∀ m, 0 ≤ c m) (hρ : Tendsto ρ atTop (𝓝 0))
    (hρ1 : ∀ m, ρ m ≤ 1 / 3) (hJ : Tendsto J atTop atTop)
    {M : ∀ m, BBRule (Fin (N m)) (Y m) (O m) × Measure (Fin (N m) × Y m)}
    (h : ∀ m, Lvl K (b m) (ev m) (σ m) (c m) (ρ m) (J m) (M m)) :
    InClass K b (fun m => lossOf (M m).1 (ev m)) (fun m => (M m).2) := by
  have hσ2 : ∀ m, 0 < σ m ^ 2 := fun m => by have := hσ m; positivity
  have prob := fun m => (h m).reg.prob
  have hD : ∀ m, |Dn K (b m) (lossOf (M m).1 (ev m)) (M m).2 - σ m ^ 2| ≤ ρ m * σ m ^ 2 := fun m => (h m).D
  have hC : ∀ m, |Cn K (b m) (lossOf (M m).1 (ev m)) (M m).2 - c m * σ m ^ 2| ≤ ρ m * σ m ^ 2 :=
    fun m => (h m).C
  set D : ℕ → ℝ := fun m => Dn K (b m) (lossOf (M m).1 (ev m)) (M m).2 with hDdef
  set C : ℕ → ℝ := fun m => Cn K (b m) (lossOf (M m).1 (ev m)) (M m).2 with hCdef
  have dlo : ∀ m, 2 / 3 * σ m ^ 2 ≤ D m := fun m => by
    have h1 := (abs_le.1 (hD m)).1
    have h2 := mul_le_mul_of_nonneg_right (hρ1 m) (hσ2 m).le
    linarith
  have slo : ∀ m, 1 / 3 * σ m ^ 2 ≤ D m + C m := fun m => by
    have h1 := (abs_le.1 (hC m)).1
    have h2 := mul_le_mul_of_nonneg_right (hρ1 m) (hσ2 m).le
    have h3 := mul_nonneg (hc m) (hσ2 m).le
    linarith [dlo m]
  refine ⟨prob, size, two, fun m => (measurable_tblOf (hev m)).comp (h m).reg.meas_obs, fun m => (h m).sq,
    fun m => lt_of_lt_of_le (by have := hσ2 m; positivity) (dlo m),
    fun m => lt_of_lt_of_le (by have := hσ2 m; positivity) (slo m), fun s hs => ?_, fun t => ?_⟩
  · -- `D̂/D → 1`
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by linarith : 0 < s / 3)
    have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have lim : Tendsto (fun m => (K : ℝ) * chiTail (b m) (1 / ((j : ℝ) + 1)) + ρ m) atTop (𝓝 0) := by
      simpa using (((chiTail_tendsto hj0).comp size).const_mul (K : ℝ)).add hρ
    refine squeeze_zero' (Eventually.of_forall fun m => measureReal_nonneg) ?_ lim
    filter_upwards [hJ.eventually_gt_atTop j, hρ.eventually (gt_mem_nhds (by linarith : 0 < s / 3))]
      with m hm1 hm2
    have := prob m
    refine (measureReal_mono ?_).trans ((h m).dh j hm1)
    intro x hx
    have hx : s * D m < |Dhat (lossTable (lossOf (M m).1 (ev m)) x) - D m| := hx
    show 1 / ((j : ℝ) + 1) * σ m ^ 2 < |Dhat (lossTable (lossOf (M m).1 (ev m)) x) - σ m ^ 2|
    by_contra hno
    rw [not_lt] at hno
    have h1 := abs_sub_le (Dhat (lossTable (lossOf (M m).1 (ev m)) x)) (σ m ^ 2) (D m)
    rw [abs_sub_comm (σ m ^ 2)] at h1
    have h2 := hD m
    have h3 := mul_le_mul_of_nonneg_left (dlo m) hs.le
    have h4 := mul_le_mul_of_nonneg_right hj.le (hσ2 m).le
    have h5 := mul_le_mul_of_nonneg_right hm2.le (hσ2 m).le
    linarith
  ·
    set w : ℕ → ℝ := fun m => σ m * √((1 + c m) / ((K : ℝ) * b m)) with hw
    set q : ℕ → ℝ := fun m => (D m + C m) / (σ m ^ 2 * (1 + c m)) with hq
    have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hb' : ∀ m, (0 : ℝ) < b m := fun m => by exact_mod_cast (by have := two m; omega : 0 < b m)
    have h1c : ∀ m, 0 < 1 + c m := fun m => by linarith [hc m]
    have hw0 : ∀ m, 0 < w m := fun m => by
      have := hσ m; have := hb' m; have := h1c m; positivity
    have qlim : Tendsto q atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun m => norm_nonneg _) (fun m => ?_)
        (by simpa using hρ.const_mul 2 : Tendsto (fun m => 2 * ρ m) atTop (𝓝 0)))
      have hp : 0 < σ m ^ 2 * (1 + c m) := mul_pos (hσ2 m) (h1c m)
      have e : q m - 1 = ((D m - σ m ^ 2) + (C m - c m * σ m ^ 2)) / (σ m ^ 2 * (1 + c m)) := by
        simp only [hq]
        rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']; ring
      have hρm : 0 ≤ ρ m * σ m ^ 2 := (abs_nonneg _).trans (hD m)
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      calc |D m - σ m ^ 2 + (C m - c m * σ m ^ 2)| ≤ ρ m * σ m ^ 2 + ρ m * σ m ^ 2 :=
            (abs_add_le _ _).trans (add_le_add (hD m) (hC m))
        _ = 2 * (ρ m * σ m ^ 2) * 1 := by ring
        _ ≤ 2 * (ρ m * σ m ^ 2) * (1 + c m) :=
            mul_le_mul_of_nonneg_left (by linarith [hc m]) (by linarith)
        _ = 2 * ρ m * (σ m ^ 2 * (1 + c m)) := by ring
    have rlim : Tendsto (fun m => t * √(q m)) atTop (𝓝 t) := by
      have h1 : Tendsto (fun m => √(q m)) atTop (𝓝 √1) := (Real.continuous_sqrt.tendsto _).comp qlim
      simpa using h1.const_mul t
    have hv : ∀ m, √((D m + C m) / ((K : ℝ) * b m)) = √(q m) * w m := fun m => by
      have hp : 0 < σ m ^ 2 * (1 + c m) := mul_pos (hσ2 m) (h1c m)
      have q0 : 0 ≤ q m := div_nonneg (by have := slo m; have := hσ2 m; linarith) hp.le
      have e : (D m + C m) / ((K : ℝ) * b m) = q m * (σ m ^ 2 * ((1 + c m) / ((K : ℝ) * b m))) := by
        have h1 := (h1c m).ne'
        have h2 := (hσ m).ne'
        have h3 := (hb' m).ne'
        simp only [hq]; field_simp
      rw [e, Real.sqrt_mul q0, Real.sqrt_mul (hσ2 m).le, Real.sqrt_sq (hσ m).le]
    let F : ℕ → ℝ → ℝ := fun m y => (sampleLaw K (b m) (M m).2).real
      {x | Rhat (lossTable (lossOf (M m).1 (ev m)) x) - Rbar (lossOf (M m).1 (ev m)) (M m).2 x ≤ y}
    have Fmono : ∀ m, Monotone (F m) := fun m y y' hy => by
      have := prob m
      refine measureReal_mono fun x hx => ?_
      exact le_trans (show Rhat (lossTable (lossOf (M m).1 (ev m)) x)
        - Rbar (lossOf (M m).1 (ev m)) (M m).2 x ≤ y from hx) hy
    show Tendsto (fun m => F m (t * √((D m + C m) / ((K : ℝ) * b m)))) atTop (𝓝 (Phi t))
    have hF : ∀ m, F m (t * √((D m + C m) / ((K : ℝ) * b m))) = F m (t * √(q m) * w m) := fun m => by
      rw [hv m, ← mul_assoc]
    simp only [hF]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := exists_dense_lt ha
      filter_upwards [hJ.eventually_gt_atTop j, rlim.eventually (lt_mem_nhds hj1),
        hρ.eventually (gt_mem_nhds (by linarith : 0 < Phi (denseSeq ℝ j) - a))] with m k1 k2 k3
      have k4 : F m (denseSeq ℝ j * w m) ≤ F m (t * √(q m) * w m) :=
        Fmono m (mul_le_mul_of_nonneg_right k2.le (hw0 m).le)
      have k5 : |F m (denseSeq ℝ j * w m) - Phi (denseSeq ℝ j)| ≤ ρ m := (h m).cdf j k1
      linarith [(abs_le.1 k5).1]
    · obtain ⟨j, hj1, hj2⟩ := exists_dense_gt ha
      filter_upwards [hJ.eventually_gt_atTop j, rlim.eventually (gt_mem_nhds hj1),
        hρ.eventually (gt_mem_nhds (by linarith : 0 < a - Phi (denseSeq ℝ j)))] with m k1 k2 k3
      have k4 : F m (t * √(q m) * w m) ≤ F m (denseSeq ℝ j * w m) :=
        Fmono m (mul_le_mul_of_nonneg_right k2.le (hw0 m).le)
      have k5 : |F m (denseSeq ℝ j * w m) - Phi (denseSeq ℝ j)| ≤ ρ m := (h m).cdf j k1
      linarith [(abs_le.1 k5).2]

end PriceOfTable.BB
