import BW.Triv
import BW.ClassBB01
/-! # The asymptotic black-box price for the misclassification loss is exactly `√(1+μ_K)` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

lemma pick_worst {ι : Type*} {A : Set ι} (hA : A.Nonempty) (p : ι → Prop) : ∃ q ∈ A, p q → ∀ q' ∈ A, p q' := by
  by_cases h : ∀ q' ∈ A, p q'
  · obtain ⟨q, hq⟩ := hA
    exact ⟨q, hq, fun _ => h⟩
  · push Not at h
    obtain ⟨q, hq, hn⟩ := h
    exact ⟨q, hq, fun hp => absurd hp hn⟩

lemma pick_best {ι : Type*} {A : Set ι} (hA : A.Nonempty) (p : ι → Prop) : ∃ q ∈ A, (∃ q' ∈ A, p q') → p q := by
  by_cases h : ∃ q' ∈ A, p q'
  · obtain ⟨q, hq, hp⟩ := h
    exact ⟨q, hq, fun _ => hp⟩
  · obtain ⟨q, hq⟩ := hA
    exact ⟨q, hq, fun h' => absurd h' h⟩

lemma diagonal_all {p : ℕ → ℕ → Prop} (h0 : ∀ m, p m 0) (h : ∀ k, ∀ᶠ m in atTop, p m k) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ m, p m (k m) := by
  classical
  refine ⟨fun m => Nat.findGreatest (p m) m, tendsto_atTop.2 fun j => ?_, fun m => Nat.findGreatest_spec (Nat.zero_le m) (h0 m)⟩
  filter_upwards [h j, eventually_ge_atTop j] with m h1 h2
  exact Nat.le_findGreatest h2 h1

/-- The minimal regularity of every member of a layer. -/
structure Base (K b : ℕ) {X : Type} [MeasurableSpace X] (E Hd : Set (BProb X)) : Prop where
  ne₀ : E.Nonempty
  ne₁ : Hd.Nonempty
  prob : ∀ q ∈ E ∪ Hd, IsProbabilityMeasure q.law
  posD : ∀ q ∈ E ∪ Hd, 0 < q.D K b
  posS : ∀ q ∈ E ∪ Hd, 0 < q.D K b + q.C K b

lemma one_le_vH {K : ℕ} (hK : 2 ≤ K) : (1 : ℝ) ≤ vH K := by rw [vH_coe hK]; linarith [muLim_pos hK]

lemma base_of_level {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {κ : ℝ} (h : κ ≤ 1 / 2) {X : Type} [MeasurableSpace X]
    {E Hd : Set (BProb X)} (L : Level K b κ E Hd) : Base K b E Hd := by
  have l0 := lam_pos hb
  have kl : κ * lam b ≤ 1 / 2 * lam b := mul_le_mul_of_nonneg_right h l0.le
  have v1 := one_le_vH hK
  have vl : lam b ≤ vH K * lam b := le_mul_of_one_le_left l0.le v1
  refine ⟨L.ne₀, L.ne₁, ?_, ?_, ?_⟩
  · rintro q (hq | hq)
    exacts [L.prob₀ q hq, L.prob₁ q hq]
  · rintro q (hq | hq)
    · have := (abs_le.1 (L.side₀ q hq).dn).1
      show 0 < Dn K b (err01 q.rule) q.law
      linarith
    · have := (abs_le.1 (L.side₁ q hq).dn).1
      show 0 < Dn K b (err01 q.rule) q.law
      linarith
  · rintro q (hq | hq)
    · have := (abs_le.1 (L.side₀ q hq).sn).1
      have e : ((1 : ℝ≥0) : ℝ) = 1 := rfl
      rw [e] at this
      show 0 < Dn K b (err01 q.rule) q.law + Cn K b (err01 q.rule) q.law
      linarith
    · have := (abs_le.1 (L.side₁ q hq).sn).1
      show 0 < Dn K b (err01 q.rule) q.law + Cn K b (err01 q.rule) q.law
      linarith

lemma base_triv {K b : ℕ} (hK : 0 < K) (hb : 0 < b) : Base K b {triv} {triv} := by
  refine ⟨singleton_nonempty _, singleton_nonempty _, ?_, ?_, ?_⟩ <;> rintro q (rfl | rfl)
  · exact inferInstance
  · exact inferInstance
  · rw [triv_D hK hb]; norm_num
  · rw [triv_D hK hb]; norm_num
  · rw [triv_D hK hb, triv_C]; norm_num
  · rw [triv_D hK hb, triv_C]; norm_num

section
variable {K : ℕ} {b : ℕ → ℕ} {X : ℕ → Type} [∀ m, MeasurableSpace (X m)] [∀ m, Fintype (X m)] [∀ m, MeasurableSingletonClass (X m)]

lemma class_of_levels (hK : 2 ≤ K) {v : ℝ≥0} (hv : v ≠ 0) (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m)
    {κ : ℕ → ℝ} (κlim : Tendsto κ atTop (𝓝 0)) {q : ∀ m, BProb (X m)} (prob : ∀ m, IsProbabilityMeasure (q m).law)
    (posD : ∀ m, 0 < (q m).D K (b m)) (posS : ∀ m, 0 < (q m).D K (b m) + (q m).C K (b m))
    (side : ∀ᶠ m in atTop, SideOK K (b m) v (κ m) (err01 (q m).rule) (q m).law) : BBClass01 K b q :=
  inClass_of_side hK hv size two prob (fun m => Measurable.of_discrete) (fun m => err01_two _) posD posS fun e he => by
    filter_upwards [side, κlim.eventually (ge_mem_nhds he)] with m h1 h2
    have := prob m
    exact side_mono (by have := two m; omega) h2 h1

lemma ratio_easy (two : ∀ m, 2 ≤ b m) {κ : ℕ → ℝ} (κlim : Tendsto κ atTop (𝓝 0)) {q : ∀ m, BProb (X m)}
    (posD : ∀ m, 0 < (q m).D K (b m)) (side : ∀ᶠ m in atTop, SideOK K (b m) 1 (κ m) (err01 (q m).rule) (q m).law) :
    Tendsto (fun m => (q m).C K (b m) / (q m).D K (b m)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [side, κlim.eventually (gt_mem_nhds (show 0 < min (1 / 2) (e / 4) by positivity))] with m h1 h2
  have l0 := lam_pos (show 0 < b m by have := two m; omega)
  have k1 := h2.trans_le (min_le_left _ _)
  have k2 := h2.trans_le (min_le_right _ _)
  have d := abs_le.1 h1.dn
  have s := abs_le.1 h1.sn
  have ev : ((1 : ℝ≥0) : ℝ) = 1 := rfl
  rw [ev] at s
  have p1 : κ m * lam (b m) < 1 / 2 * lam (b m) := mul_lt_mul_of_pos_right k1 l0
  have p2 : κ m * lam (b m) < e / 4 * lam (b m) := mul_lt_mul_of_pos_right k2 l0
  have hD : lam (b m) / 2 ≤ (q m).D K (b m) := by
    show lam (b m) / 2 ≤ Dn K (b m) (err01 (q m).rule) (q m).law
    linarith [d.1]
  have hC : |(q m).C K (b m)| < e / 2 * lam (b m) := by
    show |Cn K (b m) (err01 (q m).rule) (q m).law| < _
    rw [abs_lt]; constructor <;> linarith [d.1, d.2, s.1, s.2]
  have hD2 : e * (lam (b m) / 2) ≤ e * (q m).D K (b m) := mul_le_mul_of_nonneg_left hD he.le
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (posD m), div_lt_iff₀ (posD m)]
  linarith

lemma eta_pick {α c Λ : ℝ} (hα : 0 < α) (hα1 : α < 1) (Λ0 : 0 < Λ) (hc : c < Λ) :
    ∃ η > 0, α + 2 * η < 1 ∧ max (c + η) 0 * (2 * zq (α / 2)) * √(1 + η) < 2 * Λ * zq ((α + 2 * η) / 2) - η := by
  have z0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have cz : ContinuousAt (fun η : ℝ => (2 * Λ * zq ((α + 2 * η) / 2) - η) - max (c + η) 0 * (2 * zq (α / 2)) * √(1 + η)) 0 := by
    have h1 : ContinuousAt zq ((α + 2 * 0) / 2) := zq_continuousAt (by linarith) (by linarith)
    have h2 : ContinuousAt (fun η : ℝ => zq ((α + 2 * η) / 2)) 0 :=
      ContinuousAt.comp (f := fun η : ℝ => (α + 2 * η) / 2) (g := zq) h1 (by fun_prop)
    have h3 : ContinuousAt (fun η : ℝ => max (c + η) 0 * (2 * zq (α / 2)) * √(1 + η)) 0 := by
      have : Continuous fun η : ℝ => max (c + η) 0 * (2 * zq (α / 2)) * √(1 + η) := by fun_prop
      exact this.continuousAt
    exact ((h2.const_mul (2 * Λ)).sub continuousAt_id).sub h3
  have F0 : 0 < (2 * Λ * zq ((α + 2 * 0) / 2) - 0) - max (c + 0) 0 * (2 * zq (α / 2)) * √(1 + 0) := by
    rw [mul_zero, add_zero, add_zero, add_zero, Real.sqrt_one, sub_zero, mul_one]
    have : max c 0 < Λ := max_lt hc Λ0
    nlinarith
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (cz.eventually (lt_mem_nhds F0))
  have hα2 : 0 < 1 - α := by linarith
  refine ⟨min (ρ / 2) ((1 - α) / 4), by positivity, ?_, ?_⟩
  · have := min_le_right (ρ / 2) ((1 - α) / 4); linarith
  · have p : 0 < min (ρ / 2) ((1 - α) / 4) := by positivity
    have d : dist (min (ρ / 2) ((1 - α) / 4)) 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos p]
      have := min_le_left (ρ / 2) ((1 - α) / 4); linarith
    have := hρ d
    linarith

theorem bb_cost_lower (hK : 2 ≤ K) (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m) {κ : ℕ → ℝ}
    (κlim : Tendsto κ atTop (𝓝 0)) {E Hd : ∀ m, Set (BProb (X m))} (base : ∀ m, Base K (b m) (E m) (Hd m))
    (lev : ∀ᶠ m in atTop, Level K (b m) (κ m) (E m) (Hd m)) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : BBInterval K b X)
    {c : ℝ} (hV : M.Valid α) (hC : M.CostLeEasy α c) : √(1 + muLim K) ≤ c := by
  by_contra hlt
  have hlt := not_le.1 hlt
  rw [← vH_coe hK] at hlt
  have Λ0 : 0 < √(vH K : ℝ) := Real.sqrt_pos.2 (by linarith [one_le_vH hK])
  have z0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨η, η0, η1, hη⟩ := eta_pick hα hα1 Λ0 hlt
  have cov : ∀ᶠ m in atTop, ∀ q ∈ Hd m, ENNReal.ofReal (1 - α - η) ≤ bbCover q.rule ev01 q.law (M.law m) (Reg (M.lo m) (M.hi m)) := by
    choose Q hQ hQ' using fun m => pick_worst (base m).ne₁ fun q =>
      ENNReal.ofReal (1 - α - η) ≤ bbCover q.rule ev01 q.law (M.law m) (Reg (M.lo m) (M.hi m))
    have cls : BBClass01 K b Q := class_of_levels hK (vH_ne hK) size two κlim (fun m => (base m).prob _ (Or.inr (hQ m)))
      (fun m => (base m).posD _ (Or.inr (hQ m))) (fun m => (base m).posS _ (Or.inr (hQ m))) (lev.mono fun m h => h.side₁ _ (hQ m))
    filter_upwards [hV Q cls η η0] with m hm
    exact hQ' m hm
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ m, W m = (2 * √(vH K : ℝ) * zq ((α + 2 * η) / 2) - η) * √(lam (b m) / (K * b m)) :=
    ⟨_, fun _ => rfl⟩
  have ex : ∀ᶠ m in atTop, ∃ q ∈ E m, ENNReal.ofReal (W m) ≤ bbWidth q.rule q.law (M.law m) (Reg (M.lo m) (M.hi m)) := by
    filter_upwards [cov, lev, κlim.eventually (ge_mem_nhds η0)] with m h1 L h3
    obtain ⟨q, hq, hw⟩ := L.low (α + η) (by linarith) (by linarith) (M.seed m) (M.law m) (M.lo m) (M.hi m) (M.mlo m) (M.mhi m)
      fun q hq => by have := h1 q hq; rwa [sub_sub] at this
    refine ⟨q, hq, le_trans (ENNReal.ofReal_le_ofReal ?_) hw⟩
    rw [hW]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rcases lt_or_ge 0 (α + η + κ m) with pos | neg
    · have z1 : zq ((α + 2 * η) / 2) ≤ zq ((α + η + κ m) / 2) := zq_anti (by linarith) (by linarith) (by linarith)
      have z2 := mul_le_mul_of_nonneg_left z1 (show 0 ≤ 2 * √(vH K : ℝ) by positivity)
      linarith
    · have k0 : 0 ≤ κ m := by
        have h := L.side₀ q hq
        have l0 := lam_pos (show 0 < b m by have := two m; omega)
        have := (abs_nonneg _).trans h.dn
        exact nonneg_of_mul_nonneg_left this l0
      linarith
  choose Q hQ hQw using fun m => pick_best (base m).ne₀ fun q =>
    ENNReal.ofReal (W m) ≤ bbWidth q.rule q.law (M.law m) (Reg (M.lo m) (M.hi m))
  have pD := fun m => (base m).posD _ (Or.inl (hQ m))
  have sd := lev.mono fun m h => h.side₀ _ (hQ m)
  have cls : BBClass01 K b Q := class_of_levels hK one_ne_zero size two κlim (fun m => (base m).prob _ (Or.inl (hQ m)))
    pD (fun m => (base m).posS _ (Or.inl (hQ m))) sd
  obtain ⟨m, h1, h2, h3, h4⟩ := (ex.and ((hC Q cls (ratio_easy two κlim pD sd) η η0).and
    (sd.and (κlim.eventually (ge_mem_nhds η0))))).exists
  have up := (hQw m h1).trans h2
  have hb : 0 < b m := by have := two m; omega
  have b0 : (0 : ℝ) < b m := by exact_mod_cast hb
  have l0 := lam_pos hb
  have g0 : 0 < √(lam (b m) / (K * b m)) := Real.sqrt_pos.2 (by positivity)
  have hD : (Q m).D K (b m) ≤ (1 + η) * lam (b m) := by
    have := (abs_le.1 h3.dn).2
    have x := mul_le_mul_of_nonneg_right h4 l0.le
    show Dn K (b m) (err01 (Q m).rule) (Q m).law ≤ _
    linarith
  have sD : √((Q m).D K (b m) / (K * b m)) ≤ √(1 + η) * √(lam (b m) / (K * b m)) := by
    rw [← Real.sqrt_mul (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hD (by positivity)
  have lt : (c + η) * plainWidth ((K : ℝ) * b m) α ((Q m).D K (b m)) < W m := by
    unfold plainWidth
    calc (c + η) * (2 * zq (α / 2) * √((Q m).D K (b m) / (K * b m)))
        ≤ max (c + η) 0 * (2 * zq (α / 2) * √((Q m).D K (b m) / (K * b m))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max (c + η) 0 * (2 * zq (α / 2) * (√(1 + η) * √(lam (b m) / (K * b m)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sD (by positivity)) (le_max_right _ _)
      _ = max (c + η) 0 * (2 * zq (α / 2)) * √(1 + η) * √(lam (b m) / (K * b m)) := by ring
      _ < (2 * √(vH K : ℝ) * zq ((α + 2 * η) / 2) - η) * √(lam (b m) / (K * b m)) := mul_lt_mul_of_pos_right hη g0
      _ = W m := (hW m).symm
  have W0 : 0 < W m := by
    rw [hW]; refine mul_pos (lt_of_le_of_lt ?_ hη) g0
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (Real.sqrt_nonneg _)
  exact absurd up (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff W0).2 lt))

end

theorem env_exists {K : ℕ} (hK : 2 ≤ K) {b : ℕ → ℕ} (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m) :
    ∃ (X : ℕ → Type) (_ : ∀ m, Fintype (X m)) (_ : ∀ m, MeasurableSpace (X m)) (_ : ∀ m, MeasurableSingletonClass (X m))
      (E Hd : ∀ m, Set (BProb (X m))) (κ : ℕ → ℝ), Tendsto κ atTop (𝓝 0) ∧ (∀ m, Base K (b m) (E m) (Hd m)) ∧
        ∀ᶠ m in atTop, Level K (b m) (κ m) (E m) (Hd m) := by
  let p : ℕ → ℕ → Prop := fun m k => ∃ (X : Type) (_ : Fintype X) (_ : MeasurableSpace X) (_ : MeasurableSingletonClass X)
    (E Hd : Set (BProb X)), Base K (b m) E Hd ∧ (k ≠ 0 → Level K (b m) (1 / ((k : ℝ) + 1)) E Hd)
  have pos : ∀ m, 0 < b m := fun m => by have := two m; omega
  have p0 : ∀ m, p m 0 := fun m => ⟨Unit, inferInstance, inferInstance, inferInstance, {triv}, {triv},
    base_triv (by omega) (pos m), fun h => absurd rfl h⟩
  have pk : ∀ k, ∀ᶠ m in atTop, p m k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Eventually.of_forall p0
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    filter_upwards [size.eventually (level_ev hK (show 0 < 1 / ((k : ℝ) + 1) by positivity))] with m hm
    obtain ⟨X, i1, i2, i3, E, Hd, L⟩ := hm
    exact ⟨X, i1, i2, i3, E, Hd, base_of_level hK (pos m) (one_div_le_one_div_of_le (by norm_num) (by linarith)) L, fun _ => L⟩
  obtain ⟨k, hk, hp⟩ := diagonal_all p0 pk
  choose X i1 i2 i3 E Hd B L using hp
  refine ⟨X, i1, i2, i3, E, Hd, fun m => 1 / ((k m : ℝ) + 1), ?_, B, ?_⟩
  · simp only [one_div]
    exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).comp hk
  · filter_upwards [hk.eventually_gt_atTop 0] with m hm
    exact L m hm.ne'

/-- With black-box information and the misclassification loss the asymptotic price is exactly
`√(1+μ_K)`. For all `K ≥ 2` and all fold sizes `b m ≥ 2` tending to infinity there is a sequence
of finite input spaces `X m` such that for all `0 < α < 1` the following holds. Among black-box
interval methods that are asymptotically valid on the class of classification problems "blind to
the split, `D̂` relatively consistent, normal limit" (deterministic rules that are insensitive to
the order of the training points and output labels, with the misclassification loss), where a
method sees all labelled data, the split and the outputs of the `K` fold models and of the final
model on the whole input space, may be randomised and knows fold sizes and input spaces, the
least asymptotic ratio of expected to textbook width is exactly `√(1+μ_K)`, and it is attained;
the number is the same if widths are counted only on sequences with `C/D → 0`. -/
theorem blackbox_exact_01 {K : ℕ} (hK : 2 ≤ K) {b : ℕ → ℕ} (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m) :
    ∃ (X : ℕ → Type) (_ : ∀ m, Fintype (X m)) (_ : ∀ m, MeasurableSpace (X m)) (_ : ∀ m, MeasurableSingletonClass (X m)),
      ∀ α : ℝ, 0 < α → α < 1 →
        IsLeast {c : ℝ | ∃ M : BBInterval K b X, M.Valid α ∧ M.CostLe α c} √(1 + muLim K) ∧
        IsLeast {c : ℝ | ∃ M : BBInterval K b X, M.Valid α ∧ M.CostLeEasy α c} √(1 + muLim K) := by
  obtain ⟨X, i1, i2, i3, E, Hd, κ, κlim, B, L⟩ := env_exists hK size two
  refine ⟨X, i1, i2, i3, fun α hα hα1 => ?_⟩
  have up := widened_bb01 (b := b) (X := X) hK hα hα1
  exact ⟨⟨⟨_, up.1, up.2⟩, fun c ⟨M, hV, hC⟩ => bb_cost_lower hK size two κlim B L hα hα1 M hV hC.easy⟩,
    ⟨⟨_, up.1, up.2.easy⟩, fun c ⟨M, hV, hC⟩ => bb_cost_lower hK size two κlim B L hα hα1 M hV hC⟩⟩

end PriceOfTable.BW
