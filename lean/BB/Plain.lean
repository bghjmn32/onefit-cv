import BB.ClassBB
/-! # The textbook interval on sequences with `C/D → 0` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- The textbook interval `R̂ ± z_{α/2}√(D̂/n)`, written as a method that reads only the loss
table. -/
noncomputable def plainT (K : ℕ) (α : ℝ) : TableOnly K where
  seed _ := Unit
  mSeed _ := inferInstance
  law _ := Measure.dirac ()
  probLaw _ := inferInstance
  region b := {y | (y.1.1, y.2) ∈ {u : (Pt K b → ℝ) × ℝ | |Rhat u.1 - u.2|
    ≤ plainWidth ((K : ℝ) * b) α (Dhat u.1) / 2}}
  meas b := by
    have m1 : Measurable fun u : (Pt K b → ℝ) × ℝ => |Rhat u.1 - u.2| :=
      ((measurable_Rhat.comp measurable_fst).sub measurable_snd).abs
    have m2 : Measurable fun u : (Pt K b → ℝ) × ℝ => plainWidth ((K : ℝ) * b) α (Dhat u.1) / 2 := by
      unfold plainWidth
      exact (((measurable_Dhat.comp measurable_fst).div_const _).sqrt.const_mul _).div_const _
    have m3 : Measurable fun y : ((Pt K b → ℝ) × Unit) × ℝ => (y.1.1, y.2) := by fun_prop
    exact m3 (measurableSet_le m1 m2)

lemma plain_cover_step {K b : ℕ} {α s D S n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hn : 0 < n) (hD : 0 ≤ D) (hS : S ≤ (1 + s / 3) * D) (T : Pt K b → ℝ) (r : ℝ)
    (h1 : |r| ≤ zq (α / 2) * √(1 - s) * √(S / n)) (h2 : |Dhat T - D| ≤ s / 3 * D) :
    |r| ≤ plainWidth n α (Dhat T) / 2 := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h3 : (1 - s / 3) * D ≤ Dhat T := by have := (abs_le.1 h2).1; linarith
  have h4 : √(1 - s) * √(S / n) ≤ √(Dhat T / n) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 - s)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc (1 - s) * S ≤ (1 - s) * ((1 + s / 3) * D) := mul_le_mul_of_nonneg_left hS (by linarith)
      _ ≤ (1 - s / 3) * D := by
          have h5 : 0 ≤ s * D := mul_nonneg hs0.le hD
          have h6 : 0 ≤ s * (s * D) := mul_nonneg hs0.le h5
          nlinarith
      _ ≤ _ := h3
  calc |r| ≤ zq (α / 2) * (√(1 - s) * √(S / n)) := by rw [← mul_assoc]; exact h1
    _ ≤ zq (α / 2) * √(Dhat T / n) := mul_le_mul_of_nonneg_left h4 hz.le
    _ = _ := by unfold plainWidth; ring

section
variable {K : ℕ} {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)] {ℓ : ∀ m, Rule (Z m)}
  {P : ∀ m, Measure (Z m)}

theorem plain_valid_easy (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h : InClass K b ℓ P)
    (h0 : Tendsto (fun m => Cn K (b m) (ℓ m) (P m) / Dn K (b m) (ℓ m) (P m)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ m in atTop, 1 - α - η
      ≤ coverage K (b m) (ℓ m) (P m) ((plainT K α).law (b m)) ((plainT K α).region (b m)) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  have hc : Tendsto (fun s : ℝ => Phi (zq (α / 2) * √(1 - s))) (𝓝[>] 0) (𝓝 (1 - α / 2)) := by
    have : Continuous fun s : ℝ => Phi (zq (α / 2) * √(1 - s)) := Phi_continuous.comp (by fun_prop)
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hPz] using this
  have ev1 := hc.eventually (lt_mem_nhds (by linarith : 1 - α / 2 - η / 8 < 1 - α / 2))
  have ev2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, hs, hs0, hs1⟩ := (ev1.and ev2).exists
  set t := zq (α / 2) * √(1 - s) with ht
  have hneg : Phi (-t) = 1 - Phi t := Phi_neg t
  have e1 := (h.normal t).eventually (lt_mem_nhds (by linarith : Phi t - η / 8 < Phi t))
  have e2 := (h.normal (-t)).eventually (gt_mem_nhds (by linarith : Phi (-t) < Phi (-t) + η / 8))
  have e3 := (h.consistent (s / 3) (by linarith)).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 8))
  have e4 := h0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < s / 3))
  filter_upwards [e1, e2, e3, e4] with m a1 a2 a3 a4
  have := h.prob m
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := h.two m; omega : 0 < b m)
  have hn : (0 : ℝ) < (K : ℝ) * b m := by positivity
  have hD := h.posD m
  set D := Dn K (b m) (ℓ m) (P m) with hDd
  set S := D + Cn K (b m) (ℓ m) (P m) with hSd
  set σ := √(S / ((K : ℝ) * b m)) with hσ
  have hS : S ≤ (1 + s / 3) * D := by
    have := (div_lt_iff₀ hD).1 a4
    rw [hSd]; linarith
  show 1 - α - η ≤ covOn (sampleLaw K (b m) (P m)) (lossTable (ℓ m)) (Rbar (ℓ m) (P m)) (Measure.dirac ()) _
  have ecov := covOn_dirac (sampleLaw K (b m) (P m)) (lossTable (ℓ m)) (Rbar (ℓ m) (P m))
    {u : (Pt K (b m) → ℝ) × ℝ | |Rhat u.1 - u.2| ≤ plainWidth ((K : ℝ) * b m) α (Dhat u.1) / 2}
  refine le_trans ?_ ecov.ge
  let err : (Pt K (b m) → Z m) → ℝ := fun x => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x
  let G : Set (Pt K (b m) → Z m) := {x | (lossTable (ℓ m) x, Rbar (ℓ m) (P m) x) ∈
    {u : (Pt K (b m) → ℝ) × ℝ | |Rhat u.1 - u.2| ≤ plainWidth ((K : ℝ) * b m) α (Dhat u.1) / 2}}
  let B : Set (Pt K (b m) → Z m) := {x | s / 3 * D < |Dhat (lossTable (ℓ m) x) - D|}
  have sub : {x | err x ≤ t * σ} ⊆ (G ∪ B) ∪ {x | err x ≤ -t * σ} := fun x hx => by
    by_contra hno
    have hx' : err x ≤ t * σ := hx
    have n1 : x ∉ G := fun hh => hno (Or.inl (Or.inl hh))
    have n2 : ¬ s / 3 * D < |Dhat (lossTable (ℓ m) x) - D| := fun hh => hno (Or.inl (Or.inr hh))
    have n3 : ¬ err x ≤ -t * σ := fun hh => hno (Or.inr hh)
    refine n1 (plain_cover_step hα hα1 hs0 hs1 hn hD.le hS (lossTable (ℓ m) x) (err x)
      (abs_le.2 ⟨?_, hx'⟩) (not_lt.1 n2))
    have := not_le.1 n3
    rw [neg_mul] at this
    exact this.le
  have u1 : (sampleLaw K (b m) (P m)).real {x | err x ≤ t * σ} ≤ (sampleLaw K (b m) (P m)).real G
      + (sampleLaw K (b m) (P m)).real B + (sampleLaw K (b m) (P m)).real {x | err x ≤ -t * σ} :=
    (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
  have b1 : Phi t - η / 8 < (sampleLaw K (b m) (P m)).real {x | err x ≤ t * σ} := a1
  have b2 : (sampleLaw K (b m) (P m)).real {x | err x ≤ -t * σ} < Phi (-t) + η / 8 := a2
  have b3 : (sampleLaw K (b m) (P m)).real B < η / 8 := a3
  show 1 - α - η ≤ (sampleLaw K (b m) (P m)).real G
  have hs' : 1 - α / 2 - η / 8 < Phi t := hs
  linarith

end

lemma vol_ball (x w : ℝ) : volume {r : ℝ | |x - r| ≤ w} = ENNReal.ofReal (2 * w) := by
  have : {r : ℝ | |x - r| ≤ w} = Icc (x - w) (x + w) := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, Real.volume_Icc]; congr 1; ring

lemma plain_meanWidth {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z}
    [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    meanWidth K b ℓ P ((plainT K α).law b) ((plainT K α).region b)
      ≤ ENNReal.ofReal (plainWidth ((K : ℝ) * b) α (Dn K b ℓ P)) := by
  have hμ := mu_pos hK (by omega : 1 ≤ b)
  have hc : 0 < √(1 + mu K b) := Real.sqrt_pos.2 (by linarith)
  have h := widened_meanWidth (P := P) hK hb hℓ h2 hα hα1
  rw [ENNReal.ofReal_mul hc.le] at h
  have e : meanWidth K b ℓ P ((widened K α).law b) ((widened K α).region b)
      = ENNReal.ofReal √(1 + mu K b) * meanWidth K b ℓ P ((plainT K α).law b) ((plainT K α).region b) := by
    unfold meanWidth
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun q => ?_
    show volume {r : ℝ | |Rhat (lossTable ℓ q.1) - r|
        ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ q.1)) / 2)}
      = ENNReal.ofReal √(1 + mu K b) * volume {r : ℝ | |Rhat (lossTable ℓ q.1) - r|
        ≤ plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ q.1)) / 2}
    rw [vol_ball, vol_ball, ← ENNReal.ofReal_mul hc.le]
    congr 1; ring
  rw [e] at h
  have h0 : ENNReal.ofReal √(1 + mu K b) ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 h

theorem plain_bb {K : ℕ} (hK : 2 ≤ K) (S : Env) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ A P, BBClass K S A P →
      Tendsto (fun m => Cn K (S.b m) (lossOf (A m) (S.ev m)) (P m)
        / Dn K (S.b m) (lossOf (A m) (S.ev m)) (P m)) atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ENNReal.ofReal (1 - α - η) ≤ bbCover (A m) (S.ev m) (P m)
        ((ofTable S (plainT K α)).law m) ((ofTable S (plainT K α)).region m)) ∧
    (ofTable S (plainT K α)).CostLe α 1 := by
  refine ⟨fun A P h h0 η hη => ?_, fun A P h η hη => Eventually.of_forall fun m => ?_⟩
  · filter_upwards [plain_valid_easy (by omega) hα hα1 h.cls h0 hη] with m hm
    have := (h.reg m).prob
    exact (ENNReal.ofReal_le_ofReal hm).trans (le_of_eq ofReal_measureReal)
  · have := (h.reg m).prob
    have h1 := plain_meanWidth (P := P m) hK (h.cls.two m) (h.cls.meas m) (h.cls.sq m) hα hα1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
    have hb' : (0 : ℝ) < S.b m := by exact_mod_cast (by have := h.cls.two m; omega : 0 < S.b m)
    have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hp := plainWidth_pos (n := (K : ℝ) * S.b m) (by positivity) (h.cls.posD m) hα hα1
    nlinarith

end PriceOfTable.BB
