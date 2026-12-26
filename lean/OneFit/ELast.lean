import OneFit.EDrop
/-! # Only `K` training runs in total

The models of the folds other than `q` are trained as usual. The `K`-th training run is not the ordinary model of fold `q`: it is
this model without a random group of points of fold `k`, chosen after the losses of fold `k` have been seen. It is used only to
read the missing term of the variance. The estimate is the average loss over the `K - 1` folds that have been scored. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs MeanClose Reads Exact Safe ranged capped pairTarget)

namespace OneFit

universe u

section Defs
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {Y : Type} [MeasurableSpace Y]

/-- The interval for the `K - 1` folds other than `q`: the variance estimate `w` is within `C ρ` of the true variance in mean, and
the interval built from it has the nominal coverage up to `C √ρ + C η`. -/
structure ExactOff (A : CVNet.CVArray Z K b) (P : Measure Z) (q : Fin K) (Q : Measure Y) (w : (CVNet.Pt K b → Z) × Y → ℝ)
    (C ρ η : ℝ) : Prop where
  cover : ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod Q).real
      {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)| ≤ z * √(w y)} - (1 - α)| ≤ C * √ρ + C * η
  integrable : Integrable (fun y => w y - s2Off A P q) ((CVNet.sampleLaw K b P).prod Q)
  mean : ∫ y, |w y - s2Off A P q| ∂(CVNet.sampleLaw K b P).prod Q ≤ C * ρ

/-- The interval for the `K - 1` folds other than `q` has at least the nominal coverage, up to the same error. -/
def SafeOff (A : CVNet.CVArray Z K b) (P : Measure Z) (q : Fin K) (Q : Measure Y) (w : (CVNet.Pt K b → Z) × Y → ℝ)
    (C ρ η : ℝ) : Prop :=
  ∀ z α : ℝ, CVNet.IsTwoSided z α → 1 - α - (C * √ρ + C * η) ≤ ((CVNet.sampleLaw K b P).prod Q).real
      {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)| ≤ z * √(w y)}

/-- The estimate of the missing term of the `K - 1` folds other than `q`. -/
noncomputable def ConeOff (A : CVNet.CVArray Z K b) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (t : Fin b → ℝ) : ℝ :=
  ((K : ℝ) - 2) / ((K : ℝ) - 1) * Cone A s M h k q x t

/-- What the run with `K` training runs in total gives, for the folds other than `q`. The sum `D̂ + Ĉ` is exact. Restricted to the
range from `0` to `κ D̂` it stays exact if the true variance is at most `κ` times its within-fold part. If the missing term is at
most `κ` times the within-fold part, the estimate with floor and cap is safe, and it is exact when the missing term is not
negative. -/
structure ReadsOff (A : CVNet.CVArray Z K b) (P : Measure Z) (q : Fin K) (Q : Measure Y) (Ĉ : (CVNet.Pt K b → Z) × Y → ℝ)
    (κ₀ C ρ η : ℝ) : Prop where
  plain : ExactOff A P q Q (fun y => DhatOff A q y.1 + Ĉ y) C ρ η
  range : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → s2Off A P q ≤ κ * DnOff A P q →
    ExactOff A P q Q (fun y => ranged κ (DhatOff A q y.1) (Ĉ y)) C ρ η
  safe : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → s2Off A P q - DnOff A P q ≤ κ * DnOff A P q →
    SafeOff A P q Q (fun y => capped κ (DhatOff A q y.1) (Ĉ y)) C ρ η
  safe_integrable : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → s2Off A P q - DnOff A P q ≤ κ * DnOff A P q →
    Integrable (fun y => capped κ (DhatOff A q y.1) (Ĉ y) - max (s2Off A P q) (DnOff A P q)) ((CVNet.sampleLaw K b P).prod Q)
  safe_mean : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → s2Off A P q - DnOff A P q ≤ κ * DnOff A P q →
    ∫ y, |capped κ (DhatOff A q y.1) (Ĉ y) - max (s2Off A P q) (DnOff A P q)| ∂(CVNet.sampleLaw K b P).prod Q ≤ C * ρ
  exact : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → s2Off A P q - DnOff A P q ≤ κ * DnOff A P q → DnOff A P q ≤ s2Off A P q →
    ExactOff A P q Q (fun y => capped κ (DhatOff A q y.1) (Ĉ y)) C ρ η

end Defs

namespace BlkE

theorem meanClose_scale {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {Q : Measure Y} {Ĉ : X × Y → ℝ}
    {c B a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (H : MeanClose μ Q Ĉ c B) : MeanClose μ Q (fun s => a * Ĉ s) (a * c) B := by
  have e : (fun s => |a * Ĉ s - a * c|) = fun s => a * |Ĉ s - c| := funext fun s => by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
  refine ⟨by rw [e]; exact H.bm.const_mul a, ?_⟩
  rw [e, integral_const_mul]
  have h0 : 0 ≤ ∫ s, |Ĉ s - c| ∂μ.prod Q := integral_nonneg fun s => abs_nonneg _
  exact (mul_le_of_le_one_left h0 ha1).trans H.mean

theorem ranged_scale {a : ℝ} (ha : 0 ≤ a) (κ D C : ℝ) : ranged κ (a * D) (a * C) = a * ranged κ D C := by
  unfold ranged
  rw [mul_min_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha, mul_zero]
  congr 1
  · congr 1; ring
  · ring

theorem capped_scale {a : ℝ} (ha : 0 ≤ a) (κ D C : ℝ) : capped κ (a * D) (a * C) = a * capped κ D C := by
  unfold capped
  rw [mul_add, mul_min_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha, mul_zero]
  congr 2
  ring

/-- The interval of `drop A q` with variance estimate `a w` is the interval of the remaining folds with variance estimate `w`. -/
theorem event_iff {n a r z w : ℝ} (ha : 0 < a) : |√n * (a * r)| ≤ z * √(a * w) ↔ |√(a * n) * r| ≤ z * √w := by
  have hs := Real.sqrt_pos.mpr ha
  have e1 : √n * (a * r) = √a * (√(a * n) * r) := by
    rw [Real.sqrt_mul ha.le]
    calc √n * (a * r) = √n * ((√a * √a) * r) := by rw [Real.mul_self_sqrt ha.le]
      _ = _ := by ring
  have e2 : z * √(a * w) = √a * (z * √w) := by rw [Real.sqrt_mul ha.le]; ring
  rw [e1, e2, abs_mul, abs_of_pos hs]
  exact mul_le_mul_iff_right₀ hs

end BlkE

section Convert
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {q : Fin K} {Y : Type}
  [MeasurableSpace Y] {Q : Measure Y}

/-- The two notations describe the same interval. -/
theorem drop_event (hK : 2 ≤ K) (hb : 0 < b) (z w : ℝ) (x : CVNet.Pt K b → Z) :
    |√((K : ℝ) * b) * ((drop A q).Rhat x - (drop A q).Rbar P x)| ≤ z * √(((K : ℝ) - 1) / K * w)
      ↔ |√(((K : ℝ) - 1) * b) * (RhatOff A q x - RbarOff A P q x)| ≤ z * √w := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have ha : 0 < ((K : ℝ) - 1) / K := div_pos (by linarith) (by linarith)
  have e : ((K : ℝ) - 1) * b = ((K : ℝ) - 1) / K * ((K : ℝ) * b) := by field_simp
  rw [drop_Rhat hK hb, drop_Rbar hK P, ← mul_sub, e]
  exact BlkE.event_iff ha

theorem ExactOff.of_drop (hK : 2 ≤ K) (hb : 0 < b) {w w' : (CVNet.Pt K b → Z) × Y → ℝ} {C ρ η : ℝ} (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hw : ∀ y, w' y = ((K : ℝ) - 1) / K * w y) (H : Exact (drop A q) P Q w' C ρ η) :
    ExactOff A P q Q w (2 * C) ρ η := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set a : ℝ := ((K : ℝ) - 1) / K with ha'
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have ha2 : 1 ≤ 2 * a := by rw [ha', ← mul_div_assoc, le_div_iff₀ (by linarith)]; linarith
  have e : (fun y => w' y - (drop A q).s2 P) = fun y => a * (w y - s2Off A P q) := funext fun y => by
    rw [hw, drop_s2 hK hb, mul_sub]
  have i0 := H.integrable
  have m0 := H.mean
  rw [e] at i0
  have e' : (fun y => |w' y - (drop A q).s2 P|) = fun y => a * |w y - s2Off A P q| := funext fun y => by
    rw [congrFun e y, abs_mul, abs_of_pos ha]
  rw [e', integral_const_mul] at m0
  refine ⟨fun z α hz => ?_, ?_, ?_⟩
  · have h1 := H.cover z α hz
    simp only [hw, ha', drop_event hK hb] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ C * √ρ := by positivity
    have h3 : 0 ≤ C * η := by positivity
    linarith
  · have i1 := i0.const_mul a⁻¹
    refine i1.congr (Filter.Eventually.of_forall fun y => ?_)
    show a⁻¹ * (a * (w y - s2Off A P q)) = _
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · have h0 : 0 ≤ ∫ y, |w y - s2Off A P q| ∂(CVNet.sampleLaw K b P).prod Q := integral_nonneg fun y => abs_nonneg _
    calc _ ≤ 2 * a * ∫ y, |w y - s2Off A P q| ∂(CVNet.sampleLaw K b P).prod Q := le_mul_of_one_le_left h0 ha2
      _ = 2 * (a * ∫ y, |w y - s2Off A P q| ∂(CVNet.sampleLaw K b P).prod Q) := by ring
      _ ≤ 2 * (C * ρ) := mul_le_mul_of_nonneg_left m0 (by norm_num)
      _ = _ := by ring

/-- **Conversion**: a guarantee for `drop A q` is a guarantee for the folds other than `q`. -/
theorem ReadsOff.of_drop [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 0 < b) {Ĉ Ĉ' : (CVNet.Pt K b → Z) × Y → ℝ} {κ₀ C ρ η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η) {M : ℝ} (hM : ∀ x k B ζ, |(drop A q).φ x k B ζ| ≤ M)
    (hw : ∀ y, Ĉ' y = ((K : ℝ) - 1) / K * Ĉ y) (H : Reads (drop A q) P Q Ĉ' κ₀ C ρ η) :
    ReadsOff A P q Q Ĉ κ₀ (2 * C) ρ η := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set a : ℝ := ((K : ℝ) - 1) / K with ha'
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have ha2 : 1 ≤ 2 * a := by rw [ha', ← mul_div_assoc, le_div_iff₀ (by linarith)]; linarith
  have es : (drop A q).s2 P = a * s2Off A P q := drop_s2 hK hb P
  have eD : (drop A q).Dn P = a * DnOff A P q := drop_Dn hK P
  have eC : (drop A q).Cn P = a * (s2Off A P q - DnOff A P q) := by
    rw [mul_sub, ← es, ← eD, (CVNet.s2_decomp hK (by omega) P (drop A q) hM).1]; ring
  have eDh : ∀ x, (drop A q).Dhat x = a * DhatOff A q x := fun x => drop_Dhat hK x
  have ec : ∀ κ y, capped κ ((drop A q).Dhat y.1) (Ĉ' y) = a * capped κ (DhatOff A q y.1) (Ĉ y) := fun κ y => by
    rw [eDh, hw, BlkE.capped_scale ha.le]
  have cap : ∀ κ : ℝ, s2Off A P q - DnOff A P q ≤ κ * DnOff A P q → (drop A q).Cn P ≤ κ * (drop A q).Dn P := fun κ h => by
    rw [eC, eD]
    calc _ ≤ a * (κ * DnOff A P q) := mul_le_mul_of_nonneg_left h ha.le
      _ = _ := by ring
  have em : ∀ κ y, capped κ ((drop A q).Dhat y.1) (Ĉ' y) - max ((drop A q).s2 P) ((drop A q).Dn P)
      = a * (capped κ (DhatOff A q y.1) (Ĉ y) - max (s2Off A P q) (DnOff A P q)) := fun κ y => by
    rw [ec, es, eD, ← mul_max_of_nonneg _ _ ha.le, mul_sub]
  refine ⟨ExactOff.of_drop hK hb hC hη (fun y => ?_) H.plain, fun κ h1 h2 h3 => ExactOff.of_drop hK hb hC hη (fun y => ?_)
    (H.range κ h1 h2 ?_), fun κ h1 h2 h3 z α hz => ?_, fun κ h1 h2 h3 => ?_, fun κ h1 h2 h3 => ?_,
    fun κ h1 h2 h3 h4 => ExactOff.of_drop hK hb hC hη (fun y => ec κ y) (H.exact κ h1 h2 (cap κ h3) ?_)⟩
  · show (drop A q).Dhat y.1 + Ĉ' y = a * (DhatOff A q y.1 + Ĉ y)
    rw [eDh, hw, mul_add]
  · show ranged κ ((drop A q).Dhat y.1) (Ĉ' y) = a * ranged κ (DhatOff A q y.1) (Ĉ y)
    rw [eDh, hw, BlkE.ranged_scale ha.le]
  · rw [es, eD]
    calc _ ≤ a * (κ * DnOff A P q) := mul_le_mul_of_nonneg_left h3 ha.le
      _ = _ := by ring
  · have g := H.safe κ h1 h2 (cap κ h3) z α hz
    simp only [ec, ha', drop_event hK hb] at g
    refine le_trans ?_ g
    have g1 : 0 ≤ C * √ρ := by positivity
    have g2 : 0 ≤ C * η := by positivity
    linarith
  · have g := (H.safe_integrable κ h1 h2 (cap κ h3)).const_mul a⁻¹
    refine g.congr (Filter.Eventually.of_forall fun y => ?_)
    show a⁻¹ * (capped κ ((drop A q).Dhat y.1) (Ĉ' y) - max ((drop A q).s2 P) ((drop A q).Dn P)) = _
    rw [em, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · have g := H.safe_mean κ h1 h2 (cap κ h3)
    simp only [em, abs_mul, abs_of_pos ha] at g
    rw [integral_const_mul] at g
    set I := ∫ y, |capped κ (DhatOff A q y.1) (Ĉ y) - max (s2Off A P q) (DnOff A P q)| ∂(CVNet.sampleLaw K b P).prod Q with hI
    have h0 : 0 ≤ I := integral_nonneg fun y => abs_nonneg _
    calc I ≤ 2 * a * I := le_mul_of_one_le_left h0 ha2
      _ = 2 * (a * I) := by ring
      _ ≤ 2 * (C * ρ) := mul_le_mul_of_nonneg_left g (by norm_num)
      _ = _ := by ring
  · rw [eC]; exact mul_nonneg ha.le (by linarith)

end Convert

/-- **`K` training runs in total are enough.** The models of the folds other than `q` are trained as usual. The last training run
gives the model of fold `q` without a random group of about `h` points of fold `k`; the points of fold `q` are not scored for the
estimate. The interval for the average risk of the `K - 1` ordinary models, with the variance estimate `D̂ + (K-2)/(K-1) Ĉ₁`, has
the nominal coverage. The lower bound for the true variance concerns the folds other than `q`. -/
theorem last_fit_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hA : 0 ≤ A₀) (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨C₂, hC20, hC₂⟩ := H
  obtain ⟨C, hC0, hC⟩ := reads_of_close.{u} hK A₀ (c₀ / 2) Cω κ₀ C₂ (by positivity) hC20 hκ
  refine ⟨2 * C, by positivity, fun Z _ P _ b h A c₁ ℓ hb T h1 h2 hE k q hkq hv => ?_⟩
  have hb0 : 0 < b := by omega
  have hn := BlkE.mul_pos_of hK hb
  have hs : c₀ / 2 ≤ (drop A q).s2 P := by
    rw [drop_s2 hK hb0]
    have h3 : 1 / 2 ≤ ((K : ℝ) - 1) / K := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    calc c₀ / 2 = 1 / 2 * c₀ := by ring
      _ ≤ _ := mul_le_mul h3 hv hc.le (by linarith)
  have T' := dropTables T hA q hs
  have hη : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by have := T.one_le; positivity
  refine ReadsOff.of_drop hK hb0 hC0 hη (drop_bdd hA T.bdd)
    (Ĉ' := fun y => ((K : ℝ) - 2) / K * Cone A s A₀ h k q y.1 y.2) (fun y => ?_) ?_
  · show _ = ((K : ℝ) - 1) / K * (((K : ℝ) - 2) / ((K : ℝ) - 1) * Cone A s A₀ h k q y.1 y.2)
    have h4 : (K : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · refine hC Z P b h (drop A q) ℓ hb T' h1 _ _ _ ((measurable_Cone A s A₀ h k q).const_mul _) ?_
    rw [drop_Cn hK hb0 P hA T.bdd hE hkq]
    exact BlkE.meanClose_scale (div_nonneg (by linarith) (by linarith)) (by rw [div_le_one (by linarith)]; linarith)
      (hC₂ Z P b h A c₁ ℓ hb T h1 h2 k q hkq)

end OneFit
