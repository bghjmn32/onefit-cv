import NetPrice.Fixed
/-! # Methods that see the whole sample -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v

section defs
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Keeps training procedure and sample size and replaces the population by `P`. -/
def swap (P : Measure I.Z) [hP : IsProbabilityMeasure P] (h : GDHyp I.S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) : Inst.{u} κ :=
  { I with P := P, hP := hP, hyp := h }

/-- Probability that the interval `[A, B]`, which sees the whole sample and possibly an
independent seed `ν`, covers `R̄`. -/
noncomputable def fullCover (ν : Measure 𝒰) (A B : I.Ω × 𝒰 → ℝ) : ℝ :=
  (I.law.prod ν).real {q | A q ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ B q}

/-- Expected width of the same interval (a reversed interval counts as width zero). -/
noncomputable def fullWidth (ν : Measure 𝒰) (A B : I.Ω × 𝒰 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (B q - A q) ∂I.law.prod ν

/-- The common yardstick `2 z_{α/2} √(max(D, s²)/n)`, the larger of the textbook width and the
true width. -/
noncomputable def ruler (α : ℝ) : ℝ := 2 * PriceOfTable.zq (α / 2) * √(max (I.cv.Dn I.P) (I.cv.s2 I.P) / I.n)

end defs

/-- Reading only the loss table, the factor `ρ` is attainable on the subclass `𝒞` at `b` samples
per fold: for every training procedure there is a measurable interval (possibly with a seed) such
that, for every population for which the instance lies in `𝒞` and `s² ≥ σ²`, the coverage is at
least `1-α` and the expected width at most `ρ` times the yardstick. -/
def TabOn (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∀ I₀ : Inst.{0} κ, I₀.b = b →
    ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
      (A B : (Pt κ.K I₀.b → ℝ) × 𝒰 → ℝ), Measurable A ∧ Measurable B ∧
        ∀ (P : Measure I₀.Z) [IsProbabilityMeasure P] (h : GDHyp I₀.S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp),
          𝒞 (swap I₀ P h) → σ ^ 2 ≤ (swap I₀ P h).cv.s2 P →
            1 - α ≤ tableCover (swap I₀ P h) ν A B ∧
            tableWidth (swap I₀ P h) ν A B ≤ ENNReal.ofReal (ρ * ruler (swap I₀ P h) α)

/-- As `TabOn`, word for word, for methods that see the whole sample. -/
def FullOn (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∀ I₀ : Inst.{0} κ, I₀.b = b →
    ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
      (A B : (Pt κ.K I₀.b → I₀.Z) × 𝒰 → ℝ), Measurable A ∧ Measurable B ∧
        ∀ (P : Measure I₀.Z) [IsProbabilityMeasure P] (h : GDHyp I₀.S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp),
          𝒞 (swap I₀ P h) → σ ^ 2 ≤ (swap I₀ P h).cv.s2 P →
            1 - α ≤ fullCover (swap I₀ P h) ν A B ∧
            fullWidth (swap I₀ P h) ν A B ≤ ENNReal.ofReal (ρ * ruler (swap I₀ P h) α)

/-- The price of reading only the loss table. -/
noncomputable def priceTab (κ : Const) (𝒞 : Inst.{0} κ → Prop) (α : ℝ) : ℝ :=
  sInf {ρ : ℝ | ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → TabOn κ 𝒞 σ α ρ b}

/-- The price of seeing the whole sample (and therefore the whole training process). -/
noncomputable def priceFull (κ : Const) (𝒞 : Inst.{0} κ → Prop) (α : ℝ) : ℝ :=
  sInf {ρ : ℝ | ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → FullOn κ 𝒞 σ α ρ b}

theorem fullOn_sub {κ : Const} {𝒞 𝒞' : Inst.{0} κ → Prop} (h : ∀ I, 𝒞 I → 𝒞' I) {σ α ρ : ℝ} {b : ℕ} :
    FullOn κ 𝒞' σ α ρ b → FullOn κ 𝒞 σ α ρ b := fun H I₀ hb => by
  obtain ⟨𝒰, m, ν, hν, A, B, mA, mB, G⟩ := H I₀ hb
  exact ⟨𝒰, m, ν, hν, A, B, mA, mB, fun P _ hh hc hs => G P hh (h _ hc) hs⟩

section meas
variable {κ : Const} (I : Inst.{u} κ)

lemma measurable_tbl' : Measurable fun x : I.Ω => tbl I x := Measurable.of_eval fun p =>
  (I.cv.meas p.1 ∅).comp (measurable_id.prodMk (measurable_pi_apply p))

lemma measurable_Rhat' : Measurable fun x : I.Ω => I.cv.Rhat x := by
  unfold CVArray.Rhat
  exact (Finset.measurable_fun_sum _ fun p _ => (measurable_pi_apply p).comp (measurable_tbl' I)).div_const _

lemma measurable_Rbar' : Measurable fun x : I.Ω => I.cv.Rbar I.P x := by
  unfold CVArray.Rbar CVArray.risk
  exact (Finset.measurable_fun_sum _ fun k _ =>
    ((I.cv.meas k ∅).stronglyMeasurable.integral_prod_right' (ν := I.P)).measurable).div_const _

end meas

theorem fullOn_of_tabOn {κ : Const} {𝒞 : Inst.{0} κ → Prop} {σ α ρ : ℝ} {b : ℕ} (H : TabOn κ 𝒞 σ α ρ b) :
    FullOn κ 𝒞 σ α ρ b := fun I₀ hb => by
  obtain ⟨𝒰, m, ν, hν, A, B, mA, mB, G⟩ := H I₀ hb
  have mt : Measurable fun q : I₀.Ω × 𝒰 => (tbl I₀ q.1, q.2) :=
    ((measurable_tbl' I₀).comp measurable_fst).prodMk measurable_snd
  exact ⟨𝒰, m, ν, hν, fun q => A (tbl I₀ q.1, q.2), fun q => B (tbl I₀ q.1, q.2), mA.comp mt, mB.comp mt,
    fun P _ h hc hs => G P h hc hs⟩

/-- The seed used by the interval read along the training trajectory: the design of the sources
and a set of signs. -/
def Seed (K b h : ℕ) : Type := {a // a ∈ srcs K b h} × (Pt K b → Bool)

section seed
variable {K b h : ℕ}

noncomputable instance : Fintype (Seed K b h) := by unfold Seed; classical infer_instance
instance : MeasurableSpace (Seed K b h) := ⊤
instance : MeasurableSingletonClass (Seed K b h) := ⟨fun _ => trivial⟩

lemma seed_nonempty (hb : h ≤ b) : Nonempty (Seed K b h) :=
  ⟨(⟨_, (Pooled.srcs_nonempty hb).choose_spec⟩, fun _ => true)⟩

/-- The uniform seed. -/
noncomputable def seedM (K b h : ℕ) : Measure (Seed K b h) := (Fintype.card (Seed K b h) : ℝ≥0∞)⁻¹ • Measure.count

lemma seedM_prob (hb : h ≤ b) : IsProbabilityMeasure (seedM K b h) := ⟨by
  have := seed_nonempty (K := K) hb
  rw [seedM, smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, smul_eq_mul]
  have h0 : (Fintype.card (Seed K b h) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)⟩

lemma lintegral_seedM (hb : h ≤ b) {f : Seed K b h → ℝ} (hf : ∀ s, 0 ≤ f s)
    {g : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ} (hg : ∀ s : Seed K b h, f s = g s.1.1 s.2) :
    ∫⁻ s, ENNReal.ofReal (f s) ∂seedM K b h = ENNReal.ofReal (srcMean h fun a => signMean fun e => g a e) := by
  have := seed_nonempty (K := K) hb
  have hc : (0 : ℝ) < Fintype.card (Seed K b h) := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ s : Seed K b h, f s = ∑ a ∈ srcs K b h, ∑ e : Pt K b → Bool, g a e := by
    calc ∑ s : Seed K b h, f s = ∑ s : {a // a ∈ srcs K b h} × (Pt K b → Bool), g s.1.1 s.2 := by
          refine Fintype.sum_equiv (Equiv.refl _) _ _ fun s => hg s
      _ = ∑ a : {a // a ∈ srcs K b h}, ∑ e : Pt K b → Bool, g a.1 e := Fintype.sum_prod_type _
      _ = _ := Finset.sum_coe_sort (srcs K b h) fun a => ∑ e : Pt K b → Bool, g a e
  have h2 : (Fintype.card (Seed K b h) : ℝ) = (srcs K b h).card * (2 : ℝ) ^ (K * b) := by
    have e1 : Fintype.card (Seed K b h) = Fintype.card ({a // a ∈ srcs K b h} × (Pt K b → Bool)) :=
      Fintype.card_congr (Equiv.refl _)
    rw [e1, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; ring
  rw [seedM, lintegral_smul_measure, lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun s _ => hf s, h1,
    smul_eq_mul]
  have h3 : (Fintype.card (Seed K b h) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Fintype.card (Seed K b h) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold srcMean signMean
  rw [← Finset.sum_div, h2]
  field_simp

end seed

lemma size_h {b : ℕ} (hb : 16 ≤ b) : (b : ℝ) ^ (1 / 4 : ℝ) ≤ (⌈(b : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℝ) ∧
    (⌈(b : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℝ) ≤ (b : ℝ) ^ (1 - 1 / 4 : ℝ) ∧ ⌈(b : ℝ) ^ (1 / 4 : ℝ)⌉₊ ≤ b := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hb1 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨y, hy⟩ : ∃ y, y = (b : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hy2 : 2 ≤ y := by
    have h1 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hy, h1]; exact Real.rpow_le_rpow (by norm_num) hb1 (by norm_num)
  have hy3 : (b : ℝ) ^ (1 - 1 / 4 : ℝ) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
  have hy4 : (b : ℝ) = y ^ 4 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
  have h1 : (⌈y⌉₊ : ℝ) ≤ y ^ 3 := by
    have h2 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ y)).le
    nlinarith [mul_self_nonneg (y - 1), mul_nonneg (by linarith : 0 ≤ y) (mul_self_nonneg (y - 1))]
  rw [← hy, hy3]
  refine ⟨Nat.le_ceil _, h1, ?_⟩
  have h3 : (⌈y⌉₊ : ℝ) ≤ b := h1.trans (by
    rw [hy4]; exact pow_le_pow_right₀ (by linarith) (by norm_num))
  exact_mod_cast h3

/-- Left endpoint `R̂ - z √(V̂ᵗʳ/n)` of the interval read along the training trajectory; the seed
provides the design of the sources and the signs. It uses the sample and the training procedure
only, not the population. -/
noncomputable def loF {κ : Const} (I : Inst.{u} κ) (h : ℕ) (z : ℝ) (q : I.Ω × Seed κ.K I.b h) : ℝ :=
  I.cv.Rhat q.1 - z * √(I.Vtr h 1 true q.2.1.1 q.2.2 q.1 / I.n)

/-- Right endpoint. -/
noncomputable def hiF {κ : Const} (I : Inst.{u} κ) (h : ℕ) (z : ℝ) (q : I.Ω × Seed κ.K I.b h) : ℝ :=
  I.cv.Rhat q.1 + z * √(I.Vtr h 1 true q.2.1.1 q.2.2 q.1 / I.n)

section trace
variable {κ : Const} (I : Inst.{u} κ) {h : ℕ}

lemma am_V (hh : 1 ≤ h) (hb : h ≤ I.b) (s : Seed κ.K I.b h) : ScoreAux.AM I.law fun x => I.Vtr h 1 true s.1.1 s.2 x :=
  Pooled.am_Vtr I ⟨h, s.1.1, 1, true, hh, hb, Pooled.mem_srcs.1 s.1.2, by rw [sub_self, abs_zero]; positivity⟩ s.2

lemma measurable_loF (hh : 1 ≤ h) (hb : h ≤ I.b) (z : ℝ) : Measurable (loF I h z) :=
  measurable_from_prod_countable_left fun s =>
    (measurable_Rhat' I).sub ((((am_V I hh hb s).1.div_const _).sqrt).const_mul _)

lemma measurable_hiF (hh : 1 ≤ h) (hb : h ≤ I.b) (z : ℝ) : Measurable (hiF I h z) :=
  measurable_from_prod_countable_left fun s =>
    (measurable_Rhat' I).add ((((am_V I hh hb s).1.div_const _).sqrt).const_mul _)

lemma fullCover_trace (hh : 1 ≤ h) (hb : h ≤ I.b) (z : ℝ) :
    fullCover I (seedM κ.K I.b h) (loF I h z) (hiF I h z)
      = srcMean h (fun a => signMean fun e => I.law.real
          {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h 1 true a e x)}) := by
  have hν := seedM_prob (K := κ.K) hb
  have hn : 0 < I.n := I.n_pos
  have hsn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have mR : Measurable fun q : I.Ω × Seed κ.K I.b h => I.cv.Rbar I.P q.1 := (measurable_Rbar' I).comp measurable_fst
  have hS : MeasurableSet {q : I.Ω × Seed κ.K I.b h | loF I h z q ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ hiF I h z q} :=
    (measurableSet_le (measurable_loF I hh hb z) mR).inter (measurableSet_le mR (measurable_hiF I hh hb z))
  have e1 : ∀ s : Seed κ.K I.b h, I.law ((fun x => (x, s)) ⁻¹' {q : I.Ω × Seed κ.K I.b h |
      loF I h z q ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ hiF I h z q})
      = ENNReal.ofReal (I.law.real
        {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h 1 true s.1.1 s.2 x)}) := by
    intro s
    rw [ofReal_measureReal]
    congr 1
    ext x
    change (I.cv.Rhat x - z * √(I.Vtr h 1 true s.1.1 s.2 x / I.n) ≤ I.cv.Rbar I.P x
        ∧ I.cv.Rbar I.P x ≤ I.cv.Rhat x + z * √(I.Vtr h 1 true s.1.1 s.2 x / I.n))
      ↔ |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h 1 true s.1.1 s.2 x)
    rw [Real.sqrt_div' _ hn.le, abs_mul, abs_of_pos hsn, mul_div_assoc', ← le_div_iff₀' hsn, abs_le]
    constructor <;> rintro ⟨a1, a2⟩ <;> constructor <;> linarith
  have h0 : 0 ≤ srcMean h (fun a => signMean fun e => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h 1 true a e x)}) := by
    unfold CVNet.srcMean CVNet.signMean
    exact div_nonneg (Finset.sum_nonneg fun a _ => div_nonneg (Finset.sum_nonneg fun e _ => measureReal_nonneg)
      (by positivity)) (Nat.cast_nonneg _)
  unfold fullCover
  rw [measureReal_def, Measure.prod_apply_symm hS, lintegral_congr e1,
    lintegral_seedM hb (fun s => measureReal_nonneg)
      (g := fun a e => I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h 1 true a e x)})
      fun s => rfl]
  exact ENNReal.toReal_ofReal h0

lemma fullWidth_trace (hh : 1 ≤ h) (hb : h ≤ I.b) {z : ℝ} (hz : 0 ≤ z) :
    fullWidth I (seedM κ.K I.b h) (loF I h z) (hiF I h z)
      = ENNReal.ofReal (srcMean h (fun a => signMean fun e => ∫ x, 2 * z * √(I.Vtr h 1 true a e x / I.n) ∂I.law)) := by
  have hν := seedM_prob (K := κ.K) hb
  have mW : Measurable fun q : I.Ω × Seed κ.K I.b h => ENNReal.ofReal (hiF I h z q - loF I h z q) :=
    ((measurable_hiF I hh hb z).sub (measurable_loF I hh hb z)).ennreal_ofReal
  have e1 : ∀ s : Seed κ.K I.b h, ∫⁻ x, ENNReal.ofReal (hiF I h z (x, s) - loF I h z (x, s)) ∂I.law
      = ENNReal.ofReal (∫ x, 2 * z * √(I.Vtr h 1 true s.1.1 s.2 x / I.n) ∂I.law) := by
    intro s
    have mV := am_V I hh hb s
    have i1 : Integrable (fun x => 2 * z * √(I.Vtr h 1 true s.1.1 s.2 x / I.n)) I.law := by
      have i2 : Integrable (fun x => 1 + |I.Vtr h 1 true s.1.1 s.2 x / I.n|) I.law :=
        (integrable_const _).add ((mV.integrable.div_const _).abs)
      refine (i2.mono' (((mV.1.div_const _).sqrt).aestronglyMeasurable) (ae_of_all _ fun x => ?_)).const_mul _
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [le_abs_self (I.Vtr h 1 true s.1.1 s.2 x / I.n), abs_nonneg (I.Vtr h 1 true s.1.1 s.2 x / I.n)]
    rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => congrArg ENNReal.ofReal ?_
    change (I.cv.Rhat x + z * √(I.Vtr h 1 true s.1.1 s.2 x / I.n)) - (I.cv.Rhat x - z * √(I.Vtr h 1 true s.1.1 s.2 x / I.n)) = _
    ring
  unfold fullWidth
  rw [lintegral_prod_symm _ mW.aemeasurable, lintegral_congr e1]
  exact lintegral_seedM hb (fun s => integral_nonneg fun x => by positivity)
    (g := fun a e => ∫ x, 2 * z * √(I.Vtr h 1 true a e x / I.n) ∂I.law) fun s => rfl

end trace

theorem trace_full (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ z : ℝ, 0 < z ∧ ∃ N : ℕ, 16 ≤ N ∧ ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ h, h = ⌈(I.b : ℝ) ^ (1 / 4 : ℝ)⌉₊ →
      1 - α ≤ fullCover I (seedM κ.K I.b h) (loF I h z) (hiF I h z) ∧
      fullWidth I (seedM κ.K I.b h) (loF I h z) (hiF I h z)
        ≤ ENNReal.ofReal (ρ * (2 * PriceOfTable.zq (α / 2) * √(I.cv.s2 I.P / I.n))) := by
  obtain ⟨η, hη, hη2⟩ := exists_eta (m := 1) (ρ := ρ) one_pos (by rwa [Real.sqrt_one])
  rw [Real.sqrt_one, mul_one] at hη2
  obtain ⟨α', ha0, ha1, hz⟩ := exists_level h0 h1 hη
  have hz' : 0 < PriceOfTable.zq (α' / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hz0 : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨N₁, H₁⟩ := (trace_reading.{u} κ).2 σ hσ _ α' (twoSided_zq ha0 (by linarith)) (1 / 4) (by norm_num) (α - α')
    (by linarith)
  obtain ⟨N₂, H₂⟩ := trace_width.{u} κ hσ (τ := 1 / 4) (by norm_num) hη
  refine ⟨_, hz', max (max N₁ N₂) 16, le_max_right _ _, fun I hb hs h hh => ?_⟩
  have b1 : N₁ ≤ I.b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have b2 : N₂ ≤ I.b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  obtain ⟨g1, g2, g3⟩ := size_h ((le_max_right _ _).trans hb)
  rw [← hh] at g1 g2 g3
  have hh1 : 1 ≤ h := by
    have hb1 : (1 : ℝ) ≤ I.b := by exact_mod_cast (Nat.le_of_succ_le I.two_le_b)
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 (by norm_num)).trans g1
    exact_mod_cast this
  have hw : |(1 : ℝ) - 1| ≤ 2 * h / I.b := by rw [sub_self, abs_zero]; positivity
  rw [fullCover_trace I hh1 g3, fullWidth_trace I hh1 g3 hz'.le]
  constructor
  · have := (abs_le.1 (H₁ I h 1 true b1 g1 g2 hw hs)).1
    linarith
  · refine ENNReal.ofReal_le_ofReal ((H₂ I h 1 true b2 g1 g2 hw hs _ hz'.le).trans ?_)
    have k2 := Real.sqrt_nonneg (I.cv.s2 I.P / I.n)
    calc (1 + η) * (2 * PriceOfTable.zq (α' / 2) * √(I.cv.s2 I.P / I.n))
        ≤ (1 + η) * (2 * ((1 + η) * PriceOfTable.zq (α / 2)) * √(I.cv.s2 I.P / I.n)) := by gcongr
      _ = (1 + η) ^ 2 * (2 * PriceOfTable.zq (α / 2) * √(I.cv.s2 I.P / I.n)) := by ring
      _ ≤ ρ * (2 * PriceOfTable.zq (α / 2) * √(I.cv.s2 I.P / I.n)) := by gcongr

theorem fullOn_upper (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ N : ℕ, ∀ b, N ≤ b → FullOn κ (fun _ => True) σ α ρ b := by
  have hz0 : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨z, _, N, hN16, H⟩ := trace_full.{0} κ hσ h0 h1 hρ
  refine ⟨N, fun b hb I₀ hI => ?_⟩
  subst hI
  obtain ⟨g1, _, g3⟩ := size_h (hN16.trans hb)
  obtain ⟨h, hh⟩ : ∃ h, h = ⌈(I₀.b : ℝ) ^ (1 / 4 : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hh] at g1 g3
  have hh1 : 1 ≤ h := by
    have hb1 : (1 : ℝ) ≤ I₀.b := by exact_mod_cast (Nat.le_of_succ_le I₀.two_le_b)
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 (by norm_num)).trans g1
    exact_mod_cast this
  refine ⟨Seed κ.K I₀.b h, inferInstance, seedM κ.K I₀.b h, seedM_prob g3, loF I₀ h z, hiF I₀ h z,
    measurable_loF I₀ hh1 g3 z, measurable_hiF I₀ hh1 g3 z, fun P hP hyp _ hs => ?_⟩
  obtain ⟨k1, k2⟩ := H (swap I₀ P hyp) hb hs h hh
  refine ⟨k1, le_trans k2 (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold ruler
  have k3 : √((swap I₀ P hyp).cv.s2 P / (swap I₀ P hyp).n)
      ≤ √(max ((swap I₀ P hyp).cv.Dn P) ((swap I₀ P hyp).cv.s2 P) / (swap I₀ P hyp).n) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_max_right _ _) (swap I₀ P hyp).n_pos.le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 (by positivity)) (by linarith)

end NetPrice
