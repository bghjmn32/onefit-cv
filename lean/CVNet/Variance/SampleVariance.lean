import CVNet.StatBase
/-! # Sample variance and centring terms -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem integral_abs_le_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : BM f) {s : ℝ} (hs : 0 < s) : ∫ x, |f x| ∂μ ≤ (s * ∫ x, f x ^ 2 ∂μ + 1 / s) / 2 := by
  have h : ∫ x, |f x| ∂μ ≤ ∫ x, (s * f x ^ 2 + 1 / s) / 2 ∂μ := by
    refine integral_mono hf.abs.integrable ((((hf.pow 2).const_mul s).add (BM.const _)).div_const 2).integrable
      fun x => ?_
    show |f x| ≤ (s * f x ^ 2 + 1 / s) / 2
    have h1 : 0 ≤ (s * |f x| - 1) ^ 2 / s := by positivity
    have h2 : (s * |f x| - 1) ^ 2 / s = s * f x ^ 2 + 1 / s - 2 * |f x| := by
      rw [← sq_abs (f x)]; field_simp; ring
    linarith
  rw [integral_div, integral_add ((hf.pow 2).const_mul s).integrable (BM.const _).integrable,
    integral_const_mul] at h
  simpa using h

theorem integral_abs_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : BM f) (hg : BM g) {s : ℝ} (hs : 0 < s) :
    ∫ x, |f x * g x| ∂μ ≤ (s * ∫ x, f x ^ 2 ∂μ + (∫ x, g x ^ 2 ∂μ) / s) / 2 := by
  have h : ∫ x, |f x * g x| ∂μ ≤ ∫ x, (s * f x ^ 2 + g x ^ 2 / s) / 2 ∂μ := by
    refine integral_mono (hf.mul hg).abs.integrable
      ((((hf.pow 2).const_mul s).add ((hg.pow 2).div_const s)).div_const 2).integrable fun x => ?_
    show |f x * g x| ≤ (s * f x ^ 2 + g x ^ 2 / s) / 2
    have h1 : 0 ≤ (s * |f x| - |g x|) ^ 2 / s := by positivity
    have h2 : (s * |f x| - |g x|) ^ 2 / s = s * f x ^ 2 + g x ^ 2 / s - 2 * (|f x| * |g x|) := by
      rw [← sq_abs (f x), ← sq_abs (g x)]; field_simp; ring
    rw [abs_mul]
    linarith
  rwa [integral_div, integral_add ((hf.pow 2).const_mul s).integrable ((hg.pow 2).div_const s).integrable,
    integral_const_mul, integral_div] at h

theorem sum_sq_sub_mean {b : ℕ} (hb : b ≠ 0) (a : Fin b → ℝ) (c : ℝ) :
    ∑ i, (a i - (∑ u, a u) / b) ^ 2 = ∑ i, (a i - c) ^ 2 - (∑ i, (a i - c)) ^ 2 / b := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have e : ∀ d : ℝ, ∑ i, (a i - d) ^ 2 = ∑ i, a i ^ 2 - 2 * d * ∑ i, a i + b * d ^ 2 := by
    intro d
    have : ∀ i, (a i - d) ^ 2 = a i ^ 2 - 2 * d * a i + d ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have e2 : ∑ i, (a i - c) = ∑ i, a i - b * c := by simp [Finset.sum_sub_distrib]
  rw [e, e, e2]
  field_simp
  ring

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Sample variance of fold `k`. -/
noncomputable def Dfold (x : Pt K b → Z) (k : Fin K) : ℝ :=
  (∑ i : Fin b, (A.loss x (k, i) ∅ - (∑ u : Fin b, A.loss x (k, u) ∅) / b) ^ 2) / ((b : ℝ) - 1)

theorem Dhat_eq (x : Pt K b → Z) : A.Dhat x = (∑ k, A.Dfold x k) / K := rfl

theorem Dfold_sub (hb : 2 ≤ b) (x : Pt K b → Z) (k : Fin K) :
    A.Dfold x k - A.condVar P x k ∅
      = (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)
          - (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b + A.condVar P x k ∅) / ((b : ℝ) - 1) := by
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  unfold Dfold
  rw [sum_sq_sub_mean (by omega) (fun i => A.loss x (k, i) ∅) (A.risk P x k ∅)]
  have hJ : ∀ i : Fin b, A.J P x (k, i) ∅ = A.loss x (k, i) ∅ - A.risk P x k ∅ := fun i => rfl
  simp only [hJ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The row average subtracted by the leave-one-out centring. -/
noncomputable def rowAvg (x : Pt K b → Z) (p q : Pt K b) : ℝ :=
  (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), A.Delta P x (p.1, u) q) / ((b : ℝ) - 1)

theorem card_ne (i : Fin b) : ((univ.filter (fun u : Fin b => u ≠ i)).card : ℝ) = (b : ℝ) - 1 := by
  have h : univ.filter (fun u : Fin b => u ≠ i) = univ.erase i := by
    ext u; simp
  have hb : 1 ≤ b := by have := i.2; omega
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.cast_sub hb]
  simp

theorem center_delTable (hb : 2 ≤ b) (x : Pt K b → Z) (p q : Pt K b) :
    center (A.delTable x) p q = A.Delta P x p q - A.rowAvg P x p q := by
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set c : ℝ := if p.1 = q.1 then 0 else A.risk P x p.1 ∅ - A.risk P x p.1 {q} with hc
  have h : ∀ u : Fin b, A.delTable x (p.1, u) q = A.Delta P x (p.1, u) q + c := by
    intro u
    by_cases hpq : p.1 = q.1
    · simp [delTable, Delta, hc, hpq]
    · simp only [delTable, Delta, hc, hpq, ite_false, dJ, J, insert_empty_eq]
      ring
  have hp := h p.2
  simp only [Prod.mk.eta] at hp
  unfold center rowAvg
  rw [hp, Finset.sum_congr rfl fun u _ => h u, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    card_ne, add_div, mul_div_cancel_left₀ _ hb1]
  ring

variable [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

theorem bm_Dfold (k : Fin K) : BM fun x => A.Dfold x k :=
  (BM.sum _ fun i _ => ((A.bm_loss hM (k, i) ∅).sub
    ((BM.sum _ fun u _ => A.bm_loss hM (k, u) ∅).div_const _)).pow 2).div_const _

theorem bm_rowAvg (p q : Pt K b) : BM fun x => A.rowAvg P x p q :=
  (BM.sum _ fun u _ => A.bm_Delta P hM (p.1, u) q).div_const _

theorem integral_sq_sum_Jsq (k : Fin K) :
    ∫ x, (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)) ^ 2 ∂sampleLaw K b P ≤ b * (16 * M ^ 4) := by
  have bt : ∀ i : Fin b, BM fun x => A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅ := fun i =>
    ((A.bm_J P hM (k, i) ∅).pow 2).sub (A.bm_condVar P hM k ∅)
  rw [integral_sq_sum_orth univ (fun i _ => bt i)]
  · have h1 : ∀ i ∈ (univ : Finset (Fin b)),
        ∫ x, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅) ^ 2 ∂sampleLaw K b P ≤ 16 * M ^ 4 := by
      intro i _
      have h2 : ∫ x, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅) ^ 2 ∂sampleLaw K b P
          ≤ ∫ _x, 16 * M ^ 4 ∂sampleLaw K b P := by
        refine integral_mono ((bt i).pow 2).integrable (BM.const _).integrable fun x => ?_
        show (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅) ^ 2 ≤ 16 * M ^ 4
        have hJ := A.abs_J_le P hM x (k, i) ∅
        have hJ2 : A.J P x (k, i) ∅ ^ 2 ≤ 4 * M ^ 2 := by
          rw [← sq_abs]
          calc |A.J P x (k, i) ∅| ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hJ 2
            _ = 4 * M ^ 2 := by ring
        obtain ⟨hc0, hc1⟩ := A.condVar_le P hM x k ∅
        have hJ0 := sq_nonneg (A.J P x (k, i) ∅)
        have h3 : |A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅| ≤ 4 * M ^ 2 := by
          rw [abs_le]
          constructor
          · nlinarith [sq_nonneg M]
          · linarith
        rw [← sq_abs]
        calc |A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅| ^ 2 ≤ (4 * M ^ 2) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h3 2
          _ = 16 * M ^ 4 := by ring
      simpa using h2
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    simp
  · intro i _ j _ hij
    obtain ⟨G, hG⟩ := (bt j).2
    have hne : ((k, i) : Pt K b) ≠ (k, j) := fun e => hij (congrArg Prod.snd e)
    have h := A.integral_J_sq_mul P hM (k, i) ∅ (bt j).1 hG fun x z => by
      rw [A.J_update P x (k, j) ∅ (k, i) z hne (Or.inl rfl), A.condVar_update P x k ∅ (k, i) z (Or.inl rfl)]
    have b1 := ((A.bm_J P hM (k, i) ∅).pow 2).mul (bt j)
    have b2 := (A.bm_condVar P hM k ∅).mul (bt j)
    simp only [sub_mul]
    rw [integral_sub b1.integrable b2.integrable, h, sub_self]

theorem integral_dJ_mul_same {p p' : Pt K b} (hpp : p ≠ p') (h : p.1 = p'.1) (q q' : Pt K b) :
    ∫ x, A.dJ P x p q ∅ * A.dJ P x p' q' ∅ ∂sampleLaw K b P = 0 := by
  obtain ⟨hgm, G, hG⟩ := A.bm_dJ P hM p' q' ∅
  have hup : ∀ (x : Pt K b → Z) (z : Z), A.dJ P (Function.update x p z) p' q' ∅ = A.dJ P x p' q' ∅ := by
    intro x z
    unfold dJ
    rw [A.J_update P x p' ∅ p z hpp (Or.inl h), A.J_update P x p' _ p z hpp (Or.inl h)]
  have h1 := A.integral_J_mul P hM p ∅ hgm hG hup
  have h2 := A.integral_J_mul P hM p (insert q ∅) hgm hG hup
  have b1 := (A.bm_J P hM p ∅).mul (A.bm_dJ P hM p' q' ∅)
  have b2 := (A.bm_J P hM p (insert q ∅)).mul (A.bm_dJ P hM p' q' ∅)
  have hx : ∀ x, A.dJ P x p q ∅ * A.dJ P x p' q' ∅
      = A.J P x p ∅ * A.dJ P x p' q' ∅ - A.J P x p (insert q ∅) * A.dJ P x p' q' ∅ := by
    intro x
    rw [← sub_mul]; rfl
  simp only [hx]
  rw [integral_sub b1.integrable b2.integrable, h1, h2, sub_zero]

end CVArray

theorem integral_abs_sum_le {ι X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, BM (f i)) : ∫ x, |∑ i ∈ s, f i x| ∂μ ≤ ∑ i ∈ s, ∫ x, |f i x| ∂μ := by
  rw [← integral_finsetSum _ fun i hi => (hf i hi).abs.integrable]
  exact integral_mono (BM.sum s hf).abs.integrable (BM.sum s fun i hi => (hf i hi).abs).integrable
    fun x => Finset.abs_sum_le_sum_abs _ _

theorem integral_sq_le_of_four {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : BM f) {n Λ : ℝ} (hn : 0 < n) (hΛ : 1 ≤ Λ) (h4 : ∫ x, f x ^ 4 ∂μ ≤ Λ / n ^ 2) :
    ∫ x, f x ^ 2 ∂μ ≤ Λ / n := by
  have h := integral_abs_le_of_sq (μ := μ) (hf.pow 2) hn
  have e1 : ∀ x, |f x ^ 2| = f x ^ 2 := fun x => abs_of_nonneg (sq_nonneg _)
  have e2 : ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 := fun x => by ring
  simp only [e1, e2] at h
  have h5 : n * ∫ x, f x ^ 4 ∂μ ≤ Λ / n :=
    (mul_le_mul_of_nonneg_left h4 hn.le).trans (le_of_eq (by field_simp))
  have h6 : 1 / n ≤ Λ / n := div_le_div_of_nonneg_right hΛ hn.le
  linarith

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

omit [IsProbabilityMeasure P] in
theorem bm_delTable (p q : Pt K b) : BM fun x => A.delTable x p q :=
  BM.ite _ (fun _ => (A.bm_loss hM p ∅).sub (A.bm_loss hM p {q})) fun _ => BM.const 0

omit [IsProbabilityMeasure P] in
theorem bm_Dhat : BM fun x => A.Dhat x :=
  (BM.sum _ fun k _ => A.bm_Dfold hM k).div_const _

theorem bm_QΔ : BM fun x => Qform (A.Delta P x) :=
  (BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _
    (fun _ => (A.bm_Delta P hM p q).mul (A.bm_Delta P hM q p)) fun _ => BM.const 0).div_const _

omit [IsProbabilityMeasure P] in
theorem bm_center (p q : Pt K b) : BM fun x => center (A.delTable x) p q :=
  (A.bm_delTable hM p q).sub ((BM.sum _ fun u _ => A.bm_delTable hM (p.1, u) q).div_const _)

omit [IsProbabilityMeasure P] in
theorem bm_Qcenter : BM fun x => Qform (center (A.delTable x)) :=
  (BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _
    (fun _ => (A.bm_center hM p q).mul (A.bm_center hM q p)) fun _ => BM.const 0).div_const _

end CVArray
end CVNet
