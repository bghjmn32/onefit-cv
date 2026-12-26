import PriceLean.Held
import PriceLean.Upper
/-! # Random learners that are blind to the split -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Count
variable {K b : ℕ}

lemma sum_off_le {M : Pt K b → Pt K b → ℝ} {s : Pt K b → ℝ}
    (h : ∀ p q : Pt K b, p.1 ≠ q.1 → 2 * M p q ≤ s p + s q) :
    ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else M p q)
      ≤ ∑ p, (((K - 1) * b : ℕ) : ℝ) * s p := by
  have e1 : ∀ p q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else M p q)
      ≤ ((if p.1 = q.1 then 0 else s p) + (if p.1 = q.1 then 0 else s q)) / 2 := fun p q => by
    by_cases hf : p.1 = q.1
    · simp [hf]
    · simp only [hf, ite_false]
      have := h p q hf
      linarith
  have e2 : ∀ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else s p)
      = (((K - 1) * b : ℕ) : ℝ) * s p := fun p => by
    have : ∀ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else s p)
        = if q ∈ outFold K b p.1 then s p else 0 := fun q => by
      by_cases hf : p.1 = q.1
      · have hn : q ∉ outFold K b p.1 := fun t => mem_outFold.1 t hf.symm
        rw [ite_eq_left hf, ite_eq_right hn]
      · have hn : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
        rw [ite_eq_right hf, ite_eq_left hn]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul]
  have e3 : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else s q)
      = ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else s p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hf : p.1 = q.1
    · simp [hf]
    · simp [hf, Ne.symm hf]
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => e1 p q).trans (le_of_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [e3]
  simp only [e2]; ring

lemma alt_powerset_eq {α : Type*} (G : ℕ → ℝ) (B : Finset α) :
    ∑ A ∈ B.powerset, (-1 : ℝ) ^ B.card * (-1) ^ A.card * G A.card = (fwdDiff (1 : ℕ))^[B.card] G 0 := by
  rw [Finset.sum_powerset_apply_card (fun m => (-1 : ℝ) ^ B.card * (-1) ^ m * G m), fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ B.card := by have := Finset.mem_range.1 hm; omega
  have e : (-1 : ℝ) ^ B.card * (-1) ^ m = (-1) ^ (B.card - m) := by
    rw [← pow_add, show B.card + m = (B.card - m) + 2 * m by omega, pow_add, pow_mul]; simp
  rw [e]
  simp [zsmul_eq_mul]; ring

end Count

section Main
variable {𝒲 Z : Type*} [MeasurableSpace 𝒲] [MeasurableSpace Z] {K b : ℕ} {ω : Measure 𝒲}
  {P : Measure Z} {g : Learner 𝒲 Z K b}

/-- Abstract form of "blind to the split": after averaging over the exogenous state, `g_p(A)`
depends only on `|A|` for subsets `A` of the points outside the fold. -/
def AvgSym (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : Prop :=
  ∀ (p : Pt K b) (A A' : Finset (Pt K b)), A ⊆ outFold K b p.1 → A' ⊆ outFold K b p.1 →
    A.card = A'.card → gGam ω P g p A = gGam ω P g p A'

lemma AvgSym.curve (hs : AvgSym ω P g) (p : Pt K b) :
    ∃ G : ℕ → ℝ, ∀ A ⊆ outFold K b p.1, gGam ω P g p A = G A.card := by
  classical
  refine ⟨fun j => if h : ∃ A ⊆ outFold K b p.1, A.card = j then gGam ω P g p h.choose else 0, fun A hA => ?_⟩
  have h : ∃ A' ⊆ outFold K b p.1, A'.card = A.card := ⟨A, hA, rfl⟩
  show _ = if h : ∃ A' ⊆ outFold K b p.1, A'.card = A.card then gGam ω P g p h.choose else 0
  rw [dite_eq_left h]
  exact hs p A _ hA h.choose_spec.1 h.choose_spec.2.symm

variable [IsProbabilityMeasure ω] [IsProbabilityMeasure P]

lemma Held.curve_diff (h : Held ω P g) {p : Pt K b} {G : ℕ → ℝ}
    (hG : ∀ A ⊆ outFold K b p.1, gGam ω P g p A = G A.card) {j : ℕ} (hj : j ≤ (K - 1) * b) :
    0 ≤ (fwdDiff (1 : ℕ))^[j] G 0 := by
  obtain ⟨B, hB, rfl⟩ := Finset.exists_subset_card_eq (s := outFold K b p.1) (n := j) (by rwa [card_outFold])
  have h0 : 0 ≤ ∫ w, ∑ A ∈ B.powerset, (-1 : ℝ) ^ B.card * (-1) ^ A.card * gam P (gResid g P w) p A ∂ω := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.cent] with w hw
    have := two_diff (hw.meas p) (hw.sq p) {p} B
    simp only [← Finset.insert_eq] at this
    exact this
  rw [integral_finsetSum _ fun A _ => (h.integrable_gam p A).const_mul _] at h0
  refine h0.trans (le_of_eq ?_)
  rw [← alt_powerset_eq G B]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [integral_const_mul, ← hG A ((Finset.mem_powerset.1 hA).trans hB)]; rfl

lemma Held.cross_avg (h : Held ω P g) {G : Pt K b → ℕ → ℝ}
    (hG : ∀ p, ∀ A ⊆ outFold K b p.1, gGam ω P g p A = G p A.card) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    2 * ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)
      ≤ (G p ((K - 2) * b + 1) - G p ((K - 2) * b)) + (G q ((K - 2) * b + 1) - G q ((K - 2) * b)) := by
  classical
  set B := outFold K b p.1 ∩ outFold K b q.1 with hB
  have cB : B.card = (K - 2) * b := card_out_inter hpq
  have pB : p ∉ B := fun hh => notMem_outFold p (Finset.mem_inter.1 hh).1
  have qB : q ∉ B := fun hh => notMem_outFold q (Finset.mem_inter.1 hh).2
  have s1 : B ⊆ outFold K b p.1 := Finset.inter_subset_left
  have s2 : B ⊆ outFold K b q.1 := Finset.inter_subset_right
  have s3 : insert q B ⊆ outFold K b p.1 := Finset.insert_subset (mem_outFold.2 hpq.symm) s1
  have s4 : insert p B ⊆ outFold K b q.1 := Finset.insert_subset (mem_outFold.2 hpq) s2
  have g1 := hG p _ s3
  have g2 := hG p _ s1
  have g3 := hG q _ s4
  have g4 := hG q _ s2
  rw [Finset.card_insert_of_notMem qB, cB] at g1
  rw [Finset.card_insert_of_notMem pB, cB] at g3
  rw [cB] at g2 g4
  rw [← g1, ← g2, ← g3, ← g4, h.fubini, ← integral_const_mul]
  unfold gGam
  have i1 := h.integrable_gam p (insert q B)
  have i2 := h.integrable_gam p B
  have i3 := h.integrable_gam q (insert p B)
  have i4 := h.integrable_gam q B
  have a1 := integral_sub i1 i2
  have a2 := integral_sub i3 i4
  have a3 := integral_add (i1.sub i2) (i3.sub i4)
  rw [← a1, ← a2]
  refine le_trans ?_ (le_of_eq a3)
  refine integral_mono_ae ((h.integrable_mul p q).integral_prod_left.const_mul 2) ((i1.sub i2).add (i3.sub i4)) ?_
  filter_upwards [h.cent] with w hw
  exact hw.cross hpq

lemma Held.sum_all (hK : 1 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) :
    ∑ p : Pt K b, ∑ q : Pt K b, ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)
      = ((K : ℝ) * b) * (gD ω P g + gC ω P g) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hz : ∀ p q : Pt K b, p ≠ q → p.1 = q.1 →
      ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P) = 0 := fun p q hpq hf => by
    rw [h.fubini, ← integral_zero 𝒲 ℝ (μ := ω)]
    refine integral_congr_ae ?_
    filter_upwards [h.cent] with w hw
    exact hw.same_fold hpq hf
  have e : ∀ p q : Pt K b, ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)
      = (if p = q then ∫ u, gResid g P u.1 p u.2 ^ 2 ∂ω.prod (sampleLaw K b P) else 0)
      + (if p.1 = q.1 then 0 else
        ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)) := fun p q => by
    by_cases hpq : p = q
    · subst hpq; simp [pow_two]
    · by_cases hf : p.1 = q.1
      · rw [hz p q hpq hf]; simp [hpq, hf]
      · simp [hpq, hf]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => e p q]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold gD gC
  field_simp

theorem blind_bounds_G0 (hK : 2 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) (hs : AvgSym ω P g) :
    -(gD ω P g - gG0 ω P g) ≤ gC ω P g ∧ gC ω P g ≤ mu K b * (gD ω P g - gG0 ω P g) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  choose G hG using fun p => hs.curve p
  have G0 : ∀ p, G p 0 = gGam ω P g p ∅ := fun p => by rw [hG p ∅ (Finset.empty_subset _)]; simp
  have Gfull : ∀ p, G p ((K - 1) * b) = ∫ u, gResid g P u.1 p u.2 ^ 2 ∂ω.prod (sampleLaw K b P) := fun p => by
    rw [← h.gGam_full p, hG p _ (Finset.Subset.refl _), card_outFold]
  have hG0 : ((K : ℝ) * b) * gG0 ω P g = ∑ p, gGam ω P g p ∅ := by
    unfold gG0
    rw [mul_div_cancel₀ _ hn.ne']
    exact Finset.sum_congr rfl fun p _ => (h.gGam_empty p).symm
  have hD : ((K : ℝ) * b) * gD ω P g = ∑ p, G p ((K - 1) * b) := by
    unfold gD
    rw [mul_div_cancel₀ _ hn.ne']
    exact Finset.sum_congr rfl fun p _ => (Gfull p).symm
  constructor
  · have h1 : ∑ p, gGam ω P g p ∅ ≤ ∑ p : Pt K b, ∑ q : Pt K b,
        ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P) := by
      have a1 : ∑ p, gGam ω P g p ∅ = ∫ w, ∑ p, gam P (gResid g P w) p ∅ ∂ω :=
        (integral_finsetSum _ fun p _ => h.integrable_gam p ∅).symm
      have a2 : ∑ p : Pt K b, ∑ q : Pt K b,
          ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)
          = ∫ w, ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, gResid g P w p x * gResid g P w q x ∂sampleLaw K b P ∂ω := by
        rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (h.integrable_mul p q).integral_prod_left]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_finsetSum _ fun q _ => (h.integrable_mul p q).integral_prod_left]
        exact Finset.sum_congr rfl fun q _ => h.fubini p q
      rw [a1, a2]
      refine integral_mono_ae (integrable_finsetSum _ fun p _ => h.integrable_gam p ∅)
        (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (h.integrable_mul p q).integral_prod_left) ?_
      filter_upwards [h.cent] with w hw
      exact hw.lower
    rw [h.sum_all (by omega) hb] at h1
    have := le_of_mul_le_mul_left (hG0.le.trans h1) hn
    linarith
  · have h1 := sum_off_le (M := fun p q => ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2
        ∂ω.prod (sampleLaw K b P)) (s := fun p => G p ((K - 2) * b + 1) - G p ((K - 2) * b))
      fun p q hpq => h.cross_avg hG hpq
    have h2 : ∀ p, (((K - 1) * b : ℕ) : ℝ) * (G p ((K - 2) * b + 1) - G p ((K - 2) * b))
        ≤ mu K b * (G p ((K - 1) * b) - G p 0) := fun p =>
      slope_le_mu hK hb (G p) fun j hj => h.curve_diff (hG p) hj
    have h3 := h1.trans (Finset.sum_le_sum fun p _ => h2 p)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hD] at h3
    simp only [G0] at h3
    rw [← hG0] at h3
    have h4 : ((K : ℝ) * b) * gC ω P g ≤ ((K : ℝ) * b) * (mu K b * (gD ω P g - gG0 ω P g)) := by
      have e : ((K : ℝ) * b) * gC ω P g = ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else
          ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P)) := by
        unfold gC; rw [mul_div_cancel₀ _ hn.ne']
      rw [e]
      refine h3.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h4 hn

/-- The two-sided inequality in two versions, with `Γ₀` and with `D⁰`. -/
def TwoSided (ω : Measure 𝒲) (P : Measure Z) (g : Learner 𝒲 Z K b) : Prop :=
  (-(gD ω P g - gG0 ω P g) ≤ gC ω P g ∧ gC ω P g ≤ mu K b * (gD ω P g - gG0 ω P g)) ∧
  (-(gD ω P g - gD0 ω P g) ≤ gC ω P g ∧ gC ω P g ≤ mu K b * (gD ω P g - gD0 ω P g))

theorem blind_bounds (hK : 2 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) (hs : AvgSym ω P g) : TwoSided ω P g := by
  have h1 := blind_bounds_G0 hK hb h hs
  have h2 := h.gD0_le
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 (gD ω P g)) (mu_pos hK hb).le
  exact ⟨h1, by linarith [h1.1], h1.2.trans h3⟩

end Main

end PriceOfTable
