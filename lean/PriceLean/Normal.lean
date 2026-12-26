import Mathlib
/-! # Standard normal distribution function, quantiles, and the normal mass of a set of given
length -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Standard normal distribution function `Φ`. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

/-- Upper `q` quantile `z_q` of the standard normal: the smallest `z` with `Φ(z) ≥ 1 - q`. For `0
< q < 1` it is the unique solution of `Φ(z) = 1 - q`, see `Phi_zq` and `zq_eq_iff`. -/
noncomputable def zq (q : ℝ) : ℝ := sInf {x : ℝ | 1 - q ≤ Phi x}

lemma Phi_eq_cdf (x : ℝ) : Phi x = cdf (gaussianReal 0 1) x := (cdf_eq_real _ x).symm

lemma gauss_one_ne_zero : (1 : ℝ≥0) ≠ 0 := one_ne_zero

lemma Phi_strictMono : StrictMono Phi := by
  intro a b hab
  have h : 0 < (gaussianReal 0 1).real (Ioc a b) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, measure_lt_top _ _⟩
    have := gaussianReal_absolutelyContinuous' 0 gauss_one_ne_zero h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  have : Phi b = Phi a + (gaussianReal 0 1).real (Ioc a b) := by
    rw [Phi, Phi, ← Iic_union_Ioc_eq_Iic hab.le,
      measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  linarith

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  have : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
    conv_lhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext y; simp
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal gauss_one_ne_zero
  rw [Phi, this, Phi, ← compl_Iio, measureReal_compl measurableSet_Iio]
  simp only [probReal_univ, sub_right_inj]
  exact measureReal_congr Iio_ae_eq_Iic

lemma Phi_zero : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith

lemma Phi_continuous : Continuous Phi := by
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal gauss_one_ne_zero
  have hm := monotone_cdf (gaussianReal 0 1)
  rw [show Phi = cdf (gaussianReal 0 1) from funext Phi_eq_cdf, continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · rw [hm.continuousWithinAt_Iio_iff_leftLim_eq]
    have h := (cdf (gaussianReal 0 1)).measure_singleton x
    rw [measure_cdf, measure_singleton] at h
    have h' := ENNReal.ofReal_eq_zero.1 h.symm
    exact le_antisymm (hm.leftLim_le le_rfl) (by linarith)
  · exact ((cdf (gaussianReal 0 1)).right_continuous x).mono Ioi_subset_Ici_self

lemma Phi_lt_one (x : ℝ) : Phi x < 1 :=
  (Phi_strictMono (lt_add_one x)).trans_le measureReal_le_one

lemma Phi_pos (x : ℝ) : 0 < Phi x :=
  measureReal_nonneg.trans_lt (Phi_strictMono (sub_one_lt x))

lemma Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  rw [show Phi = cdf (gaussianReal 0 1) from funext Phi_eq_cdf]
  exact tendsto_cdf_atTop _

lemma Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  rw [show Phi = cdf (gaussianReal 0 1) from funext Phi_eq_cdf]
  exact tendsto_cdf_atBot _

theorem Phi_zq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : Phi (zq q) = 1 - q := by
  obtain ⟨a, ha⟩ := (Phi_atBot.eventually (gt_mem_nhds (show (0:ℝ) < 1 - q by linarith))).exists
  obtain ⟨b, hb⟩ := (Phi_atTop.eventually (lt_mem_nhds (show 1 - q < (1:ℝ) by linarith))).exists
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge Phi_continuous ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have : {y : ℝ | 1 - q ≤ Phi y} = Ici x := by
    ext y; rw [mem_ofPred_eq, ← hx, Phi_strictMono.le_iff_le, mem_Ici]
  rw [zq, this, csInf_Ici, hx]

lemma zq_eq_iff {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) : zq q = x ↔ Phi x = 1 - q := by
  constructor
  · rintro rfl; exact Phi_zq h0 h1
  · intro h; exact Phi_strictMono.injective (by rw [Phi_zq h0 h1, h])

lemma zq_pos_iff {q : ℝ} : 0 < zq q ↔ 0 < q ∧ q < 1 / 2 := by
  constructor
  · intro h
    have h0 : 0 < q := by
      by_contra hq
      have : {x : ℝ | 1 - q ≤ Phi x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [Phi_lt_one x, not_lt.1 hq]
      rw [zq, this, Real.sInf_empty] at h; exact lt_irrefl _ h
    refine ⟨h0, ?_⟩
    by_contra hq
    rcases lt_or_ge q 1 with h1 | h1
    · have := Phi_strictMono h
      rw [Phi_zq h0 h1, Phi_zero] at this; linarith [not_lt.1 hq]
    · have : {x : ℝ | 1 - q ≤ Phi x} = univ := by
        ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
        linarith [Phi_pos x]
      rw [zq, this, Real.sInf_univ] at h; exact lt_irrefl _ h
  · rintro ⟨h0, h1⟩
    rw [← Phi_strictMono.lt_iff_lt, Phi_zero, Phi_zq h0 (by linarith)]; linarith

lemma zq_strictAnti {q q' : ℝ} (h0 : 0 < q) (h : q < q') (h1 : q' < 1) : zq q' < zq q := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_zq (h0.trans h) h1, Phi_zq h0 (h.trans h1)]; linarith

lemma zq_continuousAt {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ContinuousAt zq q := by
  rw [Metric.continuousAt_iff]
  intro d hd
  have hl : Phi (zq q - d) < 1 - q := by
    rw [← Phi_zq h0 h1]; exact Phi_strictMono (by linarith)
  have hu : 1 - q < Phi (zq q + d) := by
    rw [← Phi_zq h0 h1]; exact Phi_strictMono (by linarith)
  refine ⟨min (min (1 - q - Phi (zq q - d)) (Phi (zq q + d) - (1 - q))) (min q (1 - q)),
    lt_min (lt_min (by linarith) (by linarith)) (lt_min h0 (by linarith)), fun {p} hp => ?_⟩
  rw [Real.dist_eq, lt_min_iff, lt_min_iff, lt_min_iff] at hp
  obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hp
  rw [abs_lt] at h2 h3 h4 h5
  have hp0 : 0 < p := by linarith [h4.1]
  have hp1 : p < 1 := by linarith [h5.2]
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : zq q - d < zq p := by
      rw [← Phi_strictMono.lt_iff_lt, Phi_zq hp0 hp1]; linarith [h2.2]
    linarith
  · have : zq p < zq q + d := by
      rw [← Phi_strictMono.lt_iff_lt, Phi_zq hp0 hp1]; linarith [h3.1]
    linarith

theorem bathtub {v : ℝ≥0} (hv : v ≠ 0) {ℓ : ℝ} (h0 : 0 ≤ ℓ) {S : Set ℝ} (hS : MeasurableSet S) :
    gaussianReal 0 v S + gaussianPDF 0 v (ℓ / 2) * ENNReal.ofReal ℓ
      ≤ gaussianReal 0 v (Icc (-(ℓ / 2)) (ℓ / 2)) + gaussianPDF 0 v (ℓ / 2) * volume S := by
  set I : Set ℝ := Icc (-(ℓ / 2)) (ℓ / 2) with hI
  have mI : MeasurableSet I := measurableSet_Icc
  set m := gaussianPDF 0 v (ℓ / 2) with hm
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have mono : ∀ {x y : ℝ}, x ^ 2 ≤ y ^ 2 → gaussianPDF 0 v y ≤ gaussianPDF 0 v x := by
    intro x y hxy
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    gcongr
  have hin : ∀ x ∈ I, m ≤ gaussianPDF 0 v x := fun x hx =>
    mono (sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2]))
  have hout : ∀ x ∉ I, gaussianPDF 0 v x ≤ m := fun x hx => by
    refine mono ?_
    rw [hI, mem_Icc, not_and_or, not_le, not_le] at hx
    rw [sq_le_sq, abs_of_nonneg (by linarith)]
    rcases hx with h | h
    · rw [le_abs]; right; linarith
    · rw [le_abs]; left; linarith
  have volI : volume I = ENNReal.ofReal ℓ := by rw [hI, Real.volume_Icc]; congr 1; ring
  have A : gaussianReal 0 v (S \ I) ≤ m * volume (S \ I) := by
    rw [gaussianReal_apply 0 hv, ← setLIntegral_const]
    exact setLIntegral_mono' (hS.diff mI) fun x hx => hout x hx.2
  have B : m * volume (I \ S) ≤ gaussianReal 0 v (I \ S) := by
    rw [gaussianReal_apply 0 hv, ← setLIntegral_const]
    exact setLIntegral_mono' (mI.diff hS) fun x hx => hin x hx.1
  have s1 := measure_inter_add_sdiff (μ := gaussianReal 0 v) S mI
  have s2 := measure_inter_add_sdiff (μ := volume) S mI
  have s3 := measure_inter_add_sdiff (μ := gaussianReal 0 v) I hS
  have s4 := measure_inter_add_sdiff (μ := volume) I hS
  rw [inter_comm] at s3 s4
  rw [← volI, ← s1, ← s2, ← s3, ← s4]
  calc _ = gaussianReal 0 v (S ∩ I) + m * volume (S ∩ I) + (gaussianReal 0 v (S \ I)
            + m * volume (I \ S)) := by ring
    _ ≤ gaussianReal 0 v (S ∩ I) + m * volume (S ∩ I) + (m * volume (S \ I)
            + gaussianReal 0 v (I \ S)) := by gcongr
    _ = _ := by ring

theorem gauss_central_mass {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ} (h0 : 0 < q) (h1 : q < 1 / 2) :
    gaussianReal 0 v (Icc (-(√v * zq q)) (√v * zq q)) = ENNReal.ofReal (1 - 2 * q) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hz : 0 < zq q := zq_pos_iff.2 ⟨h0, h1⟩
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal gauss_one_ne_zero
  rw [hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
  have : (fun x => √(v : ℝ) * x) ⁻¹' Icc (-(√v * zq q)) (√v * zq q) = Icc (-zq q) (zq q) := by
    ext x
    simp only [mem_preimage, mem_Icc, ← mul_neg, mul_le_mul_iff_right₀ hσ]
  rw [this, ← ofReal_measureReal]
  congr 1
  have e : (gaussianReal 0 1).real (Icc (-zq q) (zq q)) = Phi (zq q) - Phi (-zq q) := by
    rw [measureReal_congr Ioc_ae_eq_Icc.symm, Phi, Phi,
      ← Iic_union_Ioc_eq_Iic (show -zq q ≤ zq q by linarith),
      measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    ring
  rw [e, Phi_neg, Phi_zq h0 (by linarith)]; ring

end PriceOfTable
