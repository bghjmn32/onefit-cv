import PriceLean.OnePageRidge
import PriceLean.OnePageProof
import PriceLean.RidgeClass
/-! # Proofs of the statements in `OnePageRidge` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OnePage
open PriceOfTable (zq zq_eq_iff zq_pos_iff sqFit sqRidge)

section Match
variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam : ℝ}

lemma isRidge_eq (hl : 0 < lam) {fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ} (h : IsRidge lam fit) : fit = sqFit lam := by
  funext S
  by_contra hne
  exact absurd (h S (sqFit lam S)) (not_le.2 (PriceOfTable.sqFit_lt hl S hne))

lemma isRidge_sqFit (hl : 0 < lam) : IsRidge lam (sqFit lam : Multiset (ℝ × (ι → ℝ)) → ι → ℝ) := fun S w => by
  by_cases hw : w = sqFit lam S
  · rw [hw]
  · exact (PriceOfTable.sqFit_lt hl S hw).le

lemma squareRule_eq (hl : 0 < lam) {fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ} (h : IsRidge lam fit) :
    squareRule fit = sqRidge ι lam := by
  rw [isRidge_eq hl h]; rfl

end Match

theorem ridgePrice : RidgePrice := by
  intro K b hK hb lam α z η hl hα hα1 hz hη
  obtain rfl := z_match hα hα1 hz
  obtain ⟨m, P₀, P₁, H⟩ := PriceOfTable.price_sqRidge hK hb hl hα hα1 hη
  refine ⟨Option (Fin m), inferInstance, P₀, P₁, H.gauss₀, H.gauss₁, fun fit hfit => ?_⟩
  rw [squareRule_eq hl hfit]
  have mT : Measurable (PriceOfTable.lossTable (K := K) (b := b) (sqRidge (Option (Fin m)) lam)) :=
    PriceOfTable.measurable_sq_table hl
  refine ⟨⟨mT, H.sq₀⟩, ⟨mT, H.sq₁⟩, H.D₀, H.D₁, H.C₀, H.C₁, fun S hS => ?_, H.usual₀, H.usual₁,
    fun U mU ν hν lo hi mlo mhi hcov => ?_⟩
  · have h := H.table S hS
    unfold PriceOfTable.tableLaw at h
    rwa [map_measureReal_apply mT hS, map_measureReal_apply mT hS] at h
  · let I : Set (((Ix K b → ℝ) × U) × ℝ) := {y | lo y.1 ≤ y.2 ∧ y.2 ≤ hi y.1}
    have mI : MeasurableSet I := PriceOfTable.measurableSet_band mlo mhi
    have hcov' : 1 - α ≤ PriceOfTable.coverage K b (sqRidge (Option (Fin m)) lam) P₁ ν I := by
      unfold PriceOfTable.coverage; exact hcov
    refine (H.width U mU ν hν I mI hcov').trans (le_of_eq ?_)
    unfold PriceOfTable.meanWidth
    exact lintegral_congr fun q => PriceOfTable.volume_band (lo (table (sqRidge (Option (Fin m)) lam) q.1, q.2))
      (hi (table (sqRidge (Option (Fin m)) lam) q.1, q.2))

lemma muLim_small {K : ℕ} (hK : 2 ≤ K) (hK3 : K ≤ 3) : √(1 + muLim K) = √2 := by
  obtain rfl | rfl : K = 2 ∨ K = 3 := by omega
  · unfold muLim; norm_num
  · unfold muLim; norm_num

theorem ridgeExactPrice : RidgeExactPrice := by
  intro K hK lam hl α z hα hα1 hz
  have hex := (exactPrice K hK α z hα hα1 hz).1
  obtain rfl := z_match hα hα1 hz
  refine ⟨fun M r hV hC => ?_, fun hK3 => ?_⟩
  · refine PriceOfTable.ridge_class_lower hK hl hα hα1 M.toT (fun b ι fι dι P hG hc η hη => ?_)
      (fun b ι fι dι P hG hc η hη => ?_)
    · exact hV b ι fι (fun m => sqFit (lam (b m))) P ⟨fun m => isRidge_sqFit (hl _ (by have := hc.two m; omega)), hG, inClass_iff.2 hc⟩ η hη
    · exact hC b ι fι (fun m => sqFit (lam (b m))) P ⟨fun m => isRidge_sqFit (hl _ (by have := hc.two m; omega)), hG, inClass_iff.2 hc⟩ η hη
  · obtain ⟨M, hM, hV, hC⟩ := hex
    refine ⟨M, hM, fun b ι fι fit P h η hη => hV b _ _ _ P h.inClass η hη, fun b ι fι fit P h η hη => ?_⟩
    have := hC b _ _ _ P h.inClass η hη
    rwa [muLim_small hK hK3] at this

theorem ridgeSilent : RidgeSilent := by
  intro K hK lam hl α z hα hα1 hz
  have hz0 : 0 < z := by
    rw [z_match hα hα1 hz]; exact zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨d, P₀, P₁, G0, G1, c0, c1, -, -, -, -, tv, U, -⟩ := PriceOfTable.ridge_sequences hK hl
  refine ⟨fun m => m + 2, fun m => Option (Fin (d m)), fun m => inferInstance, fun m => sqFit (lam (m + 2)), P₀, P₁,
    ⟨fun m => isRidge_sqFit (hl _ (by omega)), G0, inClass_iff.2 c0⟩,
    ⟨fun m => isRidge_sqFit (hl _ (by omega)), G1, inClass_iff.2 c1⟩,
    fun m S hS => ?_, ?_, (U z hz0).2⟩
  · have h := (tv m).symm S hS
    unfold PriceOfTable.tableLaw at h
    rw [map_measureReal_apply (c0.meas m) hS, map_measureReal_apply (c0.meas m) hS] at h
    exact h.trans (one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
  · have h := (U z hz0).1
    have e : 2 * PriceOfTable.Phi z - 1 = 1 - α := by
      have : PriceOfTable.Phi z = 1 - α / 2 := hz
      rw [this]; ring
    rwa [e] at h

end OnePage
