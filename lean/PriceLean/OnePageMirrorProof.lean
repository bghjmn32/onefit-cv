import PriceLean.OnePageMirror
import PriceLean.OnePageTwoClassProof
import PriceLean.MirrorClass
/-! # Proofs of the statements in `OnePageMirror` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OnePage
open PriceOfTable (zq zq_pos_iff mdDual mdFit mdRule gMn mixPop)

section Match
variable {ι : Type} [Fintype ι]

lemma dual_eq (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : dual s h S t = mdDual s h S t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [dual, mdDual]
    rw [ih]; rfl

lemma mirror_eq (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : mirror s h S t = mdFit s h S t := by
  funext j
  simp only [mirror, mdFit, dual_eq]

lemma mirror_rule (s : ℕ) (h : ℝ) (t : ℕ) :
    squareRule (fun S : Multiset (ℝ × (ι → ℝ)) => mirror s h S t) = mdRule ι s h t := by
  funext S z
  show sqLoss (mirror s h S t) z = PriceOfTable.sqLoss (mdFit s h S t) z
  rw [mirror_eq]; rfl

lemma accurate_eq {K b : ℕ} (s : ℕ) (h : ℝ) (t : ℕ) (η : ℝ) (P : Measure (ℝ × (ι → ℝ))) :
    Accurate K b (fun S => mirror s h S t) η P ↔ PriceOfTable.Accurate K b (fun S => mdFit s h S t) η P := by
  have e : (fun S : Multiset (ℝ × (ι → ℝ)) => mirror s h S t) = fun S => mdFit s h S t := funext fun S => mirror_eq s h S t
  rw [e]; rfl

theorem mirror_argmin {s : ℕ} (hs : Odd s) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) {w : ι → ℝ} (hw : w ≠ mirror s h S t) :
    potential s (mirror s h S t) - ∑ j, dual s h S t j * mirror s h S t j < potential s w - ∑ j, dual s h S t j * w j :=
  PriceOfTable.mdPot_lt hs (dual s h S t) hw

theorem mirror_step {s : ℕ} (hs : Odd s) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) {w : ι → ℝ}
    (hw : w ≠ mirror s h S (t + 1)) : stepObj s h S t (mirror s h S (t + 1)) < stepObj s h S t w := by
  have k := mirror_argmin hs h S (t + 1) hw
  have e : ∀ v : ι → ℝ, stepObj s h S t v = (potential s v - ∑ j, dual s h S (t + 1) j * v j)
      + (∑ j, dual s h S t j * mirror s h S t j - potential s (mirror s h S t)) := fun v => by
    have a : ∑ j, dual s h S (t + 1) j * v j = ∑ j, dual s h S t j * v j - h * ∑ j, grad 0 S (mirror s h S t) j * v j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      show (dual s h S t j - h * grad 0 S (mirror s h S t) j) * v j = _
      ring
    have b : ∑ j, dual s h S t j * (v j - mirror s h S t j) = ∑ j, dual s h S t j * v j - ∑ j, dual s h S t j * mirror s h S t j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    unfold stepObj
    rw [a, b]; ring
  rw [e, e]; linarith

theorem mirror_one (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : mirror (2 * 0 + 1) h S t = descend h 0 S t := by
  rw [mirror_eq, descend_eq]; exact PriceOfTable.mdFit_one h S t

end Match

lemma oddFact_eq (j : ℕ) : gMn (2 * j) = oddFact j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by ring, gMn, ih, oddFact]

lemma gain_eq {K : ℕ} (hK : 2 ≤ K) (k : ℕ) : PriceOfTable.brC K (2 * k + 1) = gain K k := by
  rw [PriceOfTable.brC_formula hK k, gain, oddFact_eq]
  congr 2
  · push_cast; ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : 2 * k + 2 * i = 2 * (k + i) := by ring
    have h2 : 2 * k - 2 * i = 2 * (k - i) := by omega
    rw [h1, h2, oddFact_eq, oddFact_eq]
    rfl

lemma pairTo_of_gap {K b : ℕ} {Z : Type} [MeasurableSpace Z] {ℓ : Rule Z} {α c η : ℝ} {P₀ P₁ : Measure Z}
    (H : PriceOfTable.GapQ K b ℓ α c η P₀ P₁) : PairTo K b ℓ α (zq (α / 2)) c η P₀ P₁ where
  square₀ := ⟨H.meas, H.sq₀⟩
  square₁ := ⟨H.meas, H.sq₁⟩
  D₀ := H.D₀
  D₁ := H.D₁
  C₀ := H.C₀
  C₁ := H.C₁
  tables S hS := by
    have h := H.table S hS
    unfold PriceOfTable.tableLaw at h
    rwa [map_measureReal_apply H.meas hS, map_measureReal_apply H.meas hS] at h
  usual₀ := H.usual₀
  usual₁ := H.usual₁
  width U mU ν hν lo hi mlo mhi hcov := by
    let I : Set (((Ix K b → ℝ) × U) × ℝ) := {y | lo y.1 ≤ y.2 ∧ y.2 ≤ hi y.1}
    have mI : MeasurableSet I := PriceOfTable.measurableSet_band mlo mhi
    have hcov' : 1 - α ≤ PriceOfTable.coverage K b ℓ P₁ ν I := by
      unfold PriceOfTable.coverage; exact hcov
    refine (H.width U mU ν hν I mI hcov').trans (le_of_eq ?_)
    unfold PriceOfTable.meanWidth
    exact lintegral_congr fun q => PriceOfTable.volume_band (lo (table ℓ q.1, q.2)) (hi (table ℓ q.1, q.2))

theorem mirrorPrice : MirrorPrice := by
  intro K b hK hb α z η hα hα1 hz hη k h t hh ht
  obtain rfl := z_match hα hα1 hz
  obtain ⟨m, P₀, P₁, h0, h1, a0, a1, H⟩ := PriceOfTable.mirror_price hK hb (s := 2 * k + 1) ⟨k, rfl⟩ hh ht hα hα1 hη
  refine ⟨Option (Fin m), inferInstance, P₀, P₁, twoClass_iff.2 h0, twoClass_iff.2 h1, (accurate_eq _ h t η P₀).2 a0,
    (accurate_eq _ h t η P₁).2 a1, ?_⟩
  rw [mirror_rule, ← gain_eq hK]
  exact pairTo_of_gap H

theorem mirrorNumbers : MirrorNumbers := by
  have e5 := gain_eq (K := 5) (by norm_num) 3
  have e10 := gain_eq (K := 10) (by norm_num) 8
  rw [show 2 * 3 + 1 = 7 from rfl] at e5
  rw [show 2 * 8 + 1 = 17 from rfl] at e10
  refine ⟨fun K hK => ?_, fun K hK => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← gain_eq hK]; exact PriceOfTable.brC_one hK
  · rw [← gain_eq (by omega), show 2 * 1 + 1 = 3 from rfl, PriceOfTable.brC_three (by omega)]
    have k4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have r : 2 / 3 ≤ PriceOfTable.rK K := by
      unfold PriceOfTable.rK
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    nlinarith
  · rw [← e5]; exact PriceOfTable.brC_five_seven
  · rw [← e5]; exact PriceOfTable.sqrt_brC_five.1
  · rw [← e5]; exact PriceOfTable.sqrt_brC_five.2
  · rw [← e10]; exact PriceOfTable.sqrt_brC_ten
  · unfold gain
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, oddFact]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    norm_num [Nat.choose, oddFact]

lemma mirror_pairs {K : ℕ} (hK : 2 ≤ K) {k : ℕ} {𝓕 : Trainer} (h : IsMirror k 𝓕) :
    PriceOfTable.HasPairsQ K (fun b ι _ => squareRule (𝓕 b ι)) mixPop (gain K k) := by
  intro b hb η hη
  obtain ⟨s, t, h⟩ := h
  obtain ⟨hh, ht, hf⟩ := h b hb
  obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, -, H⟩ := PriceOfTable.mirror_twoClass_pair hK hb (s := 2 * k + 1) ⟨k, rfl⟩ hh ht hη
  refine ⟨m, _, _, ⟨⟨P₀, G0, rfl⟩, L0⟩, ⟨⟨P₁, G1, rfl⟩, L1⟩, ?_⟩
  show PriceOfTable.PairQ K b (squareRule (𝓕 b (Option (Fin m)))) (gain K k) η _ _
  have e : 𝓕 b (Option (Fin m)) = fun S => mirror (2 * k + 1) (s b) S (t b) := funext fun S => hf (Option (Fin m)) S
  rw [e, mirror_rule, ← gain_eq hK]
  exact H

lemma gain_pos {K : ℕ} (hK : 2 ≤ K) (k : ℕ) : 0 < gain K k := by
  rw [← gain_eq hK]; exact PriceOfTable.brC_pos hK ⟨k, rfl⟩

theorem mirrorClass : MirrorClass := by
  intro K hK k 𝓕 h𝓕 α z hα hα1 hz
  have hex := (exactPrice K hK α z hα hα1 hz).1
  obtain rfl := z_match hα hα1 hz
  have hp := mirror_pairs hK h𝓕
  refine ⟨fun M r hV hC => ?_, ?_, ?_⟩
  · refine PriceOfTable.famQ_class_lower hK PriceOfTable.mixPop_mono (gain_pos hK k) hp hα hα1 M.toT
      (fun b ι fι Q hQ hc η hη => ?_) (fun b ι fι Q hQ hc η hη => ?_)
    · exact hV b ι fι Q (twoClassSeq_iff.2 ⟨hQ, hc⟩) η hη
    · exact hC b ι fι Q (twoClassSeq_iff.2 ⟨hQ, hc⟩) η hη
  · obtain ⟨M, hM, hV, hC⟩ := hex
    exact ⟨M, hM, fun b ι fι Q h η hη => hV b _ _ _ Q h.inClass η hη, fun b ι fι Q h η hη => hC b _ _ _ Q h.inClass η hη⟩
  · obtain ⟨b, ι, fι, Q, hQ, hc, hl⟩ := PriceOfTable.famQ_usual hK PriceOfTable.mixPop_mono (gain_pos hK k).le hp
      (zq_pos_iff.2 ⟨by linarith, by linarith⟩ : 0 < zq (α / 2))
    exact ⟨b, ι, fι, Q, twoClassSeq_iff.2 ⟨hQ, hc⟩, hl⟩

lemma isMirror_const (k : ℕ) {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) :
    IsMirror k (fun _ _ _ S => mirror (2 * k + 1) h S t) :=
  ⟨fun _ => h, fun _ => t, fun _ _ => ⟨hh, ht, fun _ _ _ => rfl⟩⟩

lemma isRidgeOrGD_gd {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) : IsRidgeOrGD (fun _ _ _ S => descend h 0 S t) :=
  Or.inr ⟨fun _ => h, fun _ => 0, fun _ => t, fun _ _ => ⟨hh, le_rfl, by simp, ht, fun _ _ _ => rfl⟩⟩

end OnePage
