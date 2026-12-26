import PriceLean.OnePageTwoClass
import PriceLean.OnePageRidgeProof
import PriceLean.PairGap
/-! # Proofs of the statements in `OnePageTwoClass` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OnePage
open PriceOfTable (zq zq_pos_iff sqFit sqRidge gdFit gdRule mixPop)

section Match
variable {ι : Type} [Fintype ι]

theorem grad_isDeriv [DecidableEq ι] (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => ridgeObj lam S (w + s • Pi.single i 1)) (grad lam S w i) 0 :=
  PriceOfTable.hasDerivAt_sqObj lam S w i

lemma descend_eq (h lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : descend h lam S t = gdFit h lam S t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [descend, gdFit]
    rw [ih]; rfl

lemma gd_rule (h lam : ℝ) (t : ℕ) : squareRule (fun S : Multiset (ℝ × (ι → ℝ)) => descend h lam S t) = gdRule ι h lam t := by
  funext S z
  show sqLoss (descend h lam S t) z = PriceOfTable.sqLoss (gdFit h lam S t) z
  rw [descend_eq]; rfl

lemma twoClass_iff {η : ℝ} {Q : Measure (ℝ × (ι → ℝ))} : TwoClass η Q ↔ mixPop η ι Q :=
  ⟨fun h => ⟨h.mixture, h.labels⟩, fun h => ⟨h.1, h.2⟩⟩

theorem mix_mean {η : ℝ} {Q : Measure (ℝ × (ι → ℝ))} (h : TwoClass η Q) : ∫ z, z.1 ∂Q = 0 ∧ ∀ i, ∫ z, z.2 i ∂Q = 0 := by
  obtain ⟨P, G, rfl⟩ := h.mixture
  exact PriceOfTable.mix_mean_zero G

end Match

lemma pairAt_of_gap {K b : ℕ} {Z : Type} [MeasurableSpace Z] {ℓ : Rule Z} {α η : ℝ} {P₀ P₁ : Measure Z}
    (H : PriceOfTable.PairGap K b ℓ α η P₀ P₁) : PairAt K b ℓ α (zq (α / 2)) η P₀ P₁ where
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

theorem twoClassPrice : TwoClassPrice := by
  intro K b hK hb α z η hα hα1 hz hη
  obtain rfl := z_match hα hα1 hz
  obtain ⟨e, he, heη, G⟩ := PriceOfTable.gap_of_pair hα hα1 hη
  refine ⟨fun lam hl => ?_, fun h lam t hh _ h2 ht => ?_⟩
  · obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, H⟩ := PriceOfTable.ridge_twoClass_pair hK hb hl he
    refine ⟨Option (Fin m), inferInstance, _, _,
      twoClass_iff.2 (PriceOfTable.mixPop_mono _ _ _ _ _ heη ⟨⟨P₀, G0, rfl⟩, L0⟩),
      twoClass_iff.2 (PriceOfTable.mixPop_mono _ _ _ _ _ heη ⟨⟨P₁, G1, rfl⟩, L1⟩), fun fit hfit => ?_⟩
    rw [squareRule_eq hl hfit]
    exact pairAt_of_gap (G K b hK hb _ _ _ _ _ H)
  · obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, H⟩ := PriceOfTable.gd_twoClass_pair hK hb hh h2 ht he
    refine ⟨Option (Fin m), inferInstance, _, _,
      twoClass_iff.2 (PriceOfTable.mixPop_mono _ _ _ _ _ heη ⟨⟨P₀, G0, rfl⟩, L0⟩),
      twoClass_iff.2 (PriceOfTable.mixPop_mono _ _ _ _ _ heη ⟨⟨P₁, G1, rfl⟩, L1⟩), ?_⟩
    rw [gd_rule]
    exact pairAt_of_gap (G K b hK hb _ _ _ _ _ H)

lemma trainer_pairs {K : ℕ} (hK : 2 ≤ K) {𝓕 : Trainer} (h : IsRidgeOrGD 𝓕) :
    PriceOfTable.HasPairs K (fun b ι _ => squareRule (𝓕 b ι)) mixPop := by
  intro b hb η hη
  rcases h with ⟨lam, h⟩ | ⟨s, lam, t, h⟩
  · obtain ⟨hl, hf⟩ := h b hb
    obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, H⟩ := PriceOfTable.ridge_twoClass_pair hK hb hl hη
    refine ⟨m, _, _, ⟨⟨P₀, G0, rfl⟩, L0⟩, ⟨⟨P₁, G1, rfl⟩, L1⟩, ?_⟩
    show PriceOfTable.LearnerPair K b (squareRule (𝓕 b (Option (Fin m)))) η _ _
    rw [squareRule_eq hl (hf (Option (Fin m)))]
    exact H
  · obtain ⟨hh, -, h2, ht, hf⟩ := h b hb
    obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, H⟩ := PriceOfTable.gd_twoClass_pair hK hb hh h2 ht hη
    refine ⟨m, _, _, ⟨⟨P₀, G0, rfl⟩, L0⟩, ⟨⟨P₁, G1, rfl⟩, L1⟩, ?_⟩
    show PriceOfTable.LearnerPair K b (squareRule (𝓕 b (Option (Fin m)))) η _ _
    have e : 𝓕 b (Option (Fin m)) = fun S => descend (s b) (lam b) S (t b) := funext fun S => hf (Option (Fin m)) S
    rw [e, gd_rule]
    exact H

lemma twoClassSeq_iff {K : ℕ} {𝓕 : Trainer} {b : ℕ → ℕ} {ι : ℕ → Type} [∀ m, Fintype (ι m)] {Q : ∀ m, Measure (ℝ × (ι m → ℝ))} :
    TwoClassSeq K 𝓕 b Q ↔ PriceOfTable.PopFam.Seq mixPop Q ∧
      PriceOfTable.InClass K b (fun m => squareRule (𝓕 (b m) (ι m))) Q :=
  ⟨fun h => ⟨fun η hη => (h.twoClass η hη).mono fun _ k => twoClass_iff.1 k, inClass_iff.1 h.inClass⟩,
    fun h => ⟨fun η hη => (h.1 η hη).mono fun _ k => twoClass_iff.2 k, inClass_iff.2 h.2⟩⟩

theorem twoClassExact : TwoClassExact := by
  intro K hK 𝓕 h𝓕 α z hα hα1 hz
  have hex := (exactPrice K hK α z hα hα1 hz).1
  obtain rfl := z_match hα hα1 hz
  have hp := trainer_pairs hK h𝓕
  refine ⟨fun M r hV hC => ?_, fun hK3 => ?_, fun hK3 => ?_⟩
  · refine PriceOfTable.fam_class_lower hK PriceOfTable.mixPop_mono hp hα hα1 M.toT
      (fun b ι fι Q hQ hc η hη => ?_) (fun b ι fι Q hQ hc η hη => ?_)
    · exact hV b ι fι Q (twoClassSeq_iff.2 ⟨hQ, hc⟩) η hη
    · exact hC b ι fι Q (twoClassSeq_iff.2 ⟨hQ, hc⟩) η hη
  · obtain ⟨M, hM, hV, hC⟩ := hex
    refine ⟨M, hM, fun b ι fι Q h η hη => hV b _ _ _ Q h.inClass η hη, fun b ι fι Q h η hη => ?_⟩
    have := hC b _ _ _ Q h.inClass η hη
    rwa [muLim_small hK hK3] at this
  · obtain ⟨u1, b, ι, fι, Q, hQ, hc, hl⟩ := PriceOfTable.fam_usual_worst (by omega) PriceOfTable.mixPop_mono hp hα hα1
    refine ⟨fun b ι fι Q h η hη => ?_, b, ι, fι, Q, twoClassSeq_iff.2 ⟨hQ, hc⟩, hl⟩
    have k := twoClassSeq_iff.1 h
    exact u1 b ι fι Q k.1 k.2 η hη

end OnePage
