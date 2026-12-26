import BB.Transport
import BB.Pack
/-! # Real labels, real predictions and losses in `[0,1]` -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

lemma nonempty_of_reg {N K b : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] {ev : O → Y → ℝ}
    {M : BBRule (Fin N) Y O × Measure (Fin N × Y)} (h : Regular K b ev M.1 M.2) : Nonempty Y ∧ Nonempty O := by
  have := h.prob
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure M.2
  exact ⟨⟨z.2⟩, ⟨M.1 0 z.1⟩⟩

universe u

theorem blackbox_price_real (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (α η : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) :
    ∃ (N : ℕ) (ev : ℝ → ℝ → ℝ) (σ : ℝ) (Easy Hard : Set (BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ))),
      Measurable (Function.uncurry ev) ∧ (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧
      Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
        ∧ |Cn K b (lossOf M.1 ev) M.2| ≤ η * σ ^ 2) ∧
      (∀ M ∈ Hard, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - σ ^ 2| ≤ η * σ ^ 2
        ∧ |Cn K b (lossOf M.1 ev) M.2 - mu K b * σ ^ 2| ≤ η * σ ^ 2) ∧
      (∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) ℝ ℝ × 𝒰) × ℝ)), MeasurableSet C →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K b) - η)
          * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) ≤ bbWidth M.1 M.2 ν C) ∧
      (∀ M ∈ Easy ∪ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev (σ * ((√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) ∧
      (∀ M ∈ Easy, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev (σ * ((1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))))))) := by
  obtain ⟨N, Y, O, mY, mO, ev, σ, Easy, Hard, sY, sO, mev, ev01, hσ, ne₀, ne₁, h₀, h₁, low, up, base⟩ :=
    blackbox_price_bounded.{u} K b hK hb α η hα hα1 hη
  obtain ⟨M₀, hM₀⟩ := ne₀
  obtain ⟨nY, nO⟩ := nonempty_of_reg (h₀ M₀ hM₀).1
  let cY := Code.real Y
  let cO := Code.real O
  have pr₀ : ∀ M ∈ Easy, IsProbabilityMeasure M.2 := fun M hM => (h₀ M hM).1.prob
  have pr₁ : ∀ M ∈ Hard, IsProbabilityMeasure M.2 := fun M hM => (h₁ M hM).1.prob
  refine ⟨N, trEv cY cO ev, σ, trM cY cO '' Easy, trM cY cO '' Hard, ?_, fun o y => ev01 _ _, hσ,
    ⟨_, mem_image_of_mem _ hM₀⟩, ne₁.image _, ?_, ?_, ?_, ?_, ?_⟩
  · exact mev.comp ((cO.mj.comp measurable_fst).prodMk (cY.mj.comp measurable_snd))
  · rintro _ ⟨M, hM, rfl⟩
    have := pr₀ M hM
    refine ⟨(h₀ M hM).1.tr cY cO, ?_, ?_⟩
    · show |Dn K b (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i)) - σ ^ 2| ≤ _
      rw [Dn_tr]; exact (h₀ M hM).2.1
    · show |Cn K b (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i))| ≤ _
      rw [Cn_tr]; exact (h₀ M hM).2.2
  · rintro _ ⟨M, hM, rfl⟩
    have := pr₁ M hM
    refine ⟨(h₁ M hM).1.tr cY cO, ?_, ?_⟩
    · show |Dn K b (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i)) - σ ^ 2| ≤ _
      rw [Dn_tr]; exact (h₁ M hM).2.1
    · show |Cn K b (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i)) - mu K b * σ ^ 2| ≤ _
      rw [Cn_tr]; exact (h₁ M hM).2.2
  · intro 𝒰 _ ν _ C hC hcov
    obtain ⟨M, hM, hw⟩ := low 𝒰 ν (trC cY cO C) (measurableSet_trC cY cO hC) fun M hM => by
      have := pr₁ M hM
      have h2 := hcov _ (mem_image_of_mem (trM cY cO) hM)
      rwa [show bbCover (trM cY cO M).1 (trEv cY cO ev) (trM cY cO M).2 ν C
        = bbCover M.1 ev M.2 ν (trC cY cO C) from cover_tr cY cO ν C] at h2
    have := pr₀ M hM
    refine ⟨_, mem_image_of_mem (trM cY cO) hM, ?_⟩
    rw [show bbWidth (trM cY cO M).1 (trM cY cO M).2 ν C = bbWidth M.1 M.2 ν (trC cY cO C)
      from width_tr cY cO ν C, show Dn K b (lossOf (trM cY cO M).1 (trEv cY cO ev)) (trM cY cO M).2
        = Dn K b (lossOf M.1 ev) M.2 from Dn_tr cY cO]
    exact hw
  · rintro M' hM'
    rw [← image_union] at hM'
    obtain ⟨M, hM, rfl⟩ := hM'
    have : IsProbabilityMeasure M.2 := hM.elim (pr₀ M) (pr₁ M)
    refine (up M hM).trans (le_of_eq ?_)
    rw [show bbCover (trM cY cO M).1 (trEv cY cO ev) (trM cY cO M).2 (Measure.dirac ()) _
      = bbCover M.1 ev M.2 (Measure.dirac ()) (trC cY cO _) from cover_tr cY cO _ _, trC_rhatI]
  · rintro _ ⟨M, hM, rfl⟩
    have := pr₀ M hM
    refine (base M hM).trans (le_of_eq ?_)
    rw [show bbCover (trM cY cO M).1 (trEv cY cO ev) (trM cY cO M).2 (Measure.dirac ()) _
      = bbCover M.1 ev M.2 (Measure.dirac ()) (trC cY cO _) from cover_tr cY cO _ _, trC_rhatI]

theorem level_pack_real (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) {cs ρ : ℝ} (hcs0 : 0 < cs) (hcsμ : cs < mu K b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (J : ℕ) :
    ∃ (N : ℕ) (ev : ℝ → ℝ → ℝ) (σ : ℝ) (Easy Hard : Set (BBRule (Fin N) ℝ ℝ × Measure (Fin N × ℝ))),
      Measurable (Function.uncurry ev) ∧ (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧
      Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Lvl K b ev σ 0 ρ J M) ∧ (∀ M ∈ Hard, Lvl K b ev σ cs ρ J M) ∧
      ∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) ℝ ℝ × 𝒰) × ℝ)) (β : ℝ), MeasurableSet C → 0 < β → β + 3 * ρ < 1 →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - β) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal (σ * (2 * ((√(1 + cs) - ρ) * √(1 / ((K : ℝ) * b))) * zq ((β + 3 * ρ) / 2)))
          ≤ bbWidth M.1 M.2 ν C := by
  obtain ⟨N, Y, O, mY, mO, ev, σ, Easy, Hard, sY, sO, mev, ev01, hσ, ne₀, ne₁, h₀, h₁, low⟩ :=
    level_pack.{u} K b hK hb hcs0 hcsμ hρ hρ1 J
  obtain ⟨M₀, hM₀⟩ := ne₀
  obtain ⟨nY, nO⟩ := nonempty_of_reg (h₀ M₀ hM₀).reg
  let cY := Code.real Y
  let cO := Code.real O
  refine ⟨N, trEv cY cO ev, σ, trM cY cO '' Easy, trM cY cO '' Hard, ?_, fun o y => ev01 _ _, hσ,
    ⟨_, mem_image_of_mem _ hM₀⟩, ne₁.image _, ?_, ?_, ?_⟩
  · exact mev.comp ((cO.mj.comp measurable_fst).prodMk (cY.mj.comp measurable_snd))
  · rintro _ ⟨M, hM, rfl⟩
    exact (h₀ M hM).tr cY cO
  · rintro _ ⟨M, hM, rfl⟩
    exact (h₁ M hM).tr cY cO
  · intro 𝒰 _ ν _ C β hC hβ hβ1 hcov
    obtain ⟨M, hM, hw⟩ := low 𝒰 ν (trC cY cO C) β (measurableSet_trC cY cO hC) hβ hβ1 fun M hM => by
      have := (h₁ M hM).reg.prob
      have h2 := hcov _ (mem_image_of_mem (trM cY cO) hM)
      rwa [show bbCover (trM cY cO M).1 (trEv cY cO ev) (trM cY cO M).2 ν C
        = bbCover M.1 ev M.2 ν (trC cY cO C) from cover_tr cY cO ν C] at h2
    have := (h₀ M hM).reg.prob
    refine ⟨_, mem_image_of_mem (trM cY cO) hM, ?_⟩
    rw [show bbWidth (trM cY cO M).1 (trM cY cO M).2 ν C = bbWidth M.1 M.2 ν (trC cY cO C)
      from width_tr cY cO ν C]
    exact hw

end PriceOfTable.BB
