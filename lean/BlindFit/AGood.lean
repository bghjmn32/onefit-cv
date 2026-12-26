import BlindFit.ANum
import EchoFit.Total
/-! # Most tables are good

A table is good when its two parts of the variance are close to the numbers `dBar`, `cBar`, and when the deletion differences
are bounded for most samples. The three separate blocks give this for most tables by Markov's inequality. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkA
variable {N K b : ℕ}

/-! ### The two parts are bounded measurable functions of the table -/

theorem look_bdd (G : Tab N) (x : CVNet.Pt K b → Fin N) (k : Fin K) (B : Finset (CVNet.Pt K b)) (ζ : Fin N) :
    |(look K b G).φ x k B ζ| ≤ 1 := Real.abs_sin_le_one _

/-- An integral over a finite space is a finite sum, so it keeps bounded measurable dependence on a parameter. -/
theorem bm_integral {α 𝒢 : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace 𝒢]
    {μ : Measure α} [IsFiniteMeasure μ] {f : 𝒢 → α → ℝ} (hf : ∀ a, CVNet.BM fun G => f G a) :
    CVNet.BM fun G => ∫ a, f G a ∂μ := by
  have e : ∀ G, ∫ a, f G a ∂μ = ∑ a, μ.real {a} * f G a := fun G => integral_fintype Integrable.of_finite
  simp only [e]
  exact CVNet.BM.sum _ fun a _ => (hf a).const_mul _

theorem bm_phi (x : CVNet.Pt K b → Fin N) (k : Fin K) (B : Finset (CVNet.Pt K b)) (ζ : Fin N) :
    CVNet.BM fun G : Tab N => (look K b G).φ x k B ζ := by
  refine ⟨?_, 1, fun G => look_bdd G x k B ζ⟩
  show Measurable fun G : Tab N => Real.sin (fit ((K : ℝ) * b) G (rows x k B) ζ)
  unfold fit
  fun_prop

section
variable [NeZero N]

theorem bm_risk (x : CVNet.Pt K b → Fin N) (k : Fin K) (B : Finset (CVNet.Pt K b)) :
    CVNet.BM fun G : Tab N => (look K b G).risk (unifPt N) x k B := bm_integral fun ζ => bm_phi x k B ζ

theorem bm_J (x : CVNet.Pt K b → Fin N) (p : CVNet.Pt K b) (B : Finset (CVNet.Pt K b)) :
    CVNet.BM fun G : Tab N => (look K b G).J (unifPt N) x p B := (bm_phi x p.1 B (x p)).sub (bm_risk x p.1 B)

theorem bm_Dn : CVNet.BM fun G : Tab N => (look K b G).Dn (unifPt N) := by
  unfold CVNet.CVArray.Dn
  refine CVNet.BM.div_const (CVNet.BM.sum _ fun k _ => bm_integral fun x => ?_) _
  unfold CVNet.CVArray.condVar
  exact bm_integral fun ζ => ((bm_phi x k ∅ ζ).sub (bm_risk x k ∅)).pow 2

theorem bm_Cn : CVNet.BM fun G : Tab N => (look K b G).Cn (unifPt N) := by
  unfold CVNet.CVArray.Cn CVNet.Qform
  have h : ∀ (x : CVNet.Pt K b → Fin N) (p q : CVNet.Pt K b),
      CVNet.BM fun G : Tab N => if p.1 = q.1 then 0 else (look K b G).dJ (unifPt N) x p q ∅ := fun x p q =>
    CVNet.BM.ite _ (fun _ => (bm_J x p ∅).sub (bm_J x p _)) fun _ => CVNet.BM.const 0
  refine bm_integral fun x => CVNet.BM.div_const (CVNet.BM.sum _ fun p _ => CVNet.BM.sum _ fun q _ => ?_) _
  exact CVNet.BM.ite _ (fun _ => (h x p q).mul (h x q p)) fun _ => CVNet.BM.const 0

/-! ### Good tables -/

/-- Good tables: the deletion differences are bounded for most samples, and the two parts of the variance are close to the
numbers `dBar` and `cBar`. -/
def goodTab (K b N : ℕ) (ℓ ρ δ : ℝ) : Set (Tab N) :=
  {G | (CVNet.sampleLaw K b (unifPt N)).real {x | ¬ Tidy G ℓ x} ≤ 1 / ((K : ℝ) * b) ^ 8 ∧
    |(look K b G).Dn (unifPt N) - dBar K| ≤ δ ∧ |(look K b G).Cn (unifPt N) - cBar K b ρ| ≤ δ}

omit [NeZero N] in
/-- A second moment bound turned into a probability. -/
theorem prob_far {Γ : Measure (Tab N)} [IsProbabilityMeasure Γ] {f : Tab N → ℝ} (hf : CVNet.BM f) (c : ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (h : ∫ G, (f G - c) ^ 2 ∂Γ ≤ ε) : Γ.real {G | δ < |f G - c|} ≤ ε / δ ^ 2 := by
  have h1 := EchoFit.markov_lt (μ := Γ) ((hf.sub (CVNet.BM.const c)).pow 2) (fun G => sq_nonneg _) (pow_pos hδ 2)
  have hsub : {G | δ < |f G - c|} ⊆ {G | δ ^ 2 < (f G - c) ^ 2} := by
    intro G hG
    have hG' : δ < |f G - c| := hG
    show δ ^ 2 < (f G - c) ^ 2
    rw [← sq_abs (f G - c)]
    exact pow_lt_pow_left₀ hG' hδ.le two_ne_zero
  exact (measureReal_mono hsub).trans (h1.trans (div_le_div_of_nonneg_right h (by positivity)))

omit [NeZero N] in
/-- Fubini and Markov for a set that need not be measurable: if a set has probability at most `ε₁` in the product, its
sections have probability at most `ε₂`, except for a set of parameters of probability at most `ε₁ / ε₂`. -/
theorem prob_section {𝒢 X : Type*} [MeasurableSpace 𝒢] [MeasurableSpace X] {Γ : Measure 𝒢} [IsProbabilityMeasure Γ]
    {P : Measure X} [IsProbabilityMeasure P] {S : Set (𝒢 × X)} {ε₁ ε₂ : ℝ} (h2 : 0 < ε₂) (h : (Γ.prod P).real S ≤ ε₁) :
    Γ.real {G | ε₂ < P.real {x | (G, x) ∈ S}} ≤ ε₁ / ε₂ := by
  set T := toMeasurable (Γ.prod P) S with hT
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT1 : (Γ.prod P).real T = (Γ.prod P).real S := by simp only [Measure.real, hT, measure_toMeasurable]
  have m1 : Measurable fun G => P.real {x | (G, x) ∈ T} := (measurable_measure_prodMk_left mT).ennreal_toReal
  have b1 : CVNet.BM fun G => P.real {x | (G, x) ∈ T} :=
    ⟨m1, 1, fun G => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
  have h3 := EchoFit.markov_lt (μ := Γ) b1 (fun G => measureReal_nonneg) h2
  have h4 : ∫ G, P.real {x | (G, x) ∈ T} ∂Γ = (Γ.prod P).real T := by
    have hi : Integrable (T.indicator (1 : 𝒢 × X → ℝ)) (Γ.prod P) := (integrable_const (1 : ℝ)).indicator mT
    rw [← integral_indicator_one mT, integral_prod _ hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
    exact (integral_indicator_one (μ := P) (measurable_prodMk_left (x := G) mT)).symm
  rw [h4, hT1] at h3
  have hsub : {G | ε₂ < P.real {x | (G, x) ∈ S}} ⊆ {G | ε₂ < P.real {x | (G, x) ∈ T}} := by
    intro G hG
    have hG' : ε₂ < P.real {x | (G, x) ∈ S} := hG
    have hs : {x | (G, x) ∈ S} ⊆ {x | (G, x) ∈ T} := fun x hx => subset_toMeasurable _ _ hx
    exact hG'.trans_le (measureReal_mono hs)
  exact (measureReal_mono hsub).trans (h3.trans (div_le_div_of_nonneg_right h h2.le))

/-- **Most tables are good.** -/
theorem prob_goodTab {ℓ ρ δ ε : ℝ} (hn : 0 < (K : ℝ) * b) (hδ : 0 < δ)
    (hT : ((tabLaw N ρ).prod (CVNet.sampleLaw K b (unifPt N))).real {q | ¬ Tidy q.1 ℓ q.2} ≤ 1 / ((K : ℝ) * b) ^ 9)
    (hD : ∫ G, ((look K b G).Dn (unifPt N) - dBar K) ^ 2 ∂tabLaw N ρ ≤ ε)
    (hC : ∫ G, ((look K b G).Cn (unifPt N) - cBar K b ρ) ^ 2 ∂tabLaw N ρ ≤ ε) :
    (tabLaw N ρ).real (goodTab K b N ℓ ρ δ)ᶜ ≤ 1 / ((K : ℝ) * b) + 2 * ε / δ ^ 2 := by
  have h1 := prob_section (ε₂ := 1 / ((K : ℝ) * b) ^ 8) (by positivity) hT
  have h2 := prob_far bm_Dn (dBar K) hδ hD
  have h3 := prob_far bm_Cn (cBar K b ρ) hδ hC
  have e : 1 / ((K : ℝ) * b) ^ 9 / (1 / ((K : ℝ) * b) ^ 8) = 1 / ((K : ℝ) * b) := by field_simp
  rw [e] at h1
  have hsub : (goodTab K b N ℓ ρ δ)ᶜ ⊆
      {G | 1 / ((K : ℝ) * b) ^ 8 < (CVNet.sampleLaw K b (unifPt N)).real {x | (G, x) ∈ {q : Tab N × (CVNet.Pt K b → Fin N) |
        ¬ Tidy q.1 ℓ q.2}}} ∪ ({G | δ < |(look K b G).Dn (unifPt N) - dBar K|}
        ∪ {G | δ < |(look K b G).Cn (unifPt N) - cBar K b ρ|}) := by
    intro G hG
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hcon
    exact hG ⟨hcon.1, hcon.2.1, hcon.2.2⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 ((measureReal_union_le _ _).trans (add_le_add h2 h3))).trans (le_of_eq ?_)))
  ring

end

end BlindFit.BlkA
