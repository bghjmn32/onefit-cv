import CVNet.Unbounded.TanhNoVarianceAssumption
import CVNet.Reading.HistoryRefit
/-! # Definitions and conditions checked one by one -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem LHyp_iff {S : LSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ} :
    LHyp S P T A C₀ C M c Cp ↔ LHypP S P T A C₀ C c Cp ∧ ∀ z e, |S.score z e| ≤ M :=
  ⟨fun h => ⟨h.toP, h.score_bdd⟩, fun h => { h.1 with score_bdd := h.2 }⟩

end

section
variable {κ : ConstP} (I : LInstP.{u} κ)

example : I.n = (κ.K : ℝ) * I.b := rfl
example (x : Pt κ.K I.b → I.Z) (k : Fin κ.K) (D : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    I.cv.φ x k D ζ = I.S.score ζ (I.S.read ζ (I.S.theta x k D κ.T)) := rfl
example (x : Pt κ.K I.b → I.Z) : I.cv.Rhat x = (∑ p : Pt κ.K I.b, I.S.loss (x p) (I.S.theta x p.1 ∅ κ.T)) / I.n := rfl
example (x : Pt κ.K I.b → I.Z) : I.cv.Rbar I.P x = (∑ k : Fin κ.K, ∫ ζ, I.S.loss ζ (I.S.theta x k ∅ κ.T) ∂I.P) / κ.K := rfl
example : I.cv.s2 I.P = I.n * ∫ x, (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2 ∂I.law := rfl
example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) :
    I.Chat h a x = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * I.n) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
      ∑ i ∈ a k, ∑ j ∈ a l, center (I.S.dfold κ.T x a) (k, i) (l, j) * center (I.S.dfold κ.T x a) (l, j) (k, i) := rfl
example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) :
    I.ChatRad h a ξ x = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * I.n) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
      ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
        * (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i)) := rfl

end

theorem BarsOK.mem_Icc {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z} {D : ReadTab Z K b} {τ z α η : ℝ}
    (H : BarsOK A P D τ z α η) (hn : 0 < (K : ℝ) * b) {h : ℕ} (h1 : (b : ℝ) ^ τ ≤ h) (h2 : (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) :
    |srcMean h (fun a => (sampleLaw K b P).real {x | A.Rbar P x ∈ Set.Icc
        (A.Rhat x - z * √(max (A.Dhat x + chatOf h a (D x a)) 0 / ((K : ℝ) * b)))
        (A.Rhat x + z * √(max (A.Dhat x + chatOf h a (D x a)) 0 / ((K : ℝ) * b)))}) - (1 - α)| ≤ η ∧
    |srcMean h (fun a => signMean fun ξ => (sampleLaw K b P).real {x | A.Rbar P x ∈ Set.Icc
        (A.Rhat x - z * √(max (A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) 0 / ((K : ℝ) * b)))
        (A.Rhat x + z * √(max (A.Dhat x + chatSignOf h a (fun _ => ξ) (D x a)) 0 / ((K : ℝ) * b)))}) - (1 - α)| ≤ η ∧
    |(sampleLaw K b P).real {x | A.Rbar P x ∈ Set.Icc
        (A.Rhat x - z * √(max (A.Vhat x) 0 / ((K : ℝ) * b))) (A.Rhat x + z * √(max (A.Vhat x) 0 / ((K : ℝ) * b)))} - (1 - α)| ≤ η := by
  have r := (H.read h h1 h2).1
  have a1 := r.det
  have a2 := r.sign
  simp only [abs_le_iff_mem_Icc hn] at a1 a2
  exact ⟨a1, a2, H.cover⟩

example {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) (θ : Par d m 0) :
    netOut (rdL d m 0 x θ) = (∑ i, θ.snd (.inr (.inr (.inl i))) * Real.tanh ((∑ j, θ.fst (i, j) * x j) + θ.snd (.inr (.inl (0, i)))))
      + θ.snd (.inr (.inr (.inr ()))) := netOut_two_layer x θ

theorem trainPts_empty {K b : ℕ} (k : Fin K) : GDSpec.trainPts (b := b) k ∅ = univ.filter fun s : Pt K b => s.1 ≠ k := by
  ext s; simp [GDSpec.trainPts]

theorem two_layer_tanh_squared_spelled (K T m : ℕ) (hK : 2 ≤ K) (lr r₀ C₀ G : ℝ) {v : NNReal} (hv : 0 < v) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d p : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (u : Fin p → EuclideanSpace ℝ (Fin d)) (f : (Fin p → ℝ) → ℝ), Measurable f → (∀ t, |f t| ≤ G) →
      ∀ init : Fin K → Par d m 0, (∀ k, ‖init k‖ ≤ r₀) →
      ∀ θ : (Pt K b → EuclideanSpace ℝ (Fin d) × ℝ) → Fin K → ℕ → Par d m 0, (∀ x k, θ x k 0 = init k) →
        (∀ x k t, θ x k (t + 1) = θ x k t - lr • gradient (fun w : Par d m 0 => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ univ.filter (fun s : Pt K b => s.1 ≠ k), ((x s).2 - netOut (rdL d m 0 (x s).1 w)) ^ 2) (θ x k t)) →
      ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
        |srcMean h (fun a => signMean fun ξ => (sampleLaw K b (regLaw u f v)).real {x |
            (∑ k : Fin K, ∫ ζ, (ζ.2 - netOut (rdL d m 0 ζ.1 (θ x k T))) ^ 2 ∂regLaw u f v) / K ∈ Set.Icc
              ((∑ q : Pt K b, ((x q).2 - netOut (rdL d m 0 (x q).1 (θ x q.1 T))) ^ 2) / ((K : ℝ) * b)
                - z * √(max ((∑ k : Fin K, (∑ i : Fin b, (((x (k, i)).2 - netOut (rdL d m 0 (x (k, i)).1 (θ x k T))) ^ 2
                    - (∑ j : Fin b, ((x (k, j)).2 - netOut (rdL d m 0 (x (k, j)).1 (θ x k T))) ^ 2) / b) ^ 2) / ((b : ℝ) - 1)) / K
                  + chatSignOf h a (fun _ => ξ) ((netSq (gdHist (b := b) init lr)).dfold T x a)) 0 / ((K : ℝ) * b)))
              ((∑ q : Pt K b, ((x q).2 - netOut (rdL d m 0 (x q).1 (θ x q.1 T))) ^ 2) / ((K : ℝ) * b)
                + z * √(max ((∑ k : Fin K, (∑ i : Fin b, (((x (k, i)).2 - netOut (rdL d m 0 (x (k, i)).1 (θ x k T))) ^ 2
                    - (∑ j : Fin b, ((x (k, j)).2 - netOut (rdL d m 0 (x (k, j)).1 (θ x k T))) ^ 2) / b) ^ 2) / ((b : ℝ) - 1)) / K
                  + chatSignOf h a (fun _ => ξ) ((netSq (gdHist (b := b) init lr)).dfold T x a)) 0 / ((K : ℝ) * b)))}) - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := two_layer_tanh_squared_noise K T m hK lr r₀ C₀ G hv hz hτ hη
  refine ⟨max N 2, fun b d p hb hd u f hf hG init hi θ h0 hs h h1 h2 => ?_⟩
  have hn : 0 < (K : ℝ) * b := NormalApprox.npos hK ((le_max_right _ _).trans hb)
  have e : ∀ x k t, θ x k t = (netSq (gdHist (b := b) init lr)).theta x k ∅ t := by
    intro x k t
    induction t with
    | zero => rw [h0, LSpec.theta_zero]; rfl
    | succ t ih => rw [hs, netSq_gd, ih, trainPts_empty]
  have H := ((hN b d p ((le_max_left _ _).trans hb) hd u f hf hG init hi).mem_Icc hn h1 h2).2.1
  simp only [e]
  exact H

end CVNet
