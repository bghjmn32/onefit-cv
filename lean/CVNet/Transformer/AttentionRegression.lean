import CVNet.Transformer.RegressionNetwork
import CVNet.Transformer.Attention
/-! # The attention network for regression with Gaussian noise -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

section
variable {N d m w K b : ℕ}

theorem utemp_attOut (N m w : ℕ) : UTemp fun (_ : Unit × Unit) (e : AttRd N m w) => attOut e := UTemp.of_temperate tok_temperate_attOut

/-- The attention network for regression, trained by the linear-history rule; a sample is `(x,
y)` with `N` tokens `x` and a real response `y`. -/
noncomputable def attRegHist (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) : LSpec (Tok N d × ℝ) (AttPar d m w) (AttRd N m w) K b :=
  sqSpec (utemp_attOut N m w) () (feat := fun z : Tok N d × ℝ => z.1) (measurable_id.comp measurable_fst) (side := fun _ => ())
    (measurable_const.comp measurable_fst) (y := fun z => z.2) measurable_snd q

/-- Full-batch gradient descent: fold size `b`, initial values `init k`, step size `lr t` at step
`t`. -/
noncomputable def attRegGD (b : ℕ) (init : Fin K → AttPar d m w) (lr : ℕ → ℝ) : LSpec (Tok N d × ℝ) (AttPar d m w) (AttRd N m w) K b :=
  attRegHist (THP.gd init lr)

theorem attRegHist_loss (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) (x : Tok N d) (y : ℝ) (θ : AttPar d m w) :
    (attRegHist q).loss (x, y) θ = (y - attOut (trdL x θ)) ^ 2 := rfl

theorem attRegGD_step (init : Fin K → AttPar d m w) (lr : ℕ → ℝ) (x : Pt K b → Tok N d × ℝ) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (attRegGD b init lr).theta x k D (t + 1) = (attRegGD b init lr).theta x k D t
      - lr t • gradient (fun θ : AttPar d m w => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, ((x s).2 - attOut (trdL (x s).1 θ)) ^ 2) ((attRegGD b init lr).theta x k D t) :=
  sqSpec_gd (utemp_attOut N m w) () (feat := fun z : Tok N d × ℝ => z.1) (measurable_id.comp measurable_fst) (side := fun _ => ())
    (measurable_const.comp measurable_fst) (y := fun z => z.2) measurable_snd init lr x k D t

end

theorem attention_regression_history (K T N m w : ℕ) (hK : 2 ≤ K) (A C₀ C₁ G : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {v : NNReal} (hv : 0 < v)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (ρ : Measure (Tok N d)) [IsProbabilityMeasure ρ], TokSubG C₁ ρ (fun x => x) →
        ∀ f : Tok N d → ℝ, Measurable f → (∀ x, |f x| ≤ G) →
          ∀ q : THP d (Fin 3 × Fin m) (AttIx m w) K b, q.Bdd T A C₀ →
            BarsOK ((attRegHist q).toCV T) (regLawX ρ f v) ((attRegHist q).dfold T) τ z α η := by
  obtain ⟨n₀, hn⟩ := sq_bars_noise (utemp_attOut N m w) K T hK A C₀ C₁ G hC₀ hC₁ hv hz hτ hη
  refine ⟨n₀, fun b d hb hd ρ _ hρ f hf hG q hq => ?_⟩
  exact hn b d hb hd ρ (ft := fun x : Tok N d => x) measurable_id (sd := fun _ => ()) measurable_const hρ f hf hG () q hq

theorem attention_regression (K T N m w : ℕ) (hK : 2 ≤ K) (A r₀ C₀ G : ℝ) {v : NNReal} (hv : 0 < v) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ f : Tok N d → ℝ, Measurable f → (∀ x, |f x| ≤ G) →
        ∀ (init : Fin K → AttPar d m w) (lr : ℕ → ℝ), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          BarsOK ((attRegGD b init lr).toCV T) (regLawX (Measure.pi fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d))) f v)
            ((attRegGD b init lr).dfold T) τ z α η := by
  have hC : 0 < max (max C₀ r₀) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n₀, hn⟩ := attention_regression_history K T N m w hK (max A 1) (max (max C₀ r₀) 1) 2 G hC two_pos hv hz hτ hη
  refine ⟨n₀, fun b d hb hd f hf hG init lr hi hlr => ?_⟩
  have hid : (Measure.pi fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x : Tok N d => x)
      = Measure.pi fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d)) := Measure.map_id
  exact hn b d hb (hd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))) _
    (tokSubG_of_gauss measurable_id hid) f hf hG (THP.gd init lr)
    (THP.gd_bdd init lr T (fun k => (hi k).trans ((le_max_right _ _).trans (le_max_left _ _))) hlr)

end CVNet
