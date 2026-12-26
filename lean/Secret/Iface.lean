import Secret.Defs
/-! # A training objective kept secret at one step: the blocks of the proof

Each block is a closed proposition that mentions no other block. `Secret.Main` derives the
theorem from `RecordBlock`, `LawBlock`, `MomentBlock`, `NormBlock`, `ClassBlock` and
`ReadoutBlock`; `Secret.Glue` derives `LawBlock` for the identity link from `ConjBlock`,
`PosteriorBlock`, `CovBlock` and `RawBlock`. The family of public links is indexed by `κ`:
`fun _ => id` is the linear margin loss, a slowly saturating link gives a bounded loss. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec LSpec LHypP)
open PriceOfTable (TVLe)
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret

/-- Order in which the parameters are chosen: `e0` small, then `κ` large, then `b` large. -/
def Ev (P : ℝ → ℕ → ℕ → Prop) : Prop :=
  ∃ e1 : ℝ, 0 < e1 ∧ ∀ e0 : ℝ, 0 < e0 → e0 ≤ e1 → ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∃ b₀ : ℕ, ∀ b ≥ b₀, P e0 κ b

section Weights
variable {K b d : ℕ}

/-- Raw data with mean `d^{-1/2} v`, built from centred raw data. -/
noncomputable def shift (v : Fin d → ℝ) (ξ : Pt K b → Raw d) : Pt K b → Raw d :=
  fun p => (fun j => meanOf v j + (ξ p).1 j, (ξ p).2)

/-- First block of the fold-`k` model at step `tstar`: `A_k = (L d)^{-1/2} ∑_{i ∈ S_k} x_i`. -/
noncomputable def avec (x : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ :=
  fun j => (√((((K : ℝ) - 1) * b) * d))⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, (x s).1 j

/-- Final output weights of the fold-`k` model: `w_k = L⁻¹ ∑_{i ∈ S_k} U_{z_i}(A_k)`. -/
noncomputable def wvec (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (x : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ :=
  fun j => (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, sec hard e0 κ h (x s) (avec x k) (Pi.single j 1)

/-- Scaled error `√n (R̂ - R̄)` of fold models with output weights `W`. -/
noncomputable def errW (φ : ℝ → ℝ) (u : Fin d → ℝ) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) : ℝ :=
  √((K : ℝ) * b) * (RhatW φ x W - RbarW φ u W)

end Weights

/-- **Record.** The whole released record is one public measurable function of the raw data and
the `K` final output weights. -/
def RecordBlock (Φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ K T tstar κ b : ℕ, 2 ≤ K → 1 ≤ tstar → tstar < T → 1 ≤ κ → 1 ≤ b →
    ∃ rho : (Pt K b → Raw (dim K b κ)) × (Fin K → Fin (dim K b κ) → ℝ) → Rec K b T (dim K b κ), Measurable rho ∧
      ∀ (hard : Bool) (e0 : ℝ) (h : Secrets K (dim K b κ)) (x : Pt K b → Raw (dim K b κ)),
        record (Φ κ) T {tstar} (member hard tstar e0 κ h) x = rho (x, wvec hard e0 κ h x) ∧
          foldW T (member hard tstar e0 κ h) x = wvec hard e0 κ h x

/-- Joint law, over the prior and the sample, of (raw data, all final output weights) and the
scaled error. -/
noncomputable def jointLaw (φ : ℝ → ℝ) (hard : Bool) (e0 : ℝ) (κ K b d : ℕ) :
    Measure (((Pt K b → Raw d) × (Fin K → Fin d → ℝ)) × ℝ) :=
  ((prior K d).prod (sampleLaw K b (pop 0))).map fun q =>
    ((shift q.1.2 q.2, wvec hard e0 κ q.1 (shift q.1.2 q.2)),
      errW φ (meanOf q.1.2) (shift q.1.2 q.2) (wvec hard e0 κ q.1 (shift q.1.2 q.2)))

/-- Reference law: table `t ~ Q`, error `N(0, v)` independent of the table, plus further
independent normal noise with a scale that is a known function of the table. -/
noncomputable def spread {𝒯 : Type*} [MeasurableSpace 𝒯] (τ : 𝒯 → ℝ) (v : ℝ≥0) (Q : Measure 𝒯) : Measure (𝒯 × ℝ) :=
  (Q.prod ((gaussianReal 0 v).prod (gaussianReal 0 1))).map fun q => (q.1, q.2.1 + τ q.1 * q.2.2)

/-- Variance of the error in the reference law, `1 + (1 - e0) μ_K`. -/
noncomputable def vRef (K : ℕ) (e0 : ℝ) : ℝ≥0 := Real.toNNReal (1 + (1 - e0) * mu K)

/-- **Law.** On the hard family the scaled error looks, given the whole table, like independent
normal noise of variance at least `1 + (1 - e0) μ_K`, while the table has the law of the easy
family. -/
def LawBlock (Φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, 0 < ρ → Ev fun e0 κ b =>
    ∃ τ : (Pt K b → Raw (dim K b κ)) × (Fin K → Fin (dim K b κ) → ℝ) → ℝ, Measurable τ ∧
      TVLe (jointLaw (Φ κ) true e0 κ K b (dim K b κ)) (spread τ (vRef K e0) (jointLaw (Φ κ) false e0 κ K b (dim K b κ)).fst) ρ

/-- Limit of `C_n`: `μ_K` on the hard family, `0` on the easy family. -/
noncomputable def cLim (hard : Bool) (K : ℕ) : ℝ := if hard then mu K else 0

/-- **Moments.** For most hidden constants `D_n` is close to `1` and `C_n` to its limit. -/
def MomentBlock (Φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, 0 < ρ → Ev fun e0 κ b => ∀ hard : Bool,
    (prior K (dim K b κ)).real {h | ¬ (|DnW (K := K) (b := b) (Φ κ) (meanOf h.2) (wvec hard e0 κ h) - 1| ≤ ρ ∧
      |CnW (K := K) (b := b) (Φ κ) (meanOf h.2) (wvec hard e0 κ h) - cLim hard K| ≤ ρ)} ≤ ρ

/-- Dimension-free bounds on the hidden constants: injective norm of each tensor, operator norm
of the two matrices, length of the two vectors. -/
structure NormGood {K d : ℕ} (B : ℝ) (h : Secrets K d) : Prop where
  tensor : ∀ (l : Fin K) (v : Fin K → Fin d → ℝ), |tform h.1 l v| ≤ B * ∏ s, √(dot (v s) (v s))
  mat0 : ∀ w a : Fin d → ℝ, |form0 h.1 w a| ≤ B * (√(dot w w) * √(dot a a))
  mat1 : ∀ w a : Fin d → ℝ, |form1 h.1 w a| ≤ B * (√(dot w w) * √(dot a a))
  vec : √(dot (sig h.1) (sig h.1)) ≤ B
  mean : √(dot (meanOf h.2) (meanOf h.2)) ≤ B

/-- **Norms.** For most hidden constants the norms are bounded by one number for all dimensions. -/
def NormBlock : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, 0 < ρ → ∃ B : ℝ, ∀ d : ℕ, 1 ≤ d → (prior K d).real {h | ¬ NormGood B h} ≤ ρ

/-- **Class.** Members with bounded norms lie in the class with constants free of `b`. -/
def ClassBlock (Φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ K T tstar κ : ℕ, 2 ≤ K → 1 ≤ tstar → tstar < T → 1 ≤ κ → ∀ e0 B : ℝ, 0 < e0 → e0 ≤ 1 → ∃ Γ : Gam, ∀ b : ℕ, 2 ≤ b →
    ∀ (hard : Bool) (h : Secrets K (dim K b κ)), NormGood B h → InClass Γ K b T (Φ κ) (member hard tstar e0 κ h)

/-- **Readout.** The tangent table used by the interval theorem is one measurable function of the
record with all derivatives. -/
def ReadoutBlock (Φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ κ K b T d : ℕ, ∃ G : Rec K b T d → (Fin K → Finset (Fin b)) → Pt K b → Pt K b → ℝ,
    (∀ a p q, Measurable fun r => G r a p q) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (S : LSpec (Raw d) (Par d) E K b) (M : Member d), Realises (Φ κ) S M →
        ∀ x a, S.dfold T x a = G (record (Φ κ) T ∅ M x) a

/-! ## Pieces of the law block for the linear margin loss -/

section Pieces
variable {K b d : ℕ}

/-- `θ = 1/(n + d)`, the posterior variance of each coordinate of the unknown mean. -/
noncomputable def th (K b d : ℕ) : ℝ := ((K : ℝ) * b + d)⁻¹

/-- Sum of all first vectors of the raw data. -/
noncomputable def total (x : Pt K b → Raw d) : Fin d → ℝ := fun j => ∑ p, (x p).1 j

/-- Law of the raw data after averaging over the unknown mean. -/
noncomputable def dataLaw (K b d : ℕ) : Measure (Pt K b → Raw d) :=
  ((gs (Fin d)).prod (sampleLaw K b (pop 0))).map fun q => shift q.1 q.2

/-- Posterior draw of the standard normals behind the unknown mean: `meanOf (postv x g) = θ S +
√θ g`. -/
noncomputable def postv (x : Pt K b → Raw d) (g : Fin d → ℝ) : Fin d → ℝ :=
  fun j => √(d : ℝ) * (th K b d * total x j + √(th K b d) * g j)

/-- **Conjugacy.** Raw data and unknown mean, seen from the raw data. -/
def ConjBlock : Prop :=
  ∀ K b d : ℕ, 1 ≤ d →
    ((gs (Fin d)).prod (sampleLaw K b (pop 0))).map (fun q => (shift q.1 q.2, q.1))
      = ((dataLaw K b d).prod (gs (Fin d))).map fun q => (q.1, postv q.1 q.2)

/-- `g_m = (b d)^{-1/2} ∑_{i ∈ I_m} x_i`. -/
noncomputable def gv (x : Pt K b → Raw d) (m : Fin K) : Fin d → ℝ := fun j => (√((b : ℝ) * d))⁻¹ * ∑ i : Fin b, (x (m, i)).1 j

/-- `q_m = L (b d)^{-1/2} d⁻¹ ∑_{i ∈ I_m} x'_i`. -/
noncomputable def qv (x : Pt K b → Raw d) (m : Fin K) : Fin d → ℝ :=
  fun j => (((K : ℝ) - 1) * b) * ((√((b : ℝ) * d))⁻¹ * (d : ℝ)⁻¹) * ∑ i : Fin b, (x (m, i)).2 j

/-- `M_k p = L⁻¹ ∑_{i ∈ S_k} ⟨x_i, p⟩ x'_i`. -/
noncomputable def mk (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, dot (x s).1 p * (x s).2 j

/-- The transpose, `M_kᵀ q = L⁻¹ ∑_{i ∈ S_k} ⟨x'_i, q⟩ x_i`. -/
noncomputable def mkT (x : Pt K b → Raw d) (k : Fin K) (q : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, dot (x s).2 q * (x s).1 j

/-- `f_l = n^{-1/2} ∑_{i ∈ I_l} x_i - (√n / K) θ S`: the scaled error is `∑_l ⟨f_l, w_l⟩` once
the unknown mean is replaced by its posterior mean. -/
noncomputable def fv (x : Pt K b → Raw d) (l : Fin K) : Fin d → ℝ :=
  fun j => (√((K : ℝ) * b))⁻¹ * ∑ i : Fin b, (x (l, i)).1 j - √((K : ℝ) * b) / K * (th K b d * total x j)

/-- Raw data for which the covariance comparison works. -/
structure RawGood (R : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : Prop where
  gram : ∀ m p : Fin K, |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ R / κ
  resid : ∀ k m : Fin K, m ≠ k →
    dot (fun j => gv x m j - mkT x k (qv x m) j) (fun j => gv x m j - mkT x k (qv x m) j) ≤ R / κ
  probe : ∀ m : Fin K, dot (qv x m) (qv x m) ≤ R / (κ : ℝ) ^ 2
  held : ∀ l : Fin K, dot (mk x l (fv x l)) (mk x l (fv x l)) ≤ R * κ * d

/-- **Raw data.** Most raw data are good. -/
def RawBlock : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, 0 < ρ → ∃ R : ℝ, 0 < R ∧ Ev fun _ κ b =>
    (dataLaw K b (dim K b κ)).real {x | ¬ RawGood R κ x} ≤ ρ

/-- Scaled error for the linear margin loss. -/
noncomputable def linErr (u : Fin d → ℝ) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) : ℝ :=
  √((K : ℝ) * b) * ((∑ p : Pt K b, dot (x p).1 (W p.1)) / ((K : ℝ) * b) - (∑ k, dot u (W k)) / K)

/-- Output weights with the unknown mean replaced by its posterior mean. -/
noncomputable def wcirc (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ) : Fin K → Fin d → ℝ :=
  wvec hard e0 κ (y, postv x 0) x

/-- Scaled error with the unknown mean replaced by its posterior mean; the last term is the mean
of `|u - θ S|²` times the hidden coefficients of the unknown mean. -/
noncomputable def fcirc (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ) : ℝ :=
  linErr (meanOf (postv x 0)) x (wcirc hard e0 κ x y)
    - √((K : ℝ) * b) / K * (th K b d * d) * ∑ k, (κ : ℝ) ^ (3 / 4 : ℝ) * dot (sig y) (avec x k)

/-- Law of (output weights, scaled error) given the raw data. -/
noncomputable def condLaw (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : Measure ((Fin K → Fin d → ℝ) × ℝ) :=
  ((gs (Hid K d)).prod (gs (Fin d))).map fun q =>
    (wvec hard e0 κ (q.1, postv x q.2) x, linErr (meanOf (postv x q.2)) x (wvec hard e0 κ (q.1, postv x q.2) x))

/-- The centred Gaussian law that replaces `condLaw`, before the independent noise is added. -/
noncomputable def hatLaw (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : Measure ((Fin K → Fin d → ℝ) × ℝ) :=
  (gs (Hid K d)).map fun y => (wcirc hard e0 κ x y, fcirc hard e0 κ x y)

/-- Scale of the independent noise left by the unknown mean: `(√n / K) √θ |∑_k w_k|`. -/
noncomputable def tauOf (W : Fin K → Fin d → ℝ) (b : ℕ) : ℝ :=
  √((K : ℝ) * b) / K * √(th K b d) * √(dot (fun j => ∑ k, W k j) (fun j => ∑ k, W k j))

/-- **Posterior.** For good raw data, the unknown part of the mean only adds independent noise. -/
def PosteriorBlock : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ R : ℝ, 0 < R → ∀ ρ : ℝ, 0 < ρ → Ev fun e0 κ b => ∀ x : Pt K b → Raw (dim K b κ), RawGood R κ x →
    ∀ hard : Bool, TVLe (condLaw hard e0 κ x)
      (((hatLaw hard e0 κ x).prod (gaussianReal 0 1)).map fun q => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2)) ρ

/-- **Covariance.** For good raw data, output weights and error on the hard family have nearly the
law of the output weights on the easy family with an independent error of variance `vRef`. -/
def CovBlock : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ R : ℝ, 0 < R → ∀ ρ : ℝ, 0 < ρ → Ev fun e0 κ b => ∀ x : Pt K b → Raw (dim K b κ), RawGood R κ x →
    TVLe (hatLaw true e0 κ x) ((hatLaw false e0 κ x).fst.prod (gaussianReal 0 (vRef K e0))) ρ

end Pieces

/-- **The theorem.** For every accuracy there are class constants and a dimension ratio, free of
the fold size `b`, such that for every large `b` the conclusion `Separation` holds. -/
def Statement (Φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ K T tstar : ℕ, 2 ≤ K → 1 ≤ tstar → tstar < T → ∀ α : ℝ, 0 < α → α < 1 → ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, 0 < τ →
    ∃ (Γ : Gam) (κ : ℕ) (δ : ℝ), 0 < δ ∧ ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ Easy Hard : Set (Member (dim K b κ)),
      Separation K b T tstar (Φ κ) α ε δ τ Γ Easy Hard

end Secret
