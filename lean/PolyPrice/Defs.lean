import NetPrice.Table
/-! # The hard pair of degree `r`: definitions -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

/-- The slots. -/
abbrev Sl (m r : ℕ) := Fin m × Fin r

/-- A family of slot features. -/
abbrev Ft (K b m r d : ℕ) := Sl m r → Pt K b → Fin d → ℝ

/-- Flat coordinates `((A, (B, B')), (g, (ξ, ζ)))`, slots outermost. -/
abbrev Fl (K b m r d : ℕ) :=
  (Ft K b m r d × (Ft K b m r d × Ft K b m r d)) × ((Fin m → Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)))

/-- Law of a family of slot features. -/
noncomputable def ftM (K b m r d : ℕ) : Measure (Ft K b m r d) :=
  Measure.pi fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)

instance (K b m r d : ℕ) : IsProbabilityMeasure (ftM K b m r d) := by unfold ftM; infer_instance

/-- Law of the flat coordinates: independent standard normals. -/
noncomputable def flM (K b m r d : ℕ) : Measure (Fl K b m r d) :=
  ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d))).prod
    ((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b))))

instance (K b m r d : ℕ) : IsProbabilityMeasure (flM K b m r d) := by unfold flM; infer_instance

section
variable {K b m r d : ℕ}

/-- `⟨w_k^{hs}, A_p^{hs}⟩`. -/
noncomputable def yy (f : Fl K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) (p : Pt K b) : ℝ :=
  dot (wv (cw K b d) (f.1.2.1 (h, s)) k) (f.1.1 (h, s) p)

/-- `v_k^{hs}` after the second step: sum of `g_a^h A_a^{hs} ∏_{s' ≠ s} ⟨w_k^{hs'}, A_a^{hs'}⟩`
over the points outside the fold, times `cw`. -/
noncomputable def vv (f : Fl K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) : Fin d → ℝ := fun j =>
  cw K b d * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k),
    f.2.1 h a * (∏ s' ∈ univ.erase s, yy f h s' k a) * f.1.1 (h, s) a j

/-- `ρ_p`. -/
noncomputable def rh (kap : ℝ) (f : Fl K b m r d) (p : Pt K b) : ℝ :=
  kap * f.2.2.1 p + √(1 - kap ^ 2) * f.2.2.2 p

/-- Evaluation features: the training features on the hard side (`true`), an independent copy on
the easy side (`false`). -/
def bev (hd : Bool) (f : Fl K b m r d) : Ft K b m r d := if hd then f.1.2.1 else f.1.2.2

/-- The loss table before squashing. -/
noncomputable def tab (hd : Bool) (tau lam kap : ℝ) (f : Fl K b m r d) (p : Pt K b) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (f.2.1 h p * ∏ s, yy f h s p.1 p
      + ∑ s, dot (vv f h s p.1) (bev hd f (h, s) p))
    + tau * f.2.2.1 p + lam * tk p.1 (rh kap f)

/-- The target before squashing: average of the fold risks, `λ` times the overall mean of `ρ`. -/
noncomputable def tgt (lam kap : ℝ) (f : Fl K b m r d) : ℝ := lam * mn (rh kap f)

end

/-- `c_r = r q^{r-1}` with `q = (K-2)/(K-1)`; `c_1 = 1` and `c_{K-1} = μ_K`. -/
noncomputable def cr (K r : ℕ) : ℝ := r * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (r - 1)

/-- `λ = -2 (D + c_r)/τ` with `D = 1 + τ²`. -/
noncomputable def lamC (K r : ℕ) (tau : ℝ) : ℝ := -2 * (1 + tau ^ 2 + cr K r) / tau

/-- Correlation on the easy side, `(D + c_r/2)/(2 (D + c_r))`; on the hard side it is `1/2`. -/
noncomputable def kE (K r : ℕ) (tau : ℝ) : ℝ := (1 + tau ^ 2 + cr K r / 2) / (2 * (1 + tau ^ 2 + cr K r))

/-- The probabilistic core: the number of groups `m` is chosen first, uniformly in `b ≥ 1` and `d
≥ (K-1) b`. -/
def CoreStmt : Prop :=
  ∀ K r : ℕ, 2 ≤ K → 1 ≤ r → ∀ tau : ℝ, 0 < tau → tau ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ m : ℕ, 1 ≤ m ∧ ∀ b d : ℕ, 1 ≤ b → (K - 1) * b ≤ d →
      ∃ Q : Measure (Pt K b → ℝ), IsProbabilityMeasure Q ∧
        TVLe ((flM K b m r d).map (tab false tau (lamC K r tau) (kE K r tau))) Q ε ∧
        TVLe ((flM K b m r d).map fun f =>
            (tab true tau (lamC K r tau) (1 / 2) f, tgt (lamC K r tau) (1 / 2) f))
          (gaussTarget Q mn (Real.toNNReal ((1 + tau ^ 2 + cr K r) / ((K : ℝ) * b)))) ε

/-- Exact variances: `s² = D + c_r` on the hard side and `s² = D` on the easy side. -/
def VarStmt : Prop :=
  ∀ K r m b d : ℕ, 2 ≤ K → 1 ≤ r → 1 ≤ m → 1 ≤ b → 1 ≤ d → ∀ tau lam kap : ℝ, 0 ≤ kap → kap ≤ 1 →
    (∫ f, ((K : ℝ) * b) * (mn (tab true tau lam kap f) - tgt lam kap f) ^ 2 ∂flM K b m r d
        = 1 + tau ^ 2 + cr K r) ∧
    (∫ f, ((K : ℝ) * b) * (mn (tab false tau lam kap f) - tgt lam kap f) ^ 2 ∂flM K b m r d
        = 1 + tau ^ 2)

/-- Moments of the lengths: `E ∏_s |w_k^{hs}|² = 1`, `E |v_k^{hs}|² = 1`, and second moments
bounded independently of `b` and `d`. -/
def LenStmt : Prop :=
  ∀ K r : ℕ, 2 ≤ K → 1 ≤ r → ∃ C : ℝ, ∀ m b d : ℕ, 1 ≤ b → 1 ≤ d → ∀ (h : Fin m) (k : Fin K),
    (∫ f : Fl K b m r d, ∏ s, dot (wv (cw K b d) (f.1.2.1 (h, s)) k) (wv (cw K b d) (f.1.2.1 (h, s)) k) ∂flM K b m r d = 1) ∧
    (∫ f : Fl K b m r d, (∏ s, dot (wv (cw K b d) (f.1.2.1 (h, s)) k) (wv (cw K b d) (f.1.2.1 (h, s)) k)) ^ 2
        ∂flM K b m r d ≤ C) ∧
    ∀ s : Fin r, (∫ f : Fl K b m r d, dot (vv f h s k) (vv f h s k) ∂flM K b m r d = 1) ∧
      (∫ f : Fl K b m r d, dot (vv f h s k) (vv f h s k) ^ 2 ∂flM K b m r d ≤ C)

end PolyPrice
