import CVNet.StableTraining.StableRun
import CVNet.StableTraining.HeldOutFirst
/-! # The runs of one fold as a run family

A training rule `S`, a data set `x` and a fold `k` give a `RunFam`; `GDSpec.PlainGD` and
`GDSpec.StableAt` give the quantitative conditions `Ctl` and `HeldOut` with
`H = 1 + |A| + A² + |ϱ|` and `h = √(K b)`. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem trainPts_eq_sdiff (k : Fin K) (B : Finset (Pt K b)) :
    GDSpec.trainPts k B = GDSpec.trainPts k ∅ \ B := by
  ext p; simp [GDSpec.trainPts]

theorem par_succ {S : GDSpec Z Θ E K b} {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) (t : ℕ) :
    S.par x k B (t + 1) = S.keep t • S.par x k B t - S.lr t • S.gsum x k B t (S.par x k B t) := by
  show S.keep t • (S.run x k B t).1 - S.lr t • (S.mom t • (S.run x k B t).2
      + S.gsum x k B t (S.run x k B t).1) - S.ext t • S.gsum x k B t (S.run x k B t).1 = _
  rw [hS.mom_zero, hS.ext_zero, zero_smul, zero_smul, zero_add, sub_zero]
  rfl

/-- all runs of fold `k` on the data `x` -/
noncomputable def foldRuns {S : GDSpec Z Θ E K b} {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z)
    (k : Fin K) : RunFam (Pt K b) Θ E where
  J := GDSpec.trainPts k ∅
  X := fun p => S.read (x p)
  g := fun t p e => S.wt k t p • S.grad (x p) e
  κ := S.keep
  η := S.lr
  a := (((K : ℝ) - 1) * b)⁻¹
  θ := S.par x k
  θ_zero := fun _ => rfl
  θ_succ := fun D t => by
    rw [par_succ hS, GDSpec.gsum, trainPts_eq_sdiff k D, smul_smul]
    simp only [map_smul]

variable {S : GDSpec Z Θ E K b} {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K)

theorem foldRuns_M (B : Finset (Pt K b)) (t : ℕ) : (foldRuns hS x k).M B t = S.stepLin x k B t := by
  unfold RunFam.M GDSpec.stepLin
  rw [trainPts_eq_sdiff k B]
  show S.keep t • ContinuousLinearMap.id ℝ Θ - (S.lr t * (((K : ℝ) - 1) * b)⁻¹) • _ = _
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : fderiv ℝ (fun e => S.wt k t s • S.grad (x s) e) (S.read (x s) (S.par x k B t))
      = S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t)) :=
    fderiv_const_smul (((hS.grad_smooth (x s)).differentiable (by norm_num)) _) _
  show (adjoint (S.read (x s))) ∘L (fderiv ℝ (fun e => S.wt k t s • S.grad (x s) e)
    (S.read (x s) (S.par x k B t))) ∘L S.read (x s) = _
  rw [h1, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

theorem foldRuns_Φ (B : Finset (Pt K b)) (e t : ℕ) :
    (foldRuns hS x k).Φ B e t = S.transition x k B e t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (if e ≤ t then ((foldRuns hS x k).M B t) ∘L ((foldRuns hS x k).Φ B e t) else _)
      = (if e ≤ t then (S.stepLin x k B t) ∘L (S.transition x k B e t) else _)
    rw [ih, foldRuns_M]

/-- common bound for the derivative bound, its square and the data-matrix constant -/
def hbd (A ϱ : ℝ) : ℝ := 1 + |A| + A ^ 2 + |ϱ|

theorem one_le_hbd (A ϱ : ℝ) : 1 ≤ hbd A ϱ := by
  unfold hbd; have := abs_nonneg A; have := abs_nonneg ϱ; nlinarith [sq_nonneg A]

theorem le_hbd (A ϱ : ℝ) : |A| ≤ hbd A ϱ ∧ A ^ 2 ≤ hbd A ϱ ∧ |ϱ| ≤ hbd A ϱ := by
  unfold hbd; have := abs_nonneg A; have := abs_nonneg ϱ; have := sq_nonneg A
  exact ⟨by linarith, by linarith, by linarith⟩

/-- the quantitative conditions of the run family -/
theorem foldRuns_ctl (hK : 2 ≤ K) (hb : 1 ≤ b) {T : ℕ} {ϱ Λ τ : ℝ} (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ)
    (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b)) (hx : S.StableAt T ϱ Λ τ x k) :
    ∃ w, (foldRuns hS x k).Ctl T (hbd A ϱ) (√((K : ℝ) * b)) Λ τ w := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (1 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  have hsq : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt (by linarith)
  have h1H := one_le_hbd A ϱ
  obtain ⟨hA1, hA2, hϱ⟩ := le_hbd A ϱ
  obtain ⟨w, hw0, hwe, hws⟩ := hx.envelope
  refine ⟨w, ⟨h1H, Real.one_le_sqrt.2 hn, hΛ, hτ, ?_, ?_, ?_, hS.lr_nonneg, ?_, ?_, ?_, hw0, ?_, hws, ?_, hsm⟩⟩
  · rw [hsq]
    have h1 : (GDSpec.trainPts (b := b) k ∅).card ≤ K * b := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast h1
  · show 0 ≤ (((K : ℝ) - 1) * b)⁻¹
    have : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) (by linarith)
    positivity
  · show (((K : ℝ) - 1) * b)⁻¹ * _ ≤ 2
    rw [hsq]
    have h1 : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
    rw [inv_mul_le_iff₀ h1]
    nlinarith
  · intro t s
    exact (hS.grad_smooth (x s)).const_smul (S.wt k t s)
  · intro t s e i hi
    show ‖iteratedFDeriv ℝ i (fun e => S.wt k t s • S.grad (x s) e) e‖ ≤ _
    have h1 : iteratedFDeriv ℝ i (fun e => S.wt k t s • S.grad (x s) e) e
        = S.wt k t s • iteratedFDeriv ℝ i (S.grad (x s)) e :=
      iteratedFDeriv_const_smul_apply ((((hS.grad_smooth (x s)).of_le (by exact_mod_cast hi))).contDiffAt)
    rw [h1, norm_smul, Real.norm_eq_abs]
    have h2 := hS.wt_le k t s
    have h3 := hS.grad_le (x s) e i hi
    calc |S.wt k t s| * ‖iteratedFDeriv ℝ i (S.grad (x s)) e‖ ≤ A * A :=
          mul_le_mul h2 h3 (norm_nonneg _) ((abs_nonneg _).trans h2)
      _ = A ^ 2 := by ring
      _ ≤ _ := hA2
  · intro v
    refine (hx.stack v).trans ?_
    rw [hsq]
    have h1 : ϱ ^ 2 ≤ hbd A ϱ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hϱ 2
    have : 0 ≤ (K : ℝ) * b := by linarith
    gcongr
  · intro D hD t ht e he
    rw [foldRuns_Φ]; exact hwe D hD t ht e he
  · intro D hD j hj hjJ s hs t ht e he
    rw [foldRuns_Φ]
    have hjk : j.1 ≠ k := by
      have : j ∈ GDSpec.trainPts (b := b) k ∅ := hjJ
      simpa [GDSpec.trainPts] using this
    have hs' : s ∈ GDSpec.trainPts k D := by rw [trainPts_eq_sdiff]; exact hs
    refine (hx.cross D hD j hj hjk s hs' t ht e he).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hϱ) (Real.sqrt_nonneg _)

/-- the held-out points of the fold -/
theorem foldRuns_heldOut (hK : 2 ≤ K) (hb : 1 ≤ b) {T : ℕ} {ϱ Λ τ : ℝ} (hx : S.StableAt T ϱ Λ τ x k) :
    (foldRuns hS x k).HeldOut T (hbd A ϱ) (√((K : ℝ) * b)) τ (univ.filter fun p : Pt K b => p.1 = k)
      (fun p => S.score (x p)) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsq : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt (by nlinarith)
  obtain ⟨hA1, -, -⟩ := le_hbd A ϱ
  refine ⟨?_, fun i => hS.score_smooth (x i), fun i e m hm =>
    (hS.score_le (x i) e m hm).trans ((le_abs_self _).trans hA1), ?_⟩
  · rw [hsq]
    have h1 : (univ.filter fun p : Pt K b => p.1 = k).card ≤ K * b := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast h1
  · intro i hi D hD j hj
    have hik : i.1 = k := (Finset.mem_filter.1 hi).2
    have hj' : j ∈ GDSpec.trainPts k D := by rw [trainPts_eq_sdiff]; exact hj
    have h1 := hx.heldOut i.2 D hD j hj'
    have h2 : (k, i.2) = i := by rw [← hik]
    rw [h2] at h1
    exact h1

end CVNet.StableTraining
