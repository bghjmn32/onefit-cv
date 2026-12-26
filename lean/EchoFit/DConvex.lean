import EchoFit.DStepTables
import CVNet.StableTraining.TrainingJacobian
/-! # Convex losses with a ridge penalty: any number of steps and any learning time

If the losses are convex in the readout and the parameters decay by the factor `1 - lr_t λ`, one training step is a contraction,
and one deletion moves the parameters by at most `2 A² r / (n λ)`, for every number of steps, every total learning time and every
set of points removed before. `tablesUpTo_of_convex_decay` verifies the interface of the theorem on extra fits. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit
universe u v w

namespace BlkD

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
  {S : GDSpec Z Θ E K b} {A ϱ ρ τ Λ lam : ℝ} {T : ℕ}

/-- The rule from step `t` on, started at `θ`. -/
def restart (S : GDSpec Z Θ E K b) (t : ℕ) (θ : Θ) : GDSpec Z Θ E K b :=
  { S with
    init := fun _ => θ
    keep := fun u => S.keep (t + u)
    lr := fun u => S.lr (t + u)
    wt := fun k u s => S.wt k (t + u) s }

/-- **One training step on a convex loss with a ridge penalty is a contraction.** -/
theorem norm_stepMap_sub_le (hS : S.PlainGD A) (hc : S.ConvexDecay T A ϱ lam) (hK : 2 ≤ K) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T) (θ θ' : Θ) :
    ‖S.stepMap x k B t θ - S.stepMap x k B t θ'‖ ≤ (1 - S.lr t * lam) * ‖θ - θ'‖ := by
  have hS' : ∀ ϑ, (restart S t ϑ).PlainGD A := fun ϑ =>
    { mom_zero := fun u => hS.mom_zero u
      ext_zero := fun u => hS.ext_zero u
      lr_nonneg := fun u => hS.lr_nonneg (t + u)
      wt_le := fun k u s => hS.wt_le k (t + u) s
      grad_smooth := hS.grad_smooth
      grad_le := hS.grad_le
      score_smooth := hS.score_smooth
      score_le := hS.score_le }
  have hc' : ∀ ϑ, (restart S t ϑ).ConvexDecay 1 A ϱ lam := fun ϑ =>
    { lam_pos := hc.lam_pos
      keep_eq := fun u hu => hc.keep_eq (t + u) (by omega)
      wt_nonneg := fun k u s => hc.wt_nonneg k (t + u) s
      symm := hc.symm
      psd := hc.psd
      step := fun u hu => hc.step (t + u) (by omega) }
  have hd : ∀ ϑ, HasFDerivAt (S.stepMap x k B t) ((restart S t ϑ).stepLin x k B 0) ϑ := fun ϑ =>
    GDSpec.hasFDerivAt_stepMap (hS' ϑ) x k B 0
  have hb : ∀ ϑ, ‖(restart S t ϑ).stepLin x k B 0‖ ≤ 1 - S.lr t * lam := fun ϑ =>
    GDSpec.norm_stepLin_le (hS' ϑ) (hc' ϑ) hK hx k B one_pos
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun ϑ _ => (hd ϑ).hasFDerivWithinAt)
    (fun ϑ _ => hb ϑ) (Set.mem_univ θ') (Set.mem_univ θ)

/-- **Effect of one deletion on the parameters**, for every number of steps and whatever has been removed before. -/
theorem norm_par_sub_le_convex (hS : S.PlainGD A) (hc : S.ConvexDecay T A ϱ lam) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {j : Pt K b} (hj : j ∈ GDSpec.trainPts k B) : ∀ t ≤ T,
    ‖S.par x k B t - S.par x k (insert j B) t‖ ≤ 2 * A ^ 2 * ‖S.read (x j)‖ / ((K : ℝ) * b) * (1 / lam) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have hA := hS.nonneg (x j)
  have hlam := hc.lam_pos
  have hc0 : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  have hcn : (((K : ℝ) - 1) * b)⁻¹ ≤ 2 / ((K : ℝ) * b) := by
    rw [inv_le_comm₀ hc0 (by positivity), inv_div, div_le_iff₀ (by norm_num)]
    nlinarith
  set c : ℝ := (((K : ℝ) - 1) * b)⁻¹ with hcd
  have hc1 : 0 ≤ c := (inv_pos.2 hc0).le
  set G : ℝ := 2 * A ^ 2 * ‖S.read (x j)‖ / ((K : ℝ) * b) with hG
  have hG0 : 0 ≤ G := by positivity
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : S.par x k B 0 - S.par x k (insert j B) 0 = 0 := sub_self (S.init k)
    rw [h0, norm_zero]; positivity
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hη := hS.lr_nonneg t
    set θ := S.par x k B t with hθ
    set θ' := S.par x k (insert j B) t with hθ'
    have h1 := Finset.add_sum_erase (GDSpec.trainPts k B) (fun s => S.wt k t s •
      (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) θ))) hj
    have hd : S.gsum x k B t θ - S.gsum x k (insert j B) t θ = c • (S.wt k t j •
        (ContinuousLinearMap.adjoint (S.read (x j))) (S.grad (x j) (S.read (x j) θ))) := by
      unfold GDSpec.gsum
      rw [trainPts_insert, ← h1, smul_add, add_sub_cancel_right]
    have g1 : ‖S.gsum x k B t θ - S.gsum x k (insert j B) t θ‖ ≤ G := by
      rw [hd, norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_eq_abs]
      have h2 : ‖S.grad (x j) (S.read (x j) θ)‖ ≤ A := by
        have := hS.grad_le (x j) (S.read (x j) θ) 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at this
      have h3 : ‖(ContinuousLinearMap.adjoint (S.read (x j))) (S.grad (x j) (S.read (x j) θ))‖ ≤ ‖S.read (x j)‖ * A := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      calc c * (|S.wt k t j| * ‖(ContinuousLinearMap.adjoint (S.read (x j))) (S.grad (x j) (S.read (x j) θ))‖)
          ≤ 2 / ((K : ℝ) * b) * (A * (‖S.read (x j)‖ * A)) :=
            mul_le_mul hcn (mul_le_mul (hS.wt_le k t j) h3 (norm_nonneg _) hA) (by positivity) (by positivity)
        _ = G := by rw [hG]; ring
    have hstep : S.par x k B (t + 1) - S.par x k (insert j B) (t + 1)
        = (S.stepMap x k (insert j B) t θ - S.stepMap x k (insert j B) t θ')
          - S.lr t • (S.gsum x k B t θ - S.gsum x k (insert j B) t θ) := by
      rw [GDSpec.par_succ_eq_stepMap hS, GDSpec.par_succ_eq_stepMap hS]
      unfold GDSpec.stepMap
      rw [smul_sub]
      abel
    rw [hstep]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hη]
    have h5 := norm_stepMap_sub_le hS hc hK hx k (insert j B) (t := t) (by omega) θ θ'
    have h6 : 0 ≤ 1 - S.lr t * lam := by
      have h7 := hc.step t (by omega)
      have h8 : 0 ≤ S.lr t * (2 * A ^ 2 * ϱ ^ 2) := by positivity
      nlinarith
    calc _ ≤ (1 - S.lr t * lam) * (G * (1 / lam)) + S.lr t * G :=
          add_le_add (h5.trans (mul_le_mul_of_nonneg_left ih' h6)) (mul_le_mul_of_nonneg_left g1 hη)
      _ = G * (1 / lam) := by field_simp; ring

/-- Zero weights keep the convexity conditions. -/
theorem convexDecay_muteGD (hc : S.ConvexDecay T A ϱ lam) (B : Finset (Pt K b)) : (muteGD S B).ConvexDecay T A ϱ lam where
  lam_pos := hc.lam_pos
  keep_eq := hc.keep_eq
  wt_nonneg k t s := by
    show 0 ≤ if s ∈ B then 0 else S.wt k t s
    split_ifs
    · exact le_rfl
    · exact hc.wt_nonneg k t s
  symm := hc.symm
  psd := hc.psd
  step := hc.step

open StableTraining in
/-- The quantitative conditions of the library on the runs of one fold. Only the operator norm of the data matrix and the norms
of single readouts enter. -/
theorem ctl_of_amplification (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (hΛ : 1 ≤ Λ) (hamp : ∀ k, S.BoundedAmplification T Λ x k) (hτ : 1 ≤ τ) (hρ : ρ ≤ τ)
    (hr : ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))
    (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b)) (k : Fin K) :
    ∃ w, (foldRuns hS x k).Ctl T (hbd A ϱ) (√((K : ℝ) * b)) Λ τ w := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (1 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  have hsq : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt (by linarith)
  have h1H := one_le_hbd A ϱ
  obtain ⟨hA1, hA2, hϱ⟩ := le_hbd A ϱ
  obtain ⟨w, hw0, hwe, hws⟩ := hamp k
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
    refine (hx v).trans ?_
    rw [hsq]
    have h1 : ϱ ^ 2 ≤ hbd A ϱ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hϱ 2
    have : 0 ≤ (K : ℝ) * b := by linarith
    gcongr
  · intro D hD t ht e he
    rw [foldRuns_Φ]; exact hwe D hD t ht e he
  · intro D _ j _ _ s _ t _ e _
    rw [foldRuns_Φ]
    show ‖(S.read (x s)) ∘L (S.transition x k D (e + 1) t) ∘L (ContinuousLinearMap.adjoint (S.read (x j)))‖ ≤ _
    have h0 := Real.sqrt_nonneg ((K : ℝ) * b)
    have h1 : ‖S.read (x s)‖ * ‖S.read (x j)‖ ≤ τ * (hbd A ϱ * √((K : ℝ) * b)) := by
      have h2 : ‖S.read (x s)‖ * ‖S.read (x j)‖ ≤ ρ * √((K : ℝ) * b) := by
        nlinarith [hr s, hr j, sq_nonneg (‖S.read (x s)‖ - ‖S.read (x j)‖)]
      have h3 := mul_le_mul_of_nonneg_right hρ h0
      have h4 : √((K : ℝ) * b) ≤ hbd A ϱ * √((K : ℝ) * b) := le_mul_of_one_le_left h0 h1H
      exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith)))
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc _ = ‖S.read (x s)‖ * ‖S.read (x j)‖ * ‖S.transition x k D (e + 1) t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

open StableTraining in
/-- The held-out points of a fold read every deletion at size `O(1 / √n)`. -/
theorem farRead_of_amplification (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hΛ : 1 ≤ Λ)
    (hdel : ∀ (k : Fin K) (B : Finset (Pt K b)), ∀ j ∈ GDSpec.trainPts k B,
      ‖S.par x k B T - S.par x k (insert j B) T‖ ≤ 2 * A ^ 2 * ‖S.read (x j)‖ / ((K : ℝ) * b) * Λ)
    (hτ : 1 ≤ τ) (hρ : ρ ≤ τ) (hr : ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b)) (k : Fin K) :
    FarRead (foldRuns hS x k) T (hbd A ϱ) (√((K : ℝ) * b)) Λ τ (univ.filter fun p : Pt K b => p.1 = k)
      fun p => S.score (x p) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by nlinarith
  have hsq : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt hn.le
  obtain ⟨hA1, hA2, -⟩ := le_hbd A ϱ
  have h1H := one_le_hbd A ϱ
  refine ⟨?_, fun i => hS.score_smooth (x i), fun i e m hm =>
    (hS.score_le (x i) e m hm).trans ((le_abs_self _).trans hA1), ?_⟩
  · rw [hsq]
    have h1 : (univ.filter fun p : Pt K b => p.1 = k).card ≤ K * b := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast h1
  · intro i _ D _ j hj
    have hj' : j ∈ GDSpec.trainPts k D := by rw [trainPts_eq_sdiff]; exact hj
    show ‖S.read (x i) (S.par x k D T - S.par x k (insert j D) T)‖ ≤ _
    set h := √((K : ℝ) * b) with hh
    have hh0 : 0 < h := Real.sqrt_pos.2 hn
    have hρ0 : 0 ≤ ρ * h := (sq_nonneg _).trans (hr j)
    have hr' : ∀ p, ‖S.read (x p)‖ ≤ √(ρ * h) := fun p => Real.le_sqrt_of_sq_le (hr p)
    have h1 := hdel k D j hj'
    have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
    have h3 : ‖S.read (x i) (S.par x k D T - S.par x k (insert j D) T)‖
        ≤ √(ρ * h) * (2 * A ^ 2 * √(ρ * h) / ((K : ℝ) * b) * Λ) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hr' i)
        (h1.trans (by have := hr' j; gcongr)) (norm_nonneg _) (Real.sqrt_nonneg _))
    refine h3.trans ?_
    have e1 : √(ρ * h) * (2 * A ^ 2 * √(ρ * h) / ((K : ℝ) * b) * Λ)
        = 2 * A ^ 2 * Λ * ρ / h := by
      have e2 : √(ρ * h) * √(ρ * h) = ρ * h := Real.mul_self_sqrt hρ0
      calc _ = 2 * A ^ 2 * Λ * (√(ρ * h) * √(ρ * h)) / ((K : ℝ) * b) := by ring
        _ = _ := by rw [e2, ← hsq]; field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hh0.le
    have h4 : A ^ 2 ≤ hbd A ϱ ^ 2 := hA2.trans (by nlinarith)
    have h5 : ρ * (2 * A ^ 2 * Λ) ≤ τ * (2 * A ^ 2 * Λ) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
    have h6 : τ * Λ * (2 * A ^ 2) ≤ τ * Λ * (3 * hbd A ϱ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg A]) (by positivity)
    linarith

open StableTraining in
/-- The three inequalities on one data set. -/
theorem tables_of_amplification (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (hΛ : 1 ≤ Λ) (hamp : ∀ k, S.BoundedAmplification T Λ x k)
    (hdel : ∀ (k : Fin K) (B : Finset (Pt K b)), ∀ j ∈ GDSpec.trainPts k B,
      ‖S.par x k B T - S.par x k (insert j B) T‖ ≤ 2 * A ^ 2 * ‖S.read (x j)‖ / ((K : ℝ) * b) * Λ)
    (hτ : 1 ≤ τ) (hρ : ρ ≤ τ) (hr : ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))
    (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b)) :
    (∀ (p j : Pt K b), p.1 ≠ j.1 → |(S.toCV T).loss x p ∅ - (S.toCV T).loss x p {j}|
        ≤ 30000000 * hbd A ϱ ^ 30 * Λ ^ 11 * τ ^ 6 / √((K : ℝ) * b)) ∧
    (∀ (k : Fin K) (c : Pt K b → ℝ), ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
          c r * ((S.toCV T).loss x (k, i) ∅ - (S.toCV T).loss x (k, i) {r})) ^ 2
        ≤ (30000000 * hbd A ϱ ^ 30 * Λ ^ 11 * τ ^ 6) ^ 2
          * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) ∧
    (∀ (k : Fin K) (c : Pt K b → ℝ), ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
          (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q), c r * (S.toCV T).del2 x (k, i) q r) ^ 2
        ≤ (30000000 * hbd A ϱ ^ 30 * Λ ^ 11 * τ ^ 6) ^ 2
          * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) := by
  have hH := one_le_hbd A ϱ
  refine ⟨fun p j hpj => ?_, fun k c => ?_, fun k c => ?_⟩
  · obtain ⟨w, C⟩ := ctl_of_amplification hS hK hb hx hΛ hamp hτ hρ hr hsm p.1
    have Q := farRead_of_amplification (ϱ := ϱ) hS hK hb hΛ hdel hτ hρ hr p.1
    have hj : j ∈ (foldRuns hS x p.1).J \ ∅ := by
      show j ∈ GDSpec.trainPts p.1 ∅ \ ∅
      simp [GDSpec.trainPts, Ne.symm hpj]
    refine (eval_entry C Q (D := ∅) (by simp) (i := p) (by simp) hj).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have := mono_le hH hΛ hτ (c := 3) (c' := 30000000) (by norm_num) (by norm_num)
      (show 3 ≤ 30 by norm_num) (show 1 ≤ 11 by norm_num) (show 1 ≤ 6 by norm_num)
    simpa only [pow_one] using this
  · obtain ⟨w, C⟩ := ctl_of_amplification hS hK hb hx hΛ hamp hτ hρ hr hsm k
    have Q := farRead_of_amplification (ϱ := ϱ) hS hK hb hΛ hdel hτ hρ hr k
    have h1 := eval_first C Q c
    rw [sum_fold] at h1
    rw [filter_ne_fold]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨w, C⟩ := ctl_of_amplification hS hK hb hx hΛ hamp hτ hρ hr hsm k
    have Q := farRead_of_amplification (ϱ := ϱ) hS hK hb hΛ hdel hτ hρ hr k
    have h1 := eval_second C Q c (C.grouped_pairs c le_rfl)
    rw [sum_fold] at h1
    simp only [filter_ne_fold, filter_ne_fold_ne]
    exact h1

end

end BlkD

/-- **Convex losses with a ridge penalty satisfy the interface of the theorem on extra fits for every number of deletions**, with
`ℓ = κ √(log (e n))`, for any number of steps and any learning time. The event is the same for all removed sets: the data matrix has
operator norm at most `ϱ √n`, and the squared operator norm of every single readout is at most `ρ √n`. -/
theorem tablesUpTo_of_convex_decay (A ϱ ρ lam : ℝ) : ∃ C₀ κ : ℝ, 1 ≤ κ ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (K b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Cω c₀ : ℝ), 2 ≤ K → 2 ≤ b →
        S.PlainGD A → S.ConvexDecay T A ϱ lam →
        (sampleLaw K b P).real {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))}
          ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P → C₀ ≤ √((K : ℝ) * b) → ∀ M : ℕ,
        Nonempty (DeletionTablesUpTo (S.toCV T) P A c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) M) := by
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = max 1 ρ := ⟨_, rfl⟩
  have hτ : 1 ≤ τ := by rw [hτd]; exact le_max_left _ _
  have hρ : ρ ≤ τ := by rw [hτd]; exact le_max_right _ _
  have hH := StableTraining.one_le_hbd A ϱ
  have hΛ : 1 ≤ max 1 (1 / lam) := le_max_left _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 30000000 * StableTraining.hbd A ϱ ^ 30 * max 1 (1 / lam) ^ 11 * τ ^ 6 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    have h1 := one_le_pow₀ hH (n := 30)
    have h2 := one_le_pow₀ hΛ (n := 11)
    have h3 := one_le_pow₀ hτ (n := 6)
    rw [hκ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h2) h3
  refine ⟨40800 * StableTraining.hbd A ϱ ^ 16 * max 1 (1 / lam) ^ 6 * τ ^ 2, κ, hκ1, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ K b S T Cω c₀ hK hb hS hT hbad hs2 hsm M
  have hn4 := four_le_size hK hb
  have hL : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (K : ℝ) * b by linarith)]
  set L := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hLd
  have hL1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have hκℓ : κ ≤ κ * √L := le_mul_of_one_le_right (by linarith) hL1
  have hsq : κ ^ 2 ≤ (κ * √L) ^ 2 := pow_le_pow_left₀ (by linarith) hκℓ 2
  set μ := sampleLaw K b P with hμ
  set bad : Set (Pt K b → Z) := {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} with hbadd
  have hgood : ∀ x ∈ (toMeasurable μ bad)ᶜ, S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b) := by
    intro x hx
    have hx' : x ∉ bad := fun h => hx (subset_toMeasurable μ bad h)
    rwa [hbadd, Set.mem_ofPred_eq, not_not] at hx'
  have hplain := fun (x : Pt K b → Z) B => BlkD.plainGD_muteGD hS (hS.nonneg (x (⟨0, by omega⟩, ⟨0, by omega⟩))) B
  have key := fun x hx B => BlkD.tables_of_amplification (S := BlkD.muteGD S B) (Λ := max 1 (1 / lam)) (T := T) (ρ := ρ) (τ := τ) (x := x)
    (hplain x B) hK (by omega) (hgood x hx).1 hΛ
    (fun k => (BlkD.convexDecay_muteGD hT B).boundedAmplification (hplain x B) hK (hgood x hx).1 k)
    (fun k B' j hj => (BlkD.norm_par_sub_le_convex (hplain x B) (BlkD.convexDecay_muteGD hT B) hK (by omega) (hgood x hx).1 k B' hj T
      le_rfl).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    hτ hρ (hgood x hx).2 hsm
  rw [← hκ] at key
  simp only [CVArray.del2, BlkD.loss_muteGD, Finset.empty_union, Finset.singleton_union, Finset.insert_union] at key
  exact ⟨{
    good := (toMeasurable μ bad)ᶜ
    measurable_good := (measurableSet_toMeasurable _ _).compl
    bdd := fun x k B ζ => hS.abs_score_le ζ _
    prob := by
      rw [compl_compl, measureReal_def, measure_toMeasurable]
      exact hbad
    entry := fun x hx p j B hpj _ =>
      ((key x hx B).1 p j hpj).trans (div_le_div_of_nonneg_right hκℓ (Real.sqrt_nonneg _))
    first := fun x hx k B _ c => ((key x hx B).2.1 k c).trans
      (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    second := fun x hx k B _ c => ((key x hx B).2.2 k c).trans
      (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    one_le := hκ1.trans hκℓ
    log_le := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hκ1)
    nondeg := hs2 }⟩

end EchoFit
