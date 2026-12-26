import EchoFit.DOneStep
import EchoFit.DFarRead
import CVNet.StableTraining.BoundedTime
/-! # Any number of gradient steps, with inputs of growing dimension

Training runs for a bounded learning time, with any number of steps. If the squared operator norm of every single readout is at
most a multiple of `√n`, the effect of one deletion on a held-out readout is of order `1 / √n`. This holds for every set of
points removed before, on one event: that the data matrix has operator norm of order `√n` and the single readouts are bounded. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit
universe u v w

namespace BlkD

/-- A sum of adjoint readouts is bounded by the operator norm of the stacked readouts. -/
theorem norm_sum_adjoint_le {ι Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : Finset ι) (X : ι → Θ →L[ℝ] E) (g : ι → E)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hX : ∀ v : Θ, ∑ s ∈ J, ‖X s v‖ ^ 2 ≤ R ^ 2 * ‖v‖ ^ 2)
    (hg : ∑ s ∈ J, ‖g s‖ ^ 2 ≤ M ^ 2) : ‖∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) (g s)‖ ≤ R * M := by
  obtain ⟨V, hV⟩ : ∃ V : Θ, V = ∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) (g s) := ⟨_, rfl⟩
  rw [← hV]
  have h1 : ‖V‖ ^ 2 ≤ ∑ s ∈ J, ‖g s‖ * ‖X s V‖ := by
    have h2 : (inner ℝ V V : ℝ) = ∑ s ∈ J, (inner ℝ (g s) (X s V) : ℝ) := by
      calc (inner ℝ V V : ℝ) = inner ℝ (∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) (g s)) V := by rw [← hV]
        _ = _ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun s _ => ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [← real_inner_self_eq_norm_sq, h2]
    exact Finset.sum_le_sum fun s _ => real_inner_le_norm _ _
  have h3 : ∑ s ∈ J, ‖g s‖ * ‖X s V‖ ≤ R * M * ‖V‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine (mul_le_mul hg (hX V) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (le_of_eq (by ring))
  rcases (norm_nonneg V).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖V‖ * ‖V‖ = ‖V‖ ^ 2 := (sq _).symm
      _ ≤ _ := h1.trans h3

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
  {S : GDSpec Z Θ E K b} {A ϱ H₀ r : ℝ} {T : ℕ}

/-- **Effect of one deletion on the parameters**, whatever has been removed before. -/
theorem norm_par_sub_le (hS : S.PlainGD A) (hT : S.BoundedTime T H₀) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {j : Pt K b} (hj : j ∈ GDSpec.trainPts k B) (hr0 : 0 ≤ r)
    (hr : ‖S.read (x j)‖ ≤ r) : ∀ t ≤ T, ‖S.par x k B t - S.par x k (insert j B) t‖
      ≤ 2 * A ^ 2 * r / ((K : ℝ) * b) * ((∑ u ∈ range t, S.lr u) * Real.exp (2 * A ^ 2 * ϱ ^ 2 * ∑ u ∈ range t, S.lr u)) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have hA := hS.nonneg (x j)
  set n : ℝ := (K : ℝ) * b with hnd
  have hc0 : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  have hc : (((K : ℝ) - 1) * b)⁻¹ ≤ 2 / n := by
    rw [inv_le_comm₀ hc0 (by positivity), inv_div, div_le_iff₀ (by norm_num), hnd]
    nlinarith
  set c : ℝ := (((K : ℝ) - 1) * b)⁻¹ with hcd
  have hc1 : 0 ≤ c := (inv_pos.2 hc0).le
  set q : ℝ := 2 * A ^ 2 * ϱ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set G : ℝ := 2 * A ^ 2 * r / n with hG
  have hG0 : 0 ≤ G := by positivity
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : S.par x k B 0 - S.par x k (insert j B) 0 = 0 := sub_self (S.init k)
    rw [h0, norm_zero, Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero]
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hη := hS.lr_nonneg t
    set s₀ := ∑ u ∈ range t, S.lr u with hs₀
    have hs₀0 : 0 ≤ s₀ := Finset.sum_nonneg fun u _ => hS.lr_nonneg u
    set θ := S.par x k B t with hθ
    set θ' := S.par x k (insert j B) t with hθ'
    -- the two gradients
    have h1 := Finset.add_sum_erase (GDSpec.trainPts k B) (fun s => S.wt k t s •
      (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) θ))) hj
    have hd : S.gsum x k B t θ - S.gsum x k (insert j B) t θ' = c • ((ContinuousLinearMap.adjoint (S.read (x j)))
        (S.wt k t j • S.grad (x j) (S.read (x j) θ)) + ∑ s ∈ GDSpec.trainPts k (insert j B),
          (ContinuousLinearMap.adjoint (S.read (x s)))
            (S.wt k t s • (S.grad (x s) (S.read (x s) θ) - S.grad (x s) (S.read (x s) θ')))) := by
      unfold GDSpec.gsum
      rw [← h1, ← trainPts_insert, ← smul_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      simp only [map_smul, map_sub, smul_sub]
      rfl
    have hlip : ∀ z e, ‖S.grad z e‖ ≤ A := fun z e => by
      have := hS.grad_le z e 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have g1 : ‖(ContinuousLinearMap.adjoint (S.read (x j))) (S.wt k t j • S.grad (x j) (S.read (x j) θ))‖ ≤ A ^ 2 * r := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
      calc ‖S.read (x j)‖ * (|S.wt k t j| * ‖S.grad (x j) (S.read (x j) θ)‖) ≤ r * (A * A) :=
            mul_le_mul hr (mul_le_mul (hS.wt_le k t j) (hlip _ _) (norm_nonneg _) hA) (by positivity) hr0
        _ = _ := by ring
    have hstack : ∀ v : Θ, ∑ s ∈ GDSpec.trainPts k (insert j B), ‖S.read (x s) v‖ ^ 2 ≤ (|ϱ| * √n) ^ 2 * ‖v‖ ^ 2 := fun v => by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ((hx v).trans ?_)
      rw [mul_pow, sq_abs, Real.sq_sqrt hn.le]
    have g2 : ‖∑ s ∈ GDSpec.trainPts k (insert j B), (ContinuousLinearMap.adjoint (S.read (x s)))
        (S.wt k t s • (S.grad (x s) (S.read (x s) θ) - S.grad (x s) (S.read (x s) θ')))‖ ≤ A ^ 2 * ϱ ^ 2 * n * ‖θ - θ'‖ := by
      refine (norm_sum_adjoint_le _ _ _ (R := |ϱ| * √n) (M := A ^ 2 * (|ϱ| * √n * ‖θ - θ'‖)) (by positivity) (by positivity)
        hstack ?_).trans (le_of_eq ?_)
      · have h2 : ∀ s ∈ GDSpec.trainPts k (insert j B), ‖S.wt k t s • (S.grad (x s) (S.read (x s) θ)
            - S.grad (x s) (S.read (x s) θ'))‖ ^ 2 ≤ (A ^ 2) ^ 2 * ‖S.read (x s) (θ - θ')‖ ^ 2 := fun s _ => by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have h3 := (StableTraining.taylor_first (S.grad (x s)) (hS.grad_smooth _) (hS.grad_le _) (S.read (x s) θ)
            (S.read (x s) θ')).1
          rw [norm_smul, Real.norm_eq_abs, map_sub, sq, mul_assoc]
          exact mul_le_mul (hS.wt_le k t s) h3 (norm_nonneg _) hA
        refine (Finset.sum_le_sum h2).trans ?_
        rw [← Finset.mul_sum, mul_pow]
        refine mul_le_mul_of_nonneg_left ((hstack _).trans (le_of_eq (by ring))) (by positivity)
      · have e1 : |ϱ| * √n * (A ^ 2 * (|ϱ| * √n * ‖θ - θ'‖)) = A ^ 2 * |ϱ| ^ 2 * √n ^ 2 * ‖θ - θ'‖ := by ring
        rw [e1, sq_abs, Real.sq_sqrt hn.le]
    have g3 : ‖S.gsum x k B t θ - S.gsum x k (insert j B) t θ'‖ ≤ G + q * ‖θ - θ'‖ := by
      rw [hd, norm_smul, Real.norm_of_nonneg hc1]
      have h2 := (norm_add_le _ _).trans (add_le_add g1 g2)
      have h3 : 0 ≤ A ^ 2 * r + A ^ 2 * ϱ ^ 2 * n * ‖θ - θ'‖ := by positivity
      refine (mul_le_mul hc h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [hG, hq]; field_simp
    have hstep : S.par x k B (t + 1) - S.par x k (insert j B) (t + 1)
        = S.keep t • (θ - θ') - S.lr t • (S.gsum x k B t θ - S.gsum x k (insert j B) t θ') := by
      rw [StableTraining.par_succ hS, StableTraining.par_succ hS, smul_sub, smul_sub]
      abel
    have hkeep : ‖S.keep t • (θ - θ')‖ ≤ ‖θ - θ'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hT.keep_le t (by omega))
    have h4 : ‖S.par x k B (t + 1) - S.par x k (insert j B) (t + 1)‖ ≤ (1 + q * S.lr t) * ‖θ - θ'‖ + S.lr t * G := by
      rw [hstep]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul (S.lr t), Real.norm_of_nonneg hη]
      have := mul_le_mul_of_nonneg_left g3 hη
      linarith
    refine h4.trans ?_
    rw [Finset.sum_range_succ, ← hs₀, mul_add q, Real.exp_add]
    have e1 : 1 + q * S.lr t ≤ Real.exp (q * S.lr t) := by linarith [Real.add_one_le_exp (q * S.lr t)]
    have e2 : 1 ≤ Real.exp (q * s₀) := Real.one_le_exp (mul_nonneg hq0 hs₀0)
    have e3 : 1 ≤ Real.exp (q * S.lr t) := Real.one_le_exp (mul_nonneg hq0 hη)
    calc (1 + q * S.lr t) * ‖θ - θ'‖ + S.lr t * G
        ≤ Real.exp (q * S.lr t) * (G * (s₀ * Real.exp (q * s₀))) + S.lr t * G * (Real.exp (q * s₀) * Real.exp (q * S.lr t)) := by
          refine add_le_add (mul_le_mul e1 ih' (norm_nonneg _) (Real.exp_pos _).le) ?_
          exact le_mul_of_one_le_right (mul_nonneg hη hG0) (one_le_mul_of_one_le_of_one_le e2 e3)
      _ = _ := by ring

end

end BlkD

end EchoFit
