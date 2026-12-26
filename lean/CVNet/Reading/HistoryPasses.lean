import CVNet.Reading.HistoryMain
import CVNet.Reading.Passes
/-! # General linear history updates: one tangent pass and one adjoint pass per ordered fold pair -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

theorem sum_tri {M : Type*} [AddCommMonoid M] (T : ℕ) (G : ℕ → ℕ → M) :
    ∑ t ∈ range T, ∑ r ∈ range (t + 1), G t r = ∑ r ∈ range T, ∑ t ∈ Ico r T, G t r := by
  refine sum_comm' fun t r => ?_
  simp only [mem_range, mem_Ico]
  omega

theorem sum_rev {M : Type*} [AddCommMonoid M] {T u n : ℕ} (h : T - u = n + 1) (f : ℕ → M) :
    ∑ m ∈ range (n + 1), f m = ∑ t ∈ Ico u T, f (T - 1 - t) := by
  refine sum_nbij' (fun m => T - 1 - m) (fun t => T - 1 - t) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have h1 := mem_range.1 hm
    exact mem_Ico.2 ⟨by omega, by omega⟩
  · intro t ht
    have h1 := mem_Ico.1 ht
    exact mem_range.2 (by omega)
  · intro m hm
    have h1 := mem_range.1 hm
    show T - 1 - (T - 1 - m) = m
    omega
  · intro t ht
    have h1 := mem_Ico.1 ht
    show T - 1 - (T - 1 - t) = t
    omega
  · intro m hm
    have h1 := mem_range.1 hm
    show f m = f (T - 1 - (T - 1 - m))
    congr 1
    omega

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace LSpec
variable (S : LSpec Z Θ E K b)

/-- `C_r = ∑_{s∈S_k∖R} ω_{r,s} H(θ̃_r^{(k)}; Z_s)` as a linear operator on parameter space. -/
noncomputable def curvL (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (r : ℕ) : Θ →L[ℝ] Θ :=
  ∑ s ∈ GDSpec.trainPts k R, S.wt k r s • fderiv ℝ (S.pgrad r (x s)) (S.query x k ∅ r)

theorem curvL_apply (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (r : ℕ) (ϑ : Θ) :
    S.curvL x k R r ϑ = ∑ s ∈ GDSpec.trainPts k R, S.wt k r s • S.hess r (x s) (S.query x k ∅ r) ϑ := by
  unfold curvL hess
  exact map_sum (ContinuousLinearMap.apply ℝ Θ ϑ) _ _

/-- A tangent pass with forcing `f`: the first-order tangent recursion with `ω_{r,j} ∇_θΨ(θ̃_r;
Z_j)` replaced by `f_r`. -/
noncomputable def tanF (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (f : ℕ → Θ) : ℕ → Θ
  | 0 => 0
  | t + 1 => ∑ r : Fin (t + 1), S.α t r • tanF x k R f r
      - ∑ r : Fin (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
          (f r + S.curvL x k R r (∑ u : Fin ((r : ℕ) + 1), S.γ r u • tanF x k R f u))
  decreasing_by
    · exact r.isLt
    · have h1 := r.isLt; have h2 := u.isLt; omega

theorem tanF_zero (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (f : ℕ → Θ) : S.tanF x k R f 0 = 0 := by rw [tanF]

theorem tanF_succ (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) :
    S.tanF x k R f (t + 1) = ∑ r ∈ range (t + 1), S.α t r • S.tanF x k R f r
      - ∑ r ∈ range (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
          (f r + S.curvL x k R r (∑ u ∈ range (r + 1), S.γ r u • S.tanF x k R f u)) := by
  rw [tanF, Finset.sum_range, Finset.sum_range]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_range]

theorem sum_tan {ι : Type*} (A : Finset ι) (c : ι → ℝ) (p : ι → Pt K b) (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b))
    (t : ℕ) : ∑ j ∈ A, c j • S.tan x k R (p j) t
      = S.tanF x k R (fun r => ∑ j ∈ A, c j • S.wt k r (p j) • S.pgrad r (x (p j)) (S.query x k ∅ r)) t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [tanF_zero]; exact sum_eq_zero fun j _ => by rw [tan_zero, smul_zero]
    | succ t =>
      have e1 : ∑ r ∈ range (t + 1), S.α t r • S.tanF x k R
            (fun r => ∑ j ∈ A, c j • S.wt k r (p j) • S.pgrad r (x (p j)) (S.query x k ∅ r)) r
          = ∑ j ∈ A, c j • ∑ r ∈ range (t + 1), S.α t r • S.tan x k R (p j) r := by
        simp only [smul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        rw [← ih r (mem_range.1 hr), smul_sum]
        exact sum_congr rfl fun j _ => smul_comm _ _ _
      have e2 : ∀ r ∈ range (t + 1), ∑ u ∈ range (r + 1), S.γ r u • S.tanF x k R
            (fun r => ∑ j ∈ A, c j • S.wt k r (p j) • S.pgrad r (x (p j)) (S.query x k ∅ r)) u
          = ∑ j ∈ A, c j • ∑ u ∈ range (r + 1), S.γ r u • S.tan x k R (p j) u := by
        intro r hr
        simp only [smul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun u hu => ?_
        rw [← ih u (by have := mem_range.1 hr; have := mem_range.1 hu; omega), smul_sum]
        exact sum_congr rfl fun j _ => smul_comm _ _ _
      have e3 : ∑ r ∈ range (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
            ((∑ j ∈ A, c j • S.wt k r (p j) • S.pgrad r (x (p j)) (S.query x k ∅ r))
              + S.curvL x k R r (∑ u ∈ range (r + 1), S.γ r u • S.tanF x k R
                (fun r => ∑ j ∈ A, c j • S.wt k r (p j) • S.pgrad r (x (p j)) (S.query x k ∅ r)) u))
          = ∑ j ∈ A, c j • ∑ r ∈ range (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
              (S.wt k r (p j) • S.pgrad r (x (p j)) (S.query x k ∅ r)
                + S.curvL x k R r (∑ u ∈ range (r + 1), S.γ r u • S.tan x k R (p j) u)) := by
        simp only [smul_sum (r := (c _ : ℝ))]
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        rw [e2 r hr, map_sum, ← sum_add_distrib, smul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_smul, ← smul_add, smul_comm]
      rw [tanF_succ, e1, e3, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← smul_sub, tan_succ]
      simp only [curvL_apply]

/-- An adjoint pass indexed by the number `n` of steps from the end (`adjR n` is `λ_{T-n}`
below), started at the seed `v`. -/
noncomputable def adjR (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (T : ℕ) (v : Θ) : ℕ → Θ
  | 0 => v
  | n + 1 => ∑ m : Fin (n + 1), S.α (T - 1 - m) (T - 1 - n) • adjR x k R T v m
      - ∑ m : Fin (n + 1), S.γ (T - 1 - m) (T - 1 - n) • ContinuousLinearMap.adjoint (S.curvL x k R (T - 1 - m))
          (∑ p : Fin ((m : ℕ) + 1), (S.β (T - 1 - p) (T - 1 - m) / (((K : ℝ) - 1) * b)) • adjR x k R T v p)
  decreasing_by
    · exact m.isLt
    · have h1 := m.isLt; have h2 := p.isLt; omega

/-- `λ_u` for `0 ≤ u ≤ T`. -/
noncomputable def lam (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (T : ℕ) (v : Θ) (u : ℕ) : Θ :=
  S.adjR x k R T v (T - u)

/-- `q_r = ∑_{t=r}^{T-1} (β_{t,r}/L) λ_{t+1}`. -/
noncomputable def adjQ (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (T : ℕ) (v : Θ) (r : ℕ) : Θ :=
  ∑ t ∈ Ico r T, (S.β t r / (((K : ℝ) - 1) * b)) • S.lam x k R T v (t + 1)

theorem lam_last (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (T : ℕ) (v : Θ) : S.lam x k R T v T = v := by
  unfold lam
  rw [Nat.sub_self, adjR]

theorem lam_rec (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (T : ℕ) (v : Θ) {u : ℕ} (hu : u < T) :
    S.lam x k R T v u = ∑ t ∈ Ico u T, S.α t u • S.lam x k R T v (t + 1)
      - ∑ r ∈ Ico u T, S.γ r u • ContinuousLinearMap.adjoint (S.curvL x k R r) (S.adjQ x k R T v r) := by
  obtain ⟨n, hn⟩ : ∃ n, T - u = n + 1 := ⟨T - u - 1, by omega⟩
  have h1 : T - 1 - n = u := by omega
  have h0 : S.lam x k R T v u = S.adjR x k R T v (n + 1) := by unfold lam; rw [hn]
  rw [h0, adjR, h1]
  have e1 : ∑ m : Fin (n + 1), S.α (T - 1 - m) u • S.adjR x k R T v m
      = ∑ t ∈ Ico u T, S.α t u • S.lam x k R T v (t + 1) := by
    rw [← Finset.sum_range (fun m => S.α (T - 1 - m) u • S.adjR x k R T v m), sum_rev hn]
    refine sum_congr rfl fun t ht => ?_
    have h2 := mem_Ico.1 ht
    unfold lam
    rw [show T - 1 - (T - 1 - t) = t by omega, show T - 1 - t = T - (t + 1) by omega]
  have e2 : ∀ m, m < n + 1 → ∑ p : Fin (m + 1), (S.β (T - 1 - p) (T - 1 - m) / (((K : ℝ) - 1) * b)) • S.adjR x k R T v p
      = S.adjQ x k R T v (T - 1 - m) := by
    intro m hm
    rw [← Finset.sum_range (fun p => (S.β (T - 1 - p) (T - 1 - m) / (((K : ℝ) - 1) * b)) • S.adjR x k R T v p),
      sum_rev (show T - (T - 1 - m) = m + 1 by omega)]
    unfold adjQ lam
    refine sum_congr rfl fun t ht => ?_
    have h2 := mem_Ico.1 ht
    rw [show T - 1 - (T - 1 - t) = t by omega, show T - 1 - t = T - (t + 1) by omega]
  have e3 : ∑ m : Fin (n + 1), S.γ (T - 1 - m) u • ContinuousLinearMap.adjoint (S.curvL x k R (T - 1 - m))
        (∑ p : Fin ((m : ℕ) + 1), (S.β (T - 1 - p) (T - 1 - m) / (((K : ℝ) - 1) * b)) • S.adjR x k R T v p)
      = ∑ r ∈ Ico u T, S.γ r u • ContinuousLinearMap.adjoint (S.curvL x k R r) (S.adjQ x k R T v r) := by
    have e4 : ∀ m : Fin (n + 1), S.γ (T - 1 - m) u • ContinuousLinearMap.adjoint (S.curvL x k R (T - 1 - m))
          (∑ p : Fin ((m : ℕ) + 1), (S.β (T - 1 - p) (T - 1 - m) / (((K : ℝ) - 1) * b)) • S.adjR x k R T v p)
        = S.γ (T - 1 - m) u • ContinuousLinearMap.adjoint (S.curvL x k R (T - 1 - m)) (S.adjQ x k R T v (T - 1 - m)) :=
      fun m => by rw [e2 m m.isLt]
    rw [sum_congr rfl fun m _ => e4 m,
      ← Finset.sum_range (fun m => S.γ (T - 1 - m) u • ContinuousLinearMap.adjoint (S.curvL x k R (T - 1 - m))
        (S.adjQ x k R T v (T - 1 - m))), sum_rev hn]
    refine sum_congr rfl fun t ht => ?_
    have h2 := mem_Ico.1 ht
    rw [show T - 1 - (T - 1 - t) = t by omega]
  rw [e1, e3]

theorem inner_tanF (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (f : ℕ → Θ) (T : ℕ) (v : Θ) :
    inner ℝ v (S.tanF x k R f T) = - ∑ r ∈ range T, inner ℝ (S.adjQ x k R T v r) (f r) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Θ, d = S.tanF x k R f := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ → Θ, l = S.lam x k R T v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → Θ, q = S.adjQ x k R T v := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Θ →L[ℝ] Θ, C = S.curvL x k R := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : ℕ → ℕ → ℝ, β' = fun t r => S.β t r / (((K : ℝ) - 1) * b) := ⟨_, rfl⟩
  have d0 : d 0 = 0 := by rw [hd]; exact S.tanF_zero x k R f
  have ds : ∀ t, d (t + 1) = ∑ r ∈ range (t + 1), S.α t r • d r
      - ∑ r ∈ range (t + 1), β' t r • (f r + C r (∑ u ∈ range (r + 1), S.γ r u • d u)) := by
    intro t; rw [hd, hC, hβ']; exact S.tanF_succ x k R f t
  have lT : l T = v := by rw [hl]; exact S.lam_last x k R T v
  have ls : ∀ u < T, l u = ∑ t ∈ Ico u T, S.α t u • l (t + 1)
      - ∑ r ∈ Ico u T, S.γ r u • ContinuousLinearMap.adjoint (C r) (q r) := by
    intro u hu; rw [hl, hC, hq]; exact S.lam_rec x k R T v hu
  have qs : ∀ r, q r = ∑ t ∈ Ico r T, β' t r • l (t + 1) := by intro r; rw [hq, hl, hβ']; rfl
  rw [← hd, ← hq]
  have a1 : ∑ t ∈ range T, inner ℝ (l (t + 1)) (d (t + 1))
      = (∑ r ∈ range T, ∑ t ∈ Ico r T, S.α t r * inner ℝ (l (t + 1)) (d r))
        - ∑ r ∈ range T, inner ℝ (q r) (f r + C r (∑ u ∈ range (r + 1), S.γ r u • d u)) := by
    have b1 : ∀ t ∈ range T, inner ℝ (l (t + 1)) (d (t + 1))
        = (∑ r ∈ range (t + 1), S.α t r * inner ℝ (l (t + 1)) (d r))
          - ∑ r ∈ range (t + 1), β' t r * inner ℝ (l (t + 1)) (f r + C r (∑ u ∈ range (r + 1), S.γ r u • d u)) := by
      intro t _
      rw [ds t, inner_sub_right, inner_sum, inner_sum]
      simp only [real_inner_smul_right]
    rw [sum_congr rfl b1, sum_sub_distrib, sum_tri T fun t r => S.α t r * inner ℝ (l (t + 1)) (d r),
      sum_tri T fun t r => β' t r * inner ℝ (l (t + 1)) (f r + C r (∑ u ∈ range (r + 1), S.γ r u • d u))]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [qs r, sum_inner]
    simp only [real_inner_smul_left]
  have a2 : ∑ u ∈ range T, inner ℝ (l u) (d u)
      = (∑ r ∈ range T, ∑ t ∈ Ico r T, S.α t r * inner ℝ (l (t + 1)) (d r))
        - ∑ r ∈ range T, inner ℝ (q r) (C r (∑ u ∈ range (r + 1), S.γ r u • d u)) := by
    have b1 : ∀ u ∈ range T, inner ℝ (l u) (d u)
        = (∑ t ∈ Ico u T, S.α t u * inner ℝ (l (t + 1)) (d u))
          - ∑ r ∈ Ico u T, S.γ r u * inner ℝ (ContinuousLinearMap.adjoint (C r) (q r)) (d u) := by
      intro u hu
      rw [ls u (mem_range.1 hu), inner_sub_left, sum_inner, sum_inner]
      simp only [real_inner_smul_left]
    rw [sum_congr rfl b1, sum_sub_distrib,
      ← sum_tri T fun r u => S.γ r u * inner ℝ (ContinuousLinearMap.adjoint (C r) (q r)) (d u)]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_sum]
    simp only [real_inner_smul_right]
  have a3 := sum_range_sub (fun t => inner ℝ (l t) (d t)) T
  simp only [sum_sub_distrib] at a3
  rw [a1, a2, lT, d0, inner_zero_right, sub_zero] at a3
  simp only [inner_add_right, sum_add_distrib] at a3
  linarith

/-- `∇_θ e(θ_T^{(k)}; Z_i)` with `k = i.1`. -/
noncomputable def readGrad (T : ℕ) (x : Pt K b → Z) (i : Pt K b) : Θ := gradient (S.loss (x i)) (S.theta x i.1 ∅ T)

/-- `R_{k,l} = A_l`: the sources drawn in fold `l`. -/
def exc (a : Fin K → Finset (Fin b)) (l : Fin K) : Finset (Pt K b) := univ.filter fun p : Pt K b => p.1 = l ∧ p.2 ∈ a l

/-- The tangent pass of the ordered fold pair `(k, l)` (model `k`, with `A_l` removed from the
curvature); the forcing is `∑_{j∈A_l} ξ_j ω_{r,j} ∇_θΨ(θ̃_r^{(k)}; Z_j)`. -/
noncomputable def foldFwd (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (k l : Fin K) : Θ :=
  S.tanF x k (exc a l) (fun r => ∑ j ∈ a l, sg (ξ (l, j)) • S.wt k r (l, j) • S.pgrad r (x (l, j)) (S.query x k ∅ r)) T

/-- Seed of an adjoint pass (model `l`): the signs, extended by zero and centred over all of
`I_l`, as coefficients of the readout gradients of the points. -/
noncomputable def foldSeed (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (l : Fin K) : Θ :=
  ∑ u : Fin b, looCenter (signPad a ξ l) u • S.readGrad T x (l, u)

theorem dfold_eq_inner (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {k l : Fin K} (hkl : k ≠ l) (i j : Fin b) :
    S.dfold T x a (k, i) (l, j) = inner ℝ (S.readGrad T x (k, i)) (S.tan x k (exc a l) (l, j) T) := by
  unfold dfold
  exact ite_eq_right hkl

theorem tan_eq_tanF (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    S.tan x k R j t = S.tanF x k R (fun r => S.wt k r j • S.pgrad r (x j) (S.query x k ∅ r)) t := by
  have h := S.sum_tan (univ : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => j) x k R t
  simpa using h

theorem fold_fwd (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) {k l : Fin K} (hkl : k ≠ l)
    (i : Fin b) : ∑ j ∈ a l, sg (ξ (l, j)) * center (S.dfold T x a) (k, i) (l, j)
      = looCenter (fun u => inner ℝ (S.readGrad T x (k, u)) (S.foldFwd T x a ξ k l)) i := by
  have h1 : ∀ u, inner ℝ (S.readGrad T x (k, u)) (S.foldFwd T x a ξ k l)
      = ∑ j ∈ a l, sg (ξ (l, j)) * S.dfold T x a (k, u) (l, j) := by
    intro u
    unfold foldFwd
    rw [← S.sum_tan (a l) (fun j => sg (ξ (l, j))) (fun j => (l, j)) x k (exc a l) T, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [S.dfold_eq_inner T x a hkl, real_inner_smul_right]
  simp only [h1]
  exact looCenter_sum (a l) (fun j => sg (ξ (l, j))) (fun j u => S.dfold T x a (k, u) (l, j)) i

theorem fold_bwd (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) {k l : Fin K} (hkl : k ≠ l)
    (i : Fin b) : ∑ j ∈ a l, sg (ξ (l, j)) * center (S.dfold T x a) (l, j) (k, i)
      = - ∑ r ∈ range T, S.wt l r (k, i) *
          inner ℝ (S.adjQ x l (exc a k) T (S.foldSeed T x a ξ l) r) (S.pgrad r (x (k, i)) (S.query x l ∅ r)) := by
  have h2 := S.inner_tanF x l (exc a k) (fun r => S.wt l r (k, i) • S.pgrad r (x (k, i)) (S.query x l ∅ r)) T
    (S.foldSeed T x a ξ l)
  simp only [real_inner_smul_right] at h2
  rw [← h2, ← S.tan_eq_tanF, foldSeed, sum_inner]
  have h1 : ∑ j ∈ a l, sg (ξ (l, j)) * center (S.dfold T x a) (l, j) (k, i)
      = ∑ j, signPad a ξ l j * looCenter (fun u => S.dfold T x a (l, u) (k, i)) j := by
    unfold signPad
    simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter]
    rfl
  rw [h1, looCenter_symm]
  refine sum_congr rfl fun u _ => ?_
  rw [S.dfold_eq_inner T x a (Ne.symm hkl), real_inner_smul_left]

theorem chatSignOf_two_pass (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) :
    chatSignOf h a e (S.dfold T x a) =
      (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
        ∑ i ∈ a k, looCenter (fun u => inner ℝ (S.readGrad T x (k, u)) (S.foldFwd T x a (e k) k l)) i
          * - ∑ r ∈ range T, S.wt l r (k, i) *
              inner ℝ (S.adjQ x l (exc a k) T (S.foldSeed T x a (e k) l) r) (S.pgrad r (x (k, i)) (S.query x l ∅ r)) := by
  unfold chatSignOf
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp only [hkl, ite_true]
  · simp only [hkl, ite_false]
    refine sum_congr rfl fun i _ => ?_
    rw [S.fold_fwd T x a (e k) hkl i, S.fold_bwd T x a (e k) hkl i]

theorem chatOnceOf_two_pass (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) :
    chatOnceOf h a e (S.dfold T x a) =
      (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k < l then
        2 * ∑ i ∈ a k, looCenter (fun u => inner ℝ (S.readGrad T x (k, u)) (S.foldFwd T x a (e k) k l)) i
          * - ∑ r ∈ range T, S.wt l r (k, i) *
              inner ℝ (S.adjQ x l (exc a k) T (S.foldSeed T x a (e k) l) r) (S.pgrad r (x (k, i)) (S.query x l ∅ r))
        else 0 := by
  unfold chatOnceOf
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp only [hkl, ite_true]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [S.fold_fwd T x a (e k) hkl.ne i, S.fold_bwd T x a (e k) hkl.ne i]
  · simp only [hkl, ite_false]

end LSpec
end

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

theorem ChatXi_two_pass (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : Pt κ.K I.b → I.Z) :
    I.ChatXi h a e x =
      (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
        ∑ i ∈ a k, looCenter (fun u => inner ℝ (I.S.readGrad κ.T x (k, u)) (I.S.foldFwd κ.T x a (e k) k l)) i
          * - ∑ r ∈ range κ.T, I.S.wt l r (k, i) *
              inner ℝ (I.S.adjQ x l (LSpec.exc a k) κ.T (I.S.foldSeed κ.T x a (e k) l) r)
                (I.S.pgrad r (x (k, i)) (I.S.query x l ∅ r)) :=
  I.S.chatSignOf_two_pass κ.T h x a e

theorem ChatXiOnce_two_pass (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : Pt κ.K I.b → I.Z) :
    I.ChatXiOnce h a e x =
      (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k < l then
        2 * ∑ i ∈ a k, looCenter (fun u => inner ℝ (I.S.readGrad κ.T x (k, u)) (I.S.foldFwd κ.T x a (e k) k l)) i
          * - ∑ r ∈ range κ.T, I.S.wt l r (k, i) *
              inner ℝ (I.S.adjQ x l (LSpec.exc a k) κ.T (I.S.foldSeed κ.T x a (e k) l) r)
                (I.S.pgrad r (x (k, i)) (I.S.query x l ∅ r))
        else 0 :=
  I.S.chatOnceOf_two_pass κ.T h x a e

end LInst

end CVNet
