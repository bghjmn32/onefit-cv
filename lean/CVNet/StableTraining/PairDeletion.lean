import CVNet.StableTraining.OneDeletion
/-! # The second-order effect of deleting two training points

`δ j r = θ - θ^{(j)} - θ^{(r)} + θ^{(jr)}` has size `O(Λ⁵ τ² / n)` along the whole run. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

/-- the error of the second-order expansion when both first-order moves are at most `q ≤ 1` -/
theorem quad_err {a c d q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (haq : a ≤ q) (hcq : c ≤ q)
    (hq1 : q ≤ 1) : (a + c + d) * (d + a * c) ≤ 3 * q * d + d ^ 2 + 2 * q ^ 2 * a := by
  have hq0 := ha.trans haq
  have h1 : a * c ≤ q * a := by nlinarith
  have h2 : a * c ≤ q := by nlinarith
  have h3 : (a + c) * d ≤ 2 * q * d := by nlinarith
  have h4 : (a + c) * (a * c) ≤ 2 * q * (q * a) :=
    mul_le_mul (by linarith) h1 (by positivity) (by positivity)
  have h5 : d * (a * c) ≤ d * q := mul_le_mul_of_nonneg_left h2 hd
  nlinarith [h3, h4, h5]

theorem three_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam
variable {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

theorem read_δ (s j r : ι) (t : ℕ) : F.X s (F.δ j r t) = F.X s (F.θ ∅ t) - F.X s (F.θ {r} t)
    - F.X s (F.θ {j} t) + F.X s (F.θ {r, j} t) := by
  unfold δ ξ
  simp only [map_sub, insert_empty_eq]
  abel

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

/-- residual of the second-order difference at the point `j` that is deleted first -/
theorem resid2_left {D₀ : Finset ι} {j r : ι} (hj : j ∈ F.J) (hr : r ∈ F.J) (hjr : j ≠ r)
    (hD₀ : j ∈ D₀) {t : ℕ} (ht : t ≤ T) (v : Θ) :
    ‖(F.gv ∅ t j - F.gv {r} t j) - (F.gv {j} t j - F.gv {r, j} t j) - F.mv D₀ t j v‖
      ≤ H * (34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h) := by
  have e1 : (F.gv ∅ t j - F.gv {r} t j) - (F.gv {j} t j - F.gv {r, j} t j) - F.mv D₀ t j v
      = F.g t j (F.X j (F.θ ∅ t)) - F.g t j (F.X j (F.θ {r} t)) := by
    unfold gv mv; simp [hjr, hD₀]
  rw [e1]
  refine (taylor_first (F.g t j) (C.smooth t j) (C.der t j) _ _).1.trans
    (mul_le_mul_of_nonneg_left ?_ C.H0.le)
  have h1 := (C.one_deletion (D := ∅) (by simp) (j := r) (by simpa using hr) t ht).2 j
    (by simp [hj, hjr])
  have e2 : F.X j (F.ξ ∅ r t) = F.X j (F.θ ∅ t) - F.X j (F.θ {r} t) := by
    unfold ξ; rw [map_sub, insert_empty_eq]
  rwa [e2] at h1

theorem read_le_q {j s : ι} (hj : j ∈ F.J) (hs : s ∈ F.J) (hsj : s ≠ j) {t : ℕ} (ht : t ≤ T) :
    ‖F.X s (F.ξ ∅ j t)‖ ≤ 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h :=
  (C.one_deletion (D := ∅) (by simp) (j := j) (by simpa using hj) t ht).2 s (by simp [hs, hsj])

theorem read_le_q' {j r s : ι} (hr : r ∈ F.J) (hs : s ∈ F.J) (hjr : r ≠ j) (hsj : s ≠ j)
    (hsr : s ≠ r) {t : ℕ} (ht : t ≤ T) :
    ‖F.X s (F.ξ {j} r t)‖ ≤ 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h :=
  (C.one_deletion (D := {j}) (by simp) (j := r) (by simp [hr, hjr]) t ht).2 s
    (by simp [hs, hsj, hsr])

theorem norm_snd_le (t : ℕ) (s : ι) (e x y : E) :
    ‖fderiv ℝ (fderiv ℝ (F.g t s)) e x y‖ ≤ H * ‖x‖ * ‖y‖ :=
  (le_opNorm₂ _ _ _).trans (by
    have := (taylor_norms' (F.g t s) (C.der t s) e).2.2
    gcongr)

/-- residual along the run without both points, for a training point present in all four runs -/
theorem resid2_both {j r s : ι} (hsj : s ≠ j) (hsr : s ≠ r) (t : ℕ) :
    ‖(F.gv ∅ t s - F.gv {r} t s) - (F.gv {j} t s - F.gv {r, j} t s)
        - F.mv {r, j} t s (F.δ j r t)‖
      ≤ H * (‖F.X s (F.ξ {j} r t)‖ * ‖F.X s (F.ξ {r} j t)‖
        + (‖F.X s (F.ξ {j} r t)‖ + ‖F.X s (F.ξ {r} j t)‖ + ‖F.X s (F.δ j r t)‖)
          * (‖F.X s (F.δ j r t)‖ + ‖F.X s (F.ξ {j} r t)‖ * ‖F.X s (F.ξ {r} j t)‖)) := by
  have h1 := taylor_second (F.g t s) (C.smooth t s) (C.der t s) (F.X s (F.θ {r, j} t))
    (F.X s (F.θ {j} t)) (F.X s (F.θ {r} t)) (F.X s (F.θ ∅ t))
  have e1 : F.X s (F.θ {r, j} t) - F.X s (F.θ {j} t) = -F.X s (F.ξ {j} r t) := by
    unfold ξ; rw [map_sub]; abel
  have e2 : F.X s (F.θ {r, j} t) - F.X s (F.θ {r} t) = -F.X s (F.ξ {r} j t) := by
    unfold ξ; rw [map_sub, Finset.pair_comm r j]; abel
  have e3 : F.X s (F.θ {r, j} t) - F.X s (F.θ {j} t) - F.X s (F.θ {r} t) + F.X s (F.θ ∅ t)
      = F.X s (F.δ j r t) := by rw [read_δ]; abel
  have h2 := C.norm_snd_le t s (F.X s (F.θ {r, j} t)) (-F.X s (F.ξ {j} r t)) (-F.X s (F.ξ {r} j t))
  rw [e3, e1, e2] at h1
  simp only [norm_neg] at h1 h2
  have e4 : (F.gv ∅ t s - F.gv {r} t s) - (F.gv {j} t s - F.gv {r, j} t s)
        - F.mv {r, j} t s (F.δ j r t)
      = (F.g t s (F.X s (F.θ {r, j} t)) - F.g t s (F.X s (F.θ {j} t)) - F.g t s (F.X s (F.θ {r} t))
          + F.g t s (F.X s (F.θ ∅ t))
          - fderiv ℝ (F.g t s) (F.X s (F.θ {r, j} t)) (F.X s (F.δ j r t))
          - fderiv ℝ (fderiv ℝ (F.g t s)) (F.X s (F.θ {r, j} t)) (-F.X s (F.ξ {j} r t))
              (-F.X s (F.ξ {r} j t)))
        + fderiv ℝ (fderiv ℝ (F.g t s)) (F.X s (F.θ {r, j} t)) (-F.X s (F.ξ {j} r t))
              (-F.X s (F.ξ {r} j t)) := by
    unfold gv mv
    simp only [Finset.notMem_empty, ite_false, Finset.mem_singleton, Finset.mem_insert, hsj, hsr,
      or_self]
    abel
  rw [e4]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-- The second-order effect of two deletions is at most `1632 H¹² Λ⁵ τ² / n` at every time. -/
theorem pair_deletion {j r : ι} (hj : j ∈ F.J) (hr : r ∈ F.J) (hjr : j ≠ r) :
    ∀ t ≤ T, ‖F.δ j r t‖ ≤ 1632 * H ^ 12 * Λ ^ 5 * τ ^ 2 / h ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hh]
    exact (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1632 * H ^ 12 * Λ ^ 5 * τ ^ 2 / h ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hGq : G = Λ * (2 * H / h * (24 * H ^ 4 * Λ * q)) := by rw [hG, hq]; field_simp; ring
  have hHG : H * h * G = 48 * H ^ 6 * Λ ^ 2 * q := by rw [hGq]; field_simp; ring
  have hG1 : H * h * G ≤ 3 * H ^ 3 * Λ := by
    have h1 : 16 * H ^ 3 * Λ * q ≤ 1 := by
      have : 16 * H ^ 3 * Λ * q = 544 * H ^ 10 * Λ ^ 4 * τ ^ 2 / h := by rw [hq]; ring
      rw [this, div_le_one hh]
      exact (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
    rw [hHG]
    calc 48 * H ^ 6 * Λ ^ 2 * q = 3 * H ^ 3 * Λ * (16 * H ^ 3 * Λ * q) := by ring
      _ ≤ 3 * H ^ 3 * Λ := mul_le_of_le_one_right (by positivity) h1
  have hG2 : (H * h * G) ^ 2 ≤ q * (3 * H ^ 3 * Λ) := by
    have h1 : 768 * H ^ 9 * Λ ^ 3 * q ≤ 1 := by
      have : 768 * H ^ 9 * Λ ^ 3 * q = 26112 * H ^ 16 * Λ ^ 6 * τ ^ 2 / h := by rw [hq]; ring
      rw [this, div_le_one hh]
      exact (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
    rw [hHG]
    calc (48 * H ^ 6 * Λ ^ 2 * q) ^ 2 = q * (3 * H ^ 3 * Λ) * (768 * H ^ 9 * Λ ^ 3 * q) := by ring
      _ ≤ q * (3 * H ^ 3 * Λ) := mul_le_of_le_one_right (by positivity) h1
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ι → E, u = fun t s =>
    (F.gv ∅ t s - F.gv {r} t s) - (F.gv {j} t s - F.gv {r, j} t s)
      - F.mv {r, j} t s (F.δ j r t) := ⟨_, rfl⟩
  have hduh := F.duhamel {r, j} (F.δ j r) (fun e => -(F.a • ∑ s ∈ F.J, (adjoint (F.X s)) (u e s)))
    (F.δ_zero j r) (fun t => by rw [F.δ_succ {r, j} j r t, hu])
  have hcard : ({r, j} : Finset ι).card ≤ 2 := Finset.card_le_two
  have hrj : r ≠ j := hjr.symm
  intro t
  rw [← hG]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hsrc : ∀ e < t, ∑ s ∈ F.J, ‖u e s‖ ^ 2 ≤ (24 * H ^ 4 * Λ * q) ^ 2 := by
      intro e he
      have heT : e ≤ T := by omega
      have hGe := ih e he heT
      have h1 : ∀ s ∈ F.J, ‖u e s‖ ^ 2 ≤ (if s = j then (H * q) ^ 2 else 0)
          + (if s = r then (H * q) ^ 2 else 0)
          + 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.ξ {j} r e)‖ ^ 2 + 9 * q ^ 2 * ‖F.X s (F.δ j r e)‖ ^ 2
              + ‖F.X s (F.δ j r e)‖ ^ 4) := by
        intro s hs
        have hpos : 0 ≤ 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.ξ {j} r e)‖ ^ 2
            + 9 * q ^ 2 * ‖F.X s (F.δ j r e)‖ ^ 2 + ‖F.X s (F.δ j r e)‖ ^ 4) := by positivity
        by_cases hsj : s = j
        · have h2 : ‖u e s‖ ≤ H * q := by
            rw [hu, hq, hsj]; exact C.resid2_left hj hr hjr (by simp) heT _
          rw [ite_eq_left hsj, ite_eq_right (by rw [hsj]; exact hjr)]
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          linarith
        by_cases hsr : s = r
        · have h2 : ‖u e s‖ ≤ H * q := by
            have h3 := C.resid2_left (D₀ := {r, j}) hr hj hrj (by simp) heT (F.δ j r e)
            rw [hu, hq, hsr]
            convert h3 using 2
            rw [Finset.pair_comm r j]
            abel
          rw [ite_eq_right hsj, ite_eq_left hsr]
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          linarith
        rw [ite_eq_right hsj, ite_eq_right hsr]
        have ha : ‖F.X s (F.ξ {j} r e)‖ ≤ q := by rw [hq]; exact C.read_le_q' hr hs hrj hsj hsr heT
        have hc : ‖F.X s (F.ξ {r} j e)‖ ≤ q := by rw [hq]; exact C.read_le_q' hj hs hjr hsr hsj heT
        have h2 := C.resid2_both (F := F) hsj hsr e
        have h3 := quad_err (norm_nonneg _) (norm_nonneg (F.X s (F.ξ {r} j e)))
          (norm_nonneg (F.X s (F.δ j r e))) ha hc hq1
        have h4 : ‖u e s‖ ≤ H * (3 * q * ‖F.X s (F.ξ {j} r e)‖ + 3 * q * ‖F.X s (F.δ j r e)‖
            + ‖F.X s (F.δ j r e)‖ ^ 2) := by
          rw [hu]
          refine h2.trans (mul_le_mul_of_nonneg_left ?_ hH0.le)
          have h5 : ‖F.X s (F.ξ {j} r e)‖ * ‖F.X s (F.ξ {r} j e)‖ ≤ q * ‖F.X s (F.ξ {j} r e)‖ := by
            rw [mul_comm q]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
          have h6 : 2 * q ^ 2 * ‖F.X s (F.ξ {j} r e)‖ ≤ 2 * q * ‖F.X s (F.ξ {j} r e)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            nlinarith
          linarith
        have h7 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        have h8 := three_sq_le (3 * q * ‖F.X s (F.ξ {j} r e)‖) (3 * q * ‖F.X s (F.δ j r e)‖)
          (‖F.X s (F.δ j r e)‖ ^ 2)
        have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg H)
        nlinarith [h7, h9]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' F.J j,
        Finset.sum_ite_eq' F.J r, ite_eq_left hj, ite_eq_left hr, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hξ := (C.one_deletion (D := {j}) (by simp) (j := r) (by simp [hr, hrj]) e heT).1
      have k1 : ∑ s ∈ F.J, ‖F.X s (F.ξ {j} r e)‖ ^ 2 ≤ (3 * H ^ 3 * Λ) ^ 2 := by
        refine (C.sum_sq_le F.J _).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        refine (mul_le_mul_of_nonneg_left hξ (by positivity)).trans (le_of_eq ?_)
        field_simp
      have hδ : H * h * ‖F.δ j r e‖ ≤ H * h * G := mul_le_mul_of_nonneg_left hGe (by positivity)
      have k2 : ∑ s ∈ F.J, ‖F.X s (F.δ j r e)‖ ^ 2 ≤ (3 * H ^ 3 * Λ) ^ 2 :=
        (C.sum_sq_le F.J _).trans (pow_le_pow_left₀ (by positivity) (hδ.trans hG1) 2)
      have k3 : ∑ s ∈ F.J, ‖F.X s (F.δ j r e)‖ ^ 4 ≤ q ^ 2 * (3 * H ^ 3 * Λ) ^ 2 := by
        refine (C.sum_four_le F.J _).trans ?_
        calc (H * h * ‖F.δ j r e‖) ^ 4 ≤ (H * h * G) ^ 4 := pow_le_pow_left₀ (by positivity) hδ 4
          _ = ((H * h * G) ^ 2) ^ 2 := by ring
          _ ≤ (q * (3 * H ^ 3 * Λ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hG2 2
          _ = _ := by ring
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 3 * H ^ 3 * Λ := ⟨_, rfl⟩
      have hm1 : 1 ≤ m := by
        rw [hm]
        have := mono_le hH hΛ le_rfl (c := 1) (c' := 3) (by norm_num) (by norm_num)
          (Nat.zero_le 3) (Nat.zero_le 1) (le_refl 0)
        norm_num at this
        linarith
      rw [← hm] at k1 k2 k3
      have hqm : q ^ 2 ≤ q ^ 2 * m ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hm1)
      have k4 : 9 * q ^ 2 * ∑ s ∈ F.J, ‖F.X s (F.ξ {j} r e)‖ ^ 2 ≤ 9 * q ^ 2 * m ^ 2 :=
        mul_le_mul_of_nonneg_left k1 (by positivity)
      have k5 : 9 * q ^ 2 * ∑ s ∈ F.J, ‖F.X s (F.δ j r e)‖ ^ 2 ≤ 9 * q ^ 2 * m ^ 2 :=
        mul_le_mul_of_nonneg_left k2 (by positivity)
      have k6 : 3 * H ^ 2 * (9 * q ^ 2 * ∑ s ∈ F.J, ‖F.X s (F.ξ {j} r e)‖ ^ 2
          + 9 * q ^ 2 * ∑ s ∈ F.J, ‖F.X s (F.δ j r e)‖ ^ 2 + ∑ s ∈ F.J, ‖F.X s (F.δ j r e)‖ ^ 4)
          ≤ 3 * H ^ 2 * (19 * (q ^ 2 * m ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k7 : (24 * H ^ 4 * Λ * q) ^ 2 = 64 * (H ^ 2 * (q ^ 2 * m ^ 2)) := by rw [hm]; ring
      rw [k7]
      have k8 : (H * q) ^ 2 ≤ H ^ 2 * (q ^ 2 * m ^ 2) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hqm (sq_nonneg _)
      have k9 : 0 ≤ H ^ 2 * (q ^ 2 * m ^ 2) := by positivity
      linarith
    rw [hduh t, hGq]
    exact C.sum_le hcard ht _ (by positivity) fun e he => C.src_le F.J _ (by positivity) (hsrc e he)

end Ctl
end RunFam
end CVNet.StableTraining
