import CVNet.StableTraining.RunFamily
/-! # The effect of deleting one training point

Along the whole run the parameters move by `O(Λ / √n)`, and every other training point reads this
move at size `O(Λ³ τ² / √n)`, although the crude bound is `O(Λ)`. The constants do not involve the
number of steps. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

/-- comparison of monomials in quantities that are at least one -/
theorem mono_le {H Λ τ : ℝ} (hH : 1 ≤ H) (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) {c c' : ℝ} (hc : c ≤ c')
    (hc' : 0 ≤ c') {a a' b b' d d' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') :
    c * H ^ a * Λ ^ b * τ ^ d ≤ c' * H ^ a' * Λ ^ b' * τ ^ d' := by
  have h1 := pow_le_pow_right₀ hH ha
  have h2 := pow_le_pow_right₀ hΛ hb
  have h3 := pow_le_pow_right₀ hτ hd
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  calc c * H ^ a * Λ ^ b * τ ^ d ≤ c' * H ^ a * Λ ^ b * τ ^ d := by gcongr
    _ ≤ c' * H ^ a' * Λ ^ b' * τ ^ d' := by gcongr

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam
variable {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

theorem sum_split {D : Finset ι} {j : ι} (hj : j ∈ F.J \ D) (f : ι → Θ) (h0 : ∀ s ∈ D, f s = 0) :
    ∑ s ∈ F.J, f s = f j + ∑ s ∈ F.J \ insert j D, f s := by
  have h1 : j ∉ F.J \ insert j D := by simp
  rw [← Finset.sum_insert h1]
  symm
  refine Finset.sum_subset (fun s hs => ?_) (fun s hs hs' => ?_)
  · rcases Finset.mem_insert.1 hs with h | h
    · exact h ▸ (Finset.mem_sdiff.1 hj).1
    · exact (Finset.mem_sdiff.1 h).1
  · refine h0 s ?_
    by_contra h
    refine hs' (Finset.mem_insert.2 ?_)
    by_cases h2 : s = j
    · exact Or.inl h2
    · exact Or.inr (Finset.mem_sdiff.2 ⟨hs, by simp [h2, h]⟩)

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

theorem grad_le (t : ℕ) (s : ι) (e : E) : ‖F.g t s e‖ ≤ H := (taylor_norms' (F.g t s) (C.der t s) e).1

/-- residual of the linearisation for a training point that is present in both runs -/
theorem resid_le {D : Finset ι} {j s : ι} (hs : s ∉ insert j D) (t : ℕ) :
    ‖F.gv D t s - F.gv (insert j D) t s - F.mv (insert j D) t s (F.ξ D j t)‖
      ≤ H * ‖F.X s (F.ξ D j t)‖ ^ 2 := by
  have hsD : s ∉ D := fun h => hs (Finset.mem_insert_of_mem h)
  unfold gv mv
  rw [ite_eq_right hs, ite_eq_right hsD, ite_eq_right hs]
  have h1 := (taylor_first (F.g t s) (C.smooth t s) (C.der t s) (F.X s (F.θ (insert j D) t))
    (F.X s (F.θ D t))).2
  have e1 : F.X s (F.θ (insert j D) t) - F.X s (F.θ D t) = -F.X s (F.ξ D j t) := by
    unfold ξ; rw [map_sub]; abel
  rw [e1, norm_neg, map_neg] at h1
  rw [← norm_neg]
  convert h1 using 2
  abel

omit C in
theorem resid_self {D : Finset ι} {j : ι} (hj : j ∉ D) (t : ℕ) (v : Θ) :
    F.gv D t j - F.gv (insert j D) t j - F.mv (insert j D) t j v = F.g t j (F.X j (F.θ D t)) := by
  unfold gv mv; simp [hj]

omit C in
theorem resid_del {D D' : Finset ι} {s : ι} (hs : s ∈ D) (hs' : s ∈ D') (t : ℕ) (v : Θ) :
    F.gv D t s - F.gv D' t s - F.mv D' t s v = 0 := by
  unfold gv mv; simp [hs, hs']

/-- One deletion, at every time up to `T`: the parameters move by at most `3 H² Λ / √n`, and every
training point that is present in both runs reads the move at size at most `34 H⁷ Λ³ τ² / √n`. -/
theorem one_deletion {D : Finset ι} (hD : D.card ≤ 1) {j : ι} (hj : j ∈ F.J \ D) :
    ∀ t ≤ T, ‖F.ξ D j t‖ ≤ 3 * H ^ 2 * Λ / h ∧
      ∀ s ∈ F.J \ insert j D, ‖F.X s (F.ξ D j t)‖ ≤ 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨hjJ, hjD⟩ := Finset.mem_sdiff.1 hj
  set D' := insert j D with hD'
  have hc : D'.card ≤ 2 := (Finset.card_insert_le _ _).trans (by omega)
  -- the two parts of the source
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ι → E, u = fun e s =>
    F.gv D e s - F.gv D' e s - F.mv D' e s (F.ξ D j e) := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℕ → Θ, f1 = fun e => -(F.a • ∑ s ∈ {j}, (adjoint (F.X s)) (u e s)) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2 : ℕ → Θ, f2 = fun e => -(F.a • ∑ s ∈ F.J \ D', (adjoint (F.X s)) (u e s)) := ⟨_, rfl⟩
  have huj : ∀ e, ‖u e j‖ ≤ H := fun e => by
    rw [hu]; show ‖F.gv D e j - F.gv D' e j - F.mv D' e j (F.ξ D j e)‖ ≤ H
    rw [hD', resid_self hjD]; exact C.grad_le _ _ _
  have hstep : ∀ t, F.ξ D j (t + 1) = F.M D' t (F.ξ D j t) + F.η t • (f1 t + f2 t) := by
    intro t
    rw [F.ξ_succ D' D j t, hf1, hf2, hu]
    congr 2
    show -(F.a • ∑ s ∈ F.J, _) = -(F.a • ∑ s ∈ {j}, _) + -(F.a • ∑ s ∈ F.J \ D', _)
    rw [sum_split hj (fun s => (adjoint (F.X s)) (F.gv D t s - F.gv (insert j D) t s
      - F.mv D' t s (F.ξ D j t))) (fun s hs => by
        rw [resid_del hs (Finset.mem_insert_of_mem hs), map_zero]), Finset.sum_singleton]
    module
  have hduh := F.duhamel D' (F.ξ D j) (fun e => f1 e + f2 e) (F.ξ_zero D j) hstep
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Θ, Y = fun t => ∑ e ∈ range t, F.η e • F.Φ D' (e + 1) t (f1 e) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → Θ, r = fun t => ∑ e ∈ range t, F.η e • F.Φ D' (e + 1) t (f2 e) := ⟨_, rfl⟩
  have hsplit : ∀ t, F.ξ D j t = Y t + r t := fun t => by
    rw [hduh t, hY, hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [map_add, smul_add]
  -- the linear part
  have hf1le : ∀ e, ‖f1 e‖ ≤ 2 * H / h * H := fun e => by
    rw [hf1]
    refine C.src_le {j} (u e) hH0.le ?_
    rw [Finset.sum_singleton]
    exact pow_le_pow_left₀ (norm_nonneg _) (huj e) 2
  have hYle : ∀ t ≤ T, ‖Y t‖ ≤ Λ * (2 * H / h * H) := fun t ht => by
    rw [hY]
    exact C.sum_le hc ht f1 (by positivity) fun e _ => hf1le e
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = 2 * H ^ 2 * τ * Λ / h := ⟨_, rfl⟩
  have hq₀h : q₀ * h = 2 * H ^ 2 * τ * Λ := by rw [hq₀]; field_simp
  have hq₀0 : 0 < q₀ := by rw [hq₀]; positivity
  have hXY : ∀ t ≤ T, ∀ s ∈ F.J \ D', ‖F.X s (Y t)‖ ≤ q₀ := by
    intro t ht s hs
    rw [hY]
    show ‖F.X s (∑ e ∈ range t, F.η e • F.Φ D' (e + 1) t (f1 e))‖ ≤ q₀
    rw [map_sum]
    have h1 : ∀ e ∈ range t, ‖F.X s (F.η e • F.Φ D' (e + 1) t (f1 e))‖
        ≤ w t e * (F.a * (τ * (H * h)) * H) := by
      intro e he
      have he' := Finset.mem_range.1 he
      have e1 : F.X s (F.η e • F.Φ D' (e + 1) t (f1 e)) = -((F.η e * F.a) •
          ((F.X s) ∘L (F.Φ D' (e + 1) t) ∘L (adjoint (F.X j))) (u e j)) := by
        rw [hf1]
        simp only [Finset.sum_singleton, map_neg, map_smul, smul_neg, smul_smul,
          ContinuousLinearMap.comp_apply]
      rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (C.η0 e) C.a0)]
      have h2 := C.cross D' hc j (Finset.mem_insert_self _ _) hjJ s hs t ht e he'
      have h3 := C.env D' hc t ht e he'
      calc F.η e * F.a * ‖((F.X s) ∘L (F.Φ D' (e + 1) t) ∘L (adjoint (F.X j))) (u e j)‖
          ≤ F.η e * F.a * ((τ * (H * h) * ‖F.Φ D' (e + 1) t‖) * H) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.η0 e) C.a0)
            exact (le_opNorm _ _).trans (mul_le_mul h2 (huj e) (norm_nonneg _) (by positivity))
        _ = (F.η e * ‖F.Φ D' (e + 1) t‖) * (F.a * (τ * (H * h)) * H) := by ring
        _ ≤ w t e * (F.a * (τ * (H * h)) * H) :=
            mul_le_mul_of_nonneg_right h3 (by have := C.a0; positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [← Finset.sum_mul]
    have h4 : F.a * h ≤ 2 / h := by
      rw [le_div_iff₀ hh]; have := C.ah; nlinarith
    calc (∑ e ∈ range t, w t e) * (F.a * (τ * (H * h)) * H)
        ≤ Λ * (F.a * (τ * (H * h)) * H) :=
          mul_le_mul_of_nonneg_right (C.wsum t ht) (by have := C.a0; positivity)
      _ = (F.a * h) * (Λ * τ * H ^ 2) := by ring
      _ ≤ 2 / h * (Λ * τ * H ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = q₀ := by rw [hq₀]; ring
  -- the quadratic part
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 8 * H ^ 2 * Λ * q₀ ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hsm : (H * h * R) ^ 2 ≤ h * q₀ ^ 2 := by
    have h1 : (H * h * R) ^ 2 = 256 * H ^ 10 * Λ ^ 4 * τ ^ 2 * q₀ ^ 2 := by
      calc (H * h * R) ^ 2 = 64 * H ^ 6 * Λ ^ 2 * (q₀ * h) ^ 2 * q₀ ^ 2 := by rw [hR]; ring
        _ = _ := by rw [hq₀h]; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
  have hrle : ∀ t ≤ T, ‖r t‖ ≤ R := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hsrc : ∀ e < t, ‖f2 e‖ ≤ 8 * H ^ 2 * q₀ ^ 2 := by
        intro e he
        have hre := ih e he (by omega)
        have h1 : ∑ s ∈ F.J \ D', ‖u e s‖ ^ 2 ≤ (4 * H * h * q₀ ^ 2) ^ 2 := by
          have h2 : ∀ s ∈ F.J \ D', ‖u e s‖ ^ 2 ≤ H ^ 2 * (8 * q₀ ^ 4 + 8 * ‖F.X s (r e)‖ ^ 4) := by
            intro s hs
            have h3 : ‖u e s‖ ≤ H * ‖F.X s (F.ξ D j e)‖ ^ 2 := by
              rw [hu]; exact C.resid_le (Finset.mem_sdiff.1 hs).2 e
            have h4 : ‖F.X s (F.ξ D j e)‖ ≤ q₀ + ‖F.X s (r e)‖ := by
              rw [hsplit e, map_add]
              exact (norm_add_le _ _).trans (add_le_add (hXY e (by omega) s hs) le_rfl)
            have h5 := add_pow_le hq₀0.le (norm_nonneg (F.X s (r e))) 4
            have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 4
            calc ‖u e s‖ ^ 2 ≤ (H * ‖F.X s (F.ξ D j e)‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
              _ = H ^ 2 * ‖F.X s (F.ξ D j e)‖ ^ 4 := by ring
              _ ≤ H ^ 2 * (8 * q₀ ^ 4 + 8 * ‖F.X s (r e)‖ ^ 4) := by
                  refine mul_le_mul_of_nonneg_left (h6.trans (h5.trans (le_of_eq ?_))) (sq_nonneg _)
                  norm_num; ring
          refine (Finset.sum_le_sum h2).trans ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
          have h7 := C.sum_four_le (F.J \ D') (r e)
          have h8 : (H * h * ‖r e‖) ^ 4 ≤ (h * q₀ ^ 2) ^ 2 := by
            calc (H * h * ‖r e‖) ^ 4 ≤ (H * h * R) ^ 4 := by gcongr
              _ = ((H * h * R) ^ 2) ^ 2 := by ring
              _ ≤ (h * q₀ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsm 2
          have h9 : ((F.J \ D').card : ℝ) ≤ h ^ 2 :=
            (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)).trans C.card
          have h10 : 8 * (((F.J \ D').card : ℝ) * q₀ ^ 4) ≤ 8 * (h ^ 2 * q₀ ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (by positivity)) (by norm_num)
          calc _ ≤ H ^ 2 * (8 * (h ^ 2 * q₀ ^ 4) + 8 * (h * q₀ ^ 2) ^ 2) := by
                refine mul_le_mul_of_nonneg_left (add_le_add h10 ?_) (sq_nonneg _)
                exact mul_le_mul_of_nonneg_left (h7.trans h8) (by norm_num : (0 : ℝ) ≤ 8)
            _ = (4 * H * h * q₀ ^ 2) ^ 2 := by ring
        have h11 := C.src_le (F.J \ D') (u e) (W := 4 * H * h * q₀ ^ 2) (by positivity) h1
        rw [hf2]
        refine h11.trans (le_of_eq ?_)
        field_simp
        ring
      have h12 := C.sum_le hc ht f2 (by positivity) hsrc
      rw [hr]
      refine h12.trans (le_of_eq ?_)
      rw [hR]; ring
  -- conclusion
  have hRh : H * h * R = 32 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h := by
    rw [hR, hq₀]; field_simp; ring
  intro t ht
  constructor
  · rw [hsplit t]
    refine (norm_add_le _ _).trans ((add_le_add (hYle t ht) (hrle t ht)).trans ?_)
    have h1 : R ≤ H ^ 2 * Λ / h := by
      have h2 : 32 * H ^ 4 * Λ ^ 2 * τ ^ 2 ≤ h :=
        (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
      have h3 : R = (H ^ 2 * Λ / h) * (32 * H ^ 4 * Λ ^ 2 * τ ^ 2 / h) := by
        rw [hR, hq₀]; field_simp; ring
      rw [h3]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hh).2 h2)
    calc Λ * (2 * H / h * H) + R ≤ Λ * (2 * H / h * H) + H ^ 2 * Λ / h := by linarith
      _ = 3 * H ^ 2 * Λ / h := by ring
  · intro s hs
    rw [hsplit t, map_add]
    have h1 : ‖F.X s (r t)‖ ≤ H * h * R :=
      (C.read_le s (r t)).trans (mul_le_mul_of_nonneg_left (hrle t ht) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add (hXY t ht s hs) h1).trans ?_)
    rw [hRh, hq₀, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have h2 := mono_le hH hΛ hτ (c := 2) (c' := 2) le_rfl (by norm_num)
      (show 2 ≤ 7 by norm_num) (show 1 ≤ 3 by norm_num) (show 1 ≤ 2 by norm_num)
    nlinarith [h2]

end Ctl
end RunFam
end CVNet.StableTraining
