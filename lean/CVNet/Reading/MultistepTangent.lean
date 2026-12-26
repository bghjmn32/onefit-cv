import CVNet.Reading.Readout
import CVNet.Multistep.Main
/-! # Tangent readings of a linear multistep method and of its embedding -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {K b : ℕ}

/-- The deterministic estimator `Ĉ_h` as a function of the table of readings `D = (Δ̃_ij)`:
`b²/(h² n) ∑_{k≠l} ∑_{i∈A_k, j∈A_l} Δ̇_ij Δ̇_ji` with `Δ̇ = P_b Δ̃`. -/
noncomputable def chatOf (h : ℕ) (a : Fin K → Finset (Fin b)) (D : Pt K b → Pt K b → ℝ) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
    ∑ i ∈ a k, ∑ j ∈ a l, center D (k, i) (l, j) * center D (l, j) (k, i)

/-- The estimator with random signs as a function of the table of readings, `e k (l, j) =
ξ_j^{(k,l)}`. The single-sign estimator `Ĉ_h^ξ` uses one sign per source, which is `e k = ξ`. -/
noncomputable def chatSignOf (h : ℕ) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) (D : Pt K b → Pt K b → ℝ) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
    ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * center D (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * center D (l, j) (k, i))

/-- The form used in the implementation: every unordered fold pair once and doubled, with one set
of signs used in both directions. -/
noncomputable def chatOnceOf (h : ℕ) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) (D : Pt K b → Pt K b → ℝ) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k < l then
    2 * ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * center D (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * center D (l, j) (k, i)) else 0

variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GDSpec.ChatFold_eq_chatOf (S : GDSpec Z Θ E K b) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    S.ChatFold T h x a = chatOf h a (S.dfold T x a) := rfl

theorem GDSpec.ChatFoldSign_eq_chatSignOf (S : GDSpec Z Θ E K b) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (e : PairSigns K b) : S.ChatFoldSign T h x a e = chatSignOf h a e (S.dfold T x a) := rfl

theorem GDSpec.ChatFoldOnce_eq_chatOnceOf (S : GDSpec Z Θ E K b) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (e : PairSigns K b) : S.ChatFoldOnce T h x a e = chatOnceOf h a e (S.dfold T x a) := rfl

namespace MSpec
variable (S : MSpec Z Θ E K b)

/-- Forcing of the source `j` at step `t`: its own weighted gradient, evaluated along the full
training trajectory. -/
noncomputable def force (x : Pt K b → Z) (k : Fin K) (t : ℕ) (j : Pt K b) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • S.wt k t j • (ContinuousLinearMap.adjoint (S.read (x j)))
    (S.grad t (x j) (S.read (x j) (S.pt x k ∅ t)))

/-- Curvature at step `t` after removing `G`, applied to the direction `ϑ`; evaluated along the
full training trajectory, the denominator is still `L`. -/
noncomputable def curv (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k G, S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s)))
    (fderiv ℝ (S.grad t (x s)) (S.read (x s) (S.pt x k ∅ t)) (S.read (x s) ϑ))

/-- At time `t`, the tangent of the evaluation point prepared for step `i` (the first `min t i`
steps are already included). -/
noncomputable def accD (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) : ℕ → ℕ → Θ
  | 0 => fun _ => 0
  | t + 1 => fun i => accD x k G j t i
      + (if t < i then S.coef i t else 0) • (S.force x k t j + S.curv x k G t (accD x k G j t t))

/-- Tangent of the source `j`: linearisation of the point at which step `t` evaluates the
gradient; for `t = T` it is the linearisation of the final parameter. -/
noncomputable def tan (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) : Θ := S.accD x k G j t t

theorem accD_eq (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t i : ℕ) :
    S.accD x k G j t i = ∑ r ∈ range t, (if r < i then S.coef i r else 0) • (S.force x k r j + S.curv x k G r (S.tan x k G j r)) := by
  induction t with
  | zero => simp [accD]
  | succ t ih => rw [sum_range_succ, ← ih]; rfl

theorem tan_eq (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    S.tan x k G j t = ∑ r ∈ range t, S.coef t r • (S.force x k r j + S.curv x k G r (S.tan x k G j r)) := by
  rw [tan, accD_eq]
  refine sum_congr rfl fun r hr => ?_
  rw [ite_eq_left (mem_range.mp hr)]

/-- The table of readings `Δ̃_ij = ⟨∇_θ e(θ_T^{(k)}; z_i), D_{j,T}⟩`; the tangent in the model `k
= i.1` removes only the sources of the source fold `j.1` from the curvature; zero inside a fold. -/
noncomputable def dfold (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (i j : Pt K b) : ℝ :=
  if i.1 = j.1 then 0 else
    fderiv ℝ (S.score (x i)) (S.read (x i) (S.pt x i.1 ∅ T)) (S.read (x i) (S.tan x i.1 (remSet false a j.1) j T))

variable {T : ℕ} {ρ : ℕ → ℝ → ℝ} (hρ : ∀ r, Measurable (ρ r))

theorem toGD_adjoint_spread (z : Z) (c : Fin (T + 1) → ℝ) (v : E) :
    ContinuousLinearMap.adjoint ((S.toGD T ρ hρ).read z) ((Blk.spread c : E →L[ℝ] Blk (T + 1) E) v)
      = (Blk.spread c : Θ →L[ℝ] Blk (T + 1) Θ) (ContinuousLinearMap.adjoint (S.read z) v) := by
  show ContinuousLinearMap.adjoint (Blk.lift (T + 1) (S.read z)) _ = _
  rw [Blk.adjoint_lift]
  exact Blk.ext' (fun j => by simp only [Blk.lift_fst, Blk.spread_fst, map_smul]) rfl

theorem toGD_grad_at (hsw : IsSwitch T ρ) {t : ℕ} (ht : t < T) (z : Z) (e : Blk (T + 1) E) (he : e.snd = ((2 : ℝ) ^ t)⁻¹) :
    (S.toGD T ρ hρ).grad z e = (Blk.spread (S.cf T t) : E →L[ℝ] Blk (T + 1) E)
      (S.grad t z ((Blk.proj ((2 : ℝ) ^ t) (Fin.castSucc ⟨t, ht⟩) : Blk (T + 1) E →L[ℝ] E) e)) := by
  show (∑ r : Fin T, (Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E)
    (ρ r (Blk.clk (T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))) = _
  simp only [Blk.clk_apply, he]
  rw [sum_eq_single (⟨t, ht⟩ : Fin T)]
  · rw [hsw t ht t ht, ite_eq_left rfl, one_smul]
  · intro r _ hr
    have hr' : (r : ℕ) ≠ t := fun h => hr (Fin.ext h)
    rw [hsw r r.isLt t ht, ite_eq_right hr', zero_smul, map_zero]
  · intro h; exact absurd (mem_univ _) h

theorem toGD_fderiv_grad (hsw : IsSwitch T ρ) {t : ℕ} (ht : t < T) (z : Z)
    (hd : Differentiable ℝ ((S.toGD T ρ hρ).grad z)) (hg : Differentiable ℝ (S.grad t z))
    (e v : Blk (T + 1) E) (he : e.snd = ((2 : ℝ) ^ t)⁻¹) (hv : v.snd = 0) :
    fderiv ℝ ((S.toGD T ρ hρ).grad z) e v = (Blk.spread (S.cf T t) : E →L[ℝ] Blk (T + 1) E)
      (fderiv ℝ (S.grad t z) ((Blk.proj ((2 : ℝ) ^ t) (Fin.castSucc ⟨t, ht⟩) : Blk (T + 1) E →L[ℝ] E) e)
        ((Blk.proj ((2 : ℝ) ^ t) (Fin.castSucc ⟨t, ht⟩) : Blk (T + 1) E →L[ℝ] E) v)) := by
  obtain ⟨p, hp⟩ : ∃ p : Blk (T + 1) E →L[ℝ] E, p = Blk.proj ((2 : ℝ) ^ t) (Fin.castSucc ⟨t, ht⟩) := ⟨_, rfl⟩
  obtain ⟨sp, hsp⟩ : ∃ sp : E →L[ℝ] Blk (T + 1) E, sp = Blk.spread (S.cf T t) := ⟨_, rfl⟩
  have hF : HasFDerivAt (fun e => sp (S.grad t z (p e))) (sp.comp ((fderiv ℝ (S.grad t z) (p e)).comp p)) e :=
    sp.hasFDerivAt.comp e ((hg (p e)).hasFDerivAt.comp e p.hasFDerivAt)
  have h1 : lineDeriv ℝ ((S.toGD T ρ hρ).grad z) e v = lineDeriv ℝ (fun e => sp (S.grad t z (p e))) e v := by
    unfold lineDeriv
    congr 1
    funext s
    rw [hsp, hp]
    refine S.toGD_grad_at hρ hsw ht z (e + s • v) ?_
    show e.snd + s * v.snd = _
    rw [hv, mul_zero, add_zero, he]
  rw [← hp, ← hsp, ← (hd e).lineDeriv_eq_fderiv, h1, hF.differentiableAt.lineDeriv_eq_fderiv, hF.fderiv]
  rfl

theorem toGD_par (hsw : IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) :
    (S.toGD T ρ hρ).par x k B t = Blk.mk (fun j => ((2 : ℝ) ^ t)⁻¹ • S.acc x k B t j) (((2 : ℝ) ^ t)⁻¹) :=
  S.toGD_run hρ hsw x k B ht

theorem proj_read_par (hsw : IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T) (z : Z) :
    (Blk.proj ((2 : ℝ) ^ t) (Fin.castSucc ⟨t, ht⟩) : Blk (T + 1) E →L[ℝ] E)
      ((S.toGD T ρ hρ).read z ((S.toGD T ρ hρ).par x k B t)) = S.read z (S.pt x k B t) := by
  rw [S.toGD_par hρ hsw x k B ht.le]
  show (2 : ℝ) ^ t • S.read z (((2 : ℝ) ^ t)⁻¹ • S.acc x k B t t) = _
  rw [map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rfl

theorem toGD_force (hsw : IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) {t : ℕ} (ht : t < T) (j : Pt K b) :
    (S.toGD T ρ hρ).force x k t j = (Blk.spread (S.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (S.force x k t j) := by
  have he : ((S.toGD T ρ hρ).read (x j) ((S.toGD T ρ hρ).par x k ∅ t)).snd = ((2 : ℝ) ^ t)⁻¹ := by
    rw [S.toGD_par hρ hsw x k ∅ ht.le]; rfl
  unfold GDSpec.force force
  rw [S.toGD_grad_at hρ hsw ht (x j) _ he, S.proj_read_par hρ hsw x k ∅ ht (x j), S.toGD_adjoint_spread hρ, map_smul, map_smul]
  rfl

theorem toGD_curv (hsw : IsSwitch T ρ) (hd : ∀ z, Differentiable ℝ ((S.toGD T ρ hρ).grad z))
    (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) {t : ℕ} (ht : t < T)
    (V : Blk (T + 1) Θ) (hV : V.snd = 0) :
    (S.toGD T ρ hρ).curv x k G t V
      = (Blk.spread (S.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (S.curv x k G t ((2 : ℝ) ^ t • V.fst (Fin.castSucc ⟨t, ht⟩))) := by
  unfold GDSpec.curv curv
  rw [map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have he : ((S.toGD T ρ hρ).read (x s) ((S.toGD T ρ hρ).par x k ∅ t)).snd = ((2 : ℝ) ^ t)⁻¹ := by
    rw [S.toGD_par hρ hsw x k ∅ ht.le]; rfl
  have hv : ((S.toGD T ρ hρ).read (x s) V).snd = 0 := hV
  have h2 : (Blk.proj ((2 : ℝ) ^ t) (Fin.castSucc ⟨t, ht⟩) : Blk (T + 1) E →L[ℝ] E) ((S.toGD T ρ hρ).read (x s) V)
      = S.read (x s) ((2 : ℝ) ^ t • V.fst (Fin.castSucc ⟨t, ht⟩)) := by
    show (2 : ℝ) ^ t • S.read (x s) (V.fst (Fin.castSucc ⟨t, ht⟩)) = _
    rw [map_smul]
  rw [S.toGD_fderiv_grad hρ hsw ht (x s) (hd _) (hg t _) _ _ he hv, S.proj_read_par hρ hsw x k ∅ ht (x s), h2,
    S.toGD_adjoint_spread hρ]
  exact (map_smul (Blk.spread (S.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) _ _).symm

theorem toGD_tan (hsw : IsSwitch T ρ) (hd : ∀ z, Differentiable ℝ ((S.toGD T ρ hρ).grad z))
    (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) {t : ℕ}
    (ht : t ≤ T) :
    ((S.toGD T ρ hρ).tan 1 x k G j t).1 = Blk.mk (fun i => ((2 : ℝ) ^ t)⁻¹ • S.accD x k G j t i) 0 := by
  induction t with
  | zero => exact Blk.ext' (fun i => by simp [GDSpec.tan, GDSpec.tanF, accD]) (by simp [GDSpec.tan, GDSpec.tanF])
  | succ t ih =>
    have htT : t < T := ht
    have h1 := ih htT.le
    have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
    have h3 := S.toGD_curv hρ hsw hd hg x k G htT ((S.toGD T ρ hρ).tan 1 x k G j t).1 (by rw [h1]; rfl)
    have h4 : (2 : ℝ) ^ t • ((S.toGD T ρ hρ).tan 1 x k G j t).1.fst (Fin.castSucc ⟨t, htT⟩) = S.accD x k G j t t := by
      rw [h1, Blk.mk_fst, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    rw [h4] at h3
    have h5 : ((S.toGD T ρ hρ).tan 1 x k G j (t + 1)).1
        = (1 / 2 : ℝ) • ((S.toGD T ρ hρ).tan 1 x k G j t).1
          - (1 : ℝ) • ((0 : ℝ) • ((S.toGD T ρ hρ).tan 1 x k G j t).2
            + ((1 : ℝ) • (S.toGD T ρ hρ).curv x k G t ((S.toGD T ρ hρ).tan 1 x k G j t).1 + (S.toGD T ρ hρ).force x k t j))
          - (0 : ℝ) • ((1 : ℝ) • (S.toGD T ρ hρ).curv x k G t ((S.toGD T ρ hρ).tan 1 x k G j t).1
            + (S.toGD T ρ hρ).force x k t j) := rfl
    rw [h5, h3, S.toGD_force hρ hsw x k htT j, h1, zero_smul, zero_smul, sub_zero, zero_add, one_smul, one_smul, ← map_add,
      add_comm (S.curv x k G t _)]
    refine Blk.ext' (fun i => ?_) ?_
    · show (1 / 2 : ℝ) • ((2 : ℝ) ^ t)⁻¹ • S.accD x k G j t i
          - S.cf T t i • (S.force x k t j + S.curv x k G t (S.accD x k G j t t))
        = ((2 : ℝ) ^ (t + 1))⁻¹ • (S.accD x k G j t i
          + (if t < (i : ℕ) then S.coef i t else 0) • (S.force x k t j + S.curv x k G t (S.accD x k G j t t)))
      have h6 : S.cf T t i = -(((2 : ℝ) ^ (t + 1))⁻¹ * (if t < (i : ℕ) then S.coef i t else 0)) := by
        unfold cf; split_ifs <;> simp
      have h7 : (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ = ((2 : ℝ) ^ (t + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
      rw [h6, smul_smul, h7, neg_smul, sub_neg_eq_add, mul_smul, ← smul_add]
    · show (1 / 2 : ℝ) * 0 - 0 = 0
      norm_num

theorem toGD_dfold (hsw : IsSwitch T ρ) (hd : ∀ z, Differentiable ℝ ((S.toGD T ρ hρ).grad z))
    (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (hs : ∀ z, Differentiable ℝ (S.score z)) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) : (S.toGD T ρ hρ).dfold T x a = S.dfold T x a := by
  funext i j
  unfold GDSpec.dfold GDSpec.dtil dfold
  by_cases hij : i.1 = j.1
  · simp only [hij, ite_true]
  · simp only [hij, ite_false]
    obtain ⟨p, hp⟩ : ∃ p : Blk (T + 1) E →L[ℝ] E, p = Blk.proj ((2 : ℝ) ^ T) (Fin.last T) := ⟨_, rfl⟩
    have h2 : (2 : ℝ) ^ T ≠ 0 := by positivity
    have hf : ∀ e, fderiv ℝ ((S.toGD T ρ hρ).score (x i)) e = (fderiv ℝ (S.score (x i)) (p e)).comp p := by
      intro e
      have h1 : (S.toGD T ρ hρ).score (x i) = (S.score (x i)) ∘ p := by rw [hp]; rfl
      rw [h1]
      exact ((hs (x i) (p e)).hasFDerivAt.comp e p.hasFDerivAt).fderiv
    have h3 : p ((S.toGD T ρ hρ).read (x i) ((S.toGD T ρ hρ).par x i.1 ∅ T)) = S.read (x i) (S.pt x i.1 ∅ T) := by
      rw [S.toGD_par hρ hsw x i.1 ∅ le_rfl, hp]
      show (2 : ℝ) ^ T • S.read (x i) (((2 : ℝ) ^ T)⁻¹ • S.acc x i.1 ∅ T T) = _
      rw [map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    have h4 : p ((S.toGD T ρ hρ).read (x i) ((S.toGD T ρ hρ).tan 1 x i.1 (remSet false a j.1) j T).1)
        = S.read (x i) (S.tan x i.1 (remSet false a j.1) j T) := by
      rw [S.toGD_tan hρ hsw hd hg x i.1 _ j le_rfl, hp]
      show (2 : ℝ) ^ T • S.read (x i) (((2 : ℝ) ^ T)⁻¹ • S.accD x i.1 (remSet false a j.1) j T T) = _
      rw [map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    rw [hf, ContinuousLinearMap.comp_apply, h3, h4]

end MSpec
end

end CVNet
