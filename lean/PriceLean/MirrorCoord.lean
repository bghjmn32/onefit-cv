import PriceLean.Mirror
/-! # Mirror descent on a Gaussian population -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section TameMore
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma Tame.pow {F : ℝ → (ι → κ → ℝ) → ℝ} (hF : Tame F) (n : ℕ) : Tame fun ε ω => F ε ω ^ n := by
  induction n with
  | zero => exact (Tame.const 1).congr fun _ _ => pow_zero _
  | succ n ih => exact (ih.mul hF).congr fun _ _ => pow_succ _ _

variable {K b : ℕ}

/-- Average over the training sample of fold `k`. -/
noncomputable def av (K b : ℕ) (k : Fin K) (f : Pt K b → ℝ) : ℝ := (∑ a ∈ outFold K b k, f a) / (((K - 1) * b : ℕ) : ℝ)

lemma Tame.av {F : Pt K b → ℝ → (ι → κ → ℝ) → ℝ} (h : ∀ a, Tame (F a)) (k : Fin K) :
    Tame fun ε ω => PriceOfTable.av K b k fun a => F a ε ω := (Tame.sum _ h).div_const _

lemma av_mul (k : Fin K) (c : ℝ) (f : Pt K b → ℝ) : av K b k (fun a => c * f a) = c * av K b k f := by
  unfold av; rw [← Finset.mul_sum, mul_div_assoc]

lemma av_one_add (hK : 2 ≤ K) (hb : 1 ≤ b) (k : Fin K) (c : ℝ) (f : Pt K b → ℝ) :
    av K b k (fun a => 1 + c * f a) = 1 + c * av K b k f := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  unfold av
  rw [Finset.sum_add_distrib, Finset.sum_const, card_outFold, nsmul_eq_mul, mul_one, ← Finset.mul_sum, add_div, div_self hL,
    mul_div_assoc]

end TameMore

/-- Mean of the main feature, `A = ρ^{-2/(s+1)}`. -/
noncomputable def mA (s : ℕ) (ρ : ℝ) : ℝ := ((ρ ^ 2)⁻¹) ^ (((s + 1 : ℕ) : ℝ)⁻¹)

lemma mA_pos (s : ℕ) {ρ : ℝ} (h : ρ ≠ 0) : 0 < mA s ρ := Real.rpow_pos_of_pos (by positivity) _

lemma mA_pow (s : ℕ) {ρ : ℝ} (h : ρ ≠ 0) : mA s ρ ^ s * mA s ρ * ρ ^ 2 = 1 := by
  have : mA s ρ ^ (s + 1) = (ρ ^ 2)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero s)
  rw [← pow_succ, this, inv_mul_cancel₀ (pow_ne_zero 2 h)]

/-- Parameters of the population as a function of `ρ`. -/
noncomputable def mpar (K b s m : ℕ) (π : RPar) (ρ : ℝ) : RPar where
  θ := π.θ - mA s ρ ^ 2
  r0 := π.r0
  a := π.a + π.κ / s - mA s ρ ^ 2 * (π.κ / s * ρ ^ 2)
  κ := mA s ρ ^ 2 * (π.κ / s * ρ ^ 2)
  τ := mA s ρ * (π.κ / s * ρ ^ 2)
  lam := bσ K b s m π.lam ^ 2 * √(m : ℝ)

section Coord
variable {K b m : ℕ} (s t : ℕ) (π : RPar)

/-- The label coordinate `o = θ + r₀ξ + (a+κ/s)u`. -/
noncomputable def mO (s : ℕ) (π : RPar) (g : Option (Option (Fin m)) → ℝ) : ℝ :=
  π.θ + π.r0 * g (some none) + (π.a + π.κ / s) * g none

/-- The main feature divided by `A`: `1 + (κ/s)ρ²u`. -/
noncomputable def mX (s : ℕ) (π : RPar) (ρ : ℝ) (g : Option (Option (Fin m)) → ℝ) : ℝ := 1 + π.κ / s * ρ ^ 2 * g none

/-- The other features, `σh_j`. -/
noncomputable def mH (K b s : ℕ) (π : RPar) (g : Option (Option (Fin m)) → ℝ) (j : Fin m) : ℝ :=
  bσ K b s m π.lam * g (some (some j))

variable {s} {π}

lemma mpoint_ratio (hs : s ≠ 0) (hκ : π.κ ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (mpar K b s m π ρ).κ / (mpar K b s m π ρ).τ = mA s ρ := by
  have a0 := (mA_pos s hρ).ne'
  have s0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  simp only [mpar]
  field_simp

lemma mpoint_y (hs : s ≠ 0) (hκ : π.κ ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) (g : Option (Option (Fin m)) → ℝ) :
    (rpoint (mpar K b s m π ρ) m g).1 = mO s π g := by
  show (mpar K b s m π ρ).θ + ((mpar K b s m π ρ).κ / (mpar K b s m π ρ).τ) ^ 2 + _ + _ = _
  rw [mpoint_ratio hs hκ hρ]
  simp only [mpar, mO]
  ring

lemma mpoint_none (hs : s ≠ 0) (hκ : π.κ ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) (g : Option (Option (Fin m)) → ℝ) :
    (rpoint (mpar K b s m π ρ) m g).2 none = mA s ρ * mX s π ρ g := by
  show (mpar K b s m π ρ).κ / (mpar K b s m π ρ).τ + _ = _
  rw [mpoint_ratio hs hκ hρ]
  simp only [mpar, mX]
  ring

lemma mpoint_some (hlam : 0 ≤ π.lam) (ρ : ℝ) (g : Option (Option (Fin m)) → ℝ) (j : Fin m) :
    (rpoint (mpar K b s m π ρ) m g).2 (some j) = mH K b s π g j := by
  have hm' : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast j.pos)
  show √(bσ K b s m π.lam ^ 2 * √(m : ℝ) / √(m : ℝ)) * _ = _
  rw [mul_div_cancel_right₀ _ hm'.ne', Real.sqrt_sq (bσ_nonneg s m hlam)]
  rfl

variable (s) (π)

/-- The state of fold `k` after `n` steps: `none` is the correction of the main feature, `some j`
the dual variable of feature `j`. -/
noncomputable def mN (ρ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : ℕ → Option (Fin m) → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i => match i with
    | none => mN ρ ω k n none - (t : ℝ)⁻¹ * (ρ ^ 2 * av K b k (fun a => mX s π ρ (ω a) ^ 2) * ((n : ℝ) / t + ρ ^ 2 * mN ρ ω k n none) ^ s
        + ρ ^ 4 * ∑ j, av K b k (fun a => mX s π ρ (ω a) * mH K b s π (ω a) j) * mN ρ ω k n (some j) ^ s
        - av K b k (fun a => π.κ / s * ω a none + ρ ^ 4 * (mO s π (ω a) * mX s π ρ (ω a))))
    | some j => mN ρ ω k n (some j) - (t : ℝ)⁻¹
        * (ρ ^ 4 * av K b k (fun a => mX s π ρ (ω a) * mH K b s π (ω a) j) * ((n : ℝ) / t + ρ ^ 2 * mN ρ ω k n none) ^ s
        + ρ ^ 6 * ∑ j', av K b k (fun a => mH K b s π (ω a) j * mH K b s π (ω a) j') * mN ρ ω k n (some j') ^ s
        - av K b k (fun a => (1 + ρ ^ 6 * mO s π (ω a)) * mH K b s π (ω a) j))

variable {s} {π}

theorem mdU_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hs : s ≠ 0) (hκ : π.κ ≠ 0) (hlam : 0 ≤ π.lam) {ρ : ℝ} (hρ : ρ ≠ 0)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) (n : ℕ) :
    mdU s t (ρ ^ 3) (trainSet (fun q => rpoint (mpar K b s m π ρ) m (ω q)) k) n none
        = mA s ρ * ((n : ℝ) / t + ρ ^ 2 * mN s t π ρ ω k n none) ∧
      ∀ j, mdU s t (ρ ^ 3) (trainSet (fun q => rpoint (mpar K b s m π ρ) m (ω q)) k) n (some j) = mN s t π ρ ω k n (some j) := by
  have hA := mA_pow s hρ
  set A := mA s ρ with hAdef
  set S := trainSet (fun q => rpoint (mpar K b s m π ρ) m (ω q)) k with hS
  have G : ∀ i j, gramS S i j = av K b k fun a => (rpoint (mpar K b s m π ρ) m (ω a)).2 i
      * (rpoint (mpar K b s m π ρ) m (ω a)).2 j := fun i j => by
    simp only [hS, gramS, Matrix.of_apply, sq_sum_trainSet, card_trainSet', av]
  have G00 : gramS S none none = A ^ 2 * av K b k fun a => mX s π ρ (ω a) ^ 2 := by
    rw [G, ← av_mul]
    congr 1; funext a
    rw [mpoint_none hs hκ hρ]; ring
  have G01 : ∀ j, gramS S none (some j) = A * av K b k fun a => mX s π ρ (ω a) * mH K b s π (ω a) j := fun j => by
    rw [G, ← av_mul]
    congr 1; funext a
    rw [mpoint_none hs hκ hρ, mpoint_some hlam]; ring
  have G10 : ∀ j, gramS S (some j) none = A * av K b k fun a => mX s π ρ (ω a) * mH K b s π (ω a) j := fun j => by
    rw [G, ← av_mul]
    congr 1; funext a
    rw [mpoint_none hs hκ hρ, mpoint_some hlam]; ring
  have G11 : ∀ j j', gramS S (some j) (some j') = av K b k fun a => mH K b s π (ω a) j * mH K b s π (ω a) j' := fun j j' => by
    rw [G]
    congr 1; funext a
    rw [mpoint_some hlam, mpoint_some hlam]
  have M : ∀ i, mS (ρ ^ 3) S i = av K b k fun a => (1 + (ρ ^ 3) ^ 2 * (rpoint (mpar K b s m π ρ) m (ω a)).1)
      * (rpoint (mpar K b s m π ρ) m (ω a)).2 i := fun i => by
    simp only [hS, mS, sq_sum_trainSet, card_trainSet', av]
  have M0 : mS (ρ ^ 3) S none = A * (1 + ρ ^ 2 * av K b k fun a => π.κ / s * ω a none
      + ρ ^ 4 * (mO s π (ω a) * mX s π ρ (ω a))) := by
    rw [M, ← av_one_add hK hb, ← av_mul]
    congr 1; funext a
    rw [mpoint_none hs hκ hρ, mpoint_y hs hκ hρ]
    simp only [mX]; ring
  have M1 : ∀ j, mS (ρ ^ 3) S (some j) = av K b k fun a => (1 + ρ ^ 6 * mO s π (ω a)) * mH K b s π (ω a) j := fun j => by
    rw [M]
    congr 1; funext a
    rw [mpoint_some hlam, mpoint_y hs hκ hρ]; ring
  induction n with
  | zero => exact ⟨by simp [mdU, mN], fun j => by simp [mdU, mN]⟩
  | succ n ih =>
    obtain ⟨i0, i1⟩ := ih
    constructor
    · simp only [mdU, mN]
      rw [Fintype.sum_option, i0, G00, M0]
      simp only [i1, G01]
      have e : ∑ j, A * av K b k (fun a => mX s π ρ (ω a) * mH K b s π (ω a) j) * mN s t π ρ ω k n (some j) ^ s
          = A * ∑ j, av K b k (fun a => mX s π ρ (ω a) * mH K b s π (ω a) j) * mN s t π ρ ω k n (some j) ^ s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, mul_pow A]
      push_cast
      linear_combination (-((t : ℝ)⁻¹ * ρ ^ 4 * av K b k (fun a => mX s π ρ (ω a) ^ 2)
        * ((n : ℝ) / t + ρ ^ 2 * mN s t π ρ ω k n none) ^ s * A)) * hA
    · intro j
      simp only [mdU, mN]
      rw [Fintype.sum_option, i0, i1, G10, M1]
      simp only [i1, G11]
      rw [mul_pow A]
      linear_combination (-((t : ℝ)⁻¹ * ρ ^ 4 * av K b k (fun a => mX s π ρ (ω a) * mH K b s π (ω a) j)
        * ((n : ℝ) / t + ρ ^ 2 * mN s t π ρ ω k n none) ^ s)) * hA

variable (s) (π)

/-- The residual plus `ρ^{-2}`. -/
noncomputable def mR (K b : ℕ) (ρ : ℝ) (N : Option (Fin m) → ℝ) (g : Option (Option (Fin m)) → ℝ) : ℝ :=
  mO s π g - (π.κ / s * g none * (1 + ρ ^ 2 * N none) ^ s + N none * ∑ i ∈ Finset.range s, (1 + ρ ^ 2 * N none) ^ i)
    - ∑ j, mH K b s π g j * N (some j) ^ s

/-- From the residual to the loss. -/
noncomputable def mL (ρ x : ℝ) : ℝ := (1 - ρ ^ 4) * x + ρ ^ 6 * x ^ 2 / 2

/-- The common constant. -/
noncomputable def mc (ρ : ℝ) : ℝ := 1 / (2 * (ρ ^ 3) ^ 2) - (ρ ^ 2)⁻¹ + ρ ^ 2 / 2

variable {s} {π}

lemma m_res (hs : s ≠ 0) (hκ : π.κ ≠ 0) (hlam : 0 ≤ π.lam) {ρ : ℝ} (hρ : ρ ≠ 0) (N : Option (Fin m) → ℝ)
    {V : Option (Fin m) → ℝ} (V0 : V none = (mA s ρ * (1 + ρ ^ 2 * N none)) ^ s) (V1 : ∀ j, V (some j) = N (some j) ^ s)
    (g : Option (Option (Fin m)) → ℝ) : resV V (rpoint (mpar K b s m π ρ) m g) = mR s π K b ρ N g - (ρ ^ 2)⁻¹ := by
  have hA := mA_pow s hρ
  have r2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hA' : mA s ρ ^ s * mA s ρ = (ρ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hA
  unfold resV mR
  rw [Fintype.sum_option, V0, mpoint_none hs hκ hρ, mpoint_y hs hκ hρ]
  simp only [V1, mpoint_some hlam]
  have gs := mul_geom_sum (1 + ρ ^ 2 * N none) s
  rw [add_sub_cancel_left] at gs
  rw [mul_pow (mA s ρ)]
  have e : mA s ρ * mX s π ρ g * (mA s ρ ^ s * (1 + ρ ^ 2 * N none) ^ s)
      = (ρ ^ 2)⁻¹ * (mX s π ρ g * (1 + ρ ^ 2 * N none) ^ s) := by rw [← hA']; ring
  have e2 : (ρ ^ 2)⁻¹ * (mX s π ρ g * (1 + ρ ^ 2 * N none) ^ s) = (ρ ^ 2)⁻¹
      + (π.κ / s * g none * (1 + ρ ^ 2 * N none) ^ s + N none * ∑ i ∈ Finset.range s, (1 + ρ ^ 2 * N none) ^ i) := by
    rw [inv_mul_eq_iff_eq_mul₀ r2, mul_add, mul_inv_cancel₀ r2]
    simp only [mX]
    linear_combination -gs
  rw [e, e2]
  ring

theorem md_point (hK : 2 ≤ K) (hb : 1 ≤ b) (hs : s ≠ 0) (hκ : π.κ ≠ 0) (hlam : 0 ≤ π.lam) (ht : 1 ≤ t) {l h : ℝ} (hl : 0 < l)
    (hl2 : (h * t * √l) ^ s * √l = 1) {ρ : ℝ} (hρ : ρ ≠ 0) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K)
    (g : Option (Option (Fin m)) → ℝ) :
    mdRule _ s h t ((trainSet (fun q => rpoint (mpar K b s m π ρ) m (ω q)) k).map (sc l (ρ ^ 3)))
        (sc l (ρ ^ 3) (rpoint (mpar K b s m π ρ) m g))
      = mc ρ + mL ρ (mR s π K b ρ (mN s t π ρ ω k t) g) := by
  have t0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  obtain ⟨u0, u1⟩ := mdU_eq t hK hb hs hκ hlam hρ ω k t
  rw [div_self t0] at u0
  rw [md_loss hl (pow_ne_zero 3 hρ) ht hl2]
  unfold losV
  rw [m_res hs hκ hlam hρ (mN s t π ρ ω k t) (V := fun j =>
    mdU s t (ρ ^ 3) (trainSet (fun q => rpoint (mpar K b s m π ρ) m (ω q)) k) t j ^ s) (by simp only [u0])
    (fun j => by simp only [u1]) g]
  unfold mc mL
  field_simp
  ring

variable (s) (π)

/-- Mean of the residual at a new point. -/
noncomputable def mAl (ρ : ℝ) (N : Option (Fin m) → ℝ) : ℝ :=
  π.θ - N none * ∑ i ∈ Finset.range s, (1 + ρ ^ 2 * N none) ^ i

/-- Coefficient of `u` in the residual at a new point. -/
noncomputable def mBe (ρ : ℝ) (N : Option (Fin m) → ℝ) : ℝ := π.a + π.κ / s - π.κ / s * (1 + ρ ^ 2 * N none) ^ s

/-- Expected loss at a new point minus the common constant. -/
noncomputable def mE (K b : ℕ) (ρ : ℝ) (N : Option (Fin m) → ℝ) : ℝ :=
  (1 - ρ ^ 4) * mAl s π ρ N + ρ ^ 6 * (mAl s π ρ N ^ 2 + (mBe s π ρ N ^ 2 + (π.r0 ^ 2
    + ∑ j, (bσ K b s m π.lam * N (some j) ^ s) ^ 2))) / 2

/-- The residual as a linear form in standard normal coordinates. -/
noncomputable def mCo (K b : ℕ) (ρ : ℝ) (N : Option (Fin m) → ℝ) : Option (Option (Fin m)) → ℝ
  | none => mBe s π ρ N
  | some none => π.r0
  | some (some j) => -(bσ K b s m π.lam * N (some j) ^ s)

lemma mR_lin (ρ : ℝ) (N : Option (Fin m) → ℝ) (g : Option (Option (Fin m)) → ℝ) :
    mR s π K b ρ N g = mAl s π ρ N + ∑ c, mCo s π K b ρ N c * g c := by
  have e : ∑ j, mCo s π K b ρ N (some (some j)) * g (some (some j)) = -∑ j, mH K b s π g j * N (some j) ^ s := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [mCo, mH]; ring
  rw [Fintype.sum_option, Fintype.sum_option, e]
  simp only [mR, mCo, mAl, mBe, mO]
  ring

lemma mR_int (ρ : ℝ) (N : Option (Fin m) → ℝ) :
    Integrable (fun g => mL ρ (mR s π K b ρ N g)) (stdG (Option (Option (Fin m)))) ∧
      ∫ g, mL ρ (mR s π K b ρ N g) ∂stdG (Option (Option (Fin m))) = mE s π K b ρ N := by
  simp only [mR_lin, mL]
  have m1 := stdG_lin_memLp (mAl s π ρ N) (mCo s π K b ρ N)
  have i1 : Integrable (fun g : Option (Option (Fin m)) → ℝ => (1 - ρ ^ 4) * (mAl s π ρ N + ∑ c, mCo s π K b ρ N c * g c))
    (stdG (Option (Option (Fin m)))) := (m1.integrable one_le_two).const_mul _
  have i2 : Integrable (fun g : Option (Option (Fin m)) → ℝ => ρ ^ 6 * (mAl s π ρ N + ∑ c, mCo s π K b ρ N c * g c) ^ 2 / 2)
    (stdG (Option (Option (Fin m)))) := (m1.integrable_sq.const_mul _).div_const 2
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, stdG_lin, integral_div, integral_const_mul, stdG_lin_sq, Fintype.sum_option,
    Fintype.sum_option]
  simp only [mE, mCo, neg_sq]

section T
variable (K b)

lemma tame_mO (a : Pt K b) : Tame fun (_ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mO s π (ω a) :=
  ((Tame.const π.θ).add ((Tame.coord a (some none)).const_mul π.r0)).add ((Tame.coord a none).const_mul (π.a + π.κ / s))

lemma tame_mX (a : Pt K b) : Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mX s π ρ (ω a) :=
  (Tame.const 1).add ((Tame.eps.sq.const_mul (π.κ / s)).mul (Tame.coord a none))

lemma tame_mH (a : Pt K b) (j : Fin m) :
    Tame fun (_ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mH K b s π (ω a) j :=
  (Tame.coord a (some (some j))).const_mul _

end T

lemma tame_mN (k : Fin K) (n : ℕ) (i : Option (Fin m)) :
    Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mN s t π ρ ω k n i := by
  induction n generalizing i with
  | zero => exact Tame.const 0
  | succ n ih =>
    have y : Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => ((n : ℝ) / t + ρ ^ 2 * mN s t π ρ ω k n none) ^ s :=
      ((Tame.const _).add (Tame.eps.sq.mul (ih none))).pow s
    cases i with
    | none =>
      exact (ih none).sub ((((((Tame.eps.pow 2).mul (Tame.av (fun a => (tame_mX K b s π a).pow 2) k)).mul y).add
        ((Tame.eps.pow 4).mul (Tame.sum Finset.univ fun j =>
          (Tame.av (fun a => (tame_mX K b s π a).mul (tame_mH K b s π a j)) k).mul ((ih (some j)).pow s)))).sub
        (Tame.av (fun a => ((Tame.coord a none).const_mul (π.κ / s)).add ((Tame.eps.pow 4).mul
          ((tame_mO K b s π a).mul (tame_mX K b s π a)))) k)).const_mul _)
    | some j =>
      exact (ih (some j)).sub ((((((Tame.eps.pow 4).mul
          (Tame.av (fun a => (tame_mX K b s π a).mul (tame_mH K b s π a j)) k)).mul y).add
        ((Tame.eps.pow 6).mul (Tame.sum Finset.univ fun j' =>
          (Tame.av (fun a => (tame_mH K b s π a j).mul (tame_mH K b s π a j')) k).mul ((ih (some j')).pow s)))).sub
        (Tame.av (fun a => ((Tame.const 1).add ((Tame.eps.pow 6).mul (tame_mO K b s π a))).mul (tame_mH K b s π a j)) k)).const_mul _)

/-- The loss table minus the common constant. -/
noncomputable def mT (ρ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : ℝ :=
  mL ρ (mR s π K b ρ (mN s t π ρ ω p.1 t) (ω p))

/-- The fold risk minus the common constant. -/
noncomputable def mRk (ρ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : ℝ :=
  mE s π K b ρ (mN s t π ρ ω k t)

variable {s} {π}

lemma mN_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) (n : ℕ) :
    mN s t π 0 ω k n none = (n : ℝ) / t * (π.κ / s * av K b k fun a => ω a none) ∧
      ∀ j, mN s t π 0 ω k n (some j) = (n : ℝ) / t * (bσ K b s m π.lam * av K b k fun a => ω a (some (some j))) := by
  induction n with
  | zero => simp [mN]
  | succ n ih =>
    constructor
    · simp only [mN]
      rw [ih.1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, zero_sub, av_mul]
      push_cast; ring
    · intro j
      simp only [mN]
      rw [ih.2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, zero_sub, one_mul, mH, av_mul]
      push_cast; ring

theorem mirror_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hs : Odd s) (hlam : 0 ≤ π.lam) (ht : 1 ≤ t) :
    NearId (K := K) (b := b) (m := m) s π (mT s t π) (mRk s t π) := by
  have s0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  have t0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have y : ∀ k : Fin K, Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => 1 + ρ ^ 2 * mN s t π ρ ω k t none := fun k =>
    (Tame.const 1).add (Tame.eps.sq.mul (tame_mN s t π k t none))
  have al : ∀ k : Fin K, Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mAl s π ρ (mN s t π ρ ω k t) := fun k =>
    (Tame.const π.θ).sub ((tame_mN s t π k t none).mul (Tame.sum _ fun i => (y k).pow i))
  have be : ∀ k : Fin K, Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mBe s π ρ (mN s t π ρ ω k t) := fun k =>
    (Tame.const (π.a + π.κ / s)).sub (((y k).pow s).const_mul _)
  refine ⟨fun p => ?_, fun k => ?_, fun ω p => ?_, fun ω k => ?_⟩
  · have r : Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mR s π K b ρ (mN s t π ρ ω p.1 t) (ω p) :=
      ((tame_mO K b s π p).sub (((((Tame.coord p none).const_mul (π.κ / s)).mul ((y p.1).pow s))).add
        ((tame_mN s t π p.1 t none).mul (Tame.sum _ fun i => (y p.1).pow i)))).sub
        (Tame.sum Finset.univ fun j => (tame_mH K b s π p j).mul ((tame_mN s t π p.1 t (some j)).pow s))
    exact (((Tame.const 1).sub (Tame.eps.pow 4)).mul r).add (((Tame.eps.pow 6).mul (r.pow 2)).div_const 2)
  · exact (((Tame.const 1).sub (Tame.eps.pow 4)).mul (al k)).add (((Tame.eps.pow 6).mul (((al k).pow 2).add
      (((be k).pow 2).add ((Tame.const (π.r0 ^ 2)).add (Tame.sum Finset.univ fun j =>
        (((tame_mN s t π k t (some j)).pow s).const_mul _).pow 2))))).div_const 2)
  · obtain ⟨n0, n1⟩ := mN_zero (s := s) t (π := π) ω p.1 t
    rw [div_self t0, one_mul] at n0
    simp only [div_self t0, one_mul] at n1
    unfold mT mL mR idTab rbase kernX
    simp only [n0, n1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, sub_zero, one_mul, one_pow,
      zero_div, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e : ∀ j : Fin m, π.lam * ((√(m : ℝ))⁻¹ * brV K b s (fun q => ω q (some (some j))) p)
        = -(mH K b s π (ω p) j * (bσ K b s m π.lam * av K b p.1 fun a => ω a (some (some j))) ^ s) := fun j => by
      rw [← bridge_col hK hb hs m hlam, hs.neg_pow, mul_div_assoc]
      unfold mH av; ring
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib]
    unfold mO av
    field_simp
    ring
  · obtain ⟨n0, -⟩ := mN_zero (s := s) t (π := π) ω k t
    rw [div_self t0, one_mul] at n0
    unfold mRk mE mAl idRk
    simp only [n0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, sub_zero, one_mul, one_pow,
      zero_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    unfold av
    field_simp

theorem mirror_repr (hK : 2 ≤ K) (hb : 1 ≤ b) (hs : s ≠ 0) (hκ : π.κ ≠ 0) (hlam : 0 ≤ π.lam) (ht : 1 ≤ t) {l h : ℝ} (hl : 0 < l)
    (hl2 : (h * t * √l) ^ s * √l = 1) {ρ : ℝ} (hρ : ρ ≠ 0) :
    Repr (K := K) (b := b) (mdRule (Option (Fin m)) s h t) (spop l (ρ ^ 3) (mpar K b s m π ρ) m)
      (sqPt (mpar K b s m π ρ) m l (ρ ^ 3)) (mc ρ) (mT s t π ρ) (mRk s t π ρ) where
  prob := inferInstance
  meas := measurable_md_table s h t
  measΦ := measurable_sqPt _ m l _
  law := sampleLaw_spop _ m l _
  table ω p := by
    unfold lossTable sqPt
    rw [trainSet_comp (sc l (ρ ^ 3)) (fun q => rpoint (mpar K b s m π ρ) m (ω q)) p.1,
      md_point t hK hb hs hκ hlam ht hl hl2 hρ ω p.1 (ω p)]
    rfl
  fold ω k := by
    unfold foldRisk sqPt spop rpop
    rw [trainSet_comp (sc l (ρ ^ 3)) (fun q => rpoint (mpar K b s m π ρ) m (ω q)) k,
      Measure.map_map (measurable_sc l _) (measurable_rpoint _ m),
      integral_map ((measurable_sc l _).comp (measurable_rpoint _ m)).aemeasurable (measurable_mdRule s h t _).aestronglyMeasurable]
    simp only [Function.comp, md_point t hK hb hs hκ hlam ht hl hl2 hρ ω k]
    obtain ⟨i1, i2⟩ := mR_int (K := K) (b := b) s π ρ (mN s t π ρ ω k t)
    rw [integral_add (integrable_const _) i1, i2, integral_const]
    simp only [probReal_univ, one_smul]
    rfl

end Coord

end PriceOfTable
