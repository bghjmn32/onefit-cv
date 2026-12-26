import CVNet.Reading.HistoryPasses
import CVNet.Reading.HistoryGD
import CVNet.Reading.HistoryRefit
import CVNet.Reading.RademacherCorollaries
/-! # Explicit formulas checked against the definitions -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ} (S : LSpec Z Θ E K b)

example (k : Fin K) (D : Finset (Pt K b)) (s : Pt K b) : s ∈ GDSpec.trainPts k D ↔ s.1 ≠ k ∧ s ∉ D := by
  simp [GDSpec.trainPts]

-- `|S_k| = L = (K-1) b`
example (k : Fin K) : (GDSpec.trainPts (b := b) k ∅).card = (K - 1) * b := by
  have h : GDSpec.trainPts (b := b) k ∅ = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext s; simp [GDSpec.trainPts]
  rw [h, card_product, card_erase_of_mem (mem_univ k), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]

example (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : S.theta x k D 0 = S.init k := S.theta_zero x k D

-- `θ̃_t^D = ∑_{τ=0}^t γ_{t,τ} θ_τ^D`
example (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.query x k D t = ∑ τ ∈ range (t + 1), S.γ t τ • S.theta x k D τ := rfl

-- `θ_{t+1}^D = ∑_{τ=0}^t α_{t,τ} θ_τ^D - ∑_{τ=0}^t (β_{t,τ}/L) ∑_{s∈S_k∖D} ω_{τ,s} ∇_θΨ(θ̃_τ^D; Z_s)`
example (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.theta x k D (t + 1) = ∑ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ
      - ∑ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
          S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ) := S.theta_succ x k D t

example {t : ℕ} {z : Z} {ψ : E → ℝ} (hψ : Differentiable ℝ ψ) (h : S.grad t z = gradient ψ) (θ : Θ) :
    S.pgrad t z θ = gradient (fun θ => ψ (S.read z θ)) θ := S.pgrad_eq_gradient hψ h θ

example (t : ℕ) (z : Z) (θ ϑ : Θ) : S.hess t z θ ϑ = fderiv ℝ (S.pgrad t z) θ ϑ := rfl

-- `D̃_{j,0} = 0`
example (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) : S.tan x k R j 0 = 0 := S.tan_zero x k R j

-- `D̃_{j,t+1} = ∑_{r≤t} α_{t,r} D̃_{j,r} - ∑_{r≤t} (β_{t,r}/L) [ω_{r,j} ∇_θΨ(θ̃_r; Z_j) + ∑_{s∈S_k∖R} ω_{r,s} H(θ̃_r; Z_s)[∑_{u≤r} γ_{r,u} D̃_{j,u}]]`
example (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    S.tan x k R j (t + 1) = ∑ r ∈ range (t + 1), S.α t r • S.tan x k R j r
      - ∑ r ∈ range (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
          (S.wt k r j • S.pgrad r (x j) (S.query x k ∅ r)
            + ∑ s ∈ GDSpec.trainPts k R, S.wt k r s •
                S.hess r (x s) (S.query x k ∅ r) (∑ u ∈ range (r + 1), S.γ r u • S.tan x k R j u)) :=
  S.tan_succ x k R j t

-- `R_{k,l} = A_l`
example (a : Fin K → Finset (Fin b)) (l : Fin K) (p : Pt K b) : p ∈ LSpec.exc a l ↔ p.1 = l ∧ p.2 ∈ a l := by
  simp [LSpec.exc]

example (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {k l : Fin K} (hkl : k ≠ l) (i j : Fin b) :
    S.dfold T x a (k, i) (l, j)
      = inner ℝ (gradient (S.loss (x (k, i))) (S.theta x k ∅ T)) (S.tan x k (LSpec.exc a l) (l, j) T) :=
  S.dfold_eq_inner T x a hkl i j

-- `e(θ; z)`
example (z : Z) (θ : Θ) : S.loss z θ = S.score z (S.read z θ) := rfl

-- `Δ̇_ij = Δ̃_ij - (b-1)⁻¹ ∑_{u∈I_k∖i} Δ̃_uj`
example (D : Pt K b → Pt K b → ℝ) (k : Fin K) (i : Fin b) (q : Pt K b) :
    center D (k, i) q = D (k, i) q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), D (k, u) q) / ((b : ℝ) - 1) := rfl

end

section
variable {κ : Const} (I : LInst.{u} κ)

example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) :
    I.Chat h a x = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * I.n) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
      ∑ i ∈ a k, ∑ j ∈ a l, center (I.S.dfold κ.T x a) (k, i) (l, j) * center (I.S.dfold κ.T x a) (l, j) (k, i) := rfl

example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) :
    I.ChatRad h a ξ x = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * I.n) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
      ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
        * (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i)) := rfl

example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : Pt κ.K I.b → I.Z) :
    I.ChatXi h a e x = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * I.n) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
      ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
        * (∑ j ∈ a l, sg (e k (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i)) := rfl

example (x : Pt κ.K I.b → I.Z) (k : Fin κ.K) (D : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    I.cv.φ x k D ζ = I.S.loss ζ (I.S.theta x k D κ.T) := rfl

example (x : Pt κ.K I.b → I.Z) :
    I.cv.Rhat x = (∑ p : Pt κ.K I.b, I.S.loss (x p) (I.S.theta x p.1 ∅ κ.T)) / I.n := rfl
example (x : Pt κ.K I.b → I.Z) :
    I.cv.Rbar I.P x = (∑ k : Fin κ.K, ∫ ζ, I.S.loss ζ (I.S.theta x k ∅ κ.T) ∂I.P) / κ.K := rfl

example (x : Pt κ.K I.b → I.Z) :
    I.cv.Dhat x = (∑ k : Fin κ.K, ∑ i : Fin I.b, (I.S.loss (x (k, i)) (I.S.theta x k ∅ κ.T)
        - (∑ u : Fin I.b, I.S.loss (x (k, u)) (I.S.theta x k ∅ κ.T)) / I.b) ^ 2) / ((κ.K : ℝ) * ((I.b : ℝ) - 1)) := by
  show (∑ k : Fin κ.K, (∑ i : Fin I.b, (I.S.loss (x (k, i)) (I.S.theta x k ∅ κ.T)
        - (∑ u : Fin I.b, I.S.loss (x (k, u)) (I.S.theta x k ∅ κ.T)) / I.b) ^ 2) / ((I.b : ℝ) - 1)) / κ.K = _
  rw [← sum_div, div_div, mul_comm ((I.b : ℝ) - 1)]

example (x : Pt κ.K I.b → I.Z) (p : Pt κ.K I.b) :
    I.cv.J I.P x p ∅ = I.S.loss (x p) (I.S.theta x p.1 ∅ κ.T) - ∫ ζ, I.S.loss ζ (I.S.theta x p.1 ∅ κ.T) ∂I.P := rfl

-- `D_n = n⁻¹ ∑_i E J_i²`
example : I.cv.Dn I.P = (∑ p : Pt κ.K I.b, ∫ x, I.cv.J I.P x p ∅ ^ 2 ∂I.law) / I.n := by
  have h1 : ∀ p : Pt κ.K I.b, ∫ x, I.cv.J I.P x p ∅ ^ 2 ∂I.law = ∫ x, I.cv.condVar I.P x p.1 ∅ ∂I.law := fun p =>
    I.cv.integral_J_sq I.P (fun _ _ _ ζ => I.hyp.score_bdd ζ _) p ∅
  have hb : (I.b : ℝ) ≠ 0 := by have h2 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
                                linarith
  have hK : (κ.K : ℝ) ≠ 0 := by have h2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
                                linarith
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  show (∑ k : Fin κ.K, ∫ x, I.cv.condVar I.P x k ∅ ∂I.law) / κ.K = _ / ((κ.K : ℝ) * I.b)
  field_simp

example : I.cv.Cn I.P = (∑ p : Pt κ.K I.b, ∑ q : Pt κ.K I.b, if p.1 = q.1 then 0 else
      ∫ x, I.cv.J I.P x p ∅ * I.cv.J I.P x q ∅ ∂I.law) / I.n := by
  refine (I.cv.Cn_eq I.P fun _ _ _ ζ => I.hyp.score_bdd ζ _).trans ?_
  show _ / ((κ.K : ℝ) * I.b) = _ / ((κ.K : ℝ) * I.b)
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact (I.cv.integral_J_mul_diff I.P (fun _ _ _ ζ => I.hyp.score_bdd ζ _) h).symm

-- `s_n² = n E(R̂ - R̄)² = D_n + C_n`
example : I.cv.s2 I.P = I.n * ∫ x, (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2 ∂I.law := rfl
example : I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P := ((multistep_history.{u} κ).1 I).1

example : I.cv.Cn I.P = ∫ x, (∑ p : Pt κ.K I.b, ∑ q : Pt κ.K I.b, if p.1 = q.1 then 0 else
      (if p.1 = q.1 then 0 else I.cv.J I.P x p ∅ - I.cv.J I.P x p (insert q ∅))
        * (if q.1 = p.1 then 0 else I.cv.J I.P x q ∅ - I.cv.J I.P x q (insert p ∅))) / I.n ∂I.law := rfl

example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) : a ∈ srcs κ.K I.b h ↔ ∀ k, (a k).card = h := dsg_mem_srcs
example (h : ℕ) : (srcs κ.K I.b h).card = I.b.choose h ^ κ.K := dsg_card_srcs κ.K I.b h
example (h : ℕ) (f : (Fin κ.K → Finset (Fin I.b)) → ℝ) :
    srcMean h f = (∑ a ∈ srcs κ.K I.b h, f a) / (srcs κ.K I.b h).card := rfl

example (f : (Pt κ.K I.b → Bool) → ℝ) : signMean f = (∑ ξ, f ξ) / Fintype.card (Pt κ.K I.b → Bool) := by
  unfold signMean
  congr 1
  simp
example (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) {ξ ξ' : Pt κ.K I.b → Bool} (x : Pt κ.K I.b → I.Z)
    (hξ : ∀ l, ∀ j ∈ a l, ξ (l, j) = ξ' (l, j)) : I.ChatRad h a ξ x = I.ChatRad h a ξ' x := I.ChatRad_congr h a x hξ

example (f : PairSigns κ.K I.b → ℝ) : pairSignMean f = (∑ e, f e) / Fintype.card (PairSigns κ.K I.b) := by
  unfold pairSignMean
  congr 1
  simp [PairSigns, Fintype.card_bool, ← pow_mul, mul_comm]
example (e : Bool) : sg e = 1 ∨ sg e = -1 := by cases e <;> simp [sg]

end

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ} (S : GDSpec Z Θ E K b)

example (ϱ : ℝ) (hk : ∀ t, S.keep t = 1) (hm : ∀ t, S.mom t = ϱ) (hl : ∀ t, S.lr t = 1) (he : ∀ t, S.ext t = 0) {t τ : ℕ}
    (h : τ ≤ t) : S.toL.α t τ = (if τ = t then 1 else 0) ∧ S.toL.γ t τ = (if τ = t then 1 else 0) ∧
      S.toL.β t τ = ϱ ^ (t - τ) := by
  refine ⟨?_, rfl, ?_⟩
  · show (if τ = t then S.keep t else 0) = _
    rw [hk]
  · show S.lr t * momProd S.mom t τ + (if τ = t then S.ext t else 0) = _
    unfold momProd
    simp only [hl, he, hm, one_mul, ite_self, add_zero, prod_const, Nat.card_Ico]
    congr 1
    omega

example (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : S.toL.theta x k D t = S.par x k D t :=
  S.toL_theta x k D t

end

end CVNet
