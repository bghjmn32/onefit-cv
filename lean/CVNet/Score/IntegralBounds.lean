import CVNet.Score.NewPoint
/-! # Bookkeeping for upper bounds of integrals over a new point -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

namespace ScoreAux
variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {f g : Z → ℝ} {a b : ℝ}

/-- `f` has moments of all orders and its integral is at most `a`. -/
def IB (P : Measure Z) (f : Z → ℝ) (a : ℝ) : Prop := AM P f ∧ ∫ z, f z ∂P ≤ a

theorem IB.add (hf : IB P f a) (hg : IB P g b) : IB P (fun z => f z + g z) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1.integrable hg.1.integrable]
  exact add_le_add hf.2 hg.2

theorem IB.const_mul (hf : IB P f a) {c : ℝ} (hc : 0 ≤ c) : IB P (fun z => c * f z) (c * a) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 hc

theorem IB.sum {ι : Type*} (s : Finset ι) {F : ι → Z → ℝ} {A : ι → ℝ} (h : ∀ i ∈ s, IB P (F i) (A i)) :
    IB P (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, A i) := by
  refine ⟨AM.sum s fun i hi => (h i hi).1, ?_⟩
  rw [integral_finsetSum s fun i hi => (h i hi).1.integrable]
  exact Finset.sum_le_sum fun i hi => (h i hi).2

theorem IB.mono (hg : IB P g b) (hf : AM P f) (h : ∀ z, f z ≤ g z) (hab : b ≤ a) : IB P f a :=
  ⟨hf, (integral_mono hf.integrable hg.1.integrable h).trans (hg.2.trans hab)⟩

theorem IB.of_cs (hf : AM P f) (hg : AM P g) (h : √(∫ z, g z ^ 2 ∂P) ≤ b) :
    IB P (fun z => f z * g z) (√(∫ z, f z ^ 2 ∂P) * b) :=
  ⟨hf.mul hg, (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    ((cs hf hg).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))))⟩

end ScoreAux

namespace Inst
variable (I : Inst.{u} κ) {W : I.Z → ℝ}

theorem ib1 (hW : AM I.P W) (ϑ : I.Θ) :
    IB I.P (fun ζ => W ζ * ‖I.S.read ζ ϑ‖) (√(∫ ζ, W ζ ^ 2 ∂I.P) * (κ.K3 * ‖ϑ‖)) :=
  IB.of_cs hW (I.am_read ϑ) (I.sqrt_int1 ϑ)

theorem ib2 (hW : AM I.P W) (ϑ₁ ϑ₂ : I.Θ) :
    IB I.P (fun ζ => W ζ * (‖I.S.read ζ ϑ₁‖ * ‖I.S.read ζ ϑ₂‖))
      (√(∫ ζ, W ζ ^ 2 ∂I.P) * (κ.K3 * (‖ϑ₁‖ * ‖ϑ₂‖))) :=
  IB.of_cs hW ((I.am_read ϑ₁).mul (I.am_read ϑ₂)) (I.sqrt_int2 ϑ₁ ϑ₂)

theorem ib3 (hW : AM I.P W) (ϑ₁ ϑ₂ ϑ₃ : I.Θ) :
    IB I.P (fun ζ => W ζ * (‖I.S.read ζ ϑ₁‖ * (‖I.S.read ζ ϑ₂‖ * ‖I.S.read ζ ϑ₃‖)))
      (√(∫ ζ, W ζ ^ 2 ∂I.P) * (κ.K3 * (‖ϑ₁‖ * (‖ϑ₂‖ * ‖ϑ₃‖)))) :=
  IB.of_cs hW ((I.am_read ϑ₁).mul ((I.am_read ϑ₂).mul (I.am_read ϑ₃))) (I.sqrt_int3 ϑ₁ ϑ₂ ϑ₃)

theorem ibR (hW : AM I.P W) (a b e : I.Θ) :
    IB I.P (fun ζ => W ζ * ((‖I.S.read ζ a‖ + ‖I.S.read ζ b‖ + ‖I.S.read ζ e‖)
        * (‖I.S.read ζ e‖ + ‖I.S.read ζ a‖ * ‖I.S.read ζ b‖)))
      (√(∫ ζ, W ζ ^ 2 ∂I.P) * (κ.K3 * ((‖a‖ + ‖b‖ + ‖e‖) * (‖e‖ + ‖a‖ * ‖b‖)))) := by
  have h := ((((I.ib2 hW a e).add (I.ib3 hW a a b)).add (I.ib2 hW b e)).add
    ((I.ib3 hW b a b).add (I.ib2 hW e e))).add (I.ib3 hW e a b)
  refine h.mono ?_ (fun ζ => le_of_eq (by ring)) (le_of_eq (by ring))
  exact hW.mul ((((I.am_read a).add (I.am_read b)).add (I.am_read e)).mul
    ((I.am_read e).add ((I.am_read a).mul (I.am_read b))))

/-- `(∫ Qs² dP)^{1/2}`. -/
noncomputable def A2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : ℝ :=
  √(∫ ζ, I.Qs x k B ζ ^ 2 ∂I.P)
/-- `(∫ Qs⁴ dP)^{1/2}`. -/
noncomputable def A4 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : ℝ :=
  √(∫ ζ, (I.Qs x k B ζ ^ 2) ^ 2 ∂I.P)

theorem A2_nonneg (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : 0 ≤ I.A2 x k B := Real.sqrt_nonneg _
theorem A4_nonneg (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : 0 ≤ I.A4 x k B := Real.sqrt_nonneg _

theorem int_grp1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) {D ν : ℝ}
    (hD : ∀ c : Pt κ.K I.b → ℝ, ‖∑ r, c r • del r (I.θ x k κ.T) B‖ ≤ D * √(∑ r, c r ^ 2))
    (hν : ∀ r, ‖del r (I.θ x k κ.T) B‖ ≤ ν) (c : Pt κ.K I.b → ℝ) :
    ∫ ζ, |∑ r, c r * del r (I.ls x k ζ) B| ∂I.P
      ≤ I.A2 x k B * κ.K3 * (D + √I.n * ν ^ 2) * √(∑ r, c r ^ 2) := by
  have hW := I.am_Qs x k B
  have hA := I.A2_nonneg x k B
  have hK := κ.K3_nonneg
  have hm : AM I.P fun ζ => |∑ r, c r * del r (I.ls x k ζ) B| :=
    (AM.sum (F := fun r ζ => c r * del r (I.ls x k ζ) B) univ
      fun r _ => (I.am_del1 x k B r).const_mul (c r)).abs
  have h := (I.ib1 hW (∑ r, c r • del r (I.θ x k κ.T) B)).add
    (IB.sum (univ : Finset (Pt κ.K I.b)) (fun r _ =>
      (I.ib2 hW (del r (I.θ x k κ.T) B) (del r (I.θ x k κ.T) B)).const_mul (abs_nonneg (c r))))
  refine (h.mono hm (fun ζ => ?_) le_rfl).2.trans ?_
  · refine (I.ls_grp1' x k B ζ c).trans (le_of_eq ?_)
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by simp only [q1]; ring
  · have hs := sum_abs_le (univ : Finset (Pt κ.K I.b)) c (card_pt I).le
    have h1 : ∀ r, ‖del r (I.θ x k κ.T) B‖ * ‖del r (I.θ x k κ.T) B‖ ≤ ν ^ 2 := fun r => by
      rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hν r) 2
    calc I.A2 x k B * (κ.K3 * ‖∑ r, c r • del r (I.θ x k κ.T) B‖)
          + ∑ r, |c r| * (I.A2 x k B * (κ.K3 * (‖del r (I.θ x k κ.T) B‖ * ‖del r (I.θ x k κ.T) B‖)))
        ≤ I.A2 x k B * (κ.K3 * (D * √(∑ r, c r ^ 2)))
          + ∑ r, |c r| * (I.A2 x k B * (κ.K3 * ν ^ 2)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun r _ => ?_)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD c) hK) hA
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h1 r) hK) hA) (abs_nonneg _)
      _ = I.A2 x k B * (κ.K3 * (D * √(∑ r, c r ^ 2)))
          + (∑ r, |c r|) * (I.A2 x k B * (κ.K3 * ν ^ 2)) := by rw [Finset.sum_mul]
      _ ≤ I.A2 x k B * (κ.K3 * (D * √(∑ r, c r ^ 2)))
          + (√I.n * √(∑ r, c r ^ 2)) * (I.A2 x k B * (κ.K3 * ν ^ 2)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity))
      _ = _ := by ring

theorem int_sq1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (r : Pt κ.K I.b) {ν : ℝ}
    (hν : ‖del r (I.θ x k κ.T) B‖ ≤ ν) :
    ∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P ≤ I.A4 x k B * κ.K3 * ν ^ 2 := by
  have hW := (I.am_Qs x k B).pow 2
  have h := I.ib2 hW (del r (I.θ x k κ.T) B) (del r (I.θ x k κ.T) B)
  have hK := κ.K3_nonneg
  have hA := I.A4_nonneg x k B
  refine (h.mono ((I.am_del1 x k B r).pow 2) (fun ζ => ?_) le_rfl).2.trans ?_
  · have h1 := I.ls_one' x k B ζ r
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    refine h2.trans (le_of_eq ?_)
    simp only [q1]; ring
  · have h1 : ‖del r (I.θ x k κ.T) B‖ * ‖del r (I.θ x k κ.T) B‖ ≤ ν ^ 2 := by
      rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hν 2
    calc I.A4 x k B * (κ.K3 * (‖del r (I.θ x k κ.T) B‖ * ‖del r (I.θ x k κ.T) B‖))
        ≤ I.A4 x k B * (κ.K3 * ν ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK) hA
      _ = _ := by ring

theorem int_grp2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) {D ν₁ ν₂ : ℝ}
    (hν₁0 : 0 ≤ ν₁) (hν₂0 : 0 ≤ ν₂)
    (hν₁ : ∀ r, ‖del r (I.θ x k κ.T) B‖ ≤ ν₁)
    (hν₂ : ∀ r j, r ≠ j → ‖del r (del j (I.θ x k κ.T)) B‖ ≤ ν₂) (c : Pt κ.K I.b → ℝ) (j : Pt κ.K I.b)
    (hD : ‖∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B‖ ≤ D * √(∑ r, c r ^ 2)) :
    ∫ ζ, |∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k ζ)) B| ∂I.P
      ≤ I.A2 x k B * κ.K3 * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖
        + I.A2 x k B * κ.K3 * (ν₁ * D + √I.n * ((2 * ν₁ + ν₂) * (ν₂ + ν₁ ^ 2)))
            * √(∑ r, c r ^ 2) := by
  have hW := I.am_Qs x k B
  have hA := I.A2_nonneg x k B
  have hK := κ.K3_nonneg
  have hm : AM I.P fun ζ => |∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k ζ)) B| :=
    (AM.sum (F := fun r ζ => c r * del r (del j (I.ls x k ζ)) B) (univ.erase j)
      fun r _ => (I.am_del2 x k B r j).const_mul (c r)).abs
  have h := ((I.ib1 hW (∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B)).add
      (I.ib2 hW (del j (I.θ x k κ.T) B) (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B))).add
    (IB.sum ((univ : Finset (Pt κ.K I.b)).erase j) (fun r _ =>
      (I.ibR hW (del r (I.θ x k κ.T) B) (del j (I.θ x k κ.T) B)
        (del r (del j (I.θ x k κ.T)) B)).const_mul (abs_nonneg (c r))))
  refine (h.mono hm (fun ζ => ?_) le_rfl).2.trans ?_
  · refine (I.ls_grp2' x k B ζ c j).trans (le_of_eq ?_)
    rw [mul_add, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by simp only [q1, q2]; ring
  · have hs : ∑ r ∈ univ.erase j, |c r| ≤ √I.n * √(∑ r, c r ^ 2) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j univ)
        fun r _ _ => abs_nonneg _).trans (sum_abs_le univ c (card_pt I).le)
    have h1 : ∀ r ∈ univ.erase j,
        (‖del r (I.θ x k κ.T) B‖ + ‖del j (I.θ x k κ.T) B‖ + ‖del r (del j (I.θ x k κ.T)) B‖)
          * (‖del r (del j (I.θ x k κ.T)) B‖ + ‖del r (I.θ x k κ.T) B‖ * ‖del j (I.θ x k κ.T) B‖)
        ≤ (2 * ν₁ + ν₂) * (ν₂ + ν₁ ^ 2) := fun r hr => by
      have hrj := Finset.ne_of_mem_erase hr
      have a1 := hν₁ r; have a2 := hν₁ j; have a3 := hν₂ r j hrj
      refine mul_le_mul (by linarith) (add_le_add a3 ?_) (by positivity) (by positivity)
      rw [sq]; exact mul_le_mul a1 a2 (norm_nonneg _) hν₁0
    set R := (2 * ν₁ + ν₂) * (ν₂ + ν₁ ^ 2) with hR
    have hR0 : 0 ≤ R := by positivity
    calc _ ≤ I.A2 x k B * (κ.K3 * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖)
          + I.A2 x k B * (κ.K3 * (ν₁ * (D * √(∑ r, c r ^ 2))))
          + ∑ r ∈ univ.erase j, |c r| * (I.A2 x k B * (κ.K3 * R)) := by
          refine add_le_add (add_le_add le_rfl ?_) (Finset.sum_le_sum fun r hr => ?_)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul (hν₁ j) hD (norm_nonneg _) hν₁0) hK) hA
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h1 r hr) hK) hA) (abs_nonneg _)
      _ = I.A2 x k B * (κ.K3 * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖)
          + I.A2 x k B * (κ.K3 * (ν₁ * (D * √(∑ r, c r ^ 2))))
          + (∑ r ∈ univ.erase j, |c r|) * (I.A2 x k B * (κ.K3 * R)) := by rw [Finset.sum_mul]
      _ ≤ I.A2 x k B * (κ.K3 * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖)
          + I.A2 x k B * (κ.K3 * (ν₁ * (D * √(∑ r, c r ^ 2))))
          + (√I.n * √(∑ r, c r ^ 2)) * (I.A2 x k B * (κ.K3 * R)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity))
      _ = _ := by ring

end Inst

end CVNet
