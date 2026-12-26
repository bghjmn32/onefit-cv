import Stein.Interaction

/-! # Differences under replacement of one or two coordinates -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace Chatterjee
variable {n : ℕ} {E : Type*}
variable {f : (I n → E) → ℝ} {a : I n → ℝ} {c : I n → I n → ℝ}

def diff (f : (I n → E) → ℝ) (i : I n) (u : E) (x : I n → E) :=
  f x - f (Function.update x i u)

/-- The mixed difference in two different coordinates. The diagonal terms are treated separately
by a first-order bound. -/
def mixed (f : (I n → E) → ℝ) (j i : I n) (v u : E) (x : I n → E) :=
  diff (diff f i u) j v x

def rowCost (a : I n → ℝ) (c : I n → I n → ℝ) (j : I n) :=
  ∑ i, a i * (if j = i then 2 * a i else c j i)

lemma D_eq_diff (s : Finset (I n)) (i : I n) (z : Pair n E) :
    D f s i z = diff f i (z (.inr i)) (mix s z) := by
  have he : mix (insert i s) z = Function.update (mix s z) i (z (.inr i)) := by
    funext j
    by_cases h : j = i
    · subst j; simp [mix]
    · simp [mix,h]
  rw [D,diff,he]

lemma D_bound (ha : ∀ i u x, |diff f i u x| ≤ a i)
    (s : Finset (I n)) (i : I n) (z : Pair n E) : |D f s i z| ≤ a i := by
  rw [D_eq_diff]; exact ha _ _ _

lemma D_change (ha : ∀ i u x, |diff f i u x| ≤ a i)
    (hc : ∀ j i, j ≠ i → ∀ v u x, |mixed f j i v u x| ≤ c j i)
    {j : I n} {z z' : Pair n E} (hz : ∀ t : I n ⊕ I n, t.elim id id ≠ j → z t = z' t)
    (s : Finset (I n)) (i : I n) :
    |D f s i z - D f s i z'| ≤ if j = i then 2*a i else c j i := by
  split
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (D_bound ha _ _ _) (D_bound ha _ _ _))
  · rename_i h
    have hu := hz (.inr i) (Ne.symm h)
    have hx : mix s z' = Function.update (mix s z) j (mix s z' j) := by
      funext k
      by_cases hk : k = j
      · subst k; simp
      · rw [Function.update_of_ne hk]
        simp only [mix, hz (.inl k) hk,hz (.inr k) hk]
    rw [D_eq_diff, D_eq_diff,← hu,hx]
    exact hc j i h _ _ _

lemma T_change (ha : ∀ i u x, |diff f i u x| ≤ a i)
    (hc : ∀ j i, j ≠ i → ∀ v u x, |mixed f j i v u x| ≤ c j i)
    {j : I n} {z z' : Pair n E} (hz : ∀ t : I n ⊕ I n, t.elim id id ≠ j → z t = z' t) :
    |T f z - T f z'| ≤ rowCost a c j := by
  let v (i) := if j = i then 2*a i else c j i
  have he (σ : Order n) (i : I n) :
      |edge f f σ i z - edge f f σ i z'| ≤ 2 * (a (σ i) * v (σ i)) := by
    let k := σ i
    let s := past σ i
    have h₀ := D_change ha hc hz ∅ k
    have h₁ := D_change ha hc hz s k
    change |D f ∅ k z * D f s k z - D f ∅ k z' * D f s k z'| ≤ 2*(a k * v k)
    apply (abs_sub_le _ (D f ∅ k z * D f s k z') _).trans
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,two_mul,mul_comm _ |D f s k z'|]
    exact add_le_add
      (mul_le_mul (D_bound ha _ _ _) h₁ (abs_nonneg _) ((abs_nonneg _).trans (D_bound ha ∅ k z)))
      (mul_le_mul (D_bound ha _ _ _) h₀ (abs_nonneg _) ((abs_nonneg _).trans (D_bound ha ∅ k z')))
  have hp (σ : Order n) :
      |(∑ i, edge f f σ i z) - ∑ i, edge f f σ i z'| ≤ 2 * rowCost a c j := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => he σ i).trans ?_)
    rw [← mul_sum,Equiv.sum_comp σ (fun k => a k * v k)]
    exact le_rfl
  rw [T,B,B,← mul_sub,abs_mul,abs_of_pos (scale_pos _), ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun σ _ => hp σ)) (scale_pos n).le).trans (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,scale]
  have hn : (Fintype.card (Order n) : ℝ) ≠ 0 := by positivity
  field_simp
end Chatterjee
