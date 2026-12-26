import CVNet.Design.Averages
/-! # Fourth mixed moments of signs and variance of quadratic forms -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem dsg_sg_mul_self (e : Bool) : sg e * sg e = 1 := by cases e <;> simp [sg]

theorem dsg_sg_not (e : Bool) : sg (!e) = -sg e := by cases e <;> simp [sg]

theorem dsg_abs_sg (e : Bool) : |sg e| = 1 := by cases e <;> simp [sg]

theorem dsg_signMean_flip (j : Pt K b) (f : (Pt K b → Bool) → ℝ) :
    signMean (fun e => f (Function.update e j (!e j))) = signMean f := by
  unfold signMean
  congr 1
  have hinv : Function.Involutive fun e : Pt K b → Bool => Function.update e j (!e j) := by
    intro e
    funext p
    by_cases hp : p = j
    · subst hp; simp
    · simp [hp]
  exact Equiv.sum_comp hinv.toPerm f

theorem dsg_signMean_odd (j : Pt K b) (f : (Pt K b → Bool) → ℝ)
    (H : ∀ e, f (Function.update e j (!e j)) = -f e) : signMean f = 0 := by
  have h1 := dsg_signMean_flip j f
  rw [dsg_signMean_congr H, dsg_signMean_neg] at h1
  linarith

theorem dsg_signMean_sg (j : Pt K b) : signMean (fun e => sg (e j)) = 0 :=
  dsg_signMean_odd j _ fun e => by simp [dsg_sg_not]

theorem dsg_signMean_sg2 {j j' : Pt K b} (hj : j ≠ j') : signMean (fun e => sg (e j) * sg (e j')) = 0 :=
  dsg_signMean_odd j _ fun e => by simp [dsg_sg_not, hj.symm]

theorem dsg_signMean_sg4 (p q : Pt K b × Pt K b) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    signMean (fun e => (sg (e p.1) * sg (e p.2)) * (sg (e q.1) * sg (e q.2)))
      = (if q = p then 1 else 0) + (if q = p.swap then 1 else 0) := by
  obtain ⟨j, j'⟩ := p
  obtain ⟨m, m'⟩ := q
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hp hq ⊢
  by_cases h1 : m = j ∧ m' = j'
  · obtain ⟨rfl, rfl⟩ := h1
    have : ¬(m = m' ∧ m' = m) := fun h => hq h.1
    simp only [and_self, ite_true, this, ite_false, add_zero]
    rw [dsg_signMean_congr (g := fun _ => 1), dsg_signMean_const]
    intro e
    calc sg (e m) * sg (e m') * (sg (e m) * sg (e m'))
        = (sg (e m) * sg (e m)) * (sg (e m') * sg (e m')) := by ring
      _ = 1 := by rw [dsg_sg_mul_self, dsg_sg_mul_self, one_mul]
  by_cases h2 : m = j' ∧ m' = j
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [h1, ite_false, and_self, ite_true, zero_add]
    rw [dsg_signMean_congr (g := fun _ => 1), dsg_signMean_const]
    intro e
    calc sg (e m') * sg (e m) * (sg (e m) * sg (e m'))
        = (sg (e m) * sg (e m)) * (sg (e m') * sg (e m')) := by ring
      _ = 1 := by rw [dsg_sg_mul_self, dsg_sg_mul_self, one_mul]
  simp only [h1, h2, ite_false, add_zero]
  by_cases h3 : j = m ∨ j = m'
  · have h4 : j' ≠ m ∧ j' ≠ m' := by
      rcases h3 with rfl | rfl
      · exact ⟨hp.symm, fun h => h1 ⟨rfl, h.symm⟩⟩
      · exact ⟨fun h => h2 ⟨h.symm, rfl⟩, hp.symm⟩
    exact dsg_signMean_odd j' _ fun e => by
      simp [dsg_sg_not, hp, h4.1.symm, h4.2.symm]
  · push Not at h3
    exact dsg_signMean_odd j _ fun e => by
      simp [dsg_sg_not, hp.symm, h3.1.symm, h3.2.symm]

end CVNet
