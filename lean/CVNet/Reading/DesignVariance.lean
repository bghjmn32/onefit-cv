import CVNet.Reading.IncrementOrder
import CVNet.Reading.SubsetVariance
/-! # Foldwise reading: variance over the design of sources -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem am_center_tabB (I : Inst.{u} κ) (_hb : 1 ≤ I.b) (B : Finset (Fin I.b)) (p : Pt κ.K I.b) {q : Pt κ.K I.b}
    (hq : q.2 ∈ B) : AM I.law fun x : I.Ω => center (tabB I x B) p q := by
  have h1 : 1 ≤ B.card := card_pos.2 ⟨_, hq⟩
  have h2 : B.card ≤ I.b := by simpa using card_le_univ B
  exact am_dcen (I := I) ⟨B.card, fun _ => B, h1, h2, fun _ => rfl⟩ p hq

theorem am_Yp (I : Inst.{u} κ) (k l : Fin κ.K) (A B : Finset (Fin I.b)) : AM I.law fun x : I.Ω => Yp I x k l A B := by
  have hb : 1 ≤ I.b := by have := I.two_le_b; omega
  unfold Yp
  exact AM.sum A fun i hi => AM.sum B fun j hj =>
    (am_center_tabB I hb B (k, i) (q := (l, j)) hj).mul (am_center_tabB I hb A (l, j) (q := (k, i)) hi)

theorem am_avg (I : Inst.{u} κ) {α : Type*} (S : Finset α) (f : α → I.Ω → ℝ) (h : ∀ a, AM I.law (f a)) :
    AM I.law fun x => dsg_avg S fun a => f a x := by
  unfold dsg_avg
  exact Pooled.am_div (AM.sum _ fun a _ => h a) _

theorem Yp_symm (I : Inst.{u} κ) (x : I.Ω) (k l : Fin κ.K) (A B : Finset (Fin I.b)) : Yp I x k l A B = Yp I x l k B A := by
  unfold Yp
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _

theorem var_col (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K)
    (A : Finset (Fin I.b)), 1 ≤ h → 2 * h ≤ I.b → k ≠ l → A.card = h →
    ∫ x, dsg_foldMean h (fun B => (Yp I x k l A B - dsg_foldMean h (Yp I x k l A)) ^ 2) ∂I.law
      ≤ (h : ℝ) ^ 3 * (C * I.n ^ (ε - 2)) := by
  obtain ⟨C, hC0, hC⟩ := (inc_dom.{u} (κ := κ)).moment 1 hε
  refine ⟨C, hC0, fun I h k l A hh h2 hkl cA => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  have hh0 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hcard : r + 1 ≤ (univ : Finset (Fin I.b)).card := by simp; omega
  have aY := fun B => am_Yp I k l A B
  have aL : AM I.law fun x : I.Ω => dsg_foldMean (r + 1) (fun B => (Yp I x k l A B - dsg_foldMean (r + 1) (Yp I x k l A)) ^ 2) :=
    am_avg I _ _ fun B => (Pooled.am_sub (aY B) (am_avg I _ (fun B x => Yp I x k l A B) aY)).pow 2
  have aR : ∀ C : Finset (Fin I.b), AM I.law fun x : I.Ω => dsg_avg (univ \ C) fun s => (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2 :=
    fun C => am_avg I _ _ fun s => (Pooled.am_sub (aY _) (aY _)).pow 2
  have h1 : ∀ x : I.Ω, dsg_foldMean (r + 1) (fun B => (Yp I x k l A B - dsg_foldMean (r + 1) (Yp I x k l A)) ^ 2)
      ≤ ((r : ℝ) + 1) * dsg_avg ((univ : Finset (Fin I.b)).powersetCard r) fun C =>
        dsg_avg (univ \ C) fun s => (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2 := fun x =>
    subset_var univ hcard (Yp I x k l A) (Yp I x k l A)
  have h3 : ∫ x, ((r : ℝ) + 1) * dsg_avg ((univ : Finset (Fin I.b)).powersetCard r) (fun C =>
        dsg_avg (univ \ C) fun s => (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2) ∂I.law
      = ((r : ℝ) + 1) * dsg_avg ((univ : Finset (Fin I.b)).powersetCard r) fun C =>
        ∫ x, dsg_avg (univ \ C) (fun s => (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2) ∂I.law := by
    rw [integral_const_mul]
    congr 1
    exact dsg_integral_avg fun C _ => (aR C).integrable
  refine (integral_mono aL.integrable ((am_avg I _ _ aR).const_mul ((r : ℝ) + 1)).integrable h1).trans ?_
  rw [h3]
  have h4 : dsg_avg ((univ : Finset (Fin I.b)).powersetCard r) (fun C =>
      ∫ x, dsg_avg (univ \ C) (fun s => (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2) ∂I.law)
      ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (C * I.n ^ (ε - 2)) := by
    refine dsg_avg_le_const (by have := Real.rpow_nonneg I.n_pos.le (ε - 2); positivity) fun D hD => ?_
    have h5 := hC I ⟨r + 1, k, l, A, D, h2, hkl, cA, by rw [(mem_powersetCard.1 hD).2]⟩
    simp only [pow_one, Nat.cast_one, one_mul] at h5
    have e : ∀ x : I.Ω, dsg_avg (univ \ D) (fun s => (Yp I x k l A (insert s D) - Yp I x k l A D) ^ 2)
        = ((r + 1 : ℕ) : ℝ) ^ 2 * |dsg_avg (univ \ D) (fun s => (Yp I x k l A (insert s D) - Yp I x k l A D) ^ 2)
          / ((r + 1 : ℕ) : ℝ) ^ 2| := fun x => by
      rw [abs_of_nonneg (div_nonneg (dsg_avg_nonneg fun _ _ => sq_nonneg _) (by positivity))]
      field_simp
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul]
    refine mul_le_mul_of_nonneg_left (h5.trans (le_of_eq ?_)) (by positivity)
    rw [sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  push_cast; ring

theorem two_var {b h : ℕ} (hb : h ≤ b) (Y : Finset (Fin b) → Finset (Fin b) → ℝ) :
    dsg_foldMean h (fun A => dsg_foldMean h fun B => (Y A B - dsg_foldMean h fun A => dsg_foldMean h (Y A)) ^ 2)
      ≤ dsg_foldMean h (fun A => dsg_foldMean h fun B => (Y A B - dsg_foldMean h (Y A)) ^ 2)
        + dsg_foldMean h (fun B => dsg_foldMean h fun A => (Y A B - dsg_foldMean h fun A => Y A B) ^ 2) := by
  have hne := dsg_fold_nonempty hb
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin b) → ℝ, ∀ A, dsg_foldMean h (Y A) = g A := ⟨_, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, dsg_foldMean h g = μ := ⟨_, rfl⟩
  have hμ' : dsg_foldMean h (fun A => dsg_foldMean h (Y A)) = μ := by simp only [hg]; exact hμ
  rw [hμ']
  simp only [hg]
  have h1 : ∀ A, dsg_foldMean h (fun B => (Y A B - μ) ^ 2)
      = dsg_foldMean h (fun B => (Y A B - g A) ^ 2) + (g A - μ) ^ 2 := by
    intro A
    have e : ∀ B, (Y A B - μ) ^ 2 = ((Y A B - g A) ^ 2 + (Y A B - g A) * (2 * (g A - μ))) + (g A - μ) ^ 2 := fun B => by ring
    simp only [e]
    have hz : dsg_foldMean h (fun B => Y A B - g A) = 0 := by
      have h2 := hg A
      unfold dsg_foldMean at h2 ⊢
      rw [dsg_avg_sub, dsg_avg_const hne]
      change dsg_avg _ (Y A) - g A = 0
      rw [h2, sub_self]
    unfold dsg_foldMean at hz ⊢
    rw [dsg_avg_add, dsg_avg_add, dsg_avg_mul_const, hz, dsg_avg_const hne]
    ring
  simp only [h1]
  have h2 : dsg_foldMean h (fun A => dsg_foldMean h (fun B => (Y A B - g A) ^ 2) + (g A - μ) ^ 2)
      = dsg_foldMean h (fun A => dsg_foldMean h fun B => (Y A B - g A) ^ 2) + dsg_foldMean h fun A => (g A - μ) ^ 2 :=
    dsg_avg_add _ _ _
  rw [h2]
  refine add_le_add le_rfl ?_
  have h3 : ∀ A, g A - μ = dsg_foldMean h fun B => Y A B - dsg_foldMean h fun A => Y A B := by
    intro A
    have h4 : μ = dsg_foldMean h fun B => dsg_foldMean h fun A => Y A B := by
      rw [← hμ']; exact dsg_avg_comm _ _ _
    have h5 : dsg_foldMean h (fun B => Y A B - dsg_foldMean h fun A => Y A B)
        = dsg_foldMean h (Y A) - dsg_foldMean h fun B => dsg_foldMean h fun A => Y A B := dsg_avg_sub _ _ _
    rw [h5, hg, ← h4]
  have h6 : ∀ A, (g A - μ) ^ 2 ≤ dsg_foldMean h fun B => (Y A B - dsg_foldMean h fun A => Y A B) ^ 2 := by
    intro A
    rw [h3]
    exact dsg_avg_sq_le _ _
  refine (dsg_avg_mono fun A _ => h6 A).trans (le_of_eq ?_)
  exact dsg_avg_comm _ _ _

end Reading
end CVNet
