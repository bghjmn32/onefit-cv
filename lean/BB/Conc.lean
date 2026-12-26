import BB.Thm1
import BB.Wick
/-! # Concentration for single members: residuals -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- `a₀² + a₁² + β² + g²`. -/
def totA (π : HPar) : ℝ := π.a0 ^ 2 + π.a1 ^ 2 + (π.β ^ 2 + π.g ^ 2)

lemma totA_nonneg (π : HPar) : 0 ≤ totA π := by unfold totA; positivity

section Norms
variable {N K b : ℕ}

lemma tau_sq_le (K : ℕ) (A : Finset (Fin N)) {x : Fin N} (hx : x ∉ A) :
    tauV K A x ⬝ᵥ tauV K A x ≤ 1 := by
  by_cases hA : K - 1 ≤ A.card
  · rw [tau_tau_same hA hx hx]; simp
  · have : tauV K A x = 0 := by
      unfold tauV
      rw [Finset.powersetCard_eq_empty.2 (by omega)]; simp
    rw [this]; simp

lemma jay_sq_le (K : ℕ) (π : HPar) (A : Finset (Fin N)) {x : Fin N} (hx : x ∉ A) :
    jayV K π A x ⬝ᵥ jayV K π A x ≤ π.a0 ^ 2 + π.a1 ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (tau_sq_le K A hx) (sq_nonneg π.a1)
  have e : jayV K π A x ⬝ᵥ jayV K π A x
      = π.a0 ^ 2 + π.a1 ^ 2 * (tauV K A x ⬝ᵥ tauV K A x) := by
    unfold jayV
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, xi_xi, xi_tau, tau_xi,
      smul_eq_mul, ite_true]
    ring
  rw [e]; linarith

lemma eta_sq_le (π : HPar) (A : Finset (Fin N)) : etaV π A ⬝ᵥ etaV π A ≤ π.β ^ 2 + π.g ^ 2 := by
  rw [eta_eta, Finset.inter_self]
  have h0 : 0 ≤ π.β ^ 2 + π.g ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos A.card with h | h
  · rw [h]; simpa using h0
  · have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast h
    have h2 : (A.card : ℝ) ≠ 0 := by positivity
    have e : (A.card : ℝ)⁻¹ * ((A.card : ℝ)⁻¹ * ((π.β ^ 2 + π.g ^ 2) * A.card))
        = (π.β ^ 2 + π.g ^ 2) * (A.card : ℝ)⁻¹ := by field_simp
    rw [e]
    exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ h1)

/-- Coefficient vector of the actual loss (minus `θ`); it is 0 at training points. -/
noncomputable def hidV (K : ℕ) (π : HPar) (A : Finset (Fin N)) (x : Fin N) : Crd N → ℝ :=
  if x ∉ A then lamV K π A x else 0

lemma hidV_sq_le (K : ℕ) (π : HPar) (A : Finset (Fin N)) (x : Fin N) :
    hidV K π A x ⬝ᵥ hidV K π A x ≤ totA π := by
  unfold hidV
  by_cases hx : x ∈ A
  · rw [ite_eq_right (not_not.2 hx)]; simpa using totA_nonneg π
  · rw [ite_eq_left hx]
    have h1 := jay_sq_le K π A hx
    have h2 := eta_sq_le π A
    unfold lamV
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (etaV π A) (jayV K π A x), jay_eta,
      ite_eq_right hx]
    unfold totA; linarith

lemma riskV_eq (π : HPar) (i : Pt K b → Fin N) (k : Fin K) :
    riskV π i k = (Fintype.card (Fin N) : ℝ)⁻¹ • ∑ x, hidV K π (page i k) x := by
  unfold riskV hidV
  rw [Fintype.card_fin, Finset.sum_filter]

lemma riskV_sq_le [NeZero N] (π : HPar) (i : Pt K b → Fin N) (k : Fin K) :
    riskV π i k ⬝ᵥ riskV π i k ≤ totA π := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  rw [riskV_eq]
  exact avg_dot_le _ fun x => hidV_sq_le K π _ x

/-- Coefficient vector of the centred loss `J_p` for an arbitrary tuple of identifiers. -/
noncomputable def resV (π : HPar) (i : Pt K b → Fin N) (p : Pt K b) : Crd N → ℝ :=
  hidV K π (page i p.1) (i p) - riskV π i p.1

lemma sub_sq_le {κ : Type*} [Fintype κ] {u v : κ → ℝ} {M : ℝ} (hu : u ⬝ᵥ u ≤ M) (hv : v ⬝ᵥ v ≤ M) :
    (u - v) ⬝ᵥ (u - v) ≤ 4 * M := by
  have h := dot_self_nonneg (u + v)
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u] at h
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
  linarith

lemma resV_sq_le [NeZero N] (π : HPar) (i : Pt K b → Fin N) (p : Pt K b) :
    resV π i p ⬝ᵥ resV π i p ≤ 4 * totA π :=
  sub_sq_le (hidV_sq_le K π _ _) (riskV_sq_le π i p.1)

lemma abs_dot_le_of {κ : Type*} [Fintype κ] {u v : κ → ℝ} {M : ℝ} (hu : u ⬝ᵥ u ≤ M)
    (hv : v ⬝ᵥ v ≤ M) : |u ⬝ᵥ v| ≤ M := by
  have hM := (dot_self_nonneg u).trans hu
  calc _ ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := abs_dot_le u v
    _ ≤ √M * √M := by gcongr
    _ = M := Real.mul_self_sqrt hM

lemma resV_dot_le [NeZero N] (π : HPar) (i j : Pt K b → Fin N) (p q : Pt K b) :
    |resV π i p ⬝ᵥ resV π j q| ≤ 4 * totA π :=
  abs_dot_le_of (resV_sq_le π i p) (resV_sq_le π j q)

/-- The correction for finite `N`. -/
noncomputable def errN (π : HPar) (N : ℕ) : ℝ := 2 * √(totA π / N) + totA π / N

lemma errN_nonneg (π : HPar) (N : ℕ) : 0 ≤ errN π N := by
  have := totA_nonneg π
  unfold errN; positivity

lemma resV_eq (π : HPar) {i : Pt K b → Fin N} (hi : Function.Injective i) (p : Pt K b) :
    resV π i p = jV π i p - (riskV π i p.1 - etaV π (page i p.1)) := by
  unfold resV hidV jV lamV
  rw [ite_eq_left (notMem_page hi p)]; abel

lemma res_res [NeZero N] {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) {i j : Pt K b → Fin N}
    (hi : Function.Injective i) (hj : Function.Injective j) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    |resV π i p ⬝ᵥ resV π j q - jV π i p ⬝ᵥ jV π j q| ≤ errN π N := by
  have a1 : jV π i p ⬝ᵥ jV π i p ≤ 1 := by rw [jV_jV hi hK hb, ite_eq_left rfl, hu]
  have a2 : jV π j q ⬝ᵥ jV π j q ≤ 1 := by rw [jV_jV hj hK hb, ite_eq_left rfl, hu]
  have b1 : _ ≤ totA π / N := riskV_sub_sq (π := π) hi hK hb p.1
  have b2 : _ ≤ totA π / N := riskV_sub_sq (π := π) hj hK hb q.1
  rw [resV_eq π hi, resV_eq π hj]
  set d := riskV π i p.1 - etaV π (page i p.1)
  set d' := riskV π j q.1 - etaV π (page j q.1)
  have hT : 0 ≤ totA π / N := (dot_self_nonneg d).trans b1
  have c1 : |jV π i p ⬝ᵥ d'| ≤ √(totA π / N) := by
    calc _ ≤ √(jV π i p ⬝ᵥ jV π i p) * √(d' ⬝ᵥ d') := abs_dot_le _ _
      _ ≤ √1 * √(totA π / N) := by gcongr
      _ = _ := by simp
  have c2 : |d ⬝ᵥ jV π j q| ≤ √(totA π / N) := by
    calc _ ≤ √(d ⬝ᵥ d) * √(jV π j q ⬝ᵥ jV π j q) := abs_dot_le _ _
      _ ≤ √(totA π / N) * √1 := by gcongr
      _ = _ := by simp
  have c3 : |d ⬝ᵥ d'| ≤ totA π / N := abs_dot_le_of b1 b2
  have e : (jV π i p - d) ⬝ᵥ (jV π j q - d') - jV π i p ⬝ᵥ jV π j q
      = -(jV π i p ⬝ᵥ d') - d ⬝ᵥ jV π j q + d ⬝ᵥ d' := by
    simp only [sub_dotProduct, dotProduct_sub]; ring
  rw [e]
  unfold errN
  rw [abs_le] at c1 c2 c3 ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

lemma jV_cross (π : HPar) {i j : Pt K b → Fin N} (h : ∀ p q, i p ≠ j q) (p q : Pt K b) :
    jV π i p ⬝ᵥ jV π j q = 0 := by
  have ht : tauV K (page i p.1) (i p) ⬝ᵥ tauV K (page j q.1) (j q) = 0 := by
    unfold tauV
    rw [smul_dotProduct, dotProduct_smul, sum_dotProduct]
    have : ∀ G ∈ (page i p.1).powersetCard (K - 1),
        hhV (insert (i p) G) ⬝ᵥ ∑ G' ∈ (page j q.1).powersetCard (K - 1), hhV (insert (j q) G') = 0 := by
      intro G _
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun G' hG' => ?_
      rw [hh_hh]
      refine ite_eq_right fun e => ?_
      have hm : i p ∈ insert (j q) G' := e ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hm with t | t
      · exact h p q t
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.1 ((Finset.mem_powersetCard.1 hG').1 t)
        exact h p r hr.symm
    rw [Finset.sum_congr rfl this]; simp
  unfold jV jayV
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, xi_xi, xi_tau, tau_xi, ht,
    ite_eq_right (h p q), smul_eq_mul, mul_zero, add_zero]

end Norms

section Weights
variable {K b N : ℕ}

/-- Probability of a tuple of identifiers. -/
noncomputable def wI (K b N : ℕ) (i : Pt K b → Fin N) : ℝ := (idxLaw K b N).real {i}

lemma wI_nonneg (i : Pt K b → Fin N) : 0 ≤ wI K b N i := measureReal_nonneg

variable [NeZero N]

lemma wI_ind (S : Set (Pt K b → Fin N)) [DecidablePred (· ∈ S)] :
    ∑ i, wI K b N i * (if i ∈ S then 1 else 0) = (idxLaw K b N).real S := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold wI
  rw [sum_measureReal_singleton]
  congr 1
  ext i; simp

lemma wI_sum : ∑ i, wI K b N i = 1 := by
  classical
  have := wI_ind (K := K) (b := b) (N := N) univ
  simpa using this

lemma wI_ninj [DecidablePred fun i : Pt K b → Fin N => Function.Injective i] :
    ∑ i, wI K b N i * (if Function.Injective i then 0 else 1) ≤ dltN K b N := by
  classical
  have h := wI_ind (K := K) (b := b) (N := N) {i | ¬ Function.Injective i}
  have e : ∑ i, wI K b N i * (if Function.Injective i then 0 else 1)
      = (idxLaw K b N).real {i | ¬ Function.Injective i} := by
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Function.Injective i <;> simp [hi]
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [e, measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hN) idx_collision).trans ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, dltN]

lemma wI_eval (p : Pt K b) (x : Fin N) :
    ∑ i, wI K b N i * (if i p = x then 1 else 0) = (N : ℝ)⁻¹ := by
  classical
  have h := wI_ind (K := K) (b := b) (N := N) {i | i p = x}
  simp only [mem_ofPred_eq] at h
  rw [h]
  have h1 := (measurePreserving_eval (fun _ : Pt K b => (uniformOn univ : Measure (Fin N))) p).measureReal_preimage
    (s := {x}) (MeasurableSet.of_discrete).nullMeasurableSet
  have h2 : (uniformOn univ : Measure (Fin N)).real {x} = (N : ℝ)⁻¹ := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]; simp
  rw [h2] at h1
  exact h1

end Weights

end PriceOfTable.BB
