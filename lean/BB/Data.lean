import BB.Hidden
/-! # Distinct identifiers: covariances of the loss table, ideal error and ideal target -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Data
variable {N K b : ℕ}

lemma page_card {i : Pt K b → Fin N} (hi : Function.Injective i) (k : Fin K) :
    (page i k).card = (K - 1) * b := by
  unfold page; rw [Finset.card_image_of_injective _ hi, card_outFold]

lemma mem_page {i : Pt K b → Fin N} (hi : Function.Injective i) {q : Pt K b} {k : Fin K} :
    i q ∈ page i k ↔ q.1 ≠ k := by
  unfold page
  rw [hi.mem_finset_image, mem_outFold]

lemma notMem_page {i : Pt K b → Fin N} (hi : Function.Injective i) (p : Pt K b) : i p ∉ page i p.1 :=
  fun h => (mem_page hi).1 h rfl

lemma page_inter_card {i : Pt K b → Fin N} (hi : Function.Injective i) (k l : Fin K) :
    (page i k ∩ page i l).card = if k = l then (K - 1) * b else (K - 2) * b := by
  unfold page
  rw [← Finset.image_inter _ _ hi, Finset.card_image_of_injective _ hi]
  split_ifs with h
  · subst h; rw [Finset.inter_self, card_outFold]
  · exact card_out_inter h

lemma sum_powerset_page {i : Pt K b → Fin N} (hi : Function.Injective i) (k : Fin K) (m : ℕ)
    (f : Finset (Fin N) → ℝ) :
    ∑ G ∈ (page i k).powersetCard m, f G = ∑ G ∈ (outFold K b k).powersetCard m, f (G.image i) := by
  have h : page i k = (outFold K b k).map ⟨i, hi⟩ := by rw [Finset.map_eq_image]; rfl
  rw [h, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun G _ => ?_
  congr 1
  simp [Finset.mapEmbedding_apply, Finset.map_eq_image]

lemma tau_tau {i : Pt K b → Fin N} (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    tauV K (page i p.1) (i p) ⬝ᵥ tauV K (page i q.1) (i q)
      = if p = q then 1 else if p.1 = q.1 then 0 else mu K b / (((K - 1) * b : ℕ) : ℝ) := by
  have cpos : (0 : ℝ) < ((K - 1) * b).choose (K - 1) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  have hs : (√(((K - 1) * b).choose (K - 1) : ℝ))⁻¹ * (√(((K - 1) * b).choose (K - 1) : ℝ))⁻¹
      = (((K - 1) * b).choose (K - 1) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt cpos.le]
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) hb
    exact_mod_cast this.ne'
  unfold tauV
  rw [page_card hi, page_card hi, smul_dotProduct, dotProduct_smul, sum_dotProduct]
  simp only [dotProduct_sum, hh_hh, smul_eq_mul]
  rw [← mul_assoc, hs, sum_powerset_page hi]
  simp only [sum_powerset_page hi q.1 (K - 1), ← Finset.image_insert,
    (Finset.image_injective hi).eq_iff]
  rw [count_shared hK p q, mu_eq_count hK hb]
  split_ifs
  · exact inv_mul_cancel₀ cpos.ne'
  · simp
  · field_simp

/-- Coefficient vector of the centred loss `J_p`. -/
noncomputable def jV (π : HPar) (i : Pt K b → Fin N) (p : Pt K b) : Crd N → ℝ :=
  jayV K π (page i p.1) (i p)

/-- Coefficient vector of entry `p` of the loss table (minus `θ`). -/
noncomputable def tV (π : HPar) (i : Pt K b → Fin N) (p : Pt K b) : Crd N → ℝ :=
  lamV K π (page i p.1) (i p)

lemma tV_eq (π : HPar) (i : Pt K b → Fin N) (p : Pt K b) :
    tV π i p = jV π i p + etaV π (page i p.1) := rfl

variable {π : HPar} {i : Pt K b → Fin N}

lemma jV_jV (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    jV π i p ⬝ᵥ jV π i q = if p = q then π.a0 ^ 2 + π.a1 ^ 2 else if p.1 = q.1 then 0
      else π.a1 ^ 2 * mu K b / (((K - 1) * b : ℕ) : ℝ) := by
  unfold jV jayV
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, xi_xi, xi_tau, tau_xi,
    tau_tau hi hK hb, smul_eq_mul, hi.eq_iff]
  split_ifs <;> ring

lemma jV_eta (hi : Function.Injective i) (p : Pt K b) (k : Fin K) :
    jV π i p ⬝ᵥ etaV π (page i k)
      = if p.1 = k then 0 else (((K - 1) * b : ℕ) : ℝ)⁻¹ * (π.β * π.a0) := by
  unfold jV
  rw [jay_eta, page_card hi]
  simp only [mem_page hi, ite_not]

lemma eta_eta_page (hi : Function.Injective i) (k l : Fin K) :
    etaV π (page i k) ⬝ᵥ etaV π (page i l)
      = (((K - 1) * b : ℕ) : ℝ)⁻¹ * ((((K - 1) * b : ℕ) : ℝ)⁻¹ * ((π.β ^ 2 + π.g ^ 2)
          * ((if k = l then (K - 1) * b else (K - 2) * b : ℕ) : ℝ))) := by
  rw [eta_eta, page_card hi, page_card hi, page_inter_card hi]

theorem tV_tV (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    tV π i p ⬝ᵥ tV π i q
      = (if p = q then π.a0 ^ 2 + π.a1 ^ 2 else if p.1 = q.1 then 0
          else (π.a1 ^ 2 * mu K b + 2 * (π.β * π.a0)) / (((K - 1) * b : ℕ) : ℝ))
        + (((K - 1) * b : ℕ) : ℝ)⁻¹ * ((((K - 1) * b : ℕ) : ℝ)⁻¹ * ((π.β ^ 2 + π.g ^ 2)
          * ((if p.1 = q.1 then (K - 1) * b else (K - 2) * b : ℕ) : ℝ))) := by
  rw [tV_eq, tV_eq, add_dotProduct, dotProduct_add, dotProduct_add, jV_jV hi hK hb, jV_eta hi,
    dotProduct_comm (etaV π (page i p.1)) (jV π i q), jV_eta hi, eta_eta_page hi]
  by_cases h : p = q
  · subst h; simp
  · by_cases h' : p.1 = q.1
    · simp [h, h']
    · simp only [h, h', Ne.symm h', ite_false]; ring

lemma sum_pattern (q : Pt K b) (x y : ℝ) :
    ∑ p : Pt K b, (if p = q then x else if p.1 = q.1 then 0 else y)
      = x + (((K - 1) * b : ℕ) : ℝ) * y := by
  have h : ∀ p : Pt K b, (if p = q then x else if p.1 = q.1 then 0 else y)
      = (if p = q then x else 0) + if p ∈ outFold K b q.1 then y else 0 := fun p => by
    by_cases h1 : p = q
    · subst h1; simp [mem_outFold]
    · by_cases h2 : p.1 = q.1
      · simp [h1, h2, mem_outFold]
      · simp [h1, h2, mem_outFold]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul]

lemma sum_pattern' (k : Fin K) (y : ℝ) :
    ∑ p : Pt K b, (if p.1 = k then 0 else y) = (((K - 1) * b : ℕ) : ℝ) * y := by
  have h : ∀ p : Pt K b, (if p.1 = k then 0 else y) = if p ∈ outFold K b k then y else 0 := fun p => by
    by_cases h2 : p.1 = k <;> simp [h2, mem_outFold]
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul]

/-- Coefficient vector of the ideal error `R̄° - R̂`. -/
noncomputable def idV (π : HPar) (i : Pt K b → Fin N) : Crd N → ℝ :=
  (-((K : ℝ) * b)⁻¹) • ∑ p, jV π i p

lemma L_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < K - 1) hb

theorem tV_idV (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) (q : Pt K b) :
    tV π i q ⬝ᵥ idV π i
      = -((K : ℝ) * b)⁻¹ * (π.a0 ^ 2 + π.a1 ^ 2 + π.a1 ^ 2 * mu K b + π.β * π.a0) := by
  have hL := (L_pos hK hb).ne'
  rw [dotProduct_comm]
  unfold idV
  rw [smul_dotProduct, sum_dotProduct, tV_eq]
  simp only [dotProduct_add, jV_jV hi hK hb, jV_eta hi, smul_eq_mul]
  rw [Finset.sum_add_distrib, sum_pattern, sum_pattern']
  field_simp

theorem idV_idV (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    idV π i ⬝ᵥ idV π i = (π.a0 ^ 2 + π.a1 ^ 2 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b) := by
  have hL := (L_pos hK hb).ne'
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold idV
  rw [smul_dotProduct, dotProduct_smul, sum_dotProduct]
  simp only [dotProduct_sum, jV_jV hi hK hb, smul_eq_mul]
  rw [Finset.sum_comm]
  have hn : ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b := by simp
  simp only [sum_pattern, Finset.sum_const, nsmul_eq_mul, hn]
  field_simp

/-- Coefficient vector of the risk of fold `k` (minus `θ`). -/
noncomputable def riskV (π : HPar) (i : Pt K b → Fin N) (k : Fin K) : Crd N → ℝ :=
  (N : ℝ)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x => x ∉ page i k), lamV K π (page i k) x

/-- Coefficient vector of the target `R̄` (minus `θ`). -/
noncomputable def tgtV (π : HPar) (i : Pt K b → Fin N) : Crd N → ℝ :=
  (K : ℝ)⁻¹ • ∑ k, riskV π i k

lemma hid_lam (θ : ℝ) (γ : Crd N → ℝ) (A : Finset (Fin N)) (x : Fin N) :
    hid θ (lam K θ π γ) A x = θ + (if x ∉ A then lamV K π A x else 0) ⬝ᵥ γ := by
  unfold hid lam
  by_cases h : x ∈ A <;> simp [h]

lemma risk_lam [NeZero N] (θ : ℝ) (γ : Crd N → ℝ) (i : Pt K b → Fin N) (k : Fin K) :
    risk θ (lam K θ π γ) i k = θ + riskV π i k ⬝ᵥ γ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold risk riskV
  simp only [hid_lam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_dotProduct, smul_eq_mul]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN, one_mul, ← sum_dotProduct, Finset.sum_filter]

lemma tgt_lam [NeZero N] (hK : 1 ≤ K) (θ : ℝ) (γ : Crd N → ℝ) (i : Pt K b → Fin N) :
    tgt θ (lam K θ π γ) i = θ + tgtV π i ⬝ᵥ γ := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold tgt tgtV
  simp only [risk_lam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_dotProduct, smul_eq_mul, sum_dotProduct]
  field_simp

lemma tab_lam (hi : Function.Injective i) (θ : ℝ) (γ : Crd N → ℝ) :
    tab θ (lam K θ π γ) i = fun p => θ + tV π i p ⬝ᵥ γ := by
  funext p
  unfold tab hid lam tV
  rw [ite_eq_right (notMem_page hi p)]

lemma riskV_sub [NeZero N] (hi : Function.Injective i) (k : Fin K) :
    riskV π i k - etaV π (page i k)
      = (N : ℝ)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x => x ∉ page i k), jayV K π (page i k) x
        - ((N : ℝ)⁻¹ * (((K - 1) * b : ℕ) : ℝ)) • etaV π (page i k) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : ((Finset.univ.filter fun x => x ∉ page i k).card : ℝ) = N - (((K - 1) * b : ℕ) : ℝ) := by
    have h1 : (Finset.univ.filter fun x => x ∉ page i k) = (page i k)ᶜ := by ext x; simp
    rw [h1, Finset.card_compl, page_card hi, Fintype.card_fin, Nat.cast_sub]
    rw [← page_card hi k]; exact (Finset.card_le_univ _).trans (by simp)
  unfold riskV lamV
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hc, smul_add, smul_smul]
  have : (N : ℝ)⁻¹ * (N - (((K - 1) * b : ℕ) : ℝ)) = 1 - (N : ℝ)⁻¹ * (((K - 1) * b : ℕ) : ℝ) := by
    field_simp
  rw [this, sub_smul, one_smul]
  abel

lemma riskV_sub_sq [NeZero N] (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) (k : Fin K) :
    (riskV π i k - etaV π (page i k)) ⬝ᵥ (riskV π i k - etaV π (page i k))
      ≤ (π.a0 ^ 2 + π.a1 ^ 2 + (π.β ^ 2 + π.g ^ 2)) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hL := L_pos hK hb
  have hcard : K - 1 ≤ (page i k).card := by rw [page_card hi]; exact Nat.le_mul_of_pos_right _ hb
  have hLN : (((K - 1) * b : ℕ) : ℝ) ≤ N := by
    rw [← page_card hi k]; exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  set S := Finset.univ.filter fun x => x ∉ page i k with hS
  have hc : (S.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have e1 : (∑ x ∈ S, jayV K π (page i k) x) ⬝ᵥ (∑ x ∈ S, jayV K π (page i k) x)
      = S.card * (π.a0 ^ 2 + π.a1 ^ 2) := by
    rw [sum_dotProduct]
    have : ∀ x ∈ S, jayV K π (page i k) x ⬝ᵥ (∑ y ∈ S, jayV K π (page i k) y)
        = π.a0 ^ 2 + π.a1 ^ 2 := by
      intro x hx
      rw [dotProduct_sum, Finset.sum_congr rfl fun y hy =>
        jay_jay_same π hcard (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2,
        Finset.sum_ite_eq, ite_eq_left hx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have e2 : (∑ x ∈ S, jayV K π (page i k) x) ⬝ᵥ etaV π (page i k) = 0 := by
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [jay_eta, ite_eq_right (Finset.mem_filter.1 hx).2]
  have e3 := eta_eta_page (π := π) hi k k
  rw [ite_eq_left rfl] at e3
  rw [riskV_sub hi, ← hS]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, e1, e2,
    dotProduct_comm (etaV π (page i k)) (∑ x ∈ S, jayV K π (page i k) x), e3]
  have h1 : 0 ≤ π.a0 ^ 2 + π.a1 ^ 2 := by positivity
  have h2 : 0 ≤ π.β ^ 2 + π.g ^ 2 := by positivity
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ)
  have : (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (S.card * (π.a0 ^ 2 + π.a1 ^ 2)) - (N : ℝ)⁻¹ * L * 0)
      - (N : ℝ)⁻¹ * L * ((N : ℝ)⁻¹ * 0
        - (N : ℝ)⁻¹ * L * (L⁻¹ * (L⁻¹ * ((π.β ^ 2 + π.g ^ 2) * L))))
      = (S.card * (π.a0 ^ 2 + π.a1 ^ 2) + L * (π.β ^ 2 + π.g ^ 2)) / (N * N) := by
    field_simp; ring
  rw [this, div_le_div_iff₀ (by positivity) hN]
  nlinarith [mul_le_mul_of_nonneg_right hc h1, mul_le_mul_of_nonneg_right hLN h2]

lemma avg_dot_le {κ : Type*} [Fintype κ] {τ : Type*} [Fintype τ] [Nonempty τ] (d : τ → κ → ℝ) {M : ℝ}
    (h : ∀ t, d t ⬝ᵥ d t ≤ M) :
    ((Fintype.card τ : ℝ)⁻¹ • ∑ t, d t) ⬝ᵥ ((Fintype.card τ : ℝ)⁻¹ • ∑ t, d t) ≤ M := by
  have hc : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ s t, d s ⬝ᵥ d t ≤ M := fun s t => by
    have h2 := dot_self_nonneg (d s - d t)
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (d t) (d s)] at h2
    linarith [h s, h t]
  rw [smul_dotProduct, dotProduct_smul, sum_dotProduct]
  simp only [dotProduct_sum, smul_eq_mul]
  calc _ ≤ (Fintype.card τ : ℝ)⁻¹ * ((Fintype.card τ : ℝ)⁻¹ * ∑ _s : τ, ∑ _t : τ, M) := by
        gcongr with s _ t _; exact h1 s t
    _ = M := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- Coefficient vector of the difference between the target and the ideal target. -/
noncomputable def dltV (π : HPar) (i : Pt K b → Fin N) : Crd N → ℝ :=
  (K : ℝ)⁻¹ • ∑ k, (riskV π i k - etaV π (page i k))

lemma dltV_sq [NeZero N] (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    dltV π i ⬝ᵥ dltV π i ≤ (π.a0 ^ 2 + π.a1 ^ 2 + (π.β ^ 2 + π.g ^ 2)) / N := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have h := avg_dot_le (fun k => riskV π i k - etaV π (page i k)) fun k => riskV_sub_sq hi hK hb k
  rw [Fintype.card_fin] at h
  exact h

lemma tgtV_eq (hK : 1 ≤ K) (hb : 1 ≤ b) (i : Pt K b → Fin N) :
    tgtV π i = idV π i + ∑ s, (fun _ : Pt K b => ((K : ℝ) * b)⁻¹) s • tV π i s + dltV π i := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h1 : ∑ p : Pt K b, etaV π (page i p.1) = (b : ℝ) • ∑ k, etaV π (page i k) := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_smul_eq_nsmul]
  unfold tgtV dltV idV
  simp only [tV_eq, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_smul,
    Finset.sum_sub_distrib, smul_sub]
  have h2 : ((K : ℝ) * b)⁻¹ * b = (K : ℝ)⁻¹ := by field_simp
  rw [h2, neg_smul]
  abel

end Data
end PriceOfTable.BB
