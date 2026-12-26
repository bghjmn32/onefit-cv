import PriceLean.Sample
/-! # The extremal rule: covariances of table and error -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- Matches the parameters to `(D, c, B, A)`: `D` is the within-fold variance, `C = cD`,
`Cov(J,η) = BD`, `Var η = AD`. -/
structure Calib (K b : ℕ) (π : Par) (D c B A : ℝ) : Prop where
  hD : π.r0 ^ 2 + π.ap ^ 2 + π.am ^ 2 = D
  hc : π.ap ^ 2 * mu K b - π.am ^ 2 = c * D
  hB : π.r0 * π.r1 = B * D
  hA : π.r1 ^ 2 + π.r2 ^ 2 = A * D
  h0 : π.ap = 0 ∨ π.am = 0

/-- Covariances of the table in units of `D`: `1 + A/L` for one entry, `A/L` for two entries of
one fold, `c/L + 2B/L + A(K-2)b/L²` for two entries of different folds. -/
noncomputable def tcov (K b : ℕ) (c B A : ℝ) (p q : Pt K b) : ℝ :=
  if p = q then 1 + A / (((K - 1) * b : ℕ) : ℝ)
  else if p.1 = q.1 then A / (((K - 1) * b : ℕ) : ℝ)
  else c / (((K - 1) * b : ℕ) : ℝ) + 2 * B / (((K - 1) * b : ℕ) : ℝ)
    + A * (((K - 2) * b : ℕ) : ℝ) / (((K - 1) * b : ℕ) : ℝ) ^ 2

lemma ip_inl_hv (a : Pt K b) (t : Bool) (δ : Pt K b → Disc N) (E : Finset (Pt K b)) :
    ip (unitVec a (Sum.inl t)) (hv δ E) = 0 := by
  unfold hv; rw [ip_smul_right, ip_sum_right]; simp [ip_unitVec]

lemma ip_inl_hPlusV (a : Pt K b) (t : Bool) (δ : Pt K b → Disc N) (p : Pt K b) :
    ip (unitVec a (Sum.inl t)) (hPlusV δ p) = 0 := by
  unfold hPlusV; rw [ip_smul_right, ip_sum_right]; simp [ip_inl_hv]

lemma ip_inl_hMinusV (a : Pt K b) (t : Bool) (δ : Pt K b → Disc N) (p : Pt K b) :
    ip (unitVec a (Sum.inl t)) (hMinusV δ p) = 0 := by
  have e : ∀ x, ip (unitVec a (Sum.inl t)) (qv δ p x) = 0 := fun x => by
    unfold qv; simp only [ip_smul_right, ip_add_right, ip_unitVec]; simp
  unfold hMinusV; rw [ip_smul_right, ip_sum_right]; simp [e]

lemma ip_hPlusV_inl (a : Pt K b) (t : Bool) (δ : Pt K b → Disc N) (p : Pt K b) :
    ip (hPlusV δ p) (unitVec a (Sum.inl t)) = 0 := by rw [ip_comm, ip_inl_hPlusV]

lemma ip_hMinusV_inl (a : Pt K b) (t : Bool) (δ : Pt K b → Disc N) (p : Pt K b) :
    ip (hMinusV δ p) (unitVec a (Sum.inl t)) = 0 := by rw [ip_comm, ip_inl_hMinusV]

lemma ip_jV_jV {π : Par} (h0 : π.ap = 0 ∨ π.am = 0) (δ : Pt K b → Disc N) (p q : Pt K b) :
    ip (jV π δ p) (jV π δ q) = π.r0 ^ 2 * (if p = q then 1 else 0)
      + (π.ap ^ 2 * ip (hPlusV δ p) (hPlusV δ q) + π.am ^ 2 * ip (hMinusV δ p) (hMinusV δ q)) := by
  unfold jV
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_unitVec, ip_inl_hPlusV,
    ip_inl_hMinusV, ip_hPlusV_inl, ip_hMinusV_inl, and_true]
  rcases h0 with h | h <;> rw [h] <;> ring

theorem E_jV {𝔼 : Avg (Pt K b → Disc N)} (h : Cancel 𝔼) (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Par}
    {D c B A : ℝ} (hπ : Calib K b π D c B A) (p q : Pt K b) :
    𝔼.E (fun δ => ip (jV π δ p) (jV π δ q))
      = if p = q then D else if p.1 = q.1 then 0 else c * D / (((K - 1) * b : ℕ) : ℝ) := by
  simp only [ip_jV_jV hπ.h0, 𝔼.add, 𝔼.mul, 𝔼.const, E_hPlusV h hK hb, E_hMinusV h hK hb]
  split_ifs
  · rw [← hπ.hD]; ring
  · ring
  · rw [← hπ.hc]; ring

lemma ip_jV_eV {π : Par} {D c B A : ℝ} (hπ : Calib K b π D c B A) (δ : Pt K b → Disc N)
    (p a : Pt K b) : ip (jV π δ p) (eV π a) = if p = a then B * D else 0 := by
  unfold jV eV
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_unitVec, ip_hPlusV_inl,
    ip_hMinusV_inl]
  rw [← hπ.hB]
  by_cases h : p = a
  · subst h; simp; ring
  · simp [h]

lemma ip_eV_eV {π : Par} {D c B A : ℝ} (hπ : Calib K b π D c B A) (a e : Pt K b) :
    ip (eV (N := N) π a) (eV π e) = if a = e then A * D else 0 := by
  unfold eV
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_unitVec]
  rw [← hπ.hA]
  by_cases h : a = e <;> simp [h]
  ring

section Good
variable {δ : Pt K b → Disc N} {π : Par} {D c B A : ℝ}

lemma ip_jV_good (hδ : Good δ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (p q : Pt K b) :
    ip (jV π δ p) (jV π δ q)
      = if p = q then D else if p.1 = q.1 then 0 else c * D / (((K - 1) * b : ℕ) : ℝ) :=
  E_jV (cancel_at hδ) hK hb hπ p q

lemma L_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < K - 1) hb

lemma sum_eV_right (hπ : Calib K b π D c B A) (p : Pt K b) (k : Fin K) :
    ∑ a ∈ outFold K b k, ip (jV π δ p) (eV π a) = if p.1 = k then 0 else B * D := by
  simp only [ip_jV_eV hπ, Finset.sum_ite_eq, mem_outFold]
  by_cases h : p.1 = k <;> simp [h]

lemma sum_eV_eV (hπ : Calib K b π D c B A) (k l : Fin K) :
    ∑ a ∈ outFold K b k, ∑ e ∈ outFold K b l, ip (eV (N := N) π a) (eV π e)
      = (if k = l then (((K - 1) * b : ℕ) : ℝ) else (((K - 2) * b : ℕ) : ℝ)) * (A * D) := by
  simp only [ip_eV_eV hπ, Finset.sum_ite_eq]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  by_cases h : k = l
  · subst h; simp only [Finset.inter_self, card_outFold, ite_true]
  · simp only [card_out_inter h, h, ite_false]

theorem ip_tabV (hδ : Good δ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (p q : Pt K b) :
    ip (tabV π δ p) (tabV π δ q) = D * tcov K b c B A p q := by
  have hL := (L_pos hK hb).ne'
  have s1 : ip (jV π δ p) (∑ a ∈ outFold K b q.1, eV π a) = if p.1 = q.1 then 0 else B * D := by
    rw [ip_sum_right]; exact sum_eV_right hπ p q.1
  have s2 : ip (∑ a ∈ outFold K b p.1, eV π a) (jV π δ q) = if q.1 = p.1 then 0 else B * D := by
    rw [ip_comm, ip_sum_right]; exact sum_eV_right hπ q p.1
  have s3 : ip (∑ a ∈ outFold K b p.1, eV (N := N) π a) (∑ a ∈ outFold K b q.1, eV π a)
      = (if p.1 = q.1 then (((K - 1) * b : ℕ) : ℝ) else (((K - 2) * b : ℕ) : ℝ)) * (A * D) := by
    rw [ip_sum_left]; simp only [ip_sum_right]; exact sum_eV_eV hπ p.1 q.1
  unfold tabV
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, s1, s2, s3,
    ip_jV_good hδ hK hb hπ]
  unfold tcov
  by_cases h : p = q
  · subst h; simp only [ite_true]; field_simp; ring
  · by_cases hf : p.1 = q.1
    · simp only [h, hf, ite_true, ite_false]; field_simp; ring
    · simp only [h, hf, Ne.symm hf, ite_false]; field_simp; ring

lemma sum_jV_right (hδ : Good δ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (p : Pt K b) :
    ∑ q, ip (jV π δ p) (jV π δ q) = (1 + c) * D := by
  have hL := (L_pos hK hb).ne'
  have e : ∀ q, ip (jV π δ p) (jV π δ q) = (if p = q then D else 0)
      + (if q ∈ outFold K b p.1 then c * D / (((K - 1) * b : ℕ) : ℝ) else 0) := fun q => by
    rw [ip_jV_good hδ hK hb hπ]
    by_cases h : p = q
    · subst h; simp [notMem_outFold]
    · by_cases hf : p.1 = q.1
      · have : q ∉ outFold K b p.1 := fun t => mem_outFold.1 t hf.symm
        rw [ite_eq_right h, ite_eq_left hf, ite_eq_right h, ite_eq_right this, add_zero]
      · have : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
        rw [ite_eq_right h, ite_eq_right hf, ite_eq_right h, ite_eq_left this, zero_add]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul]
  field_simp

theorem ip_tabV_errV (hδ : Good δ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (p : Pt K b) :
    ip (tabV π δ p) (errV π δ) = -((1 + c + B) * D / ((K : ℝ) * b)) := by
  have hL := (L_pos hK hb).ne'
  have e1 : ∀ a, ∑ q, ip (eV π a) (jV π δ q) = B * D := fun a => by
    simp only [ip_comm (eV π _) (jV π δ _), ip_jV_eV hπ]; simp
  unfold tabV errV
  rw [ip_smul_right, ip_add_left, ip_sum_right, sum_jV_right hδ hK hb hπ, ip_smul_left, ip_sum_left]
  simp only [ip_sum_right, e1, Finset.sum_const, card_outFold, nsmul_eq_mul]
  field_simp

theorem ip_errV_errV (hδ : Good δ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) :
    ip (errV π δ) (errV π δ) = (1 + c) * D / ((K : ℝ) * b) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold errV
  rw [ip_smul_left, ip_smul_right, ip_sum_left]
  simp only [ip_sum_right, sum_jV_right hδ hK hb hπ, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

end Good

theorem tcov_same {K b : ℕ} {c c' B B' A : ℝ} (h : c + 2 * B = c' + 2 * B') (p q : Pt K b) :
    tcov K b c B A p q = tcov K b c' B' A p q := by
  unfold tcov
  split_ifs
  · rfl
  · rfl
  · rw [← add_div, ← add_div, h]

end PriceOfTable
