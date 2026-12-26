import OpenPrice.Counts
import PriceLean.TwoSteps.Monomials
/-! # The covariance matrix of the limit at `ε = 0` -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

/-! ## Covariance of functions of a uniform pattern -/

section Acov
variable {K b : ℕ}

/-- Covariance of two functions of a uniform pattern. -/
noncomputable def acov (φ ψ : Typ K b → ℝ) : ℝ := Av (fun σ => φ σ * ψ σ) - Av φ * Av ψ

lemma acov_comm (φ ψ : Typ K b → ℝ) : acov φ ψ = acov ψ φ := by
  unfold acov; rw [mul_comm (Av φ)]; simp only [mul_comm (φ _)]
lemma acov_add_left (φ φ' ψ : Typ K b → ℝ) : acov (fun σ => φ σ + φ' σ) ψ = acov φ ψ + acov φ' ψ := by
  unfold acov; simp only [add_mul, Av_add]; ring
lemma acov_mul_left (c : ℝ) (φ ψ : Typ K b → ℝ) : acov (fun σ => c * φ σ) ψ = c * acov φ ψ := by
  unfold acov; simp only [mul_assoc, Av_mul_left]; ring
lemma acov_const_left (c : ℝ) (ψ : Typ K b → ℝ) : acov (fun _ => c) ψ = 0 := by
  unfold acov; rw [Av_mul_left, Av_const]; ring
lemma acov_sum_left {τ : Type*} (s : Finset τ) (φ : τ → Typ K b → ℝ) (ψ : Typ K b → ℝ) :
    acov (fun σ => ∑ t ∈ s, φ t σ) ψ = ∑ t ∈ s, acov (φ t) ψ := by
  unfold acov
  simp only [Finset.sum_mul, Av_sum, Finset.sum_sub_distrib]
lemma acov_add_right (φ ψ ψ' : Typ K b → ℝ) : acov φ (fun σ => ψ σ + ψ' σ) = acov φ ψ + acov φ ψ' := by
  rw [acov_comm, acov_add_left, acov_comm ψ, acov_comm ψ']
lemma acov_mul_right (c : ℝ) (φ ψ : Typ K b → ℝ) : acov φ (fun σ => c * ψ σ) = c * acov φ ψ := by
  rw [acov_comm, acov_mul_left, acov_comm ψ]
lemma acov_const_right (c : ℝ) (φ : Typ K b → ℝ) : acov φ (fun _ => c) = 0 := by rw [acov_comm, acov_const_left]
lemma acov_sum_right {τ : Type*} (s : Finset τ) (φ : Typ K b → ℝ) (ψ : τ → Typ K b → ℝ) :
    acov φ (fun σ => ∑ t ∈ s, ψ t σ) = ∑ t ∈ s, acov φ (ψ t) := by
  rw [acov_comm, acov_sum_left]; exact Finset.sum_congr rfl fun t _ => acov_comm _ _

/-- Covariance of two sums of monomials: the number of coincidences. -/
lemma acov_chi {α β : Type*} (s : Finset α) (t : Finset β) (f : α → Finset (Pt K b)) (g : β → Finset (Pt K b))
    (hf : ∀ a ∈ s, f a ≠ ∅) :
    acov (fun σ => ∑ a ∈ s, chi (f a) σ) (fun σ => ∑ c ∈ t, chi (g c) σ)
      = ∑ a ∈ s, ∑ c ∈ t, if f a = g c then (1 : ℝ) else 0 := by
  rw [acov_sum_left]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [acov_sum_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold acov
  rw [Av_chi_mul, Av_chi, ite_eq_right (hf a ha), zero_mul, sub_zero]

/-- `e₂` of the training points of fold `k`. -/
noncomputable def HH (k : Fin K) (σ : Typ K b) : ℝ := esy 2 k (sv σ)
/-- `e_q` of the training points times the sign of the held-out point. -/
noncomputable def WW (r : ℕ) (i : Pt K b) (σ : Typ K b) : ℝ := esy r i.1 (sv σ) * sv σ i

lemma HH_chi (k : Fin K) : HH (b := b) k = fun σ => ∑ E ∈ (outFold K b k).powersetCard 2, chi E σ := rfl

lemma WW_chi (r : ℕ) (i : Pt K b) :
    WW r i = fun σ => ∑ G ∈ (outFold K b i.1).powersetCard r, chi (insert i G) σ := by
  funext σ
  unfold WW esy
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hi : i ∉ G := fun e => notMem_outFold i ((Finset.mem_powersetCard.1 hG).1 e)
  unfold chi
  rw [Finset.prod_insert hi]; ring

lemma ne_empty_of_card {E : Finset (Pt K b)} (h : 0 < E.card) : E ≠ ∅ := (Finset.card_pos.1 h).ne_empty

lemma acov_HH (k l : Fin K) : acov (HH (b := b) k) (HH l)
    = if k = l then Lr K b * (Lr K b - 1) / 2 else mr K b * (mr K b - 1) / 2 := by
  rw [HH_chi, HH_chi, acov_chi _ _ (fun E => E) (fun E => E) fun E hE =>
    ne_empty_of_card (by rw [(Finset.mem_powersetCard.1 hE).2]; norm_num)]
  have e : ∑ E ∈ (outFold K b k).powersetCard 2, ∑ F ∈ (outFold K b l).powersetCard 2, (if E = F then (1 : ℝ) else 0)
      = (((outFold K b k ∩ outFold K b l).card.choose 2 : ℕ) : ℝ) := by
    have i1 : ∀ E ∈ (outFold K b k).powersetCard 2, (∑ F ∈ (outFold K b l).powersetCard 2, (if E = F then (1 : ℝ) else 0))
        = if E ∈ (outFold K b l).powersetCard 2 then 1 else 0 := fun E _ => by rw [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl i1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.card_powersetCard]
    congr 2
    ext E
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [e, Nat.cast_choose_two]
  by_cases h : k = l
  · subst h
    rw [Finset.inter_self, card_outFold, ite_eq_left rfl]; rfl
  · rw [card_out_inter h, ite_eq_right h]; rfl

lemma acov_WW (r : ℕ) (i j : Pt K b) : acov (WW (r + 1) i) (WW (r + 1) j)
    = if i = j then (((K - 1) * b).choose (r + 1) : ℝ) else if i.1 = j.1 then 0 else (((K - 2) * b).choose r : ℝ) := by
  rw [WW_chi, WW_chi, acov_chi _ _ (fun G => insert i G) (fun G => insert j G) fun G _ => (Finset.insert_nonempty i G).ne_empty]
  exact count_shared_deg r i j

lemma acov_HW {h : ℕ} (hh : 1 ≤ h) (k : Fin K) (j : Pt K b) : acov (HH k) (WW (2 * h + 1) j) = 0 := by
  rw [HH_chi, WW_chi, acov_chi _ _ (fun E => E) (fun G => insert j G) fun E hE =>
    ne_empty_of_card (by rw [(Finset.mem_powersetCard.1 hE).2]; norm_num)]
  refine Finset.sum_eq_zero fun E hE => Finset.sum_eq_zero fun G hG => ite_eq_right fun e => ?_
  have h1 := (Finset.mem_powersetCard.1 hE).2
  have h2 := (Finset.mem_powersetCard.1 hG).2
  have hj : j ∉ G := fun e => notMem_outFold j ((Finset.mem_powersetCard.1 hG).1 e)
  rw [e, Finset.card_insert_of_notMem hj, h2] at h1
  omega

end Acov

/-! ## The covariance matrix of the limit -/

namespace Prm
variable {h : ℕ} {π : Prm h} {K b : ℕ}

/-- Covariance matrix of the limit. -/
noncomputable def gram (π : Prm h) (s t : Option (Pt K b)) : ℝ :=
  ∑ c, π.mco s c * π.mco t c + acov (fun σ : Typ K b => π.psi s (sv σ)) fun σ => π.psi t (sv σ)

lemma psi_some (hL : 0 < Lr K b) (i : Pt K b) : (fun σ : Typ K b => π.psi (some i) (sv σ))
    = fun σ => -π.ah + (-(2 * π.ah / Lr K b) * HH i.1 σ + π.aw * WW (2 * h + 1) i σ) := by
  funext σ
  show -(π.ah * (Lr K b * avgOut i.1 (sv σ) ^ 2)) + π.aw * (esy (2 * h + 1) i.1 (sv σ) * sv σ i) = _
  rw [avg_sq hL]; unfold HH WW; ring

lemma psi_none (hK : 2 ≤ K) (hL : 0 < Lr K b) : (fun σ : Typ K b => π.psi (none : Option (Pt K b)) (sv σ))
    = fun σ => -π.ah + -(2 * π.ah / (Lr K b * K)) * ∑ k, HH k σ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  funext σ
  show -(π.ah * ((∑ k : Fin K, Lr K b * avgOut k (sv σ) ^ 2) / K)) = _
  simp only [avg_sq hL]
  unfold HH
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

lemma acov_psi_some (hh : 1 ≤ h) (hL : 0 < Lr K b) (i j : Pt K b) :
    acov (fun σ : Typ K b => π.psi (some i) (sv σ)) (fun σ => π.psi (some j) (sv σ))
      = (2 * π.ah / Lr K b) ^ 2 * (if i.1 = j.1 then Lr K b * (Lr K b - 1) / 2 else mr K b * (mr K b - 1) / 2)
        + π.aw ^ 2 * (if i = j then (((K - 1) * b).choose (2 * h + 1) : ℝ)
          else if i.1 = j.1 then 0 else (((K - 2) * b).choose (2 * h) : ℝ)) := by
  rw [psi_some hL, psi_some hL, acov_add_left, acov_const_left, acov_add_right, acov_const_right, acov_add_left,
    acov_add_right, acov_add_right, acov_mul_left, acov_mul_left, acov_mul_left, acov_mul_left, acov_mul_right,
    acov_mul_right, acov_mul_right, acov_mul_right, acov_HH, acov_WW, acov_HW hh, acov_comm (WW (2 * h + 1) i), acov_HW hh]
  ring

lemma sum_HH (l : Fin K) : ∑ k, acov (HH (b := b) k) (HH l)
    = Lr K b * (Lr K b - 1) / 2 + ((K : ℝ) - 1) * (mr K b * (mr K b - 1) / 2) := by
  simp only [acov_HH]
  have e : ∀ k : Fin K, (if k = l then Lr K b * (Lr K b - 1) / 2 else mr K b * (mr K b - 1) / 2)
      = mr K b * (mr K b - 1) / 2 + if k = l then Lr K b * (Lr K b - 1) / 2 - mr K b * (mr K b - 1) / 2 else 0 := fun k => by
    by_cases hk : k = l <;> simp [hk]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma acov_psi_none (hh : 1 ≤ h) (hK : 2 ≤ K) (hL : 0 < Lr K b) (j : Pt K b) :
    acov (fun σ : Typ K b => π.psi (none : Option (Pt K b)) (sv σ)) (fun σ => π.psi (some j) (sv σ))
      = (2 * π.ah / Lr K b) ^ 2 / K * (Lr K b * (Lr K b - 1) / 2 + ((K : ℝ) - 1) * (mr K b * (mr K b - 1) / 2)) := by
  rw [psi_none hK hL, psi_some hL, acov_add_left, acov_const_left, acov_add_right, acov_const_right, acov_mul_left,
    acov_add_right, acov_mul_right, acov_mul_right, acov_sum_left, acov_sum_left, sum_HH,
    Finset.sum_eq_zero fun k _ => acov_HW hh k j]
  field_simp
  ring

lemma acov_psi_none' (hK : 2 ≤ K) (hL : 0 < Lr K b) :
    acov (fun σ : Typ K b => π.psi (none : Option (Pt K b)) (sv σ)) (fun σ => π.psi (none : Option (Pt K b)) (sv σ))
      = (2 * π.ah / Lr K b) ^ 2 / K * (Lr K b * (Lr K b - 1) / 2 + ((K : ℝ) - 1) * (mr K b * (mr K b - 1) / 2)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  rw [psi_none hK hL, acov_add_left, acov_const_left, acov_add_right, acov_const_right, acov_mul_left, acov_mul_right,
    acov_sum_right]
  simp only [acov_sum_left, sum_HH, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-! ### The part of the normal numbers -/

/-- Indicator that `a` is outside the fold of `i`. -/
def oo (i a : Pt K b) : ℝ := if a.1 = i.1 then 0 else 1

lemma mco_split (i a : Pt K b) : π.mco (some i) (some a) = π.σ₀ * ((if i = a then 1 else 0) - π.cb / Lr K b * oo i a) := by
  show π.σ₀ * ((if i = a then 1 else 0) - if a.1 = i.1 then 0 else π.cb / Lr K b) = _
  unfold oo
  by_cases h : a.1 = i.1
  · rw [ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, mul_one]

lemma sum_oo (i : Pt K b) : ∑ a : Pt K b, oo i a = Lr K b := by
  have e : ∀ a : Pt K b, oo i a = if a ∈ outFold K b i.1 then 1 else 0 := fun a => by
    unfold oo; by_cases h : a.1 = i.1 <;> simp [h, mem_outFold]
  simp only [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, card_outFold]; rfl

lemma sum_oo_mul (i j : Pt K b) : ∑ a : Pt K b, oo i a * oo j a = if i.1 = j.1 then Lr K b else mr K b := by
  have e : ∀ a : Pt K b, oo i a * oo j a = if a ∈ outFold K b i.1 ∩ outFold K b j.1 then 1 else 0 := fun a => by
    unfold oo
    by_cases h1 : a.1 = i.1
    · rw [ite_eq_left h1, zero_mul, ite_eq_right]
      intro h; exact mem_outFold.1 (Finset.mem_inter.1 h).1 h1
    · by_cases h2 : a.1 = j.1
      · rw [ite_eq_left h2, mul_zero, ite_eq_right]
        intro h; exact mem_outFold.1 (Finset.mem_inter.1 h).2 h2
      · rw [ite_eq_right h1, ite_eq_right h2, mul_one, ite_eq_left]
        exact Finset.mem_inter.2 ⟨mem_outFold.2 h1, mem_outFold.2 h2⟩
  simp only [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h : i.1 = j.1
  · rw [h, Finset.inter_self, card_outFold, ite_eq_left rfl]; rfl
  · rw [card_out_inter h, ite_eq_right h]; rfl

lemma mco_some_some (hK : 2 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    ∑ a : Pt K b, π.mco (some i) (some a) * π.mco (some j) (some a)
      = π.σ₀ ^ 2 * ((if i = j then 1 else 0) + if i.1 = j.1 then π.cb ^ 2 / Lr K b
        else -(2 * π.cb / Lr K b) + π.cb ^ 2 * mr K b / Lr K b ^ 2) := by
  have hL := Lr_pos hK hb
  have e : ∀ a : Pt K b, π.mco (some i) (some a) * π.mco (some j) (some a)
      = π.σ₀ ^ 2 * ((if i = a then (if j = a then 1 else 0) else 0) - π.cb / Lr K b * (if i = a then oo j a else 0)
        - π.cb / Lr K b * (if j = a then oo i a else 0) + (π.cb / Lr K b) ^ 2 * (oo i a * oo j a)) := fun a => by
    rw [mco_split, mco_split]
    by_cases h1 : i = a <;> by_cases h2 : j = a <;> simp only [h1, h2, ite_true, ite_false] <;> ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_oo_mul]
  unfold oo
  by_cases h : i.1 = j.1
  · have h' : j.1 = i.1 := h.symm
    rw [ite_eq_left h, ite_eq_left h', ite_eq_left h, ite_eq_left h]
    simp only [eq_comm (a := j) (b := i)]
    field_simp
    ring
  · have h' : ¬j.1 = i.1 := fun e => h e.symm
    rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h]
    simp only [eq_comm (a := j) (b := i)]
    field_simp
    ring

lemma mco_none_some (hK : 2 ≤ K) (hb : 1 ≤ b) (j : Pt K b) :
    ∑ a : Pt K b, π.mco none (some a) * π.mco (some j) (some a) = -(π.σ₀ ^ 2 * π.cb * (1 - π.cb) / (K * b)) := by
  have hL := Lr_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : ∀ a : Pt K b, π.mco none (some a) * π.mco (some j) (some a)
      = -(π.σ₀ ^ 2 * π.cb / (K * b)) * ((if j = a then 1 else 0) - π.cb / Lr K b * oo j a) := fun a => by
    rw [mco_split]
    show -(π.cb * π.σ₀ / (K * b)) * _ = _
    ring
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_oo]
  field_simp

lemma mco_none_none (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∑ a : Pt K b, π.mco none (some a) * π.mco none (some a) = π.σ₀ ^ 2 * π.cb ^ 2 / (K * b) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [mco, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-! ### The matrix -/

/-- `x = c̄/(K-1)`, `L = (K-1) b`, `m = (K-2) b`. -/
lemma Lr_eq (hK : 2 ≤ K) : Lr K b = ((K : ℝ) - 1) * b := by
  unfold Lr; push_cast [Nat.cast_sub (by omega : 1 ≤ K)]; ring
lemma mr_eq (hK : 2 ≤ K) : mr K b = ((K : ℝ) - 2) * b := by
  unfold mr; push_cast [Nat.cast_sub hK]; ring

/-- Two held-out residuals: covariance `β`, plus `D` on the diagonal. This is where `(★)` enters. -/
theorem gram_some_some (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    π.gram (some i) (some j) = π.β K b + if i = j then π.D K b else 0 := by
  have hL := Lr_pos hK hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hs := hπ.star
  unfold gram
  rw [Fintype.sum_option, mco_some_some hK hb, acov_psi_some hh hL]
  show (1 - π.cb) * π.τH * ((1 - π.cb) * π.τH) + _ + _ = _
  unfold β D
  set x := π.cb / ((K : ℝ) - 1) with hx
  have ex : π.cb = x * ((K : ℝ) - 1) := by rw [hx]; field_simp
  have m1 : π.cb ^ 2 / Lr K b = x ^ 2 * ((K : ℝ) - 1) / b := by rw [ex, Lr_eq hK]; field_simp
  have m2 : -(2 * π.cb / Lr K b) + π.cb ^ 2 * mr K b / Lr K b ^ 2 = (-2 * x + x ^ 2 * ((K : ℝ) - 2)) / b := by
    rw [ex, Lr_eq hK, mr_eq hK]; field_simp
  rw [m1, m2]
  have hL2 : Lr K b ≠ 0 := hL.ne'
  by_cases h1 : i = j
  · subst h1
    simp only [ite_true]
    field_simp at hs ⊢
    linear_combination hs
  · by_cases h2 : i.1 = j.1
    · simp only [h1, h2, ite_true, ite_false]
      field_simp at hs ⊢
      linear_combination hs
    · simp only [h1, h2, ite_false]
      field_simp
      ring

lemma Q_pos (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < π.D K b / (K * b) + π.β K b := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have := hπ.σ₀_pos
  have := hπ.β_pos
  have : 0 < π.D K b := by unfold D; positivity
  positivity

lemma D_pos (hπ : π.Valid K b) : 0 < π.D K b := by
  have := hπ.σ₀_pos
  unfold D; positivity

/-- Target and held-out residual. -/
theorem gram_none_some (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (j : Pt K b) :
    π.gram none (some j) = π.γ K b * (π.D K b / (K * b) + π.β K b) := by
  have hL := Lr_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hs := hπ.star
  have hQ := Q_pos hπ hK hb
  have e1 : π.γ K b * (π.D K b / (K * b) + π.β K b) = π.D K b / (K * b) + π.β K b - π.ϖ K b := by
    unfold γ
    generalize π.D K b / (K * b) + π.β K b = Q at hQ ⊢
    have := hQ.ne'
    field_simp
  rw [e1]
  unfold gram
  rw [Fintype.sum_option, mco_none_some hK hb, acov_psi_none hh hK hL]
  show (1 - π.cb) * π.τH * ((1 - π.cb) * π.τH) + _ + _ = _
  unfold ϖ C β
  set x := π.cb / ((K : ℝ) - 1) with hx
  have ex : π.cb = x * ((K : ℝ) - 1) := by rw [hx]; field_simp
  rw [Lr_eq hK, mr_eq hK] at hs ⊢
  generalize π.D K b = D
  rw [ex]
  linear_combination (norm := (field_simp; ring)) (1 / (K : ℝ)) * hs

/-- Variance of the target. -/
theorem gram_none_none (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    π.gram (K := K) (b := b) none none = π.s2 K b + π.γ K b ^ 2 * (π.D K b / (K * b) + π.β K b) := by
  have hL := Lr_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hs := hπ.star
  have hQ := Q_pos hπ hK hb
  have e1 : π.s2 K b + π.γ K b ^ 2 * (π.D K b / (K * b) + π.β K b)
      = (π.D K b + π.C K b) / (K * b) + (π.D K b / (K * b) + π.β K b) - 2 * π.ϖ K b := by
    unfold γ s2
    generalize π.D K b / (K * b) + π.β K b = Q at hQ ⊢
    have := hQ.ne'
    field_simp
    ring
  rw [e1]
  unfold gram
  rw [Fintype.sum_option, mco_none_none hK hb, acov_psi_none' hK hL]
  show (1 - π.cb) * π.τH * ((1 - π.cb) * π.τH) + _ + _ = _
  unfold ϖ C β
  set x := π.cb / ((K : ℝ) - 1) with hx
  have ex : π.cb = x * ((K : ℝ) - 1) := by rw [hx]; field_simp
  rw [Lr_eq hK, mr_eq hK] at hs ⊢
  generalize π.D K b = D
  rw [ex]
  linear_combination (norm := (field_simp; ring)) (1 / (K : ℝ)) * hs

/-! ### The limit and the reference law as linear images of standard normal vectors -/

/-- Coefficients of the limit: patterns and normal numbers. -/
noncomputable def uu (π : Prm h) (t : Option (Pt K b)) (c : Typ K b ⊕ Option (Pt K b)) : ℝ :=
  c.elim (fun σ => (√(Fintype.card (Typ K b) : ℝ))⁻¹ * (π.psi t (sv σ) - Av fun τ : Typ K b => π.psi t (sv τ))) (π.mco t)

lemma uu_mul (s t : Option (Pt K b)) : ∑ c, π.uu s c * π.uu t c = π.gram s t := by
  have hN := card_Typ_pos (K := K) (b := b)
  rw [Fintype.sum_sum_type]
  unfold gram
  rw [add_comm]
  congr 1
  unfold uu
  simp only [Sum.elim_inl]
  set N : ℝ := (Fintype.card (Typ K b) : ℝ) with hNd
  have hs : (√N)⁻¹ * (√N)⁻¹ = N⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hN.le]
  set f : Typ K b → ℝ := fun σ => π.psi s (sv σ) with hf
  set g : Typ K b → ℝ := fun σ => π.psi t (sv σ) with hg
  have e : ∀ σ : Typ K b, (√N)⁻¹ * (f σ - Av f) * ((√N)⁻¹ * (g σ - Av g))
      = N⁻¹ * (f σ * g σ) - N⁻¹ * (Av g * f σ) - N⁻¹ * (Av f * g σ) + N⁻¹ * (Av f * Av g) := fun σ => by
    rw [← hs]; ring
  have A1 : ∀ φ : Typ K b → ℝ, N⁻¹ * ∑ σ, φ σ = Av φ := fun φ => by unfold Av; rw [← hNd]; field_simp
  show ∑ σ : Typ K b, (√N)⁻¹ * (f σ - Av f) * ((√N)⁻¹ * (g σ - Av g)) = acov f g
  have A2 : ∀ (c : ℝ) (φ : Typ K b → ℝ), ∑ σ, N⁻¹ * (c * φ σ) = c * Av φ := fun c φ => by
    rw [← A1, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
  have A3 : ∑ _σ : Typ K b, N⁻¹ * (Av f * Av g) = Av f * Av g := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNd]; field_simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [A2, A2, A3, ← Finset.mul_sum, A1]
  unfold acov
  ring

/-- The conditional variance of the target given the table is nonnegative. -/
theorem s2_nonneg (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 ≤ π.s2 K b := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set y := π.γ K b / (K * b) with hy
  have h0 : 0 ≤ ∑ c, (π.uu (none : Option (Pt K b)) c - y * ∑ i : Pt K b, π.uu (some i) c) ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  have e : ∑ c, (π.uu (none : Option (Pt K b)) c - y * ∑ i : Pt K b, π.uu (some i) c) ^ 2
      = π.gram (none : Option (Pt K b)) none - 2 * y * ∑ i : Pt K b, π.gram none (some i)
        + y ^ 2 * ∑ i : Pt K b, ∑ j : Pt K b, π.gram (some i) (some j) := by
    have e1 : ∀ c, (π.uu (none : Option (Pt K b)) c - y * ∑ i : Pt K b, π.uu (some i) c) ^ 2
        = π.uu (none : Option (Pt K b)) c * π.uu none c - 2 * y * ∑ i : Pt K b, π.uu none c * π.uu (some i) c
          + y ^ 2 * ∑ i : Pt K b, ∑ j : Pt K b, π.uu (some i) c * π.uu (some j) c := fun c => by
      rw [← Finset.mul_sum, ← Finset.sum_mul_sum]; ring
    have e2 : ∑ c, ∑ i : Pt K b, π.uu none c * π.uu (some i) c = ∑ i : Pt K b, π.gram none (some i) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => uu_mul _ _
    have e3 : ∑ c, ∑ i : Pt K b, ∑ j : Pt K b, π.uu (some i) c * π.uu (some j) c
        = ∑ i : Pt K b, ∑ j : Pt K b, π.gram (some i) (some j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => uu_mul _ _
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, e2, e3, uu_mul]
  rw [e, gram_none_none hπ hK hb] at h0
  simp only [gram_none_some hπ hh hK hb, gram_some_some hπ hh hK hb, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true] at h0
  push_cast at h0
  have e2 : π.s2 K b + π.γ K b ^ 2 * (π.D K b / (K * b) + π.β K b)
      - 2 * y * ((K : ℝ) * b * (π.γ K b * (π.D K b / (K * b) + π.β K b)))
      + y ^ 2 * ((K : ℝ) * b * ((K : ℝ) * b * π.β K b) + (K : ℝ) * b * π.D K b) = π.s2 K b := by
    rw [hy]; field_simp; ring
  rwa [e2] at h0

/-- Coefficients of the reference law. -/
noncomputable def refc (π : Prm h) (t : Option (Pt K b)) (c : Option (Option (Pt K b))) : ℝ :=
  match t, c with
  | some _, none => 0
  | some _, some none => √(π.β K b)
  | some i, some (some j) => if i = j then √(π.D K b) else 0
  | none, none => -√(π.s2 K b)
  | none, some none => π.γ K b * √(π.β K b)
  | none, some (some _) => π.γ K b * √(π.D K b) / (K * b)

lemma refc_mul (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (s t : Option (Pt K b)) :
    ∑ c, π.refc s c * π.refc t c = π.gram s t := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have qβ := Real.mul_self_sqrt hπ.β_pos.le
  have qD := Real.mul_self_sqrt (D_pos hπ).le
  have qs := Real.mul_self_sqrt (s2_nonneg hπ hh hK hb)
  have key : ∀ j : Pt K b, ∑ c, π.refc none c * π.refc (some j) c = π.gram none (some j) := fun j => by
    rw [gram_none_some hπ hh hK hb, Fintype.sum_option, Fintype.sum_option]
    show -√(π.s2 K b) * 0 + (π.γ K b * √(π.β K b) * √(π.β K b)
      + ∑ a : Pt K b, π.γ K b * √(π.D K b) / (K * b) * (if j = a then √(π.D K b) else 0)) = _
    rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
    linear_combination π.γ K b * qβ + π.γ K b / (K * b) * qD
  have sym : ∀ s t, π.gram (K := K) (b := b) s t = π.gram t s := fun s t => by
    unfold gram; rw [acov_comm]; simp only [mul_comm (π.mco s _)]
  cases s with
  | none =>
    cases t with
    | none =>
      rw [gram_none_none hπ hK hb, Fintype.sum_option, Fintype.sum_option]
      show -√(π.s2 K b) * -√(π.s2 K b) + (π.γ K b * √(π.β K b) * (π.γ K b * √(π.β K b))
        + ∑ _a : Pt K b, π.γ K b * √(π.D K b) / (K * b) * (π.γ K b * √(π.D K b) / (K * b))) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have e : (K : ℝ) * b * (π.γ K b * √(π.D K b) / (K * b) * (π.γ K b * √(π.D K b) / (K * b)))
          = π.γ K b ^ 2 / (K * b) * (√(π.D K b) * √(π.D K b)) := by field_simp
      rw [e]
      linear_combination qs + π.γ K b ^ 2 * qβ + π.γ K b ^ 2 / (K * b) * qD
    | some j => exact key j
  | some i =>
    cases t with
    | none => rw [sym, ← key i]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    | some j =>
      rw [gram_some_some hπ hh hK hb, Fintype.sum_option, Fintype.sum_option]
      show 0 * 0 + (√(π.β K b) * √(π.β K b)
        + ∑ a : Pt K b, (if i = a then √(π.D K b) else 0) * (if j = a then √(π.D K b) else 0)) = _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        linear_combination qβ + qD
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
        linear_combination qβ

end Prm

end OpenPrice
