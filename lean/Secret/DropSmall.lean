import Secret.RawMom
/-! # The small terms of the output weights

`vk` is the tensor part of the output weights with coefficient one: all other hidden terms are
switched off. `drop_small` bounds the mean square of `w_k - V_k`; `drop_small_ev` is the same
statement in the order of quantifiers of the blocks. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

section Coef

/-- Tensor part `V_k` of the output weights, with coefficient one. -/
noncomputable def vk (hard : Bool) (h : Secrets K d) (ξ : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ := wh0 hard 0 0 h ξ k

theorem measurable_vk (hard : Bool) (k : Fin K) : Measurable fun q : Secrets K d × (Pt K b → Raw d) => vk hard q.1 q.2 k :=
  measurable_wh0 hard 0 0 k

/-- Coefficients of `⟨p, V_k⟩` on the hidden normals. -/
noncomputable def cV0 (hard : Bool) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) : Hid K d → ℝ :=
  fun i => sc d * Sum.elim (fun q => (√(K : ℝ))⁻¹ * cT hard (avec x k) p q) (fun _ => 0) i

theorem cV_zero (hard : Bool) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) : cV hard 0 0 x k p η = cV0 hard x k p := by
  have z1 : ((0 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) = 0 := by rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
  have z2 : ((0 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 0 := by rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
  funext i
  unfold cV0 cV cR
  rw [z1, z2]
  rcases i with q | q | q | i <;> simp

/-- `⟨p, V_k⟩` as a linear function of the hidden normals. -/
theorem dot_vk (hK : 2 ≤ K) (hb : 1 ≤ b) (hard : Bool) (y : Hid K d → ℝ) (v : Fin d → ℝ) (ξ : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) :
    dot p (vk hard (y, v) ξ k) = dot (cV0 hard (shift v ξ) k p) y := by
  have h1 : dot p (vk hard (y, v) ξ k) = ∑ j, p j * dot (cV hard 0 0 (shift v ξ) k (Pi.single j 1) (meanOf v j)) y :=
    Finset.sum_congr rfl fun j _ => by rw [← wvec_eq hK hb]; rfl
  rw [h1, ← cV_zero hard (shift v ξ) k p (dot p (meanOf v))]
  have h2 : cV hard 0 0 (shift v ξ) k p (dot p (meanOf v)) = fun i => ∑ j, p j * cV hard 0 0 (shift v ξ) k (Pi.single j 1) (meanOf v j) i :=
    funext fun i => (cV_coord hard 0 0 (shift v ξ) k p (meanOf v) i).symm
  rw [h2, NetPrice.dot_sum_left univ (fun j i => p j * cV hard 0 0 (shift v ξ) k (Pi.single j 1) (meanOf v j) i)]
  exact Finset.sum_congr rfl fun j _ => (NetPrice.dot_smul_left _ _ _).symm

/-- Covariance of `⟨p, V_k⟩` and `⟨p', V_l⟩` over the hidden normals, for two sets of raw data. -/
theorem dot_cV0 (hard : Bool) (x x' : Pt K b → Raw d) (k l : Fin K) (p p' : Fin d → ℝ) :
    dot (cV0 hard x k p) (cV0 hard x' l p') = (d : ℝ)⁻¹ * (dot (avec x k) (avec x' l) ^ (K - 1) * dot p p'
      + if hard then ((K : ℝ) - 1) * (dot (avec x k) (avec x' l) ^ (K - 2) * (dot p (avec x' l) * dot (avec x k) p')) else 0) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have h1 : dot (cV0 hard x k p) (cV0 hard x' l p') = sc d ^ 2 * ((√(K : ℝ))⁻¹ ^ 2 * dot (cT (K := K) hard (avec x k) p) (cT hard (avec x' l) p')) := by
    unfold cV0
    rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right, sq, mul_assoc]
    congr 2
    unfold dot
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 : sc d ^ 2 = (d : ℝ)⁻¹ := by unfold sc; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [h1, h2, dot_cT, inv_pow, Real.sq_sqrt hK.le]
  congr 1
  field_simp

/-- Coefficients of `⟨p, w_k - V_k⟩` on the hidden normals. -/
noncomputable def cGap (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) : Hid K d → ℝ :=
  fun i => sc d * Sum.elim (fun q => (√(1 - e0) - 1) * (√(K : ℝ))⁻¹ * cT hard (avec x k) p q) (cR e0 κ x k p η) i

theorem cGap_eq (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) (i : Hid K d) :
    cV hard e0 κ x k p η i - cV0 hard x k p i = cGap hard e0 κ x k p η i := by
  unfold cV cV0 cGap
  rcases i with q | q
  · simp only [Sum.elim_inl]; ring
  · simp only [Sum.elim_inr]; ring

theorem dot_cGap {e0 : ℝ} (he : 0 ≤ e0) (hard : Bool) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) :
    dot (cGap hard e0 κ x k p η) (cGap hard e0 κ x k p η) = (d : ℝ)⁻¹ * ((√(1 - e0) - 1) ^ 2 * (dot (avec x k) (avec x k) ^ (K - 1) * dot p p
        + if hard then ((K : ℝ) - 1) * (dot (avec x k) (avec x k) ^ (K - 2) * (dot p (avec x k) * dot (avec x k) p)) else 0)
      + dot (avec x k) (avec x k) * (e0 * dot p p + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * dot (mk x k p) (mk x k p)
        + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η))) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have h1 : dot (cGap hard e0 κ x k p η) (cGap hard e0 κ x k p η)
      = sc d ^ 2 * (((√(1 - e0) - 1) * (√(K : ℝ))⁻¹) ^ 2 * dot (cT (K := K) hard (avec x k) p) (cT hard (avec x k) p) + dot (cR e0 κ x k p η) (cR e0 κ x k p η)) := by
    unfold cGap
    rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right, sq, mul_assoc]
    congr 2
    unfold dot
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 : sc d ^ 2 = (d : ℝ)⁻¹ := by unfold sc; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [h1, h2, dot_cT, dot_cR he, mul_pow, inv_pow, Real.sq_sqrt hK.le]
  congr 2
  field_simp

/-- Mean square of `w_k - V_k` over the hidden normals, for fixed raw data. -/
theorem sum_cGap_le {e0 : ℝ} (hK : 2 ≤ K) (hd : 1 ≤ d) (he : 0 ≤ e0) (he1 : e0 ≤ 1) (hard : Bool) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (u : Fin d → ℝ) :
    ∑ j, dot (cGap hard e0 κ x k (Pi.single j 1) (u j)) (cGap hard e0 κ x k (Pi.single j 1) (u j))
      ≤ e0 * (K * dot (avec x k) (avec x k) ^ (K - 1) + dot (avec x k) (avec x k))
        + (d : ℝ)⁻¹ * (((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * (dot (avec x k) (avec x k) * hsM x k)
          + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (dot (avec x k) (avec x k) * dot u u)) := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set c := dot (avec x k) (avec x k) with hc
  have hc0 : 0 ≤ c := dot_self_nonneg _
  set c1 := ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2
  set c2 := ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2
  set t : ℝ := if hard then (K : ℝ) - 1 else 0 with ht
  have ht0 : 0 ≤ t := by rw [ht]; split_ifs <;> linarith
  have ht1 : t ≤ K - 1 := by rw [ht]; split_ifs <;> linarith
  have hp : c ^ (K - 2) * c = c ^ (K - 1) := by rw [← pow_succ]; congr 1; omega
  have e1 : ∀ j, dot (cGap hard e0 κ x k (Pi.single j 1) (u j)) (cGap hard e0 κ x k (Pi.single j 1) (u j))
      = (d : ℝ)⁻¹ * ((√(1 - e0) - 1) ^ 2 * (c ^ (K - 1) + t * c ^ (K - 2) * (avec x k j * avec x k j))
        + c * (e0 + c1 * dot (mk x k (Pi.single j 1)) (mk x k (Pi.single j 1)) + c2 * (u j * u j))) := fun j => by
    rw [dot_cGap he, dot_single_left, dot_single_right, dot_single_left, Pi.single_eq_same, ht]
    cases hard <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  have e2 : ∑ j, dot (cGap hard e0 κ x k (Pi.single j 1) (u j)) (cGap hard e0 κ x k (Pi.single j 1) (u j))
      = (√(1 - e0) - 1) ^ 2 * (c ^ (K - 1) * (1 + t / d)) + e0 * c + (d : ℝ)⁻¹ * (c1 * (c * hsM x k) + c2 * (c * dot u u)) := by
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ j, avec x k j * avec x k j = c from rfl, show ∑ j, u j * u j = dot u u from rfl,
      show ∑ j, dot (mk x k (Pi.single j 1)) (mk x k (Pi.single j 1)) = hsM x k from rfl, mul_assoc t, hp]
    field_simp
    ring
  have h1 : (√(1 - e0) - 1) ^ 2 ≤ e0 := by
    have h2 : √(1 - e0) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h3 : √(1 - e0) ^ 2 = 1 - e0 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - e0)]
  have h4 : 1 + t / d ≤ K := by
    have : t / d ≤ t := div_le_self ht0 hd0
    linarith
  have h5 : 0 ≤ c ^ (K - 1) := pow_nonneg hc0 _
  have h6 : (√(1 - e0) - 1) ^ 2 * (c ^ (K - 1) * (1 + t / d)) ≤ e0 * (K * c ^ (K - 1)) := by
    refine mul_le_mul h1 ?_ (by positivity) he
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h4 h5
  rw [e2]
  linarith

end Coef

section Average

/-- `w_k - V_k`. -/
noncomputable def gapW (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (ξ : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ :=
  fun j => wh0 hard e0 κ h ξ k j - vk hard h ξ k j

theorem measurable_gapW (hard : Bool) (e0 : ℝ) (κ : ℕ) (k : Fin K) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => gapW hard e0 κ q.1 q.2 k :=
  (measurable_wh0 hard e0 κ k).sub (measurable_vk hard k)

theorem gapW_apply (hK : 2 ≤ K) (hb : 1 ≤ b) (hard : Bool) (e0 : ℝ) (κ : ℕ) (y : Hid K d → ℝ) (v : Fin d → ℝ) (ξ : Pt K b → Raw d) (k : Fin K)
    (j : Fin d) : gapW hard e0 κ (y, v) ξ k j = dot (cGap hard e0 κ (shift v ξ) k (Pi.single j 1) (meanOf v j)) y := by
  have h1 : wh0 hard e0 κ (y, v) ξ k j = dot (cV hard e0 κ (shift v ξ) k (Pi.single j 1) (meanOf v j)) y := wvec_eq hK hb hard e0 κ y v (shift v ξ) k j
  have h2 : vk hard (y, v) ξ k j = dot (cV0 hard (shift v ξ) k (Pi.single j 1)) y := by rw [← dot_vk hK hb, dot_single_left]
  unfold gapW
  rw [h1, h2]
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← cGap_eq]; ring

/-- Constant of `drop_small`. -/
noncomputable def cDrop (K : ℕ) : ℝ := K * (2 ^ (K - 1) * gmom (K - 1)) + 2 * gmom 1 + 8 * gmom 2

theorem cDrop_nonneg (K : ℕ) : 0 ≤ cDrop K := by
  have h1 := gmom_nonneg (K - 1); have h2 := gmom_nonneg 1; have h3 := gmom_nonneg 2
  unfold cDrop; positivity

/-- **The small terms are small in mean square**, over hidden constants and sample. -/
theorem drop_small (S : Big K b d κ) {e0 : ℝ} (he : 0 ≤ e0) (he1 : e0 ≤ 1) (hard : Bool) (k : Fin K) :
    ∫⁻ q, ENNReal.ofReal (dot (gapW hard e0 κ q.1 q.2 k) (gapW hard e0 κ q.1 q.2 k)) ∂(prior K d).prod (sampleLaw K b (pop 0))
      ≤ ENNReal.ofReal (cDrop K * (e0 + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * κ + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / d)) := by
  have hκ := S.κ1; have hd := S.d1; have hb1 : 1 ≤ b := by exact_mod_cast S.b1
  have g1 := gmom_nonneg (K - 1); have g2 := gmom_nonneg 1; have g3 := gmom_nonneg 2
  rw [lint_split (measurable_dot₂ (measurable_gapW hard e0 κ k) (measurable_gapW hard e0 κ k)).ennreal_ofReal]
  set c1 := ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 with hc1
  set c2 := ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 with hc2
  have h1 : 0 ≤ c1 := sq_nonneg _
  have h2 : 0 ≤ c2 := sq_nonneg _
  have B := ((((lenA_mom S k (K - 1)).cmul (Nat.cast_nonneg K)).add (lenA_mom S k 1)).cmul he).fst.add
    ((((lenA_hsM_mom S k).cmul h1).add ((lenA_lenU_mom S k).fst.cmul h2)).cmul (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ d)))
  refine (lintegral_mono fun q => ?_).trans (B.le.trans (ENNReal.ofReal_le_ofReal ?_))
  · have e1 : ∀ y : Hid K d → ℝ, dot (gapW hard e0 κ (y, vOf q) (xiOf q) k) (gapW hard e0 κ (y, vOf q) (xiOf q) k)
        = ∑ j, dot (cGap hard e0 κ (raw q) k (Pi.single j 1) (meanOf (vOf q) j)) y ^ 2 := fun y =>
      Finset.sum_congr rfl fun j _ => by rw [gapW_apply S.hK hb1, shift_raw, sq]
    simp only [e1]
    rw [lint_sum_sq']
    refine ENNReal.ofReal_le_ofReal ((sum_cGap_le S.hK S.d1' he he1 hard κ (raw q) k (meanOf (vOf q))).trans (le_of_eq ?_))
    rw [lenA_raw, lenU_raw, pow_one]
  · have e2 : (d : ℝ)⁻¹ * (c1 * (8 * κ * d * gmom 2) + c2 * (5 * gmom 2)) = 8 * gmom 2 * (c1 * κ) + 5 * gmom 2 * (c2 / d) := by field_simp
    rw [e2]
    have h3 : 0 ≤ c1 * κ := by positivity
    have h4 : 0 ≤ c2 / d := by positivity
    have h5 : 0 ≤ (K : ℝ) * (2 ^ (K - 1) * gmom (K - 1)) := by positivity
    unfold cDrop
    nlinarith [mul_nonneg h5 h3, mul_nonneg h5 h4, mul_nonneg g2 h3, mul_nonneg g2 h4, mul_nonneg g3 h3, mul_nonneg g3 h4, mul_nonneg g3 he]

theorem c1_sq {κ : ℕ} (hκ : 1 ≤ κ) : ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * κ = (√(κ : ℝ))⁻¹ := by
  have h : (0 : ℝ) < κ := by exact_mod_cast hκ
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, Real.sqrt_eq_rpow, ← Real.rpow_neg h.le]
  nth_rewrite 2 [← Real.rpow_one (κ : ℝ)]
  rw [← Real.rpow_add h]
  norm_num

/-- **The small terms are small**: first `e0`, then `κ`, then `b`. -/
theorem drop_small_ev (hK : 2 ≤ K) {ρ : ℝ} (hρ : 0 < ρ) : Ev fun e0 κ b => ∀ (hard : Bool) (k : Fin K),
    ∫⁻ q, ENNReal.ofReal (dot (gapW hard e0 κ q.1 q.2 k) (gapW hard e0 κ q.1 q.2 k)) ∂(prior K (dim K b κ)).prod (sampleLaw K b (pop 0)) ≤ ENNReal.ofReal ρ := by
  have hC := cDrop_nonneg K
  set η : ℝ := ρ / (3 * (cDrop K + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨min 1 η, lt_min one_pos hη0, fun e0 h0 hle => ⟨max 1 ⌈1 / η ^ 2⌉₊, fun κ hκ => ⟨max κ ⌈((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / η⌉₊, fun b hb hard k => ?_⟩⟩⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have S : Big K b (dim K b κ) κ := ⟨hK, hκ1, (le_max_left _ _).trans hb, dim_cast hK⟩
  refine (drop_small S h0.le (hle.trans (min_le_left _ _)) hard k).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd := S.d1; have hb1 := S.b1; have hk1 := S.κ1
  have h1 : ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * κ ≤ η := by
    rw [c1_sq hκ1]
    have h2 : 1 / η ^ 2 ≤ κ := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hκ)
    have h3 : 1 / η ≤ √(κ : ℝ) := Real.le_sqrt_of_sq_le (by rw [div_pow, one_pow]; exact h2)
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by linarith)) hη0, ← one_div]; exact h3
  have h4 : ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (dim K b κ : ℕ) ≤ η := by
    have h5 : ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / η ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
    have h6 : (b : ℝ) ≤ (dim K b κ : ℕ) := le_trans (by nlinarith) S.bd
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hη0] at h5
    nlinarith
  have h7 : e0 ≤ η := hle.trans (min_le_right _ _)
  have h8 : cDrop K * (3 * η) ≤ ρ := by
    rw [hη, show cDrop K * (3 * (ρ / (3 * (cDrop K + 1)))) = ρ * (cDrop K / (cDrop K + 1)) by field_simp]
    exact mul_le_of_le_one_right hρ.le ((div_le_one (by linarith)).2 (by linarith))
  exact (mul_le_mul_of_nonneg_left (by linarith) hC).trans h8

end Average

end Secret
