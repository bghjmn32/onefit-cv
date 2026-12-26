import Secret.PostFibre
import Secret.GramBd
/-! # The posterior block

`posteriorBlock`: given good raw data, the part of the unknown mean that the data do not reveal only
adds independent normal noise to the scaled error. -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal Topology

namespace Secret

variable {K b d : ℕ}

theorem measurable_replPair {B : Type*} [MeasurableSpace B] :
    Measurable fun q : (Hid K d → ℝ) × ((Fin d × Fin d → ℝ) × B) => (repl q.1 q.2.1, q.2.2) := by
  have h1 : Measurable fun q : (Hid K d → ℝ) × ((Fin d × Fin d → ℝ) × B) => (q.1, q.2.1) := by fun_prop
  exact (measurable_repl.comp h1).prodMk (measurable_snd.comp measurable_snd)

theorem mkScale {κ : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hκ : 1 ≤ κ) : Scale K b (dim K b κ) κ ((κ : ℝ) ^ (1 / 4 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h2 : (κ : ℝ) = ((κ : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg κ)]
    norm_num
  refine ⟨hK, hb, Real.one_le_rpow h1 (by norm_num), h2, ?_⟩
  unfold dim
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, ← h2]

/-- The hidden coefficients of the unknown mean are small for most hidden constants. -/
theorem nu_small {κ : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hκ : 1 ≤ κ) {x : Pt K b → Raw (dim K b κ)} {R : ℝ} (hx : RawGood R κ x) (hR : K * (R / κ) ≤ 1 / 2)
    {T : ℝ} (hT : 0 < T) :
    (gs (Hid K (dim K b κ))).real {y | ¬ ∑ k, nu κ x y k ^ 2 ≤ T} ≤ ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (2 * K ^ 2) / dim K b κ / T := by
  have S := mkScale hK hb hκ
  have hd := S.dR
  have i1 : Integrable (fun y => ∑ k, nu κ x y k ^ 2) (gs (Hid K (dim K b κ))) := integrable_finsetSum _ fun k _ => (nu_sq κ x k).1
  have e1 : ∫ y, ∑ k, nu κ x y k ^ 2 ∂gs (Hid K (dim K b κ)) ≤ ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (2 * K ^ 2) / dim K b κ := by
    rw [integral_finsetSum _ fun k _ => (nu_sq κ x k).1]
    have e2 : ∀ k ∈ (univ : Finset (Fin K)), ∫ y, nu κ x y k ^ 2 ∂gs (Hid K (dim K b κ)) ≤ ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (((dim K b κ : ℕ) : ℝ)⁻¹ * (2 * K)) := fun k _ => by
      rw [(nu_sq κ x k).2]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
      rw [dot_avec_avec hK]
      exact (le_abs_self _).trans (QG_le S hx hR k k)
    refine (Finset.sum_le_sum e2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun k _ => sq_nonneg (nu κ x y k)) i1 T
  rw [le_div_iff₀ hT, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) hT.le) (h1.trans e1)
  simp only [Set.mem_ofPred_eq, not_le] at hy ⊢
  exact hy.le

/-- **The posterior block.** -/
theorem posteriorBlock : PosteriorBlock := by
  intro K hK R hR ρ hρ
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨1, one_pos, fun e0 he he1 => ?_⟩
  set s : ℝ := min 1 (ρ / 26) with hsd
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsρ : 13 * s ≤ ρ / 2 := by have : s ≤ ρ / 26 := min_le_right _ _
                                  linarith
  obtain ⟨κ₁, hκ₁⟩ := exists_nat_ge (2 * K * R)
  refine ⟨max 1 κ₁, fun κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκR : 2 * K * R ≤ κ := hκ₁.trans (by exact_mod_cast (le_max_right _ _).trans hκ)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ1
  have hRκ : K * (R / κ) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hκ0]; linarith
  set A : ℝ := ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (2 * K ^ 2) * (2 * K) / (s ^ 3 * e0) with hA
  have hA0 : 0 ≤ A := by positivity
  have lim : Tendsto (fun b : ℕ => 96 / (b : ℝ) + A / √(b : ℝ)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun b : ℕ => 96 / (b : ℝ)) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop 96
    have t2 : Tendsto (fun b : ℕ => A / √(b : ℝ)) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop A
    simpa using t1.add t2
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ((lim.eventually_lt_const (half_pos hρ)).and (eventually_ge_atTop 1))
  refine ⟨b₀, fun b hb x hx hard => ?_⟩
  obtain ⟨hlt, hb1⟩ := hb₀ b hb
  have S := mkScale hK hb1 hκ1
  have hbd : (b : ℝ) ≤ dim K b κ := by
    have : b ≤ dim K b κ := by
      unfold dim
      calc b = 1 * (1 * b) := by ring
        _ ≤ κ * ((K - 1) * b) := Nat.mul_le_mul hκ1 (Nat.mul_le_mul (by omega) le_rfl)
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hd0 := S.dR
  have hsd0 : 0 < √((dim K b κ : ℕ) : ℝ) := Real.sqrt_pos.2 hd0
  set T : ℝ := s ^ 3 * e0 / (2 * K * √((dim K b κ : ℕ) : ℝ)) with hTd
  have hT : 0 < T := by positivity
  let G : Set (Hid K (dim K b κ) → ℝ) := {y | ∑ k, nu κ x y k ^ 2 ≤ T}
  have mnu : ∀ k, Measurable fun y : Hid K (dim K b κ) → ℝ => nu κ x y k := fun k =>
    (NetPrice.measurable_dot₂ measurable_sig measurable_const).const_mul _
  have mG : MeasurableSet G := measurableSet_le (Finset.measurable_fun_sum _ fun k _ => (mnu k).pow_const 2) measurable_const
  have hG : (gs (Hid K (dim K b κ))).real Gᶜ ≤ A / √(b : ℝ) := by
    refine (nu_small hK hb1 hκ1 hx hRκ hT).trans ?_
    have e1 : ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (2 * K ^ 2) / dim K b κ / T = A / √((dim K b κ : ℕ) : ℝ) := by
      have e2 : ((dim K b κ : ℕ) : ℝ) = √((dim K b κ : ℕ) : ℝ) * √((dim K b κ : ℕ) : ℝ) := (Real.mul_self_sqrt hd0.le).symm
      rw [hA, hTd]
      set D := √((dim K b κ : ℕ) : ℝ)
      rw [e2]
      field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left hA0 (Real.sqrt_pos.2 hb0) (Real.sqrt_le_sqrt hbd)
  have mP : Measurable fun q : (Hid K (dim K b κ) → ℝ) × (Fin (dim K b κ) → ℝ) => (wvec hard e0 κ (q.1, postv x q.2) x,
      linErr (meanOf (postv x q.2)) x (wvec hard e0 κ (q.1, postv x q.2) x)) := by
    have h2 : Measurable fun q : (Hid K (dim K b κ) → ℝ) × (Fin (dim K b κ) → ℝ) => postv x q.2 := Measurable.postv measurable_const measurable_snd
    have h3 : Measurable fun q : (Hid K (dim K b κ) → ℝ) × (Fin (dim K b κ) → ℝ) => wvec hard e0 κ (q.1, postv x q.2) x :=
      Measurable.wvec hard e0 κ (measurable_fst.prodMk h2) measurable_const
    exact h3.prodMk (Measurable.linErr (measurable_meanOf.comp h2) measurable_const h3)
  have mc : Measurable fun y : Hid K (dim K b κ) → ℝ => (wcirc hard e0 κ x y, fcirc hard e0 κ x y) :=
    (Measurable.wcirc hard e0 κ measurable_const measurable_id).prodMk (Measurable.fcirc hard e0 κ measurable_const measurable_id)
  have mA : Measurable fun q : ((Fin K → Fin (dim K b κ) → ℝ) × ℝ) × ℝ => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2) := by
    have h : Measurable fun q : ((Fin K → Fin (dim K b κ) → ℝ) × ℝ) × ℝ => tauOf q.1.1 b := by
      have h' := (measurable_tauOf (K := K) (b := b) (d := dim K b κ)).comp
        (measurable_fst.comp measurable_fst : Measurable fun q : ((Fin K → Fin (dim K b κ) → ℝ) × ℝ) × ℝ => q.1.1)
      exact h'
    fun_prop
  let Ψ : (Hid K (dim K b κ) → ℝ) × ℝ → (Fin K → Fin (dim K b κ) → ℝ) × ℝ := fun q =>
    (wcirc hard e0 κ x q.1, fcirc hard e0 κ x q.1 + tauOf (wcirc hard e0 κ x q.1) b * q.2)
  have mΨ : Measurable Ψ := mA.comp (mc.prodMap measurable_id)
  have e3 : ((hatLaw hard e0 κ x).prod (gaussianReal 0 1)).map (fun q => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2)) = ((gs (Hid K (dim K b κ))).prod (gaussianReal 0 1)).map Ψ := by
    have a1 := Measure.map_prod_map (gs (Hid K (dim K b κ))) (gaussianReal 0 1) mc measurable_id
    rw [Measure.map_id] at a1
    unfold hatLaw
    rw [a1, Measure.map_map mA (mc.prodMap measurable_id)]
    rfl
  rw [e3]
  unfold condLaw
  rw [prod_repl (gs (Fin (dim K b κ))) mP, prod_repl (gaussianReal 0 1) mΨ]
  refine (tvLe_mix (gs (Hid K (dim K b κ))) ((gs (Fin (dim K b κ) × Fin (dim K b κ))).prod (gs (Fin (dim K b κ))))
    ((gs (Fin (dim K b κ) × Fin (dim K b κ))).prod (gaussianReal 0 1)) (mP.comp measurable_replPair) (mΨ.comp measurable_replPair) mG (a := 13 * s + 96 / (b : ℝ)) (by positivity) hG fun y hy => ?_).mono ?_
  · refine (post_fibre hK hb1 S.d1 hard he κ x hx.gram hRκ y hs hs1 ?_).mono (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hb0 hbd))
    have h5 : ∑ k, nu κ x y k ^ 2 ≤ T := hy
    calc 2 * K * (∑ k, nu κ x y k ^ 2) / e0 * √((dim K b κ : ℕ) : ℝ) ≤ 2 * K * T / e0 * √((dim K b κ : ℕ) : ℝ) := by gcongr
      _ = s ^ 3 := by rw [hTd]; field_simp
  · linarith

end Secret
