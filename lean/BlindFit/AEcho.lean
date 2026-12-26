import BlindFit.AClass
import EchoFit.Limit
/-! # Two more fits, the second chosen after the first, read the ratio of the two parts of the variance -/

open MeasureTheory ProbabilityTheory Finset Filter

namespace BlindFit.BlkA
universe u

/-- Error of a quotient of two estimates. -/
theorem ratio_error {D C d c s : ℝ} (hD : 1 / 4 ≤ D) (hC : |C| ≤ D) (hs : s ≤ 1 / 8) (h1 : |d - D| ≤ s)
    (h2 : |c - C| ≤ s) : |c / d - C / D| ≤ 16 * s := by
  have hD0 : 0 < D := by linarith
  have hd : 1 / 8 ≤ d := by have := (abs_le.mp h1).1; linarith
  have hd0 : 0 < d := by linarith
  have hq : |C / D| ≤ 1 := by rw [abs_div, abs_of_pos hD0, div_le_one hD0]; exact hC
  have e : c / d - C / D = ((c - C) + C / D * (D - d)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  have h3 : |C / D * (D - d)| ≤ s := by
    rw [abs_mul, abs_sub_comm D d]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans h1
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h1
  calc |(c - C) + C / D * (D - d)| ≤ |c - C| + |C / D * (D - d)| := abs_add_le _ _
    _ ≤ 2 * s := by linarith
    _ ≤ 16 * s * d := by nlinarith

/-- The two rates for `h = ⌊√b⌋` and `ℓ = κ √Λ` are at most a constant times `Λ³ / b^(1/4)`. -/
theorem rates {K b : ℕ} (hK : 1 ≤ K) (hb : 1 ≤ b) {κ Λ : ℝ} (hκ : 1 ≤ κ) (hΛ : 1 ≤ Λ) :
    (κ * √Λ) ^ 5 * (1 / √(Nat.sqrt b : ℝ)) ≤ 2 * (κ ^ 5 * (Λ ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ))) ∧
    (κ * √Λ) ^ 2 / √((K : ℝ) * b) ≤ κ ^ 5 * (Λ ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set β : ℝ := (b : ℝ) ^ (1 / 4 : ℝ) with hβ
  have hβ1 : 1 ≤ β := Real.one_le_rpow hb1 (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hβ4 : β ^ 4 = b := by
    rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]; norm_num
  set h : ℝ := (Nat.sqrt b : ℝ) with hh
  have hh1 : 1 ≤ h := by rw [hh]; exact_mod_cast Nat.sqrt_pos.mpr hb
  have e4 : (β ^ 2) ^ 2 = b := by rw [← pow_mul]; exact hβ4
  have a2 : β ^ 2 ≤ 2 * h := by
    have h1 : (b : ℝ) ≤ 4 * h ^ 2 := EchoFit.BlkD.le_four_sqrt_sq hb
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e4, mul_pow]; linarith
  have r1 : 1 / √h ≤ 2 / β := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hβ0]
    have h2 : β / 2 ≤ √h := Real.le_sqrt_of_sq_le (by rw [div_pow]; linarith)
    linarith
  have r3 : 1 / √((K : ℝ) * b) ≤ 1 / β := by
    refine one_div_le_one_div_of_le hβ0 (Real.le_sqrt_of_sq_le ?_)
    calc β ^ 2 ≤ β ^ 4 := pow_le_pow_right₀ hβ1 (by norm_num)
      _ = b := hβ4
      _ ≤ (K : ℝ) * b := le_mul_of_one_le_left (by linarith) hK1
  have hs1 : 1 ≤ √Λ := Real.one_le_sqrt.mpr hΛ
  have hs2 : √Λ ^ 6 = Λ ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  have p : ∀ m : ℕ, m ≤ 5 → (κ * √Λ) ^ m ≤ κ ^ 5 * Λ ^ 3 := by
    intro m hm
    rw [mul_pow, ← hs2]
    exact mul_le_mul (pow_le_pow_right₀ hκ hm) (pow_le_pow_right₀ hs1 (by omega)) (by positivity) (by positivity)
  have hX : 0 ≤ κ ^ 5 * Λ ^ 3 := by positivity
  refine ⟨?_, ?_⟩
  · calc (κ * √Λ) ^ 5 * (1 / √h) ≤ κ ^ 5 * Λ ^ 3 * (2 / β) := mul_le_mul (p 5 le_rfl) r1 (by positivity) hX
      _ = _ := by ring
  · calc (κ * √Λ) ^ 2 / √((K : ℝ) * b) = (κ * √Λ) ^ 2 * (1 / √((K : ℝ) * b)) := by ring
      _ ≤ κ ^ 5 * Λ ^ 3 * (1 / β) := mul_le_mul (p 2 (by norm_num)) r3 (by positivity) hX
      _ = _ := by ring

/-- Markov's inequality for the absolute value of an integrable function. -/
theorem markov_abs {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    {s : ℝ} (hs : 0 < s) : μ.real {x | s < |f x|} ≤ (∫ x, |f x| ∂μ) / s := by
  have hsub : {x | s < |f x|} ⊆ {x | s ≤ |f x|} := fun x (hx : s < |f x|) => hx.le
  rw [le_div_iff₀ hs, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hs.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg (f x)) hf.abs s)

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ}

/-- Bounds after up to `m` deletions contain the bounds after up to `m' ≤ m` deletions. -/
def fewer {m m' : ℕ} (T : EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (h : m' ≤ m) :
    EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ m' where
  good := T.good
  measurable_good := T.measurable_good
  bdd := T.bdd
  prob := T.prob
  entry := fun x hx p j B hpj hB => T.entry x hx p j B hpj (hB.trans h)
  first := fun x hx k B hB c => T.first x hx k B (hB.trans h) c
  second := fun x hx k B hB c => T.second x hx k B (hB.trans h) c
  one_le := T.one_le
  log_le := T.log_le
  nondeg := T.nondeg

end

/-- **Two more fits read the ratio of the two parts of the variance.** The group size is `⌊√b⌋`; the second fit is chosen after
the first. -/
theorem ratio_rate {K : ℕ} (hK : 2 ≤ K) {κ : ℝ} (hκ : 1 ≤ κ) : ∃ (C : ℝ) (b₀ : ℕ), 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b), b₀ ≤ b →
      Nonempty (EchoFit.DeletionTablesUpTo A P 1 (1 / 4) 1 (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) →
      EchoFit.EqualPairs A P → 1 / 4 ≤ A.Dn P → |A.Cn P| ≤ A.Dn P → ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (EchoFit.diceLaw b)).real
            {s | t < |EchoFit.Chat A (Nat.sqrt b) k q s.1 s.2 / A.Dhat s.1 - A.Cn P / A.Dn P|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t) := by
  obtain ⟨Cp, hCp0, hCp⟩ := EchoFit.two_more_fits.{u} hK 1 1 (1 / 4) 1 0 (by norm_num)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (EchoFit.BlkD.eventually_log_le_sqrt (K := K) (by omega))
  set CD : ℝ := (EchoFit.cD K 1 1 + 1) / 2 with hCD
  have hCD0 : 0 ≤ CD := by have := EchoFit.cD_nonneg (K := K) (A₀ := 1) (zero_le_one' ℝ); positivity
  refine ⟨κ ^ 5 * (16 * (CD + 2 * Cp)), max b₁ 4, by positivity, ?_⟩
  intro Z _ P _ b A hb ⟨T⟩ hE hD hCD' k q hkq t ht
  have hb4 : 4 ≤ b := (le_max_right _ _).trans hb
  have hbig := hb₁ b ((le_max_left _ _).trans hb)
  have hsq : Nat.sqrt b ^ 2 ≤ b := Nat.sqrt_le' b
  have h2 : 2 ≤ Nat.sqrt b := Nat.le_sqrt'.mpr (by omega)
  have hm : 2 * Nat.sqrt b ≤ b := by nlinarith
  have hsmall : (Nat.sqrt b : ℝ) ≤ 1 * √((K : ℝ) * b) := by
    rw [one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : Nat.sqrt b ^ 2 ≤ K * b := hsq.trans (Nat.le_mul_of_pos_left b (by omega))
    exact_mod_cast h3
  have T1 : A.DeletionTables P 1 (1 / 4) 1 (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := T.toTables (by omega)
  have H := hCp Z P b (Nat.sqrt b) A _ (by omega) (fewer T hm) hE hbig hsmall k q hkq
  have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE (by omega) (by omega)
  obtain ⟨g1, g2⟩ := rates (K := K) (b := b) (by omega) (by omega) hκ hΛ
  set Λ : ℝ := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hΛd
  set R : ℝ := κ ^ 5 * (Λ ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  set ν := (CVNet.sampleLaw K b P).prod (EchoFit.diceLaw b) with hν
  set s : ℝ := min (t / 16) (1 / 8) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : 1 / s ≤ 16 * (1 + 1 / t) := by
    have e1 : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht
    rcases min_choice (t / 16) (1 / 8) with h | h
    · rw [hs, h, one_div_div, one_div]; linarith [show (16 : ℝ) / t = 16 * t⁻¹ from div_eq_mul_inv _ _]
    · rw [hs, h, one_div]; norm_num; linarith
  have hsub : {y : (CVNet.Pt K b → Z) × EchoFit.Dice b |
      t < |EchoFit.Chat A (Nat.sqrt b) k q y.1 y.2 / A.Dhat y.1 - A.Cn P / A.Dn P|}
      ⊆ {y | y.1 ∈ {x | s < |A.Dhat x - A.Dn P|}} ∪ {y | s < |EchoFit.Chat A (Nat.sqrt b) k q y.1 y.2 - A.Cn P|} := by
    intro y hy
    have hy' : t < |EchoFit.Chat A (Nat.sqrt b) k q y.1 y.2 / A.Dhat y.1 - A.Cn P / A.Dn P| := hy
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h3 : |A.Dhat y.1 - A.Dn P| ≤ s := not_lt.mp hcon.1
    have h4 : |EchoFit.Chat A (Nat.sqrt b) k q y.1 y.2 - A.Cn P| ≤ s := not_lt.mp hcon.2
    have h5 := ratio_error hD hCD' (min_le_right _ _) h3 h4
    have h6 : 16 * s ≤ t := by have := min_le_left (t / 16) (1 / 8); linarith
    linarith
  have p1 : ν.real {y | y.1 ∈ {x | s < |A.Dhat x - A.Dn P|}} ≤ CD * R / s := by
    rw [hν, EchoFit.prod_real_fst]
    refine (EchoFit.markov_lt ((A.bm_Dhat T.bdd).sub (CVNet.BM.const _)).abs (fun _ => abs_nonneg _) hs0).trans ?_
    exact div_le_div_of_nonneg_right ((EchoFit.integral_abs_Dhat_sub_Dn T1 hK (by omega) zero_le_one).trans
      (mul_le_mul_of_nonneg_left g2 hCD0)) hs0.le
  have p2 : ν.real {y | s < |EchoFit.Chat A (Nat.sqrt b) k q y.1 y.2 - A.Cn P|} ≤ Cp * (2 * R) / s :=
    (markov_abs H.integrable hs0).trans
      (div_le_div_of_nonneg_right (H.mean.trans (mul_le_mul_of_nonneg_left g1 hCp0)) hs0.le)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add p1 p2).trans ?_))
  have hW : 0 ≤ (CD + 2 * Cp) * R := by positivity
  calc CD * R / s + Cp * (2 * R) / s = (CD + 2 * Cp) * R * (1 / s) := by ring
    _ ≤ (CD + 2 * Cp) * R * (16 * (1 + 1 / t)) := mul_le_mul_of_nonneg_left hs1 hW
    _ = κ ^ 5 * (16 * (CD + 2 * Cp)) * Λ ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t) := by rw [hR]; ring

end BlindFit.BlkA
