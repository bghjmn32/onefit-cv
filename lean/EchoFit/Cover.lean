import EchoFit.Read
/-! # From the mean error of the reading to the interval

The estimate of the missing term may use any random numbers that are independent of the data. If it is close to its target in
mean, then every variance estimate built from it and from the within-fold variance is close to the true variance in mean, and
the interval has the nominal coverage. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable [Tuning]

/-- Comparisons of the rates when `h` is at most `b / 30`. -/
theorem rate_facts {A₁ K b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ) (hK : 2 ≤ K) :
    0 < ℓ ^ 5 * (1 / √(h : ℝ)) ∧ ℓ ^ 2 / √((K : ℝ) * b) ≤ ℓ ^ 5 * (1 / √(h : ℝ)) ∧
    ℓ ^ 2 / b ≤ ℓ ^ 5 * (1 / √(h : ℝ)) ∧ 1 / ((K : ℝ) * b) ^ 8 ≤ ℓ ^ 4 / ((K : ℝ) * b) ∧
    (1 + (b : ℝ) / h) * (ℓ ^ 4 / ((K : ℝ) * b)) ≤ 2 * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
  have hb := S.b_pos
  have hh := S.h_pos
  have hℓ := S.ℓ_pos
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (30 : ℝ) ≤ h := S.h_ge
  have hbh : (h : ℝ) ≤ b := by linarith [S.few]
  set n : ℝ := (K : ℝ) * b with hn
  have hbn : (b : ℝ) ≤ n := by rw [hn]; nlinarith
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hsh := Real.sqrt_pos.mpr hh
  have hsn := Real.sqrt_pos.mpr hn0
  have l25 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ S.one_le (by norm_num)
  have l45 : ℓ ^ 4 ≤ ℓ ^ 5 := pow_le_pow_right₀ S.one_le (by norm_num)
  have l4 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ S.one_le
  have key : ∀ y : ℝ, 0 < y → √(h : ℝ) ≤ y → ℓ ^ 2 / y ≤ ℓ ^ 5 * (1 / √(h : ℝ)) := by
    intro y hy hhy
    calc ℓ ^ 2 / y ≤ ℓ ^ 5 / √(h : ℝ) := div_le_div₀ (by positivity) l25 hsh hhy
      _ = ℓ ^ 5 * (1 / √(h : ℝ)) := by ring
  have hsqh : √(h : ℝ) ≤ h := Real.sqrt_le_iff.mpr ⟨hh.le, by nlinarith⟩
  refine ⟨by positivity, key _ hsn (Real.sqrt_le_sqrt (hbh.trans hbn)), key _ hb (hsqh.trans hbh), ?_, ?_⟩
  · exact div_le_div₀ (by positivity) l4 hn0 (le_self_pow₀ hn1 (by norm_num))
  · have e1 : 1 + (b : ℝ) / h ≤ 2 * (b / h) := by
      have : 1 ≤ (b : ℝ) / h := (one_le_div hh).mpr hbh
      linarith
    have e2 : 2 * ((b : ℝ) / h) * (ℓ ^ 4 / n) = 2 * (ℓ ^ 4 / (K * h)) := by rw [hn]; field_simp
    have e3 : ℓ ^ 4 / ((K : ℝ) * h) ≤ ℓ ^ 5 / √(h : ℝ) :=
      div_le_div₀ (by positivity) l45 hsh (hsqh.trans (le_mul_of_one_le_left hh.le (by linarith)))
    calc _ ≤ 2 * ((b : ℝ) / h) * (ℓ ^ 4 / n) := mul_le_mul_of_nonneg_right e1 (by positivity)
      _ ≤ 2 * (ℓ ^ 5 / √(h : ℝ)) := by rw [e2]; exact mul_le_mul_of_nonneg_left e3 (by norm_num)
      _ = _ := by ring

omit [Tuning] in
/-- The rates `ℓ² n^{-1/2}` of the within-fold part and `ℓ⁴ n^{-1/2}` of the normal approximation are at most of the order of the
main rate, for every group size `h ≤ a √n`. -/
theorem rate_le {n h a ℓ : ℝ} (hn : 1 ≤ n) (hh : 0 < h) (ha : h ≤ a * √n) (hℓ : 1 ≤ ℓ) {m : ℕ} (hm : m ≤ 5) :
    ℓ ^ m / √n ≤ (1 + |a|) * (ℓ ^ 5 * (1 / √h)) := by
  have hs1 : 1 ≤ √n := Real.one_le_sqrt.mpr hn
  have hsh := Real.sqrt_pos.mpr hh
  have h1 : √h ≤ (1 + |a|) * √n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : h ≤ |a| * √n := ha.trans (mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith))
    have h3 : √n ≤ √n ^ 2 := le_self_pow₀ hs1 (by norm_num)
    have h4 : |a| ≤ (1 + |a|) ^ 2 := by nlinarith [abs_nonneg a]
    calc h ≤ |a| * √n := h2
      _ ≤ (1 + |a|) ^ 2 * √n ^ 2 := mul_le_mul h4 h3 (by linarith) (by positivity)
      _ = _ := by ring
  have h5 : ℓ ^ m ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ hm
  rw [div_le_iff₀ (by linarith)]
  calc ℓ ^ m ≤ ℓ ^ 5 * 1 := by linarith
    _ ≤ ℓ ^ 5 * ((1 + |a|) * √n / √h) := mul_le_mul_of_nonneg_left ((one_le_div hsh).mpr h1) (by positivity)
    _ = _ := by ring

/-- **One pair of folds, two more fits.** The number `Ĉ` of every pair of different folds is within `C ℓ⁵ h^{-1/2}` in mean of
the contribution of that pair. No relation between the pairs is assumed. -/
theorem pair_mean {K : ℕ} (hK : 2 ≤ K) (a A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) → ∀ k q : Fin K, k ≠ q →
        MeanClose (CVNet.sampleLaw K b P) (diceLaw b) (fun s => Chat A h k q s.1 s.2) (pairTarget A P k q)
          (C * (ℓ ^ 5 * (1 / √(h : ℝ)))) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : 0 ≤ (K : ℝ) - 1 := by linarith
  have hθ : (0 : ℝ) < theta := theta_pos
  set A₁ : ℕ := ⌈a ^ 2 * K / theta ^ 2⌉₊ + 1 with hA₁
  have hA1 : 1 ≤ A₁ := by omega
  have hA2 : a ^ 2 * K ≤ A₁ * theta ^ 2 := by
    rw [← div_le_iff₀ (by positivity), hA₁]; push_cast
    linarith [Nat.le_ceil (a ^ 2 * (K : ℝ) / theta ^ 2)]
  -- below this multiple of `h` the number of data points is small
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 30 / theta := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  set C₁ := max Cω 0 with hC₁
  have hC1 : 0 ≤ C₁ := le_max_right _ _
  obtain ⟨Cc, hCc0, hCc⟩ := core_final A₁ K (by omega) A₀ (lam * √(c₀ / (2 * K))) (lam * √(2 * A₀ ^ 2))
    (mul_pos lam_pos (by positivity))
  have hD := cD_nonneg (K := K) (A₀ := A₀) hC1
  have hQ := cQ_nonneg (K := K) (A₀ := A₀) hC1
  set CD : ℝ := 4 * (K : ℝ) ^ 2 * cD K A₀ C₁ / c₀ ^ 2 with hCD
  have hCD0 : 0 ≤ CD := by positivity
  set W : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ C₁ + 1) / 2) with hW
  have hW0 : 0 ≤ W := by positivity
  -- a bound for every outcome: `|Ĉ - target| ≤ M₀ (1 + b / h)`
  have hlam0 : (0 : ℝ) < lam := lam_pos
  set M₀ : ℝ := 32 * ((K : ℝ) - 1) * |A₀| * ((4 * |A₀| + lam * √(|a| * K * (2 * |A₀| ^ 2))) / theta)
    + (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * |A₀| ^ 2) with hM₀
  have hM0 : 0 ≤ M₀ := by positivity
  refine ⟨Cc + W + 20 * ((K : ℝ) - 1) + 2 * M₀ * (C₁ + CD) + (1 + t) * M₀ * (1 + t * a ^ 2 * K), by positivity, ?_⟩
  intro Z _ P _ b h A ℓ hb T₀ hbig hah k q hkq
  have T := T₀.weaken le_rfl (le_max_left Cω 0)
  have hℓ1 := T.one_le
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbr : (0 : ℝ) < b := by linarith
  have hn : 0 < (K : ℝ) * b := by positivity
  have hn1 : 1 ≤ (K : ℝ) * b := by nlinarith
  have hsn := Real.sqrt_pos.mpr hn
  have hhr : (0 : ℝ) < h := by
    have h1 : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
      linarith [Real.log_nonneg hn1]
    linarith
  have hh : 0 < h := by exact_mod_cast hhr
  have hah' : (h : ℝ) ≤ |a| * √((K : ℝ) * b) := hah.trans (mul_le_mul_of_nonneg_right (le_abs_self a) hsn.le)
  have hsq : √((K : ℝ) * b) * √((K : ℝ) * b) = K * b := Real.mul_self_sqrt hn.le
  have hr : (h : ℝ) / b ≤ |a| * K := by
    rw [div_le_iff₀ hbr, mul_assoc]
    refine hah'.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg a))
    nlinarith [Real.one_le_sqrt.mpr hn1]
  have hbd : ∀ x k B ζ, |A.φ x k B ζ| ≤ |A₀| := fun x k B ζ => (T.bdd x k B ζ).trans (le_abs_self A₀)
  have hcr : ∀ s : (CVNet.Pt K b → Z) × Dice b, |Chat A h k q s.1 s.2 - pairTarget A P k q| ≤ M₀ * (1 + b / h) := by
    intro s
    have h1 := abs_Chat_crude A hK hb hh hbd hr k q s.1 s.2
    have h2 := abs_pairTarget_le hK (by omega) A P (abs_nonneg A₀) hbd hkq
    have h3 : (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * |A₀| ^ 2) ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * |A₀| ^ 2) * (1 + b / h) :=
      le_mul_of_one_le_right (by positivity) (by linarith [div_nonneg hbr.le hhr.le])
    calc _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add h1 (h2.trans h3)
      _ = _ := by rw [hM₀]; ring
  have hρ0 : 0 ≤ ℓ ^ 5 * (1 / √(h : ℝ)) := by positivity
  by_cases hfew : 30 * (h : ℝ) ≤ theta * b
  · have h2 : (h : ℝ) ^ 2 ≤ A₁ * (theta ^ 2 * b) := by
      have h3 : (h : ℝ) ^ 2 ≤ (a * √((K : ℝ) * b)) ^ 2 := pow_le_pow_left₀ hhr.le hah 2
      rw [mul_pow, Real.sq_sqrt hn.le, ← mul_assoc] at h3
      exact h3.trans ((mul_le_mul_of_nonneg_right hA2 hbr.le).trans (le_of_eq (by ring)))
    have S := T.scale (A₁ := A₁) (by omega) hb hbig hA1 h2 hfew
    obtain ⟨r1, r2, r3, r4, r5⟩ := rate_facts (K := K) S hK
    set ρ : ℝ := ℓ ^ 5 * (1 / √(h : ℝ)) with hρ
    refine (pair_meanClose T S hK hb hC1 (B := Cc * ρ) (by positivity) (hCc b h ℓ S) hkq hcr).mono ?_
    have a1 := mul_le_mul_of_nonneg_left r2 hW0
    have a2 := mul_le_mul_of_nonneg_left r3 (by positivity : 0 ≤ 20 * ((K : ℝ) - 1))
    have a3 : 20 * ((K : ℝ) - 1) * ℓ ^ 2 / b = 20 * ((K : ℝ) - 1) * (ℓ ^ 2 / b) := by ring
    have a4 : (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ C₁ + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b))) = W * (ℓ ^ 2 / √((K : ℝ) * b)) := by
      rw [hW]; ring
    have a5 : (CVNet.sampleLaw K b P).real (goodSet T)ᶜ ≤ (C₁ + CD) * (ℓ ^ 4 / ((K : ℝ) * b)) := by
      refine (prob_goodSet_compl T S hK hb hC1 hc).trans ?_
      have h3 : C₁ / ((K : ℝ) * b) ^ 8 ≤ C₁ * (ℓ ^ 4 / ((K : ℝ) * b)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left r4 hC1
      calc _ ≤ C₁ * (ℓ ^ 4 / ((K : ℝ) * b)) + CD * (ℓ ^ 4 / ((K : ℝ) * b)) := add_le_add h3 le_rfl
        _ = _ := by ring
    have a6 : M₀ * (1 + (b : ℝ) / h) * (CVNet.sampleLaw K b P).real (goodSet T)ᶜ ≤ 2 * M₀ * (C₁ + CD) * ρ := by
      calc _ ≤ M₀ * (1 + (b : ℝ) / h) * ((C₁ + CD) * (ℓ ^ 4 / ((K : ℝ) * b))) := mul_le_mul_of_nonneg_left a5 (by positivity)
        _ = M₀ * (C₁ + CD) * ((1 + (b : ℝ) / h) * (ℓ ^ 4 / ((K : ℝ) * b))) := by ring
        _ ≤ M₀ * (C₁ + CD) * (2 * ρ) := mul_le_mul_of_nonneg_left r5 (by positivity)
        _ = _ := by ring
    have a7 : 0 ≤ (1 + t) * M₀ * (1 + t * a ^ 2 * K) * ρ := by positivity
    rw [a3, a4]
    calc _ ≤ Cc * ρ + (W * ρ + 20 * ((K : ℝ) - 1) * ρ) + 2 * M₀ * (C₁ + CD) * ρ := by linarith
      _ ≤ _ := by linarith
  · -- few data: the bound for every outcome is enough
    have hf : (b : ℝ) ≤ t * h := by
      rw [ht, div_mul_eq_mul_div, le_div_iff₀ hθ, mul_comm]; exact (not_le.mp hfew).le
    refine (MeanClose.of_bdd (measurable_Chat A h k q) hcr).mono ?_
    have h1 : √((K : ℝ) * b) ≤ t * |a| * K := by
      have h2 : √((K : ℝ) * b) * √((K : ℝ) * b) ≤ t * |a| * K * √((K : ℝ) * b) := by
        rw [hsq]
        calc (K : ℝ) * b ≤ K * (t * (|a| * √((K : ℝ) * b))) :=
              mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hah' ht0.le)) (by linarith)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h2 hsn
    have h2 : (h : ℝ) ≤ t * a ^ 2 * K := by
      calc (h : ℝ) ≤ |a| * (t * |a| * K) := hah'.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
        _ = t * |a| ^ 2 * K := by ring
        _ = _ := by rw [sq_abs]
    have hsh := Real.sqrt_pos.mpr hhr
    have hy : 0 ≤ t * a ^ 2 * K := by positivity
    have h3 : √(h : ℝ) ≤ 1 + t * a ^ 2 * K := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h4 : 1 ≤ (1 + t * a ^ 2 * K) * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
      have h5 : 1 ≤ (1 + t * a ^ 2 * K) * (1 / √(h : ℝ)) := by
        rw [mul_one_div]; exact (one_le_div hsh).mpr h3
      calc (1 : ℝ) ≤ (1 + t * a ^ 2 * K) * (1 / √(h : ℝ)) := h5
        _ ≤ (1 + t * a ^ 2 * K) * (1 / √(h : ℝ)) * ℓ ^ 5 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hℓ1)
        _ = _ := by ring
    have h5 : (b : ℝ) / h ≤ t := (div_le_iff₀ hhr).mpr hf
    have h6 : M₀ * (1 + (b : ℝ) / h) ≤ (1 + t) * M₀ * (1 + t * a ^ 2 * K) * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
      calc M₀ * (1 + (b : ℝ) / h) ≤ M₀ * (1 + t) := mul_le_mul_of_nonneg_left (by linarith) hM0
        _ = (1 + t) * M₀ * 1 := by ring
        _ ≤ (1 + t) * M₀ * ((1 + t * a ^ 2 * K) * (ℓ ^ 5 * (1 / √(h : ℝ)))) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have h7 : 0 ≤ (Cc + W + 20 * ((K : ℝ) - 1) + 2 * M₀ * (C₁ + CD)) * (ℓ ^ 5 * (1 / √(h : ℝ))) := by positivity
    linarith

omit [Tuning] in
/-- **Mean error of a variance estimate** whose distance from a number `v` is at most the error of `Ĉ` plus a multiple of the
error of `D̂`. -/
theorem estimate_meanClose {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z}
    [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hC : 0 ≤ Cω) {Y : Type} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q] {Ĉ : (CVNet.Pt K b → Z) × Y → ℝ}
    {w : (CVNet.Pt K b → Z) × Y → ℝ} {v ρ C₂ κ a₂ : ℝ} (hκ : 0 ≤ κ)
    (r2 : ℓ ^ 2 / √((K : ℝ) * b) ≤ a₂ * ρ) (H : MeanClose (CVNet.sampleLaw K b P) Q Ĉ (A.Cn P) (C₂ * ρ))
    (mw : Measurable w) (hw : ∀ s, |w s - v| ≤ |Ĉ s - A.Cn P| + (1 + κ) * |A.Dhat s.1 - A.Dn P|) :
    MeanClose (CVNet.sampleLaw K b P) Q w v ((C₂ + (1 + κ) * ((cD K A₀ Cω + 1) / 2) * a₂) * ρ) := by
  have hκ1 : 0 ≤ 1 + κ := by linarith
  have hD := cD_nonneg (K := K) (A₀ := A₀) hC
  have b1 : CVNet.BM fun x => |A.Dhat x - A.Dn P| := ((A.bm_Dhat T.bdd).sub (CVNet.BM.const _)).abs
  have b2 : CVNet.BM fun s : (CVNet.Pt K b → Z) × Y => (1 + κ) * |A.Dhat s.1 - A.Dn P| :=
    (b1.comp measurable_fst).const_mul _
  have b3 := H.bm.add b2
  have b4 : CVNet.BM fun s => |w s - v| := ⟨(mw.sub_const _).abs, b3.2.choose, fun s => by
    rw [abs_abs]; exact (hw s).trans ((le_abs_self _).trans (b3.2.choose_spec s))⟩
  refine ⟨b4, (integral_mono b4.integrable b3.integrable hw).trans ?_⟩
  rw [integral_add H.bm.integrable b2.integrable, integral_const_mul]
  have e : ∫ s : (CVNet.Pt K b → Z) × Y, |A.Dhat s.1 - A.Dn P| ∂(CVNet.sampleLaw K b P).prod Q
      = ∫ x, |A.Dhat x - A.Dn P| ∂CVNet.sampleLaw K b P := by
    rw [integral_prod _ (b1.comp measurable_fst).integrable]
    simp
  rw [e]
  have h1 := (integral_abs_Dhat_sub_Dn T hK hb hC).trans (mul_le_mul_of_nonneg_left r2 (by positivity))
  calc _ ≤ C₂ * ρ + (1 + κ) * ((cD K A₀ Cω + 1) / 2 * (a₂ * ρ)) := add_le_add H.mean (mul_le_mul_of_nonneg_left h1 hκ1)
    _ = _ := by ring

omit [Tuning] in
/-- **Coverage from the accuracy of the variance estimate.** The estimate `w` may use random numbers `Y` that are
independent of the data. -/
theorem cover_of_width {K : ℕ} (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (w : (CVNet.Pt K b → Z) × Y → ℝ)
        (ρ C₂ : ℝ), 0 < ρ → ℓ ^ 2 / √((K : ℝ) * b) ≤ ρ → 0 ≤ C₂ →
      (∀ t : ℝ, 0 < t → ((CVNet.sampleLaw K b P).prod Q).real {s | t < |w s - A.s2 P|}
        ≤ C₂ * ρ / t + C₂ * (ℓ ^ 4 / √((K : ℝ) * b))) →
      ∀ z α : ℝ, CVNet.IsTwoSided z α →
        |((CVNet.sampleLaw K b P).prod Q).real
            {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(w s)} - (1 - α)|
          ≤ (C + 2 * C₂) * √ρ + (C + C₂) * (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨Ci, hCi0, hCi⟩ := CVNet.any_learner_interval.{u} K hK A₀ c₀ Cω hc
  obtain ⟨Cs, hCs0, hCs⟩ := CVNet.any_learner_small_variance.{u} K hK A₀ c₀ Cω hc
  obtain ⟨Cv, hCv0, hCv⟩ := CVNet.any_learner_variance.{u} K hK A₀ c₀ Cω
  refine ⟨Ci + Cs + Cv + 1 + 4 / c₀, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T1 Y _ Q _ w ρ C₂ r1 r2 hC20 width z α hz
  obtain ⟨ha, ha2⟩ := rate_sq T1 hK hb
  set η : ℝ := ℓ ^ 4 / √((K : ℝ) * b) with hη
  have hη0 : 0 ≤ η := by have := T1.one_le; positivity
  set ν := (CVNet.sampleLaw K b P).prod Q with hν
  have hθ := Real.sqrt_pos.mpr r1
  set θ := √ρ with hθd
  have hθ2 : θ * θ = ρ := Real.mul_self_sqrt r1.le
  have hcov : ∀ z α : ℝ, CVNet.IsTwoSided z α →
      |ν.real {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(A.Vhat s.1)} - (1 - α)| ≤ Ci * η := by
    intro z α hz
    have h1 := hCi Z P b A ℓ hb T1 z α hz
    have e : ν.real {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(A.Vhat s.1)} = A.cover P z :=
      prod_real_fst {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Vhat x)}
    rw [e, hη, ← mul_div_assoc]; exact h1
  have hsm : ν.real {s | A.Vhat s.1 < c₀ / 2} ≤ Cs * η :=
    (prod_real_fst {x | A.Vhat x < c₀ / 2}).le.trans (hCs Z P b A ℓ hb T1)
  have bV : CVNet.BM fun x => A.Vhat x - A.s2 P :=
    ((A.bm_Dhat T1.bdd).add (A.bm_Qcenter T1.bdd)).sub (CVNet.BM.const _)
  have hV1 := integral_abs_le_rate (μ := CVNet.sampleLaw K b P) bV ha (c := Cv) (by
    rw [ha2, ← mul_div_assoc]; exact hCv Z P b A ℓ hb T1)
  have hV2 : ν.real {s | s.1 ∈ {x | θ / 2 < |A.Vhat x - A.s2 P|}} ≤ (Cv + 1) * θ := by
    rw [prod_real_fst]
    refine (markov_lt bV.abs (fun x => abs_nonneg _) (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine hV1.trans ((mul_le_mul_of_nonneg_left r2 (by positivity)).trans (le_of_eq ?_))
    rw [← hθ2]; ring
  have hcl : ν.real {s | θ < |w s - A.Vhat s.1|} ≤ 2 * C₂ * θ + C₂ * η + (Cv + 1) * θ := by
    have hsub : {s : (CVNet.Pt K b → Z) × Y | θ < |w s - A.Vhat s.1|}
        ⊆ {s | θ / 2 < |w s - A.s2 P|} ∪ {s | s.1 ∈ {x | θ / 2 < |A.Vhat x - A.s2 P|}} := by
      intro s hs
      have hs' : θ < |w s - A.Vhat s.1| := hs
      by_cases h1 : θ / 2 < |w s - A.s2 P|
      · exact Or.inl h1
      · refine Or.inr ?_
        show θ / 2 < |A.Vhat s.1 - A.s2 P|
        have h2 : |w s - A.Vhat s.1| ≤ |w s - A.s2 P| + |A.Vhat s.1 - A.s2 P| := by
          refine le_trans (le_of_eq ?_) (abs_sub _ _)
          congr 1; ring
        linarith [not_lt.mp h1]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hV2))
    refine (width (θ / 2) (by positivity)).trans (le_of_eq ?_)
    rw [← hθ2]; field_simp
  have main := CVNet.coverage_perturb ν (F := fun s => √((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1))
    (v := fun s => A.Vhat s.1) (w := w) hc hθ.le hcov hsm hcl hz
  refine main.trans ?_
  have e : (Ci + Cs + Cv + 1 + 4 / c₀ + 2 * C₂) * θ + (Ci + Cs + Cv + 1 + 4 / c₀ + C₂) * η
      = (Ci * η + Cs * η + (2 * C₂ * θ + C₂ * η + (Cv + 1) * θ) + 4 / c₀ * θ)
        + ((Ci + Cs) * θ + (Cv + 1 + 4 / c₀) * η) := by ring
  have e0 : 0 ≤ (Ci + Cs) * θ + (Cv + 1 + 4 / c₀) * η := by positivity
  rw [e]; linarith

end EchoFit
