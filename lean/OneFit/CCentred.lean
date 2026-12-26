import OneFit.COrtho
/-! # The centred part

The sum over fold `q` of the averages whose selection probabilities do not depend on the held-out point itself. These averages
are centred, and what changes when the dependence on another point `u` is removed is small in mean square over `u`: it is, to
first order, the product of the two deletion tables. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb)

namespace OneFit

universe u

namespace BlkC

/-- **Change of an average when the dependence on another point is removed**, summed over that point. -/
theorem sum_sub_sq_le {b h : ℕ} {s A₀ ℓ C : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hC : 0 ≤ C) (W : Wide b h ℓ)
    (hD : ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ (2 * A₀) ℓ (2 * h) →
      ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
        (∀ c : Fin b → ℝ, ∑ i, (∑ r, c r * meanTab Φ p r i) ^ 2 ≤ C * ℓ ^ 2 * ∑ r, c r ^ 2) ∧
        ∀ p' : Fin b → ℝ, (∀ i, 0 ≤ p' i) → (∀ i, p' i ≤ (h : ℝ) / b) →
          (∀ i, |Ex p (fun D => Φ D i) - Ex p' (fun D => Φ D i) + ∑ r, (p r - p' r) * meanTab Φ p r i|
            ≤ C * ℓ * ∑ r, (p r - p' r) ^ 2) ∧
          ∑ i, ∑ r, (meanTab Φ p r i - meanTab Φ p' r i) ^ 2 ≤ C * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2)
    {φ Ψ : Finset (Fin b) → Fin b → ℝ} (Tφ : Tame φ A₀ ℓ (2 * h)) (TΨ : Tame Ψ (2 * A₀) ℓ (2 * h)) (j : Fin b) :
    ∑ u, (Ex (fun i => incl s A₀ b h (φ {j} i)) (fun D => Ψ D j)
        - Ex (fun i => incl s A₀ b h (φ (insert u {j}) i)) (fun D => Ψ D j)) ^ 2
      ≤ 2 * C * slope s A₀ b h ^ 2 * ℓ ^ 4 + 2 * C ^ 2 * b * slope s A₀ b h ^ 4 * ℓ ^ 6 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast W.pos
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast W.pos
  have hℓ := W.one_le
  have hh : 1 ≤ 2 * h := by
    have h1 : 0 ≤ Real.log b := Real.log_nonneg hb1
    have h2 : Real.log (Real.exp 1 * b) = 1 + Real.log b := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hb'.ne', Real.log_exp]
    have h3 := W.big
    rw [h2] at h3
    have h4 : (1 : ℝ) ≤ h := by linarith
    have h5 : 1 ≤ h := by exact_mod_cast h4
    omega
  have hinc : ∀ B i, 0 ≤ incl s A₀ b h (φ B i) ∧ incl s A₀ b h (φ B i) ≤ (h : ℝ) / b := fun B i => by
    obtain ⟨h1, h2⟩ := incl_mem (h := h) hs0 hA W.pos (Tφ.bdd B i)
    refine ⟨le_trans (mul_nonneg (by linarith) ?_) h1, h2⟩
    unfold base; positivity
  obtain ⟨g, hg⟩ : ∃ g, g = slope s A₀ b h := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin b → ℝ, p = fun i => incl s A₀ b h (φ {j} i) := ⟨_, rfl⟩
  obtain ⟨c1, c2⟩ := hD Ψ TΨ p (fun i => by rw [hp]; exact (hinc _ i).1) (fun i => by rw [hp]; exact (hinc _ i).2)
  obtain ⟨v, hv⟩ : ∃ v : Fin b → ℝ, ∀ r, v r = meanTab Ψ p r j := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin b → ℝ, ∀ u, w u = ∑ r, v r * d1 φ {j} u r := ⟨_, fun _ => rfl⟩
  have hcard : ({j} : Finset (Fin b)).card ≤ 2 * h := by simpa using hh
  have hd : ∀ u, ∑ r, d1 φ {j} u r ^ 2 ≤ ℓ ^ 2 := fun u => by
    have h1 := Tφ.first {j} hcard fun r => if r = u then 1 else 0
    simpa using h1
  have hv2 : ∑ r, v r ^ 2 ≤ C * ℓ ^ 2 := by
    have h1 := EchoFit.transpose_le (M := fun i r => meanTab Ψ p r i) (L := √C * ℓ)
      (fun c => by rw [mul_pow, Real.sq_sqrt hC]; exact c1 c) (fun i => if i = j then 1 else 0)
    rw [mul_pow, Real.sq_sqrt hC] at h1
    simpa [← hv] using h1
  have hw2 : ∑ u, w u ^ 2 ≤ ℓ ^ 2 * (C * ℓ ^ 2) := by
    have h1 := EchoFit.transpose_le (M := fun r u => d1 φ {j} u r) (L := ℓ) (Tφ.first {j} hcard) v
    simp only [← hw] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hv2 (by positivity))
  have hu : ∀ u ∈ (univ : Finset (Fin b)), (Ex p (fun D => Ψ D j)
      - Ex (fun i => incl s A₀ b h (φ (insert u {j}) i)) (fun D => Ψ D j)) ^ 2
        ≤ 2 * C ^ 2 * g ^ 4 * ℓ ^ 6 + 2 * g ^ 2 * w u ^ 2 := by
    intro u _
    obtain ⟨p', hp'⟩ : ∃ p' : Fin b → ℝ, p' = fun i => incl s A₀ b h (φ (insert u {j}) i) := ⟨_, rfl⟩
    have h1 := (c2 p' (fun i => by rw [hp']; exact (hinc _ i).1) (fun i => by rw [hp']; exact (hinc _ i).2)).1 j
    have e1 : ∀ r, p r - p' r = g * d1 φ {j} u r := fun r => by
      rw [hp, hp', hg]; unfold incl d1; ring
    have e2 : ∑ r, (p r - p' r) * meanTab Ψ p r j = g * w u := by
      rw [hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [e1, hv]; ring
    have e3 : ∑ r, (p r - p' r) ^ 2 = g ^ 2 * ∑ r, d1 φ {j} u r ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [e1]; ring
    rw [e2, e3] at h1
    rw [← hp']
    obtain ⟨t, ht⟩ : ∃ t, t = Ex p (fun D => Ψ D j) - Ex p' (fun D => Ψ D j) := ⟨_, rfl⟩
    rw [← ht] at h1 ⊢
    have h2 : |t + g * w u| ≤ C * g ^ 2 * ℓ ^ 3 := by
      refine h1.trans ?_
      calc C * ℓ * (g ^ 2 * ∑ r, d1 φ {j} u r ^ 2) ≤ C * ℓ * (g ^ 2 * ℓ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd u) (sq_nonneg g)) (by positivity)
        _ = _ := by ring
    have h3 : (t + g * w u) ^ 2 ≤ (C * g ^ 2 * ℓ ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : t ^ 2 ≤ 2 * (t + g * w u) ^ 2 + 2 * (g * w u) ^ 2 := by nlinarith [sq_nonneg (t + 2 * (g * w u))]
    calc t ^ 2 ≤ 2 * (C * g ^ 2 * ℓ ^ 3) ^ 2 + 2 * (g * w u) ^ 2 := by linarith
      _ = _ := by ring
  rw [← hp, ← hg]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ 2 * g ^ 2)
  calc _ ≤ b * (2 * C ^ 2 * g ^ 4 * ℓ ^ 6) + 2 * g ^ 2 * (ℓ ^ 2 * (C * ℓ ^ 2)) := by linarith
    _ = _ := by ring

end BlkC

open BlkC in
/-- **The centred part is small.** Averages with probabilities that do not depend on the held-out point are centred and almost
orthogonal. -/
theorem blockCentred {K : ℕ} {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hD : BlockCurve (2 * A₀)) :
    BlockCentred.{u} K s A₀ := by
  obtain ⟨C, hC, hD⟩ := hD
  refine ⟨20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2, by positivity, ?_⟩
  intro Z _ P _ b h A ℓ W hM k q hkq S hS hT
  have hb' : (0 : ℝ) < b := by exact_mod_cast W.pos
  have hh1 : (h : ℝ) / b ≤ 1 := by
    rw [div_le_one hb']
    have := W.few
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith
  have hr0 : ∀ B x i, 0 ≤ rule A s A₀ h k q B x i := fun B x i => by
    refine le_trans (mul_nonneg (by linarith) ?_) (incl_mem (h := h) hs0 hA W.pos (hM x k _ (x (k, i)))).1
    unfold base; positivity
  have hr1 : ∀ B x i, rule A s A₀ h k q B x i ≤ 1 := fun B x i =>
    ((incl_mem (h := h) hs0 hA W.pos (hM x k _ (x (k, i)))).2).trans hh1
  have hrm := measurable_rule A s A₀ h k q
  obtain ⟨f, hf⟩ : ∃ f : Fin b → (CVNet.Pt K b → Z) → ℝ, ∀ j, f j = avg A P q k (rule A s A₀ h k q {j}) j :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin b → Fin b → (CVNet.Pt K b → Z) → ℝ,
      ∀ j u, g j u = avg A P q k (rule A s A₀ h k q (insert u {j})) j := ⟨_, fun _ _ => rfl⟩
  have e0 : ∀ x j, Ex (inclsOff A s A₀ h k q x j) (fun D => crossJ A P x q k D j) = f j x := fun x j => by rw [hf]; rfl
  simp only [e0]
  have bf : ∀ j, CVNet.BM (f j) := fun j => by rw [hf]; exact bm_avg hM q k (hrm _) (hr0 _) (hr1 _) j
  have bg : ∀ j u, CVNet.BM (g j u) := fun j u => by rw [hg]; exact bm_avg hM q k (hrm _) (hr0 _) (hr1 _) j
  have af : ∀ j x, |f j x| ≤ 2 * A₀ := fun j x => by rw [hf]; exact abs_avg_le hM q k (hr0 _) (hr1 _) j x
  have ag : ∀ j u x, |g j u x| ≤ 2 * A₀ := fun j u x => by rw [hg]; exact abs_avg_le hM q k (hr0 _) (hr1 _) j x
  have hgu : ∀ i j, i ≠ j → ∀ x z, g j i (Function.update x (q, i) z) = g j i x := fun i j hij x z => by
    rw [hg]
    exact avg_update hij (rule_update A hkq (Finset.mem_insert_self i {j}) s A₀ h) x z
  have o1 : ∀ i j, i ≠ j → ∫ x, f i x * g j i x ∂CVNet.sampleLaw K b P = 0 := fun i j hij => by
    rw [hf i]
    exact integral_avg_mul hM q k (hrm _) (hr0 _) (hr1 _) i
      (rule_update A hkq (Finset.mem_singleton_self i) s A₀ h) (bg j i) (hgu i j hij)
  have o2 : ∀ i j, i ≠ j → ∫ x, g i j x * g j i x ∂CVNet.sampleLaw K b P = 0 := fun i j hij => by
    rw [hg i j]
    exact integral_avg_mul hM q k (hrm _) (hr0 _) (hr1 _) i
      (rule_update A hkq (Finset.mem_insert_of_mem (Finset.mem_singleton_self i)) s A₀ h) (bg j i) (hgu i j hij)
  refine ⟨(CVNet.BM.sum univ fun j _ => bf j).div_const _, ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * C * slope s A₀ b h ^ 2 * ℓ ^ 4 + 2 * C ^ 2 * b * slope s A₀ b h ^ 4 * ℓ ^ 6 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by have := W.one_le; rw [hR]; positivity
  have hpt : ∀ j x, ∑ u, (f j x - g j u x) ^ 2 ≤ R + b * (16 * A₀ ^ 2) * Sᶜ.indicator (fun _ => (1 : ℝ)) x := by
    intro j x
    by_cases hx : x ∈ S
    · obtain ⟨T1, T2⟩ := hT x hx
      have h1 := sum_sub_sq_le hs0 hs1 hA hC W (hD b h ℓ W) T1 T2 j
      rw [← hR] at h1
      have h2 : x ∉ Sᶜ := fun h => h hx
      rw [Set.indicator_of_notMem h2, mul_zero, add_zero]
      simp only [hf, hg]
      exact h1
    · have h2 : x ∈ Sᶜ := hx
      rw [Set.indicator_of_mem h2, mul_one]
      have h3 : ∀ u ∈ (univ : Finset (Fin b)), (f j x - g j u x) ^ 2 ≤ 16 * A₀ ^ 2 := fun u _ => by
        have h4 := abs_le.mp (af j x)
        have h5 := abs_le.mp (ag j u x)
        have h6 : |f j x - g j u x| ≤ 4 * A₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        calc _ = |f j x - g j u x| ^ 2 := (sq_abs _).symm
          _ ≤ (4 * A₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h6 2
          _ = _ := by ring
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  have bi : CVNet.BM (Sᶜ.indicator fun _ : CVNet.Pt K b → Z => (1 : ℝ)) := CVNet.bm_indicator_one hS.compl
  have hoff : ∀ j ∈ (univ : Finset (Fin b)), ∑ u, ∫ x, (f j x - g j u x) ^ 2 ∂CVNet.sampleLaw K b P
      ≤ R + b * (16 * A₀ ^ 2) * (CVNet.sampleLaw K b P).real Sᶜ := by
    intro j _
    rw [← integral_finsetSum _ fun u _ => (((bf j).sub (bg j u)).pow 2).integrable]
    refine (integral_mono (CVNet.BM.sum _ fun u _ => ((bf j).sub (bg j u)).pow 2).integrable
      ((CVNet.BM.const R).add (bi.const_mul (b * (16 * A₀ ^ 2)))).integrable (hpt j)).trans (le_of_eq ?_)
    rw [integral_add (CVNet.BM.const R).integrable (bi.const_mul _).integrable, integral_const_mul,
      integral_indicator_const _ hS.compl]
    simp
  have hdiag : ∀ j ∈ (univ : Finset (Fin b)), ∫ x, f j x ^ 2 ∂CVNet.sampleLaw K b P ≤ 4 * A₀ ^ 2 := by
    intro j _
    have h1 : ∫ x, f j x ^ 2 ∂CVNet.sampleLaw K b P ≤ ∫ _x, 4 * A₀ ^ 2 ∂CVNet.sampleLaw K b P :=
      integral_mono ((bf j).pow 2).integrable (CVNet.BM.const _).integrable fun x => by
        show f j x ^ 2 ≤ 4 * A₀ ^ 2
        calc _ = |f j x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * A₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (af j x) 2
          _ = _ := by ring
    simpa using h1
  have hO := integral_sq_sum_almost (μ := CVNet.sampleLaw K b P) bf bg o1 o2
  have h1 := Finset.sum_le_sum hoff
  have h2 := Finset.sum_le_sum hdiag
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  obtain ⟨p, hp⟩ : ∃ p, p = (CVNet.sampleLaw K b P).real Sᶜ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact measureReal_nonneg
  rw [← hp] at h1 ⊢
  simp only [div_pow]
  rw [integral_div]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = slope s A₀ b h := ⟨_, rfl⟩
  rw [← hγ] at hR ⊢
  have h3 : (∫ x, (∑ j, f j x) ^ 2 ∂CVNet.sampleLaw K b P) / (b : ℝ) ^ 2
      ≤ (b * (4 * A₀ ^ 2) + b * (R + b * (16 * A₀ ^ 2) * p)) / (b : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine h3.trans ?_
  have hℓ := W.one_le
  have e1 : (b * (4 * A₀ ^ 2) + b * (R + b * (16 * A₀ ^ 2) * p)) / (b : ℝ) ^ 2
      = 4 * A₀ ^ 2 * (1 / b) + 2 * C * (γ ^ 2 * ℓ ^ 4 / b) + 2 * C ^ 2 * (γ ^ 4 * ℓ ^ 6) + 16 * A₀ ^ 2 * p := by
    rw [hR]; field_simp; ring
  rw [e1]
  have t1 : 0 ≤ 1 / (b : ℝ) := by positivity
  have t2 : 0 ≤ γ ^ 2 * ℓ ^ 4 / b := by positivity
  have t3 : 0 ≤ γ ^ 4 * ℓ ^ 6 := by positivity
  have a1 : 0 ≤ A₀ ^ 2 := sq_nonneg _
  have a2 : 0 ≤ C ^ 2 := sq_nonneg _
  have r1 : 4 * A₀ ^ 2 * (1 / b) ≤ (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * (1 / (b : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) t1
  have r2 : 2 * C * (γ ^ 2 * ℓ ^ 4 / b) ≤ (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * (γ ^ 2 * ℓ ^ 4 / b) :=
    mul_le_mul_of_nonneg_right (by linarith) t2
  have r3 : 2 * C ^ 2 * (γ ^ 4 * ℓ ^ 6) ≤ (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * (γ ^ 4 * ℓ ^ 6) :=
    mul_le_mul_of_nonneg_right (by linarith) t3
  have r4 : 16 * A₀ ^ 2 * p ≤ (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * p := mul_le_mul_of_nonneg_right (by linarith) hp0
  calc _ ≤ (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * (1 / (b : ℝ)) + (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * (γ ^ 2 * ℓ ^ 4 / b)
        + (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * (γ ^ 4 * ℓ ^ 6) + (20 * A₀ ^ 2 + 2 * C + 2 * C ^ 2) * p := by linarith
    _ = _ := by ring

end OneFit
