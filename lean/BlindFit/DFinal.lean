import BlindFit.Iface
import BlindFit.DTidy
import BlindFit.DGauss
import BW.Conc
/-! # Deletion differences of the table learner: most tables and most samples -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable
open scoped ENNReal

namespace BlindFit
namespace BlkD
variable {N K b : ℕ}

/-- The uniform law, written in two ways. -/
theorem unifPt_eq_unf (N : ℕ) [NeZero N] : unifPt N = PriceOfTable.BW.unf N := by
  refine Measure.ext fun s _ => ?_
  rw [unifPt, smul_apply, uniformOn_univ, smul_eq_mul, ENNReal.div_eq_inv_mul, Fintype.card_fin]

/-- A sample from many points has no repeated point with high probability. -/
theorem prob_repeat [NeZero N] :
    (CVNet.sampleLaw K b (unifPt N)).real {x | ¬ Function.Injective x} ≤ ((K : ℝ) * b) ^ 2 / N := by
  have h := PriceOfTable.BW.coll (ι := CVNet.Pt K b) (M := N)
  rw [CVNet.sampleLaw, unifPt_eq_unf]
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]

/-- The part of the table that the held-out rows of fold `k` use. -/
def block (x : CVNet.Pt K b → Fin N) (k : Fin K) (G : Tab N) : Fin b → {r : CVNet.Pt K b // r.1 ≠ k} → ℝ :=
  fun i r => G (x (k, i)) (x r.1)

theorem measurable_block (x : CVNet.Pt K b → Fin N) (k : Fin K) : Measurable (block x k) := by unfold block; fun_prop

/-- **For a sample without repeated points this part consists of independent standard normal numbers**, at every
correlation `ρ`: the entry with the two points exchanged belongs to another fold. -/
theorem map_block {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x : CVNet.Pt K b → Fin N} (hx : Function.Injective x) (k : Fin K) :
    (tabLaw N ρ).map (block x k) = gaussCoord (Fin b) {r : CVNet.Pt K b // r.1 ≠ k} := by
  have key := map_lin_eq_of_ip_eq
    (fun t : Fin b × {r : CVNet.Pt K b // r.1 ≠ k} => coef ρ (x (k, t.1)) (x t.2.1))
    (fun t : Fin b × {r : CVNet.Pt K b // r.1 ≠ k} => unitVec t.1 t.2) (by
      rintro ⟨i, r, hr⟩ ⟨j, q, hq⟩
      rw [ip_coef h0 h1, ip_unitVec_left]
      have e1 : (x (k, i) = x (k, j) ∧ x r = x q)
          ↔ (i = j ∧ (⟨r, hr⟩ : {r : CVNet.Pt K b // r.1 ≠ k}) = ⟨q, hq⟩) := by
        rw [hx.eq_iff, hx.eq_iff]; simp
      have e2 : ¬ (x (k, i) = x q ∧ x r = x (k, j)) := fun h => hq (by rw [← hx h.1])
      simp only [unitVec, e1, e2, ite_false, mul_zero, add_zero])
  have hc : Measurable fun (g : Fin b × {r : CVNet.Pt K b // r.1 ≠ k} → ℝ) (i : Fin b)
      (r : {r : CVNet.Pt K b // r.1 ≠ k}) => g (i, r) := by fun_prop
  have h := congrArg (Measure.map fun (g : Fin b × {r : CVNet.Pt K b // r.1 ≠ k} → ℝ) (i : Fin b)
      (r : {r : CVNet.Pt K b // r.1 ≠ k}) => g (i, r)) key
  rw [Measure.map_map hc (Measurable.of_eval fun t => measurable_lin _),
    Measure.map_map hc (Measurable.of_eval fun t => measurable_lin _)] at h
  rw [tabLaw, Measure.map_map (measurable_block x k) (measurable_tab ρ)]
  have e1 : block x k ∘ tab ρ = (fun (g : Fin b × {r : CVNet.Pt K b // r.1 ≠ k} → ℝ) (i : Fin b)
      (r : {r : CVNet.Pt K b // r.1 ≠ k}) => g (i, r))
        ∘ fun γ t => lin (coef ρ (x (k, t.1)) (x t.2.1)) γ := by
    funext γ i r
    exact tab_eq_lin ρ γ _ _
  have e2 : ((fun (g : Fin b × {r : CVNet.Pt K b // r.1 ≠ k} → ℝ) (i : Fin b)
      (r : {r : CVNet.Pt K b // r.1 ≠ k}) => g (i, r))
        ∘ fun (γ : Fin b → {r : CVNet.Pt K b // r.1 ≠ k} → ℝ) t => lin (unitVec t.1 t.2) γ) = id := by
    funext γ i r
    exact lin_unitVec i r γ
  rw [e1, h, e2, Measure.map_id]

/-- The numerical part: the two tails, summed over the folds. -/
theorem tails_le {L : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L ≤ K * b) :
    (K : ℝ) * ((b : ℝ) * L * (2 * Real.exp (-(48 * Real.log (Real.exp 1 * ((K : ℝ) * b)) / 4)))
        + 5 ^ L * (2 ^ b * Real.exp (-(224 * ((K : ℝ) * b) / 16)))) ≤ 2049 / 2048 / ((K : ℝ) * b) ^ 10 := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL' : (L : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast hL
  have hbn : b ≤ K * b := Nat.le_mul_of_pos_left b (by omega)
  have hnc : ((K * b : ℕ) : ℝ) = (K : ℝ) * b := by push_cast; ring
  have hKn : (K : ℝ) ≤ (K : ℝ) * b := by nlinarith
  set n : ℝ := (K : ℝ) * b with hnd
  have hn : 0 < n := by positivity
  have he := Real.exp_one_gt_d9
  -- the entries
  have h1 : Real.exp (-(48 * Real.log (Real.exp 1 * n) / 4)) ≤ 1 / (4096 * n ^ 12) := by
    have e : -(48 * Real.log (Real.exp 1 * n) / 4) = -((12 : ℕ) * Real.log (Real.exp 1 * n)) := by push_cast; ring
    rw [e, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by positivity), ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 4096 * n ^ 12 = (2 * n) ^ 12 := by ring
      _ ≤ (Real.exp 1 * n) ^ 12 := pow_le_pow_left₀ (by positivity) (by nlinarith) 12
  -- the operator norm
  have h2 : (5 : ℝ) ^ L * (2 ^ b * Real.exp (-(224 * n / 16))) ≤ 1 / n ^ 11 := by
    have h5 : (5 : ℝ) ^ L * 2 ^ b ≤ Real.exp n ^ 3 := by
      have h10 : (10 : ℝ) ≤ Real.exp 1 ^ 3 := by
        calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      calc (5 : ℝ) ^ L * 2 ^ b ≤ 5 ^ (K * b) * 2 ^ (K * b) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hL) (pow_le_pow_right₀ (by norm_num) hbn) (by positivity)
              (by positivity)
        _ = 10 ^ (K * b) := by rw [← mul_pow]; norm_num
        _ ≤ (Real.exp 1 ^ 3) ^ (K * b) := pow_le_pow_left₀ (by norm_num) h10 _
        _ = Real.exp n ^ 3 := by
            rw [← pow_mul, mul_comm 3 (K * b), pow_mul, ← Real.exp_natCast_mul, mul_one, hnc]
    have hex : Real.exp (-(224 * n / 16)) = (Real.exp n ^ 14)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have hen : n ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
    have hep := Real.exp_pos n
    rw [← mul_assoc, hex]
    calc (5 : ℝ) ^ L * 2 ^ b * (Real.exp n ^ 14)⁻¹ ≤ Real.exp n ^ 3 * (Real.exp n ^ 14)⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 1 / Real.exp n ^ 11 := by field_simp
      _ ≤ 1 / n ^ 11 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le hen 11)
  calc _ ≤ (K : ℝ) * ((b : ℝ) * n * (2 * (1 / (4096 * n ^ 12))) + 1 / n ^ 11) := by gcongr
    _ = n * n * (2 * (1 / (4096 * n ^ 12))) + K * (1 / n ^ 11) := by rw [hnd]; ring
    _ ≤ n * n * (2 * (1 / (4096 * n ^ 12))) + n * (1 / n ^ 11) := by gcongr
    _ = 2049 / 2048 / n ^ 10 := by field_simp; norm_num

/-- **The bounds hold for most tables, for every sample without repeated points.** -/
theorem prob_not_tidy {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : CVNet.Pt K b → Fin N}
    (hx : Function.Injective x) :
    tabLaw N ρ {G | ¬ Tidy G (4000 * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) x}
      ≤ ENNReal.ofReal (2049 / 2048 / ((K : ℝ) * b) ^ 10) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : 1 ≤ (K : ℝ) * b := by nlinarith
  have hlg : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hn
  choose E hE1 hE2 hE3 using fun k : Fin K => exists_bad (Fin b) {r : CVNet.Pt K b // r.1 ≠ k}
    (48 * Real.log (Real.exp 1 * ((K : ℝ) * b))) (T := 224 * ((K : ℝ) * b)) (by positivity)
  have hsub : {G : Tab N | ¬ Tidy G (4000 * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) x} ⊆ ⋃ k, block x k ⁻¹' E k := by
    intro G hG
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hc
    refine hG (tidy_of_bounds hlg hn (fun k i r hr => (hE3 k _ (hc k)).1 i ⟨r, hr⟩) fun k c => ?_)
    have h := (hE3 k _ (hc k)).2 fun r => c r.1
    have e : ∀ g : CVNet.Pt K b → ℝ, ∑ r ∈ tr k, g r = ∑ r : {r : CVNet.Pt K b // r.1 ≠ k}, g r.1 := fun g =>
      Finset.sum_subtype _ (fun r => by simp) g
    simp only [e]
    exact h
  have hcard : ∀ k : Fin K, Fintype.card {r : CVNet.Pt K b // r.1 ≠ k} ≤ K * b := fun k =>
    (Fintype.card_subtype_le _).trans (le_of_eq (by simp))
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have h2 : ∀ k : Fin K, tabLaw N ρ (block x k ⁻¹' E k)
      ≤ ENNReal.ofReal (2049 / 2048 / ((K : ℝ) * b) ^ 10 / K) := by
    intro k
    rw [← Measure.map_apply (measurable_block x k) (hE1 k), map_block h0 h1 hx k]
    refine (hE2 k).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (by linarith), mul_comm, Fintype.card_fin]
    exact tails_le hK hb (hcard k)
  refine (sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end BlkD

/-- **The deletion differences.** For most tables and most samples they are bounded with `ℓ = 4000 √(log (e n))`. -/
theorem blockTidy : BlockTidy := by
  intro K hK
  refine ⟨4000, 1, by norm_num, fun b N ρ hb hN h0 h1 => ?_⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : 2 ≤ (K : ℝ) * b := by nlinarith
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (Nat.mul_pos (by omega) (by omega)) 20) hN
  have : NeZero N := ⟨hN0.ne'⟩
  have hN' : ((K : ℝ) * b) ^ 20 ≤ N := by exact_mod_cast hN
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 4000 * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := ⟨_, rfl⟩
  have hT : ∀ x : CVNet.Pt K b → Fin N, Function.Injective x →
      tabLaw N ρ {G | ¬ Tidy G ℓ x} ≤ ENNReal.ofReal (2049 / 2048 / ((K : ℝ) * b) ^ 10) := fun x hx => by
    rw [hℓ]; exact BlkD.prob_not_tidy h0 (by linarith) hK hb hx
  rw [← hℓ]
  classical
  obtain ⟨ν, hν⟩ : ∃ ν, ν = CVNet.sampleLaw K b (unifPt N) := ⟨_, rfl⟩
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hR : ν {x | ¬ Function.Injective x} ≤ ENNReal.ofReal (((K : ℝ) * b) ^ 2 / N) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), hν]
    exact BlkD.prob_repeat
  rw [← hν]
  have hsub : {q : Tab N × (CVNet.Pt K b → Fin N) | ¬ Tidy q.1 ℓ q.2}
      ⊆ (Set.univ ×ˢ {x | ¬ Function.Injective x})
        ∪ ⋃ x ∈ univ.filter (fun x : CVNet.Pt K b → Fin N => Function.Injective x), {G | ¬ Tidy G ℓ x} ×ˢ {x} := by
    rintro ⟨G, x⟩ hq
    by_cases hx : Function.Injective x
    · refine Or.inr (Set.mem_iUnion₂.2 ⟨x, by simpa using hx, hq, rfl⟩)
    · exact Or.inl ⟨trivial, hx⟩
  have key : ((tabLaw N ρ).prod ν) {q | ¬ Tidy q.1 ℓ q.2}
      ≤ ENNReal.ofReal (((K : ℝ) * b) ^ 2 / N) + ENNReal.ofReal (2049 / 2048 / ((K : ℝ) * b) ^ 10) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [Measure.prod_prod, measure_univ, one_mul]; exact hR
    · refine (measure_biUnion_finset_le _ _).trans ?_
      calc _ ≤ ∑ x ∈ univ.filter (fun x : CVNet.Pt K b → Fin N => Function.Injective x),
            ENNReal.ofReal (2049 / 2048 / ((K : ℝ) * b) ^ 10) * ν {x} := by
              refine sum_le_sum fun x hx => ?_
              rw [Measure.prod_prod]
              exact mul_le_mul' (hT x (mem_filter.1 hx).2) le_rfl
        _ = ENNReal.ofReal (2049 / 2048 / ((K : ℝ) * b) ^ 10)
              * ν (univ.filter (fun x : CVNet.Pt K b → Fin N => Function.Injective x) : Finset _) := by
              rw [← mul_sum, sum_measure_singleton]
        _ ≤ _ := mul_le_of_le_one_right zero_le prob_le_one
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  generalize (K : ℝ) * b = n at hn hN' ⊢
  have hn0 : 0 < n := by linarith
  have h2 : n ^ 2 / N ≤ 1 / n ^ 18 := by
    calc n ^ 2 / N ≤ n ^ 2 / n ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) hN'
      _ = 1 / n ^ 18 := by field_simp
  have h8 : (256 : ℝ) ≤ n ^ 8 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ n ^ 8 := pow_le_pow_left₀ (by norm_num) hn 8
  refine (add_le_add h2 le_rfl).trans ?_
  have e : 1 / n ^ 18 + 2049 / 2048 / n ^ 10 = (1 + 2049 / 2048 * n ^ 8) / n ^ 18 := by field_simp
  have e2 : 1 / n ^ 9 = n * n ^ 8 / n ^ 18 := by field_simp
  rw [e, e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

end BlindFit
