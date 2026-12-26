import PubRecord.MixC
import PubRecord.LowerTV
/-! # The ratio `C/D` takes every value in `(0, c]` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train
universe v

set_option maxHeartbeats 1600000 in
theorem mix_params (core : CoreStmt) (var : VarStmt) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ (m r : ℕ) (H : ℝ) (hH : 0 < H) (tau lam κE : ℝ) (hκ : κE ^ 2 ≤ 1) (H' : ℝ) (hH' : 0 < H') (tau' lam' : ℝ) (δ : ℝ), 0 < δ ∧
      ∀ b (hb : 2 ≤ b), ∀ hκ' : (1 / 2 : ℝ) ^ 2 ≤ 1,
      (duoP hK hH tau lam hκ T m r hb).Near (if T = 1 then 1 else muLim K) ε ∧
      (|(duoP hK hH' tau' lam' hκ' T 0 1 hb).s2H - 1| ≤ ε ∧ |(duoP hK hH' tau' lam' hκ' T 0 1 hb).dH - 1| ≤ ε ∧
        1 ≤ (duoP hK hH' tau' lam' hκ' T 0 1 hb).s2H ∧ 1 ≤ (duoP hK hH' tau' lam' hκ' T 0 1 hb).dH) ∧
      (∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set ((((Pt K b → ℝ) × (Pt K b → ℝ)) × 𝒰) × ℝ)),
        MeasurableSet C →
        1 - α - δ ≤ (((sampleLaw K b (popP true (1 / 2) m r ((K - 1) * b))).prod (sampleLaw K b (popP true (1 / 2) 0 1 ((K - 1) * b)))).prod ν).real
          {q | (((fun p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss q.1.1 p ∅,
              fun p => ((specP H' tau' lam' 0 1 ((K - 1) * b) K b).toCV T).loss q.1.2 p ∅), q.2),
            √γ * ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b)) q.1.1
              + √(1 - γ) * ((specP H' tau' lam' 0 1 ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) 0 1 ((K - 1) * b)) q.1.2) ∈ C} →
        ENNReal.ofReal ((√(1 + γ * (if T = 1 then 1 else muLim K)) - ε) * (2 * zq (α / 2) * √((γ * (duoP hK hH tau lam hκ T m r hb).dE
            + (1 - γ) * (duoP hK hH' tau' lam' hκ' T 0 1 hb).dH) / ((K : ℝ) * b))))
          ≤ ∫⁻ q, volume {s : ℝ | (((fun p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss q.1.1 p ∅,
                fun p => ((specP H' tau' lam' 0 1 ((K - 1) * b) K b).toCV T).loss q.1.2 p ∅), q.2), s) ∈ C}
              ∂((sampleLaw K b (popP false κE m r ((K - 1) * b))).prod (sampleLaw K b (popP true (1 / 2) 0 1 ((K - 1) * b)))).prod ν) := by
  rw [← cr_rT hK T]
  have hr := one_le_rT hK T
  have hstp := stp_rT (K := K) hT
  obtain ⟨r, hrd⟩ : ∃ r, r = rT K T := ⟨_, rfl⟩
  rw [← hrd] at hr hstp ⊢
  have hc := cr_nonneg hK r
  have hγ0 : 0 ≤ 1 - γ := by linarith
  have hc' : 0 ≤ γ * cr K r := mul_nonneg hγ.le hc
  obtain ⟨x, hx, hx1, hxε, hαx, hF, hG⟩ := choose_x hα hα1 hc' hε
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hx3 : x ^ 2 ≤ x := by nlinarith
  obtain ⟨m, hm, hcore⟩ := core K r hK hr x hx hx1.le (x / 16) (by positivity)
  obtain ⟨C₄, hC0, hst⟩ := stat_all var hK hr hm hx2 (lamC K r x)
  obtain ⟨C₅, -, hmd⟩ := mdl_pop hK hr
  obtain ⟨hk0, hk1⟩ := kE_mem hK r x
  have hk2 : kE K r x ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
  obtain ⟨a, ha⟩ : ∃ a, a = -lamC K r x / x := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (1 - a / 2) / √(1 - (1 / 2 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₁, hM1⟩ : ∃ M, M = (1 + x ^ 2 + 32 * C₄) + (1 + x ^ 2 + cr K r + 32 * K * C₄) := ⟨_, rfl⟩
  obtain ⟨M₂, hM2⟩ : ∃ M, M = 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₃, hM3⟩ : ∃ M, M = (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = min (x ^ 2 / 16) (ε / 4) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hM10 : 0 ≤ M₁ := by rw [hM1]; positivity
  have hM20 : 0 ≤ M₂ := by rw [hM2]; positivity
  have hM30 : 0 ≤ M₃ := by rw [hM3]; positivity
  obtain ⟨H, hH1, hHy⟩ := exists_H (M := M₁ + M₂ + M₃) (by positivity) hy0
  have hH0 : 0 < H := by linarith
  have y0 : y ≤ x ^ 2 / 16 := hy ▸ min_le_left _ _
  have y1 : y ≤ x / 16 := by linarith
  have y3 : y ≤ ε / 4 := hy ▸ min_le_right _ _
  have hKC : 0 ≤ 32 * (K : ℝ) * C₄ := by positivity
  have hxx := sq_nonneg x
  have b2 : (1 + x ^ 2 + 32 * C₄) / H ≤ y := (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b3 : (sTar true K r x + 32 * K * C₄) / H ≤ y := by
    refine (div_le_div_of_nonneg_right ?_ hH0.le).trans hHy
    unfold sTar; rw [ite_eq_left rfl]; linarith
  have b4 : (sTar false K r x + 32 * K * C₄) / H ≤ y := by
    refine (div_le_div_of_nonneg_right ?_ hH0.le).trans hHy
    unfold sTar; rw [ite_eq_right (by simp)]; linarith
  have b5 : 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) / H ≤ x / 16 := by
    rw [← hM2]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  have b6 : (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) / H ≤ x / 16 := by
    rw [← hM3]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  obtain ⟨t, ht⟩ : ∃ t, t = √(1 + x) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.2 (by linarith)
  have ht2 : t ^ 2 = 1 + x := by rw [ht]; exact Real.sq_sqrt (by linarith)
  obtain ⟨B₄, hB0, hsF⟩ := stat_zero hK t (-2 * t)
  obtain ⟨N₁, hN1⟩ : ∃ M, M = (t ^ 2 + 32 * B₄) + (t ^ 2 + 32 * K * B₄) := ⟨_, rfl⟩
  obtain ⟨N₂, hN2⟩ : ∃ M, M = 2 * (t ^ 2 + 2 * (-2 * t) ^ 2) := ⟨_, rfl⟩
  obtain ⟨N₃, hN3⟩ : ∃ M, M = (4 / (x / 8) + 1) * 2 / |-2 * t| * (6 * (-2 * t) ^ 2 + B₄) := ⟨_, rfl⟩
  have hN10 : 0 ≤ N₁ := by rw [hN1]; positivity
  have hN20 : 0 ≤ N₂ := by rw [hN2]; positivity
  have hN30 : 0 ≤ N₃ := by rw [hN3]; positivity
  obtain ⟨H', hH'1, hH'y⟩ := exists_H (M := N₁ + N₂ + N₃) (by positivity) (show 0 < x / 32 by positivity)
  have hH'0 : 0 < H' := by linarith
  have hKB : 0 ≤ 32 * (K : ℝ) * B₄ := by positivity
  have hKB1 : 0 ≤ 32 * B₄ := by positivity
  have htt := sq_nonneg t
  have f2 : (t ^ 2 + 32 * B₄) / H' ≤ x / 32 := (div_le_div_of_nonneg_right (by linarith) hH'0.le).trans hH'y
  have f3 : (t ^ 2 + 32 * K * B₄) / H' ≤ x / 32 := (div_le_div_of_nonneg_right (by linarith) hH'0.le).trans hH'y
  have f5 : 2 * (t ^ 2 + 2 * (-2 * t) ^ 2) / H' ≤ x / 8 / 4 := by
    rw [← hN2, show x / 8 / 4 = x / 32 by ring]; exact (div_le_div_of_nonneg_right (by linarith) hH'0.le).trans hH'y
  have f6 : (4 / (x / 8) + 1) * 2 / |-2 * t| * (6 * (-2 * t) ^ 2 + B₄) / H' ≤ x / 8 / 4 := by
    rw [← hN3, show x / 8 / 4 = x / 32 by ring]; exact (div_le_div_of_nonneg_right (by linarith) hH'0.le).trans hH'y
  refine ⟨m, r, H, hH0, x, lamC K r x, kE K r x, hk2, H', hH'0, t, -2 * t, x / 2, by positivity, fun b hb hκ' => ?_⟩
  have hb1 : 1 ≤ b := by omega
  obtain ⟨p1, p2, p3, p4⟩ := hst b T hb1 hstp true (1 / 2) (by norm_num) (by norm_num) H hH1
  obtain ⟨q1, q2, -, -⟩ := hst b T hb1 hstp false (kE K r x) hk0 hk1 H hH1
  obtain ⟨u1, u2, u3, u4⟩ := hsF b T hb1 hT H' hH'1
  have hcw := cw_eq (b := b) hK hb1
  have hn := nr_pos hK hb1
  have p1' := abs_le.1 (p1.trans b3)
  have p2' := abs_le.1 (p2.trans b2)
  have q1' := abs_le.1 (q1.trans b4)
  have q2' := abs_le.1 (q2.trans b2)
  have u1' := abs_le.1 (u1.trans f3)
  have u2' := abs_le.1 (u2.trans f2)
  have sT : sTar true K r x = 1 + x ^ 2 + cr K r := by unfold sTar; rw [ite_eq_left rfl]
  have sF : sTar false K r x = 1 + x ^ 2 := by unfold sTar; rw [ite_eq_right (by simp), add_zero]
  rw [sT] at p1'
  rw [sF] at q1'
  rw [ht2] at u1' u2'
  obtain ⟨s2H, e1⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).s2 (popP true (1 / 2) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨dH, e2⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Dn (popP true (1 / 2) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨s2E, e3⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).s2 (popP false (kE K r x) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨dE, e4⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Dn (popP false (kE K r x) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨s2F, e5⟩ : ∃ s, s = ((specP H' t (-2 * t) 0 1 ((K - 1) * b) K b).toCV T).s2 (popP true (1 / 2) 0 1 ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨dF, e6⟩ : ∃ s, s = ((specP H' t (-2 * t) 0 1 ((K - 1) * b) K b).toCV T).Dn (popP true (1 / 2) 0 1 ((K - 1) * b)) := ⟨_, rfl⟩
  rw [← e1] at p1'
  rw [← e2] at p2'
  rw [← e3] at q1'
  rw [← e4] at q2'
  rw [← e5] at u1'
  rw [← e6] at u2'
  have g1 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).s2H = s2H := e1.symm
  have g2 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).dH = dH := e2.symm
  have g3 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).s2E = s2E := e3.symm
  have g4 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).dE = dE := e4.symm
  have g5 : (duoP hK hH'0 t (-2 * t) hκ' T 0 1 hb).s2H = s2F := e5.symm
  have g6 : (duoP hK hH'0 t (-2 * t) hκ' T 0 1 hb).dH = dF := e6.symm
  have g7 : dH = dE := by
    rw [e2, e4]
    exact Dn_same hr H x (lamC K r x) hstp true false (by norm_num) hk2
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rw [g2, g4]; exact g7
    · rw [g2, abs_le]; constructor <;> linarith [p2'.1, p2'.2]
    · rw [g4, abs_le]; constructor <;> linarith [q2'.1, q2'.2]
    · rw [g1, abs_le]; constructor <;> linarith [p1'.1, p1'.2]
    · rw [g3, abs_le]; constructor <;> linarith [q1'.1, q1'.2]
    · rw [g3, g4, abs_le]; constructor <;> linarith [q1'.1, q1'.2, q2'.1, q2'.2]
    · rw [g1]; linarith [p1'.1]
    · rw [g3]; linarith [q1'.1]
    · rw [g4]; linarith [q2'.1]
  · rw [g5, g6]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [u1'.1, u1'.2]
    · rw [abs_le]; constructor <;> linarith [u2'.1, u2'.2]
    · linarith [u1'.1]
    · linarith [u2'.1]
  · intro 𝒰 _ ν _ C hC hcov
    rw [g4, g6]
    obtain ⟨Q, hQ, tvE, tvH⟩ := hcore b ((K - 1) * b) hb1 le_rfl
    have hV0 : 0 < (1 + x ^ 2 + cr K r) / ((K : ℝ) * b) := by positivity
    have hd1 : 1 ≤ (K - 1) * b := by
      have : 1 ≤ K - 1 := by omega
      exact Nat.mul_pos this hb1
    have hcov' : 1 - (α + x / 2) ≤ _ := le_trans (by linarith) hcov
    have key := mix_table (T := T) hK hb1 hr hcw hcw hstp hT ht0 hV0 tvE tvH (x := √γ) (w := √(1 - γ)) (Real.sqrt_pos.2 hγ)
      (δa := x / 4) (δb := x / 8) (by positivity) (by positivity) ν
      (fun C hC => hard_move (T := T) hK hb1 hr hstp hx hx1 hH1 (hmd m hm x (lamC K r x) hx2 b ((K - 1) * b) hb1 hd1 hcw true (1 / 2) (by norm_num))
        p3 p4 ha hcd b5 b6 (ν.prod (flM K b 0 1 ((K - 1) * b))) hC)
      (fun C hC => lin_move hK hb1 hT ht0 (by positivity) (by linarith) hH'1 u3 u4 f5 f6 (ν.prod (flM K b m r ((K - 1) * b))) hC)
      hC hcov'
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    have eV : √γ ^ 2 * ((1 + x ^ 2 + cr K r) / ((K : ℝ) * b)) + √(1 - γ) ^ 2 * (t ^ 2 / ((K : ℝ) * b))
        = (γ * (1 + x ^ 2 + cr K r) + (1 - γ) * (1 + x)) / ((K : ℝ) * b) := by
      rw [Real.sq_sqrt hγ.le, Real.sq_sqrt hγ0, ht2]; ring
    rw [eV, show α + x / 2 + (x / 4 + x / 8) + x / 16 + x / 16 = α + x by ring]
    have hD : γ * dE + (1 - γ) * dF ≤ 1 + 2 * x := by
      have h1 : dE ≤ 1 + 2 * x := by linarith [q2'.2]
      have h2 : dF ≤ 1 + 2 * x := by linarith [u2'.2]
      have h3 := mul_le_mul_of_nonneg_left h1 hγ.le
      have h4 := mul_le_mul_of_nonneg_left h2 hγ0
      linarith
    have hV : 1 + γ * cr K r ≤ γ * (1 + x ^ 2 + cr K r) + (1 - γ) * (1 + x) := by
      have h3 := mul_nonneg hγ.le hxx
      have h4 := mul_nonneg hγ0 hx.le
      linarith
    have h := final_num hα hα1 hc' hx hαx hF hG hn (D := γ * dE + (1 - γ) * dF) (V := γ * (1 + x ^ 2 + cr K r) + (1 - γ) * (1 + x)) hD hV
    have h0 : 0 ≤ 2 * (x / √((K : ℝ) * b)) := by positivity
    linarith

end PubRecord
