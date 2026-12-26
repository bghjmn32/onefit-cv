import Ladder.FreshParams
import Ladder.CalmParams
/-! # One set of parameters for both easy populations

`both_params`: the parameters `m, r, H, τ, λ` can be chosen once, before the sample size, so that the pair (hard, easy) of the lower bound
and the pair (hard, calm) both have all their numbers. The two pairs then share the class, the training procedure and the hard population.
The proof puts together those of `Ladder.Fresh.big_params` and `Ladder.Calm.strict_params`. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false

namespace Ladder.Fresh
open PriceOfTable hiding sampleLaw
open NetPrice CVNet PolyPrice PolyPrice.Train Ladder.Calm
universe v w

/-- One number of groups, at least `M`: the calm table, the easy table and the hard pair (table, target) are all within `y` of one
reference law. -/
lemma choose_both {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {y : ℝ} (hy : 0 < y) (M : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ M ≤ m ∧ ∀ (b : ℕ), 1 ≤ b →
      (∀ (i₀ : Sl m r) (j₀ : Fin ((K - 1) * b)),
        TVLe ((flM K b m r ((K - 1) * b)).map (tabS x (lamC K r x) (kE K r x) i₀ j₀)) (refQ K b m r ((K - 1) * b) x) y) ∧
      TVLe ((flM K b m r ((K - 1) * b)).map (tab false x (lamC K r x) (kE K r x))) (refQ K b m r ((K - 1) * b) x) y ∧
      TVLe ((flM K b m r ((K - 1) * b)).map fun f => (tab true x (lamC K r x) (1 / 2) f, tgt (lamC K r x) (1 / 2) f))
        (gaussTarget (refQ K b m r ((K - 1) * b) x) mn (Real.toNNReal ((1 + x ^ 2 + cr K r) / ((K : ℝ) * b)))) y := by
  obtain ⟨C0, hC0, H0⟩ := leaf_easy K r hK hr
  obtain ⟨C2, hC2, H2⟩ := leaf_hard K r hK hr
  obtain ⟨C3, hC3, H3⟩ := cov K r hK hr x hx hx1
  obtain ⟨C1, hC1⟩ : ∃ C, C = √(4 * cS r) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; exact Real.sqrt_nonneg _
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (((C0 + C1 + C2 + C3) / y) ^ 2 + 1)
  obtain ⟨m, hmd⟩ : ∃ m, m = max M m₀ := ⟨_, rfl⟩
  have hm : ((C0 + C1 + C2 + C3) / y) ^ 2 + 1 ≤ m := hm₀.trans (by rw [hmd]; exact_mod_cast le_max_right _ _)
  have hm0 : (1 : ℝ) ≤ m := le_trans (by nlinarith [sq_nonneg ((C0 + C1 + C2 + C3) / y)]) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hle : (C0 + C1 + C2 + C3) / √(m : ℝ) ≤ y := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hy]
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have e0 : C0 / √(m : ℝ) ≤ y := le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hle
  have e1 : C1 / √(m : ℝ) ≤ y := le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hle
  have e2 : C2 / √(m : ℝ) + C3 / √(m : ℝ) ≤ y := by
    rw [← add_div]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hle
  refine ⟨m, hm1, hmd ▸ le_max_left _ _, fun b hb => ⟨fun i₀ j₀ => ?_, ?_, ?_⟩⟩
  · have h := (tv_calm hK hr hm1 hb le_rfl x (lamC K r x) (kE K r x) i₀ j₀).symm
    rw [← hC1] at h
    exact h.mono e1
  · exact (H0 _ _ _ m b ((K - 1) * b) hm1 hb le_rfl).mono e0
  · exact ((H2 _ _ _ m b ((K - 1) * b) hm1 hb le_rfl).trans (H3 m b ((K - 1) * b) hm1 hb le_rfl)).mono e2

set_option maxHeartbeats 1000000 in
/-- **One set of parameters for both pairs.** -/
theorem both_params (need : ℕ → ℝ → ℕ) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (m r : ℕ) (i₀ : Sl m r) (H : ℝ) (hH : 0 < H) (tau κE : ℝ) (hκ : κE ^ 2 ≤ 1),
      (1 ≤ m ∧ 1 ≤ r ∧ stp r ≤ T ∧ 0 < tau ∧ tau ^ 2 ≤ 1 ∧ need r tau ≤ m) ∧ ∀ b (hb : 2 ≤ b),
      ((|(duoP hK hH tau (lamC K r tau) hκ T m r hb).dH - 1| ≤ ε ∧ |(duoP hK hH tau (lamC K r tau) hκ T m r hb).dE - 1| ≤ ε ∧
        |(duoP hK hH tau (lamC K r tau) hκ T m r hb).s2H - (1 + cKT K T)| ≤ ε ∧
        |(duoP hK hH tau (lamC K r tau) hκ T m r hb).s2E - 1| ≤ ε) ∧
      (1 ≤ (duoP hK hH tau (lamC K r tau) hκ T m r hb).s2H ∧ 1 ≤ (duoP hK hH tau (lamC K r tau) hκ T m r hb).s2E ∧
        1 ≤ (duoP hK hH tau (lamC K r tau) hκ T m r hb).dE ∧
        |(duoP hK hH tau (lamC K r tau) hκ T m r hb).s2E - (duoP hK hH tau (lamC K r tau) hκ T m r hb).dE| ≤ ε) ∧
      TablePays.{v} (duoP hK hH tau (lamC K r tau) hκ T m r hb) α (tau / 4) (√(1 + cKT K T) - ε) ∧
      (duoP hK hH tau (lamC K r tau) hκ T m r hb).dH = (duoP hK hH tau (lamC K r tau) hκ T m r hb).dE) ∧
      ((|(duoS hK hH tau (lamC K r tau) hκ T i₀ hb).dH - 1| ≤ ε ∧ |(duoS hK hH tau (lamC K r tau) hκ T i₀ hb).dE - 1| ≤ ε ∧
        |(duoS hK hH tau (lamC K r tau) hκ T i₀ hb).s2H - (1 + cKT K T)| ≤ ε ∧
        |(duoS hK hH tau (lamC K r tau) hκ T i₀ hb).s2E - 1| ≤ ε) ∧
      (1 ≤ (duoS hK hH tau (lamC K r tau) hκ T i₀ hb).s2H ∧ 1 ≤ (duoS hK hH tau (lamC K r tau) hκ T i₀ hb).s2E ∧
        1 ≤ (duoS hK hH tau (lamC K r tau) hκ T i₀ hb).dE) ∧
      PathPays.{w} (duoS hK hH tau (lamC K r tau) hκ T i₀ hb) α (tau / 4) (√(1 + cKT K T) - ε) ∧
      meanDis (duoS hK hH tau (lamC K r tau) hκ T i₀ hb).easy ≤ 8 * lamC K r tau ^ 2 / ((K : ℝ) * b)) := by
  have hcK : cKT K T = cr K (rT K T) := (cr_rT hK T).symm
  rw [hcK]
  have hr := one_le_rT hK T
  have hstp := stp_rT (K := K) hT
  obtain ⟨r, hrd⟩ : ∃ r, r = rT K T := ⟨_, rfl⟩
  rw [← hrd] at hr hstp ⊢
  have hc := cr_nonneg hK r
  obtain ⟨x, hx, hx1, hxε, hαx, hF, hG⟩ := choose_x hα hα1 hc hε
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hx3 : x ^ 2 ≤ x := by nlinarith
  obtain ⟨m, hm, hmM, hcore⟩ := choose_both hK hr hx hx1.le (show 0 < x / 4 by positivity) (need r x)
  obtain ⟨C₄, hC0, hst⟩ := stat_all var_id hK hr hm hx2 (lamC K r x)
  obtain ⟨C₅, -, hmd⟩ := mdl_pop hK hr
  obtain ⟨hk0, hk1⟩ := kE_mem hK r x
  have hk2 : kE K r x ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
  obtain ⟨C₆, hC6⟩ : ∃ C, C = C4S m r (lamC K r x) := ⟨_, rfl⟩
  have hC60 : 0 ≤ C₆ := by rw [hC6]; exact C4S_nonneg m r _
  obtain ⟨a, ha⟩ : ∃ a, a = -lamC K r x / x := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (1 - a / 2) / √(1 - (1 / 2 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₁, hM1⟩ : ∃ M, M = (1 + x ^ 2 + 32 * C₄) + (1 + x ^ 2 + cr K r + 32 * K * C₄) := ⟨_, rfl⟩
  obtain ⟨M₂, hM2⟩ : ∃ M, M = 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₃, hM3⟩ : ∃ M, M = (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) := ⟨_, rfl⟩
  obtain ⟨M₄, hM4⟩ : ∃ M, M = (1 + x ^ 2 + 32 * K * C₆) + (1 + x ^ 2 + 32 * C₆) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = min (x ^ 2 / 16) (ε / 4) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hM10 : 0 ≤ M₁ := by rw [hM1]; positivity
  have hM20 : 0 ≤ M₂ := by rw [hM2]; positivity
  have hM30 : 0 ≤ M₃ := by rw [hM3]; positivity
  have hM40 : 0 ≤ M₄ := by rw [hM4]; positivity
  obtain ⟨H, hH1, hHy⟩ := exists_H (M := M₁ + M₂ + M₃ + M₄) (by positivity) hy0
  have hH0 : 0 < H := by linarith
  have y0 : y ≤ x ^ 2 / 16 := hy ▸ min_le_left _ _
  have y1 : y ≤ x / 16 := by linarith
  have y3 : y ≤ ε / 4 := hy ▸ min_le_right _ _
  have hKC : 0 ≤ 32 * (K : ℝ) * C₄ := by positivity
  have hKC6 : 0 ≤ 32 * (K : ℝ) * C₆ := by positivity
  have hxx := sq_nonneg x
  have b2 : (1 + x ^ 2 + 32 * C₄) / H ≤ y := (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b3 : (sTar true K r x + 32 * K * C₄) / H ≤ y := by
    refine (div_le_div_of_nonneg_right ?_ hH0.le).trans hHy
    unfold sTar; rw [ite_eq_left rfl]; linarith
  have b4 : (1 + x ^ 2 + 32 * K * C₆) / H ≤ y := (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b4' : (1 + x ^ 2 + 32 * C₆) / H ≤ y := (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b4E : (sTar false K r x + 32 * K * C₄) / H ≤ y := by
    refine (div_le_div_of_nonneg_right ?_ hH0.le).trans hHy
    unfold sTar; rw [ite_eq_right (by simp)]; linarith
  have b5 : 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) / H ≤ x / 16 := by
    rw [← hM2]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  have b6 : (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) / H ≤ x / 16 := by
    rw [← hM3]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  refine ⟨m, r, (⟨0, hm⟩, ⟨0, hr⟩), H, hH0, x, kE K r x, hk2, ⟨hm, hr, hstp, hx, hx2, hmM⟩, fun b hb => ⟨?_, ?_⟩⟩
  · have hb1 : 1 ≤ b := by omega
    obtain ⟨p1, p2, p3, p4⟩ := hst b T hb1 hstp true (1 / 2) (by norm_num) (by norm_num) H hH1
    obtain ⟨q1, q2, -, -⟩ := hst b T hb1 hstp false (kE K r x) hk0 hk1 H hH1
    have hcw := cw_eq (b := b) hK hb1
    have hn := nr_pos hK hb1
    have p1' := abs_le.1 (p1.trans b3)
    have p2' := abs_le.1 (p2.trans b2)
    have q1' := abs_le.1 (q1.trans b4E)
    have q2' := abs_le.1 (q2.trans b2)
    have sT : sTar true K r x = 1 + x ^ 2 + cr K r := by unfold sTar; rw [ite_eq_left rfl]
    have sF : sTar false K r x = 1 + x ^ 2 := by unfold sTar; rw [ite_eq_right (by simp), add_zero]
    rw [sT] at p1'
    rw [sF] at q1'
    obtain ⟨s2H, e1⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).s2 (popP true (1 / 2) m r ((K - 1) * b)) := ⟨_, rfl⟩
    obtain ⟨dH, e2⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Dn (popP true (1 / 2) m r ((K - 1) * b)) := ⟨_, rfl⟩
    obtain ⟨s2E, e3⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).s2 (popP false (kE K r x) m r ((K - 1) * b)) := ⟨_, rfl⟩
    obtain ⟨dE, e4⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Dn (popP false (kE K r x) m r ((K - 1) * b)) := ⟨_, rfl⟩
    rw [← e1] at p1'
    rw [← e2] at p2'
    rw [← e3] at q1'
    rw [← e4] at q2'
    have f1 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).s2H = s2H := e1.symm
    have f2 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).dH = dH := e2.symm
    have f3 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).s2E = s2E := e3.symm
    have f4 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).dE = dE := e4.symm
    have f5 : dH = dE := by
      rw [e2, e4]
      exact Dn_same hr H x (lamC K r x) hstp true false (by norm_num) hk2
    unfold TablePays
    rw [f1, f2, f3, f4]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, f5⟩
    · rw [abs_le]; constructor <;> linarith [p2'.1, p2'.2]
    · rw [abs_le]; constructor <;> linarith [q2'.1, q2'.2]
    · rw [abs_le]; constructor <;> linarith [p1'.1, p1'.2]
    · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2]
    · linarith [p1'.1]
    · linarith [q1'.1]
    · linarith [q2'.1]
    · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2, q2'.1, q2'.2]
    · intro 𝒰 _ ν _ C hC hcov
      obtain ⟨-, tvE, tvH⟩ := hcore b hb1
      have hV0 : 0 < (1 + x ^ 2 + cr K r) / ((K : ℝ) * b) := by positivity
      have hd1 : 1 ≤ (K - 1) * b := by
        have : 1 ≤ K - 1 := by omega
        exact Nat.mul_pos this hb1
      have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
      have hcov' : 1 - (α + x / 4) ≤ tableSetCover (duoP hK hH0 x (lamC K r x) hk2 T m r hb).hard ν C := by linarith
      have mC1 : MeasurableSet {w : ((Pt K b → ℝ) × 𝒰) × ℝ | (((fun p => sq H (w.1.1 p)), w.1.2), w.2) ∈ C} :=
        (((((measurable_sqv H).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd) : Measurable _) hC
      have hmove := hard_move (T := T) hK hb1 hr hstp hx hx1 hH1
        (hmd m hm x (lamC K r x) hx2 b ((K - 1) * b) hb1 hd1 hcw true (1 / 2) (by norm_num)) p3 p4 ha hcd b5 b6 ν mC1
      have key := lower_move (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) true (1 / 2))
        (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) false (kE K r x))
        (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
        (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
        (measurable_Rbarx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T) (popP true (1 / 2) m r ((K - 1) * b)))
        (measurable_tabP true x (lamC K r x) (1 / 2)) (measurable_tabP false x (lamC K r x) (kE K r x))
        (measurable_tgtP (lamC K r x) (1 / 2)) (measurable_sqv H)
        (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) true (1 / 2) hstp f p)
        (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) false (kE K r x) hstp f p)
        mgn (Real.toNNReal_pos.2 hV0).ne' tvE tvH ν (δ := x / 4) (by positivity) hC hmove hcov'
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
      rw [Real.coe_toNNReal _ hV0.le, show α + x / 4 + x / 4 + x / 4 + x / 4 = α + x by ring]
      have h := final_num hα hα1 hc hx hαx hF hG hn (D := dE) (V := 1 + x ^ 2 + cr K r) (by linarith [q2'.2]) (by linarith)
      have h0 : 0 ≤ 2 * (x / √((K : ℝ) * b)) := by positivity
      have en : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).easy.n = (K : ℝ) * b := rfl
      rw [en]
      linarith
  · have hb1 : 1 ≤ b := by omega
    obtain ⟨p1, p2, p3, p4⟩ := hst b T hb1 hstp true (1 / 2) (by norm_num) (by norm_num) H hH1
    obtain ⟨i₀, hi₀⟩ : ∃ i : Sl m r, i = (⟨0, hm⟩, ⟨0, hr⟩) := ⟨_, rfl⟩
    rw [← hi₀]
    obtain ⟨q1, q2⟩ := stat_calm (K := K) (b := b) (d := (K - 1) * b) hK hb1 hr hm hx.ne' hx2 hk2 (lamC K r x) i₀ (j0 hK hb) hstp hH1
    rw [← hC6] at q1 q2
    have hn := nr_pos hK hb1
    have p1' := abs_le.1 (p1.trans b3)
    have p2' := abs_le.1 (p2.trans b2)
    have q1' := abs_le.1 (q1.trans b4)
    have q2' := abs_le.1 (q2.trans b4')
    have sT : sTar true K r x = 1 + x ^ 2 + cr K r := by unfold sTar; rw [ite_eq_left rfl]
    rw [sT] at p1'
    rw [← duoS_s2H hK hH0 x (lamC K r x) hk2 T i₀ hb] at p1'
    rw [← duoS_dH hK hH0 x (lamC K r x) hk2 T i₀ hb] at p2'
    rw [← duoS_s2E hK hH0 x (lamC K r x) hk2 T i₀ hb] at q1'
    rw [← duoS_dE hK hH0 x (lamC K r x) hk2 T i₀ hb] at q2'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [p2'.1, p2'.2]
    · rw [abs_le]; constructor <;> linarith [q2'.1, q2'.2]
    · rw [abs_le]; constructor <;> linarith [p1'.1, p1'.2]
    · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2]
    · linarith [p1'.1]
    · linarith [q1'.1]
    · linarith [q2'.1]
    · refine path_pays hK hH0 x (lamC K r x) hk2 T i₀ hb fun 𝒰 _ ν _ C hC hcov => ?_
      obtain ⟨tvE', -, tvH⟩ := hcore b hb1
      have tvE := tvE' i₀ (j0 hK hb)
      have hV0 : 0 < (1 + x ^ 2 + cr K r) / ((K : ℝ) * b) := by positivity
      have hcw := cw_eq (b := b) hK hb1
      have hd1 : 1 ≤ (K - 1) * b := by
        have : 1 ≤ K - 1 := by omega
        exact Nat.mul_pos this hb1
      have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
      have mC1 : MeasurableSet {w : ((Pt K b → ℝ) × 𝒰) × ℝ | (((fun p => Train.sq H (w.1.1 p)), w.1.2), w.2) ∈ C} :=
        (((((measurable_sqv H).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd) : Measurable _) hC
      have hmove := hard_move (T := T) hK hb1 hr hstp hx hx1 hH1
        (hmd m hm x (lamC K r x) hx2 b ((K - 1) * b) hb1 hd1 hcw true (1 / 2) (by norm_num)) p3 p4 ha hcd b5 b6 ν mC1
      have hcov' : 1 - (α + x / 4) ≤ ((sampleLaw K b (popP true (1 / 2) m r ((K - 1) * b))).prod ν).real
          {w | (((fun p => ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).loss w.1 p ∅), w.2),
            ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b)) w.1) ∈ C} := by linarith
      have key := lower_move (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) true (1 / 2))
        (mp_smpS (K := K) (b := b) x (kE K r x) i₀ (j0 hK hb))
        (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
        (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
        (measurable_Rbarx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T) (popP true (1 / 2) m r ((K - 1) * b)))
        (measurable_tabP true x (lamC K r x) (1 / 2)) (measurable_tabS x (lamC K r x) (kE K r x) i₀ (j0 hK hb))
        (measurable_tgtP (lamC K r x) (1 / 2)) (measurable_sqv H)
        (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) true (1 / 2) hstp f p)
        (fun f => funext fun p => loss_calm hr hm hx.ne' H (lamC K r x) (kE K r x) i₀ (j0 hK hb) hstp f p)
        mgn (Real.toNNReal_pos.2 hV0).ne' tvE tvH ν (δ := x / 4) (by positivity) hC hmove hcov'
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
      rw [Real.coe_toNNReal _ hV0.le, show α + x / 4 + x / 4 + x / 4 + x / 4 = α + x by ring]
      have h := final_num hα hα1 hc hx hαx hF hG hn (D := (duoS hK hH0 x (lamC K r x) hk2 T i₀ hb).dE) (V := 1 + x ^ 2 + cr K r)
        (by linarith [q2'.2]) (by linarith)
      have h0 : 0 ≤ 2 * (x / √((K : ℝ) * b)) := by positivity
      linarith
    · exact dis_calm hK hH0 x (lamC K r x) hk2 T i₀ hb hr hm hx.ne' hx2 hstp

end Ladder.Fresh
