import PubRecord.Read
import CVNet.ReadTable.Measurable
import CVNet.Design.Averages
/-! # A leaderboard: every comparison is covered simultaneously -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u

/-- Changes only the number of training steps in the constants. -/
def _root_.CVNet.Const.steps (κ : Const) (T : ℕ) : Const := { κ with T := T }

/-- A leaderboard: `M` runs on the same data and folds, the `i`-th with `T i` steps. Every run
has its own training rule, parameter space and readout space and satisfies `GDHyp` with the
constants `κ` (with the number of steps replaced by `T i`). -/
structure Board (κ : Const) {M : ℕ} (T : Fin M → ℕ) : Type (u + 1) where
  b : ℕ
  two_le_b : 2 ≤ b
  Z : Type u
  [mZ : MeasurableSpace Z]
  P : Measure Z
  [hP : IsProbabilityMeasure P]
  Θ : Fin M → Type u
  E : Fin M → Type u
  [nΘ : ∀ i, NormedAddCommGroup (Θ i)]
  [iΘ : ∀ i, InnerProductSpace ℝ (Θ i)]
  [fΘ : ∀ i, FiniteDimensional ℝ (Θ i)]
  [mΘ : ∀ i, MeasurableSpace (Θ i)]
  [bΘ : ∀ i, BorelSpace (Θ i)]
  [nE : ∀ i, NormedAddCommGroup (E i)]
  [iE : ∀ i, InnerProductSpace ℝ (E i)]
  [fE : ∀ i, FiniteDimensional ℝ (E i)]
  [mE : ∀ i, MeasurableSpace (E i)]
  [bE : ∀ i, BorelSpace (E i)]
  S : ∀ i, GDSpec Z (Θ i) (E i) κ.K b
  hyp : ∀ i, GDHyp (S i) P (T i) κ.A κ.C₀ κ.C κ.M κ.c κ.Cp

attribute [instance] Board.mZ Board.hP Board.nΘ Board.iΘ Board.fΘ Board.mΘ Board.bΘ Board.nE Board.iE Board.fE Board.mE Board.bE

namespace Board
variable {κ : Const} {M : ℕ} {T : Fin M → ℕ} (B : Board.{u} κ T)

/-- Runs `i` and `j` of the leaderboard. -/
def duel (i j : Fin M) : Duel.{u} (κ.steps (T i)) (κ.steps (T j)) :=
  { b := B.b, two_le_b := B.two_le_b, Z := B.Z, Θ := B.Θ i, E := B.E i, P := B.P, S := B.S i, hyp := B.hyp i,
    Θ' := B.Θ j, E' := B.E j, S' := B.S j, hyp' := B.hyp j }

/-- Sample size `n = K b`. -/
noncomputable def n : ℝ := (κ.K : ℝ) * B.b

/-- The public record of run `i`, a function of its own training rule, number of steps, the
sample and the public seed `(a, e)`. -/
noncomputable def record (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin B.b)) (e : Pt κ.K B.b → Bool) (x : Pt κ.K B.b → B.Z)
    (i : Fin M) : Rec a := recOf (B.S i) (T i) w all x a e

/-- True risk of run `i` (average over the fold models). -/
noncomputable def risk (i : Fin M) (x : Pt κ.K B.b → B.Z) : ℝ := ((B.S i).toCV (T i)).Rbar B.P x

/-- True variance `s²` of the difference of runs `i` and `j`. -/
noncomputable def s2 (i j : Fin M) : ℝ := (((B.S i).toCV (T i)).sub ((B.S j).toCV (T j))).s2 B.P

/-- Probability that the intervals `(R̂ⁱ - R̂ʲ) ± z√(V̂_{ij}/n)` of a set `Q` of comparisons
cover their targets `R̄ⁱ - R̄ʲ` simultaneously, averaged over the data, the source design and the
signs. -/
noncomputable def cover (Q : Finset (Fin M × Fin M)) (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun e => (sampleLaw κ.K B.b B.P).real
    {x | ∀ q ∈ Q,
      (B.record w all a e x q.1).mean (B.record w all a e x q.2) - (B.record w all a e x q.1).half (B.record w all a e x q.2) h z
          ≤ B.risk q.1 x - B.risk q.2 x ∧
        B.risk q.1 x - B.risk q.2 x
          ≤ (B.record w all a e x q.1).mean (B.record w all a e x q.2) + (B.record w all a e x q.1).half (B.record w all a e x q.2) h z}

/-- Expected width for one of the pairs. -/
noncomputable def width (q : Fin M × Fin M) (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ≥0∞ := recWidth (B.duel q.1 q.2) h w all z

end Board

lemma one_sub_le_all {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (S : ι → Set Ω)
    (hS : ∀ i ∈ s, MeasurableSet (S i)) : 1 - ∑ i ∈ s, (1 - μ.real (S i)) ≤ μ.real {x | ∀ i ∈ s, x ∈ S i} := by
  have h0 : {x | ∀ i ∈ s, x ∈ S i} = ⋂ i ∈ s, S i := by ext x; simp
  have h1 : MeasurableSet {x | ∀ i ∈ s, x ∈ S i} := by rw [h0]; exact Finset.measurableSet_biInter s hS
  have h2 : {x | ∀ i ∈ s, x ∈ S i}ᶜ = ⋃ i ∈ s, (S i)ᶜ := by rw [h0]; simp [Set.compl_iInter]
  have h3 : μ.real {x | ∀ i ∈ s, x ∈ S i}ᶜ ≤ ∑ i ∈ s, μ.real (S i)ᶜ := by rw [h2]; exact measureReal_biUnion_finset_le s _
  have h4 : μ.real {x | ∀ i ∈ s, x ∈ S i}ᶜ = 1 - μ.real {x | ∀ i ∈ s, x ∈ S i} := by rw [measureReal_compl h1, probReal_univ]
  have h5 : ∑ i ∈ s, μ.real (S i)ᶜ = ∑ i ∈ s, (1 - μ.real (S i)) :=
    sum_congr rfl fun i hi => by rw [measureReal_compl (hS i hi), probReal_univ]
  linarith

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

/-- The samples for which the interval computed from two records covers `R̄¹ - R̄²`. -/
def hit (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) (a : Fin κ₁.K → Finset (Fin J.b)) (e : Pt κ₁.K J.b → Bool) : Set (Pt κ₁.K J.b → J.Z) :=
  {x | (recA J w all a e x).mean (recB J w all a e x) - (recA J w all a e x).half (recB J w all a e x) h z ≤ gap J x ∧
      gap J x ≤ (recA J w all a e x).mean (recB J w all a e x) + (recA J w all a e x).half (recB J w all a e x) h z}

lemma measurable_Vtr {κ : Const} (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b)) (e : Pt κ.K I.b → Bool) :
    Measurable fun x => I.Vtr h w all a e x := by
  have m := tbl_measurable_dtil I w all a
  have ml : ∀ p, Measurable fun x => I.cv.loss x p ∅ := fun p => I.cv.measurable_loss p ∅
  have m1 : Measurable fun x => I.cv.Dhat x := by
    unfold CVArray.Dhat
    exact (Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun i _ =>
      ((ml (k, i)).sub ((Finset.measurable_fun_sum _ fun u _ => ml (k, u)).div_const _)).pow_const 2).div_const _).div_const _
  have m2 : Measurable fun x => I.S.ChatSign κ.T h w all x a e := by
    unfold GDSpec.ChatSign
    exact ((Finset.measurable_fun_sum _ fun i _ => (Finset.measurable_fun_sum _ fun j _ => (m i j).const_mul _).mul
      (Finset.measurable_fun_sum _ fun j _ => (m j i).const_mul _)).const_mul _).div_const _
  exact m1.add m2

lemma measurableSet_hit (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) (a : Fin κ₁.K → Finset (Fin J.b)) (e : Pt κ₁.K J.b → Bool) :
    MeasurableSet (hit J h w all z a e) := by
  have e0 : hit J h w all z a e = {x | J.toInstDiff.cv.Rhat x - z * √(J.toInstDiff.Vtr h w all a e x / J.toInstDiff.n)
        ≤ J.toInstDiff.cv.Rbar J.toInstDiff.P x ∧
      J.toInstDiff.cv.Rbar J.toInstDiff.P x ≤ J.toInstDiff.cv.Rhat x + z * √(J.toInstDiff.Vtr h w all a e x / J.toInstDiff.n)} := by
    refine Set.ext fun x => ?_
    show (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
    rw [half_eq J h w all z a e x, ← rhat_diff J w all a e x, ← rbar_diff J x]
  have m1 : Measurable fun x => J.toInstDiff.cv.Rhat x := by
    unfold CVArray.Rhat
    exact (Finset.measurable_fun_sum _ fun p _ => J.toInstDiff.cv.measurable_loss p ∅).div_const _
  have m2 : Measurable fun x => J.toInstDiff.cv.Rbar J.toInstDiff.P x := by
    unfold CVArray.Rbar
    exact (Finset.measurable_fun_sum _ fun k _ => J.toInstDiff.cv.measurable_risk J.toInstDiff.P k ∅).div_const _
  have m3 : Measurable fun x => z * √(J.toInstDiff.Vtr h w all a e x / J.toInstDiff.n) :=
    (((measurable_Vtr J.toInstDiff h w all a e).div_const _).sqrt).const_mul z
  rw [e0]
  exact (measurableSet_le (m1.sub m3) m2).inter (measurableSet_le m2 (m1.add m3))

lemma recCover_hit (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) :
    recCover J h w all z = srcMean h fun a => signMean fun e => J.law.real (hit J h w all z a e) := rfl
end

theorem board_bonferroni {κ : Const} {M : ℕ} {T : Fin M → ℕ} (B : Board.{u} κ T) (Q : Finset (Fin M × Fin M)) {h : ℕ} (hh : h ≤ B.b)
    (w : ℝ) (all : Bool) (z : ℝ) :
    1 - ∑ q ∈ Q, (1 - recCover (B.duel q.1 q.2) h w all z) ≤ B.cover Q h w all z := by
  let p : Fin M × Fin M → (Fin κ.K → Finset (Fin B.b)) → (Pt κ.K B.b → Bool) → ℝ := fun q a e =>
    (sampleLaw κ.K B.b B.P).real (hit (B.duel q.1 q.2) h w all z a e)
  have e1 : ∀ q : Fin M × Fin M, recCover (B.duel q.1 q.2) h w all z
      = srcMean (K := κ.K) (b := B.b) h fun a => signMean (K := κ.K) (b := B.b) fun e => p q a e := fun q => rfl
  have e2 : 1 - ∑ q ∈ Q, (1 - recCover (B.duel q.1 q.2) h w all z)
      = srcMean (K := κ.K) (b := B.b) h fun a => signMean (K := κ.K) (b := B.b) fun e => 1 - ∑ q ∈ Q, (1 - p q a e) := by
    simp only [e1, dsg_signMean_sub, dsg_signMean_const, dsg_signMean_sum, dsg_srcMean_sub, dsg_srcMean_const hh, dsg_srcMean_sum]
  rw [e2]
  refine dsg_srcMean_mono fun a _ => dsg_signMean_mono fun e => ?_
  exact one_sub_le_all (sampleLaw κ.K B.b B.P) Q (fun q => hit (B.duel q.1 q.2) h w all z a e)
    fun q _ => measurableSet_hit (B.duel q.1 q.2) h w all z a e

theorem board_reading (κ : Const) {M : ℕ} (T : Fin M → ℕ) (Q : Finset (Fin M × Fin M)) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (B : Board.{u} κ T) (h : ℕ) (w : ℝ) (all : Bool), 1 ≤ h → h ≤ B.b → |w - 1| ≤ 2 * h / B.b →
      ∑ q ∈ Q, srcMean h (fun a => signMean fun e =>
          ∫ x, |(B.record w all a e x q.1).var (B.record w all a e x q.2) h - B.s2 q.1 q.2| ∂sampleLaw κ.K B.b B.P)
        ≤ C * B.n ^ ε * (√((h : ℝ) / B.b) + 1 / √(h : ℝ))) ∧
    (Q.Nonempty → ∀ α : ℝ, 0 < α → α < 1 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (B : Board.{u} κ T) (h : ℕ) (w : ℝ) (all : Bool), N ≤ B.b → ReadOK ρ B.b h w → (∀ q ∈ Q, σ ^ 2 ≤ B.s2 q.1 q.2) →
        1 - α - η ≤ B.cover Q h w all (zq (α / (2 * Q.card))) ∧
        ∀ q ∈ Q, B.width q h w all (zq (α / (2 * Q.card)))
          ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / (2 * Q.card)) * √(B.s2 q.1 q.2 / B.n)))) := by
  constructor
  · intro ε hε
    choose C hC using fun q : Fin M × Fin M => (record_reading.{u} (κ.steps (T q.1)) (κ.steps (T q.2))).1 ε hε
    refine ⟨∑ q ∈ Q, C q, fun B h w all h1 h2 h3 => ?_⟩
    rw [sum_mul, sum_mul]
    exact sum_le_sum fun q _ => hC q (B.duel q.1 q.2) h w all h1 h2 h3
  · intro hne α h0 h1 σ hσ ρ hρ η hη
    have hc : (1 : ℝ) ≤ Q.card := by exact_mod_cast hne.card_pos
    have hc0 : (0 : ℝ) < Q.card := by linarith
    have hα0 : 0 < α / Q.card := by positivity
    have hα1 : α / Q.card < 1 := (div_le_self h0.le hc).trans_lt h1
    have hη0 : 0 < η / Q.card := by positivity
    have hηη : η / Q.card ≤ η := div_le_self hη.le hc
    have hz : zq (α / Q.card / 2) = zq (α / (2 * Q.card)) := by congr 1; rw [div_div, mul_comm]
    choose N hN using fun q : Fin M × Fin M =>
      (record_reading.{u} (κ.steps (T q.1)) (κ.steps (T q.2))).2 (α / Q.card) hα0 hα1 σ hσ ρ hρ (η / Q.card) hη0
    refine ⟨Q.sup N, fun B h w all hb hr hs => ?_⟩
    have key : ∀ q ∈ Q, _ := fun q hq => hN q (B.duel q.1 q.2) h w all ((Finset.le_sup hq).trans hb) hr (hs q hq)
    simp only [hz] at key
    refine ⟨?_, fun q hq => (key q hq).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · refine le_trans ?_ (board_bonferroni B Q (hr.range hρ (le_trans one_le_two B.two_le_b)).2 w all _)
      have h2 : ∑ q ∈ Q, (1 - recCover (B.duel q.1 q.2) h w all (zq (α / (2 * Q.card)))) ≤ ∑ _q ∈ Q, (α / Q.card + η / Q.card) :=
        sum_le_sum fun q hq => by linarith [(abs_le.1 (key q hq).1).1]
      have h3 : ∑ _q ∈ Q, (α / Q.card + η / Q.card) = α + η := by
        rw [sum_const, nsmul_eq_mul]; field_simp
      linarith
    · have hz0 : 0 ≤ zq (α / (2 * Q.card)) := by
        rw [← hz]; exact (zq_pos_iff.2 ⟨by linarith, by linarith⟩).le
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end PubRecord
