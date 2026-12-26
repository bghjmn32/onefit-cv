import CVNet.Traj.ProductLaw
import CVNet.Traj.FamilyMoments
import CVNet.Traj.StackNorm
import CVNet.Traj.Measurable
/-! # Problem instances and the relation `Dom` (`X ≺ n^a`), with its rules -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet
universe u v w

/-- Structural constants. -/
structure Const where
  K : ℕ
  T : ℕ
  c : ℕ
  A : ℝ
  C₀ : ℝ
  C : ℝ
  M : ℝ
  Cp : ℕ → ℝ
  two_le_K : 2 ≤ K
  one_le_A : 1 ≤ A
  one_le_C₀ : 1 ≤ C₀
  one_le_C : 1 ≤ C
  one_le_M : 1 ≤ M
  one_le_Cp : ∀ q, 1 ≤ Cp q

/-- One problem instance: sample size, spaces, training rule and law; all instances share the
constants `κ`. -/
structure Inst (κ : Const) : Type (u + 1) where
  b : ℕ
  two_le_b : 2 ≤ b
  Z : Type u
  Θ : Type u
  E : Type u
  [mZ : MeasurableSpace Z]
  [nΘ : NormedAddCommGroup Θ]
  [iΘ : InnerProductSpace ℝ Θ]
  [fΘ : FiniteDimensional ℝ Θ]
  [mΘ : MeasurableSpace Θ]
  [bΘ : BorelSpace Θ]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  [fE : FiniteDimensional ℝ E]
  [mE : MeasurableSpace E]
  [bE : BorelSpace E]
  P : Measure Z
  [hP : IsProbabilityMeasure P]
  S : GDSpec Z Θ E κ.K b
  hyp : GDHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp

attribute [instance] Inst.mZ Inst.nΘ Inst.iΘ Inst.fΘ Inst.mΘ Inst.bΘ Inst.nE Inst.iE Inst.fE Inst.mE
  Inst.bE Inst.hP

/-- Deletion difference `δ_r Y^B = Y^B - Y^{B ∪ r}`, zero for `r ∈ B`. `del r (del j Y) B` is the
second-order difference. -/
def del {α V : Type*} [DecidableEq α] [Sub V] (r : α) (Y : Finset α → V) (B : Finset α) : V :=
  Y B - Y (insert r B)

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

/-- Sample space. -/
abbrev Ω := Pt κ.K I.b → I.Z
/-- Law of the sample. -/
noncomputable abbrev law : Measure I.Ω := sampleLaw κ.K I.b I.P
/-- `n = K b`. -/
noncomputable def n : ℝ := (κ.K : ℝ) * I.b
/-- The denominator `L = (K-1) b`. -/
noncomputable def L : ℝ := ((κ.K : ℝ) - 1) * I.b
/-- Operator norm of the data matrix. -/
noncomputable def X (x : I.Ω) : ℝ := stackNorm I.S.read x
/-- State (parameters, momentum) at step `t`. -/
noncomputable def run (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) : I.Θ × I.Θ :=
  I.S.run x k B t
/-- Parameters at step `t`. -/
noncomputable def θ (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) : I.Θ := (I.run x k t B).1
/-- Readout at sample `s`, acting on an arbitrary direction in parameter space. -/
noncomputable def rd (x : I.Ω) (s : Pt κ.K I.b) (ϑ : I.Θ) : I.E := I.S.read (x s) ϑ

end Inst

variable {κ : Const}

/-- `X ≺ n^a`, stated through a measurable upper bound `Y`, so that `X` itself need not be
measurable. -/
def Dom {ι : Inst.{u} κ → Type v} (X : (I : Inst.{u} κ) → ι I → I.Ω → ℝ) (a : ℝ) : Prop :=
  ∀ (p : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ≥0, ∀ (I : Inst.{u} κ) (i : ι I), ∃ Y : I.Ω → ℝ≥0∞,
    Measurable Y ∧ (∀ x, ENNReal.ofReal |X I i x| ≤ Y x) ∧
      ∫⁻ x, Y x ^ p ∂I.law ≤ C * ENNReal.ofReal (I.n ^ (ε + p * a))

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

theorem one_le_n : 1 ≤ I.n := by
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hb : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  unfold n; nlinarith

theorem n_pos : 0 < I.n := lt_of_lt_of_le one_pos I.one_le_n

theorem bd_mono (C : ℝ≥0) {e e' : ℝ} (h : e ≤ e') :
    (C : ℝ≥0∞) * ENNReal.ofReal (I.n ^ e) ≤ C * ENNReal.ofReal (I.n ^ e') := by
  have : I.n ^ e ≤ I.n ^ e' := Real.rpow_le_rpow_of_exponent_le I.one_le_n h
  gcongr

theorem bd_rpow (C : ℝ≥0) (e : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((C : ℝ≥0∞) * ENNReal.ofReal (I.n ^ e)) ^ r
      = ((C ^ r : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (e * r)) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos I.n_pos _),
    ENNReal.coe_rpow_of_nonneg _ hr, Real.rpow_mul I.n_pos.le]

theorem bd_mul (C C' : ℝ≥0) (e e' : ℝ) :
    ((C : ℝ≥0∞) * ENNReal.ofReal (I.n ^ e)) * (C' * ENNReal.ofReal (I.n ^ e'))
      = ((C * C' : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (e + e')) := by
  rw [Real.rpow_add I.n_pos, ENNReal.ofReal_mul (Real.rpow_nonneg I.n_pos.le _), ENNReal.coe_mul]
  ring

end Inst

theorem ennreal_add_pow_le (u v : ℝ≥0∞) (p : ℕ) : (u + v) ^ p ≤ 2 ^ p * (u ^ p + v ^ p) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ p ≤ (2 * v) ^ p := by rw [two_mul]; gcongr
      _ = 2 ^ p * v ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (u ^ p + v ^ p) := by gcongr; exact le_add_self
  · calc (u + v) ^ p ≤ (2 * u) ^ p := by rw [two_mul]; gcongr
      _ = 2 ^ p * u ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (u ^ p + v ^ p) := by gcongr; exact le_self_add

namespace Dom
variable {ι : Inst.{u} κ → Type v} {ι' : Inst.{u} κ → Type w}
  {X Y : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a a' : ℝ}

theorem mono (h : Dom X a) (hle : ∀ I i x, |Y I i x| ≤ |X I i x|) : Dom Y a := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h p ε hε
  refine ⟨C, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  exact ⟨W, hW, fun x => (ENNReal.ofReal_le_ofReal (hle I i x)).trans (hb x), hI⟩
theorem mono_exp (h : Dom X a) (haa : a ≤ a') : Dom X a' := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h p ε hε
  refine ⟨C, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  refine ⟨W, hW, hb, hI.trans (I.bd_mono C ?_)⟩
  have : (p : ℝ) * a ≤ p * a' := mul_le_mul_of_nonneg_left haa (by positivity)
  linarith
theorem reindex (h : Dom X a) (f : ∀ I, ι' I → ι I) : Dom (fun I i => X I (f I i)) a := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h p ε hε
  exact ⟨C, fun I i => hC I (f I i)⟩
theorem const (c : ℝ) : Dom (ι := ι) (fun _ _ _ => c) 0 := by
  intro p ε hε
  refine ⟨Real.toNNReal |c| ^ p, fun I i => ⟨fun _ => ENNReal.ofReal |c|, measurable_const,
    fun _ => le_rfl, ?_⟩⟩
  rw [lintegral_const, measure_univ, mul_one]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (I.n ^ (ε + p * 0)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow I.one_le_n (by simpa using hε.le))
  calc ENNReal.ofReal |c| ^ p = ((Real.toNNReal |c| ^ p : ℝ≥0) : ℝ≥0∞) * 1 := by
        rw [mul_one, ENNReal.coe_pow]; rfl
    _ ≤ _ := by gcongr
theorem npow (a : ℝ) : Dom (ι := ι) (fun I _ _ => I.n ^ a) a := by
  intro p ε hε
  refine ⟨1, fun I i => ⟨fun _ => ENNReal.ofReal (I.n ^ a), measurable_const, fun _ => ?_, ?_⟩⟩
  · rw [abs_of_nonneg (Real.rpow_nonneg I.n_pos.le _)]
  · rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow (Real.rpow_nonneg I.n_pos.le _),
      ← Real.rpow_mul_natCast I.n_pos.le, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le I.one_le_n ?_)
    nlinarith
theorem add (h : Dom X a) (h' : Dom Y a) : Dom (fun I i x => X I i x + Y I i x) a := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h p ε hε
  obtain ⟨C', hC'⟩ := h' p ε hε
  refine ⟨2 ^ p * (C + C'), fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  obtain ⟨W', hW', hb', hI'⟩ := hC' I i
  refine ⟨fun x => W x + W' x, hW.add hW', fun x => ?_, ?_⟩
  · calc ENNReal.ofReal |X I i x + Y I i x| ≤ ENNReal.ofReal (|X I i x| + |Y I i x|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |X I i x| + ENNReal.ofReal |Y I i x| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ W x + W' x := add_le_add (hb x) (hb' x)
  · calc ∫⁻ x, (W x + W' x) ^ p ∂I.law ≤ ∫⁻ x, 2 ^ p * (W x ^ p + W' x ^ p) ∂I.law :=
          lintegral_mono fun x => ennreal_add_pow_le _ _ _
      _ = 2 ^ p * (∫⁻ x, W x ^ p ∂I.law + ∫⁻ x, W' x ^ p ∂I.law) := by
          have hm : Measurable fun x => W x ^ p + W' x ^ p := (hW.pow_const p).add (hW'.pow_const p)
          rw [lintegral_const_mul _ hm, lintegral_add_left (hW.pow_const p)]
      _ ≤ 2 ^ p * (C * ENNReal.ofReal (I.n ^ (ε + p * a)) + C' * ENNReal.ofReal (I.n ^ (ε + p * a))) := by
          gcongr
      _ = _ := by push_cast; ring
theorem mul (h : Dom X a) (h' : Dom Y a') : Dom (fun I i x => X I i x * Y I i x) (a + a') := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h (2 * p) ε hε
  obtain ⟨C', hC'⟩ := h' (2 * p) ε hε
  refine ⟨C ^ (1 / 2 : ℝ) * C' ^ (1 / 2 : ℝ), fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  obtain ⟨W', hW', hb', hI'⟩ := hC' I i
  refine ⟨fun x => W x * W' x, hW.mul hW', fun x => ?_, ?_⟩
  · rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' (hb x) (hb' x)
  have hsq : ∀ (V : I.Ω → ℝ≥0∞) (x : I.Ω), (V x ^ p) ^ (2 : ℝ) = V x ^ (2 * p) := by
    intro V x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← pow_mul, mul_comm]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq I.law Real.HolderConjugate.two_two
    (f := fun x => W x ^ p) (g := fun x => W' x ^ p) (hW.pow_const p).aemeasurable
    (hW'.pow_const p).aemeasurable
  simp only [Pi.mul_apply, hsq] at hcs
  calc ∫⁻ x, (W x * W' x) ^ p ∂I.law = ∫⁻ x, W x ^ p * W' x ^ p ∂I.law := by simp_rw [mul_pow]
    _ ≤ _ := hcs
    _ ≤ (C * ENNReal.ofReal (I.n ^ (ε + (2 * p : ℕ) * a))) ^ (1 / 2 : ℝ)
        * (C' * ENNReal.ofReal (I.n ^ (ε + (2 * p : ℕ) * a'))) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hI (by norm_num)) (ENNReal.rpow_le_rpow hI' (by norm_num))
    _ = _ := by
        rw [I.bd_rpow _ _ (by norm_num), I.bd_rpow _ _ (by norm_num), I.bd_mul]
        congr 3
        push_cast; ring
theorem pow (h : Dom X a) (m : ℕ) : Dom (fun I i x => X I i x ^ m) (m * a) := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h (m * p) ε hε
  refine ⟨C, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  refine ⟨fun x => W x ^ m, hW.pow_const m, fun x => ?_, ?_⟩
  · rw [abs_pow, ENNReal.ofReal_pow (abs_nonneg _)]
    exact pow_le_pow_left (hb x) m
  · simp_rw [← pow_mul]
    refine hI.trans (le_of_eq ?_)
    congr 3
    push_cast; ring
theorem of_large (k₁ : ℝ)
    (h : ∀ p : ℕ, ∃ q : ℕ, p ≤ q ∧ 1 ≤ q ∧ ∃ C : ℝ≥0, ∀ (I : Inst.{u} κ) (i : ι I),
      ∃ W : I.Ω → ℝ≥0∞, Measurable W ∧ (∀ x, ENNReal.ofReal |X I i x| ≤ W x) ∧
        ∫⁻ x, W x ^ q ∂I.law ≤ C * ENNReal.ofReal (I.n ^ (k₁ + q * a))) : Dom X a := by
  intro p ε hε
  obtain ⟨q, hpq, hq, C, hC⟩ := h (max p ⌈k₁ * p / ε⌉₊)
  have hpq' : p ≤ q := (le_max_left _ _).trans hpq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkq : k₁ * p / ε ≤ q :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right p ⌈k₁ * p / ε⌉₊).trans hpq)
  have hr : 0 ≤ (p : ℝ) / q := by positivity
  refine ⟨C ^ ((p : ℝ) / q), fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  refine ⟨W, hW, hb, ?_⟩
  calc ∫⁻ x, W x ^ p ∂I.law ≤ (∫⁻ x, W x ^ q ∂I.law) ^ ((p : ℝ) / q) :=
        lintegral_pow_le_rpow _ hW.aemeasurable hpq' hq
    _ ≤ (C * ENNReal.ofReal (I.n ^ (k₁ + q * a))) ^ ((p : ℝ) / q) := ENNReal.rpow_le_rpow hI hr
    _ = _ := I.bd_rpow _ _ hr
    _ ≤ _ := I.bd_mono _ ?_
  have h1 : k₁ * p / q ≤ ε := by
    rw [div_le_iff₀ hq0]
    have := (div_le_iff₀ hε).1 hkq
    linarith
  have h2 : (k₁ + q * a) * ((p : ℝ) / q) = k₁ * p / q + p * a := by field_simp
  rw [h2]; linarith

theorem sqrt (h : Dom X a) : Dom (fun I i x => √|X I i x|) (a / 2) := by
  refine of_large 1 fun p => ⟨2 * (p + 1), by omega, by omega, ?_⟩
  obtain ⟨C, hC⟩ := h (p + 1) 1 one_pos
  refine ⟨C, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  refine ⟨fun x => W x ^ (1 / 2 : ℝ), hW.pow_const _, fun x => ?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    exact ENNReal.rpow_le_rpow (hb x) (by norm_num)
  · have : ∀ x, (W x ^ (1 / 2 : ℝ)) ^ (2 * (p + 1)) = W x ^ (p + 1) := by
      intro x
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
      congr 1
      push_cast; ring
    simp_rw [this]
    refine hI.trans (le_of_eq ?_)
    congr 3
    push_cast; ring

theorem exists_max {F : Inst.{u} κ → Type w} [∀ I, Finite (F I)] (k₀ : ℕ) (C : ℝ)
    (hcard : ∀ I : Inst.{u} κ, (Nat.card (F I) : ℝ) ≤ C * I.n ^ k₀)
    {X : (I : Inst.{u} κ) → ι I → F I → I.Ω → ℝ}
    (h : Dom (ι := fun I => ι I × F I) (fun I q => X I q.1 q.2) a) :
    ∃ Y : (I : Inst.{u} κ) → ι I → I.Ω → ℝ, Dom Y a ∧ (∀ I i x, 0 ≤ Y I i x) ∧
      ∀ I i f x, |X I i f x| ≤ Y I i x := by
  classical
  refine ⟨fun I i x => ⨆ f, |X I i f x|, ?_, fun I i x => Real.iSup_nonneg fun f => abs_nonneg _,
    fun I i f x => le_ciSup (f := fun f => |X I i f x|) (Set.finite_range _).bddAbove f⟩
  refine of_large (k₀ + 1) fun p => ⟨p + 1, by omega, by omega, ?_⟩
  obtain ⟨D, hD⟩ := h (p + 1) 1 one_pos
  refine ⟨Real.toNNReal C * D, fun I i => ?_⟩
  choose W hW hb hI using fun f => hD I (i, f)
  cases nonempty_fintype (F I)
  have hq0 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun x => (∑ f, W f x ^ (p + 1)) ^ (1 / ((p + 1 : ℕ) : ℝ)), ?_, fun x => ?_, ?_⟩
  · exact (Finset.measurable_fun_sum _ fun f _ => (hW f).pow_const _).pow_const _
  · rcases isEmpty_or_nonempty (F I) with he | hne
    · simp
    · obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite (f := fun f => |X I i f x|)
      rw [abs_of_nonneg (Real.iSup_nonneg fun f => abs_nonneg _), ← hf]
      calc ENNReal.ofReal |X I i f x| ≤ W f x := hb f x
        _ = (W f x ^ (p + 1)) ^ (1 / ((p + 1 : ℕ) : ℝ)) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
              ENNReal.rpow_one]
        _ ≤ (∑ f, W f x ^ (p + 1)) ^ (1 / ((p + 1 : ℕ) : ℝ)) := by
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            exact Finset.single_le_sum (f := fun f => W f x ^ (p + 1)) (fun _ _ => bot_le)
              (Finset.mem_univ f)
  · have hpw : ∀ x, ((∑ f, W f x ^ (p + 1)) ^ (1 / ((p + 1 : ℕ) : ℝ))) ^ (p + 1)
        = ∑ f, W f x ^ (p + 1) := by
      intro x
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp_rw [hpw]
    rw [lintegral_finsetSum _ fun f _ => (hW f).pow_const _]
    have hc : (Fintype.card (F I) : ℝ≥0∞) ≤ Real.toNNReal C * ENNReal.ofReal (I.n ^ (k₀ : ℝ)) := by
      have h1 := hcard I
      rw [Nat.card_eq_fintype_card] at h1
      calc (Fintype.card (F I) : ℝ≥0∞) = ENNReal.ofReal (Fintype.card (F I) : ℝ) :=
            (ENNReal.ofReal_natCast _).symm
        _ ≤ ENNReal.ofReal (C * I.n ^ k₀) := ENNReal.ofReal_le_ofReal h1
        _ = _ := by rw [ENNReal.ofReal_mul' (pow_nonneg I.n_pos.le _), Real.rpow_natCast]; rfl
    calc ∑ f, ∫⁻ x, W f x ^ (p + 1) ∂I.law
        ≤ ∑ _f : F I, D * ENNReal.ofReal (I.n ^ (1 + ((p + 1 : ℕ) : ℝ) * a)) :=
          Finset.sum_le_sum fun f _ => hI f
      _ = (Fintype.card (F I) : ℝ≥0∞) * (D * ENNReal.ofReal (I.n ^ (1 + ((p + 1 : ℕ) : ℝ) * a))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Real.toNNReal C * ENNReal.ofReal (I.n ^ (k₀ : ℝ)))
          * (D * ENNReal.ofReal (I.n ^ (1 + ((p + 1 : ℕ) : ℝ) * a))) := mul_le_mul_left hc _
      _ = _ := by
          rw [I.bd_mul]
          congr 3
          ring

theorem moment (h : Dom X a) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I i, ∫ x, |X I i x| ^ p ∂I.law ≤ C * I.n ^ (ε + p * a) := by
  obtain ⟨C, hC⟩ := h p ε hε
  refine ⟨C, C.coe_nonneg, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  have hn : 0 ≤ I.n ^ (ε + p * a) := Real.rpow_nonneg I.n_pos.le _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hn), ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ hI
  have h0 : 0 ≤ ∫ x, |X I i x| ^ p ∂I.law := integral_nonneg fun x => by positivity
  calc ENNReal.ofReal (∫ x, |X I i x| ^ p ∂I.law) = ‖∫ x, |X I i x| ^ p ∂I.law‖ₑ :=
        (Real.eNorm_of_nonneg h0).symm
    _ ≤ ∫⁻ x, ‖|X I i x| ^ p‖ₑ ∂I.law := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, W x ^ p ∂I.law := by
        refine lintegral_mono fun x => ?_
        rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
        exact pow_le_pow_left (hb x) p

theorem indep {F : Inst.{u} κ → Type w} [∀ I, Fintype (F I)] (s : ∀ I, ι I → Pt κ.K I.b)
    (ϑ : (I : Inst.{u} κ) → ι I → F I → I.Ω → I.Θ) (hm : ∀ I i f, Measurable (ϑ I i f))
    (hs : ∀ I i f x z, ϑ I i f (Function.update x (s I i) z) = ϑ I i f x)
    (h : Dom (fun I i x => √(∑ f, ‖ϑ I i f x‖ ^ 2)) a) :
    Dom (fun I i x => √(∑ f, ‖I.S.read (x (s I i)) (ϑ I i f x)‖ ^ 2)) a := by
  refine of_large 1 fun p => ⟨2 * (p + 1), by omega, by omega, ?_⟩
  obtain ⟨D, hD⟩ := h (2 * (p + 1)) 1 one_pos
  refine ⟨Real.toNNReal (κ.Cp (2 * (p + 1))) * D, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hD I i
  have hCp : 0 ≤ κ.Cp (2 * (p + 1)) := zero_le_one.trans (κ.one_le_Cp _)
  have hsq : ∀ v : ℝ, 0 ≤ v → ENNReal.ofReal |√v| ^ (2 * (p + 1)) = ENNReal.ofReal (v ^ (p + 1)) := by
    intro v hv
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), pow_mul,
      Real.sq_sqrt hv]
  have hterm : ∀ f, Measurable fun q : I.Ω × I.Z => ‖I.S.read q.2 (ϑ I i f q.1)‖ ^ 2 := by
    intro f
    have h0 := I.S.measurable_read_uncurry.comp (measurable_snd.prodMk ((hm I i f).comp measurable_fst))
    have h1 := h0.norm.pow_const 2
    exact h1
  have hsum : Measurable fun q : I.Ω × I.Z => ∑ f, ‖I.S.read q.2 (ϑ I i f q.1)‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun f _ => hterm f
  have hG : Measurable (Function.uncurry fun (x : I.Ω) (ζ : I.Z) =>
      ENNReal.ofReal ((∑ f, ‖I.S.read ζ (ϑ I i f x)‖ ^ 2) ^ (p + 1))) :=
    ENNReal.measurable_ofReal.comp (hsum.pow_const (p + 1))
  have hdiag : Measurable fun x : I.Ω => (x, x (s I i)) :=
    measurable_id.prodMk (measurable_pi_apply (s I i))
  have hmeas : Measurable fun x : I.Ω =>
      ENNReal.ofReal |√(∑ f, ‖I.S.read (x (s I i)) (ϑ I i f x)‖ ^ 2)| := by
    have h1 := (hsum.comp hdiag).sqrt
    have h2 := ENNReal.measurable_ofReal.comp (measurable_norm.comp h1)
    exact h2
  refine ⟨_, hmeas, fun x => le_rfl, ?_⟩
  have h0 : ∀ x : I.Ω, (0 : ℝ) ≤ ∑ f, ‖I.S.read (x (s I i)) (ϑ I i f x)‖ ^ 2 := fun x =>
    Finset.sum_nonneg fun f _ => by positivity
  have h0' : ∀ x : I.Ω, (0 : ℝ) ≤ ∑ f, ‖ϑ I i f x‖ ^ 2 := fun x =>
    Finset.sum_nonneg fun f _ => by positivity
  calc ∫⁻ x, ENNReal.ofReal |√(∑ f, ‖I.S.read (x (s I i)) (ϑ I i f x)‖ ^ 2)| ^ (2 * (p + 1)) ∂I.law
      = ∫⁻ x, ENNReal.ofReal ((∑ f, ‖I.S.read (x (s I i)) (ϑ I i f x)‖ ^ 2) ^ (p + 1)) ∂I.law :=
        lintegral_congr fun x => hsq _ (h0 x)
    _ = ∫⁻ x, ∫⁻ ζ, ENNReal.ofReal ((∑ f, ‖I.S.read ζ (ϑ I i f x)‖ ^ 2) ^ (p + 1)) ∂I.P ∂I.law :=
        lintegral_indep_coord I.P (s I i)
          (fun x ζ => ENNReal.ofReal ((∑ f, ‖I.S.read ζ (ϑ I i f x)‖ ^ 2) ^ (p + 1))) hG
          (fun x z ζ => by simp only [hs])
    _ ≤ ∫⁻ x, ENNReal.ofReal (κ.Cp (2 * (p + 1)) * (∑ f, ‖ϑ I i f x‖ ^ 2) ^ (p + 1)) ∂I.law :=
        lintegral_mono fun x => lintegral_sum_sq_pow_le I.P I.S.read (by omega) hCp
          (fun v => I.hyp.dir_int _ v) (fun v => I.hyp.dir_mom _ v) (fun f => ϑ I i f x)
    _ ≤ ∫⁻ x, ENNReal.ofReal (κ.Cp (2 * (p + 1))) * W x ^ (2 * (p + 1)) ∂I.law := by
        refine lintegral_mono fun x => ?_
        change ENNReal.ofReal (κ.Cp (2 * (p + 1)) * (∑ f, ‖ϑ I i f x‖ ^ 2) ^ (p + 1))
          ≤ ENNReal.ofReal (κ.Cp (2 * (p + 1))) * W x ^ (2 * (p + 1))
        rw [ENNReal.ofReal_mul hCp, ← hsq _ (h0' x)]
        exact mul_le_mul_right (pow_le_pow_left (hb x) _) _
    _ = ENNReal.ofReal (κ.Cp (2 * (p + 1))) * ∫⁻ x, W x ^ (2 * (p + 1)) ∂I.law :=
        lintegral_const_mul _ (hW.pow_const _)
    _ ≤ ENNReal.ofReal (κ.Cp (2 * (p + 1)))
        * (D * ENNReal.ofReal (I.n ^ (1 + ((2 * (p + 1) : ℕ) : ℝ) * a))) := mul_le_mul_right hI _
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]; rfl

theorem indep_one (s : ∀ I, ι I → Pt κ.K I.b)
    (ϑ : (I : Inst.{u} κ) → ι I → I.Ω → I.Θ) (hm : ∀ I i, Measurable (ϑ I i))
    (hs : ∀ I i x z, ϑ I i (Function.update x (s I i) z) = ϑ I i x)
    (h : Dom (fun I i x => ‖ϑ I i x‖) a) :
    Dom (fun I i x => ‖I.S.read (x (s I i)) (ϑ I i x)‖) a := by
  have h1 := indep (F := fun _ => Unit) s (fun I i _ => ϑ I i) (fun I i _ => hm I i)
    (fun I i _ => hs I i) (a := a) (by simpa [Real.sqrt_sq (norm_nonneg _)] using h)
  simpa [Real.sqrt_sq (norm_nonneg _)] using h1

theorem newpoint (s : ∀ I, ι I → Pt κ.K I.b) (G : (I : Inst.{u} κ) → ι I → I.Ω → I.Z → ℝ)
    (hm : ∀ I i, Measurable (Function.uncurry (G I i)))
    (hs : ∀ I i x z ζ, G I i (Function.update x (s I i) z) ζ = G I i x ζ)
    (h : Dom (fun I i x => G I i x (x (s I i))) a) (q : ℕ) (_hq : 1 ≤ q) :
    Dom (fun I i x => ∫ ζ, |G I i x ζ| ^ q ∂I.P) (q * a) := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h (q * p) ε hε
  refine ⟨C, fun I i => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  have hGm : Measurable (Function.uncurry fun (x : I.Ω) (ζ : I.Z) =>
      ENNReal.ofReal (|G I i x ζ| ^ q)) := by
    have h1 := ENNReal.measurable_ofReal.comp ((measurable_norm.comp (hm I i)).pow_const q)
    exact h1
  refine ⟨fun x => ∫⁻ ζ, ENNReal.ofReal (|G I i x ζ| ^ q) ∂I.P, hGm.lintegral_prod_right', fun x => ?_, ?_⟩
  · have h0 : 0 ≤ ∫ ζ, |G I i x ζ| ^ q ∂I.P := integral_nonneg fun ζ => by positivity
    rw [abs_of_nonneg h0, ← Real.eNorm_of_nonneg h0]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    exact lintegral_congr fun ζ => Real.eNorm_of_nonneg (by positivity)
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simpa using hI
  have hj : ∀ x : I.Ω, (∫⁻ ζ, ENNReal.ofReal (|G I i x ζ| ^ q) ∂I.P) ^ p
      ≤ ∫⁻ ζ, ENNReal.ofReal (|G I i x ζ| ^ q) ^ p ∂I.P := by
    intro x
    have hx : Measurable fun ζ => ENNReal.ofReal (|G I i x ζ| ^ q) := hGm.of_uncurry_left
    have h1 := lintegral_pow_le_rpow I.P hx.aemeasurable (p := 1) (q := p) hp hp
    simp only [pow_one, Nat.cast_one] at h1
    calc _ ≤ ((∫⁻ ζ, ENNReal.ofReal (|G I i x ζ| ^ q) ^ p ∂I.P) ^ (1 / (p : ℝ))) ^ p :=
          pow_le_pow_left h1 p
      _ = _ := by
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hp0, ENNReal.rpow_one]
  calc ∫⁻ x, (∫⁻ ζ, ENNReal.ofReal (|G I i x ζ| ^ q) ∂I.P) ^ p ∂I.law
      ≤ ∫⁻ x, ∫⁻ ζ, ENNReal.ofReal (|G I i x ζ| ^ q) ^ p ∂I.P ∂I.law := lintegral_mono hj
    _ = ∫⁻ x, ENNReal.ofReal (|G I i x (x (s I i))| ^ q) ^ p ∂I.law :=
        (lintegral_indep_coord I.P (s I i) (fun x ζ => ENNReal.ofReal (|G I i x ζ| ^ q) ^ p)
          (hGm.pow_const p) (fun x z ζ => by simp only [hs])).symm
    _ ≤ ∫⁻ x, W x ^ (q * p) ∂I.law := by
        refine lintegral_mono fun x => ?_
        change ENNReal.ofReal (|G I i x (x (s I i))| ^ q) ^ p ≤ W x ^ (q * p)
        rw [ENNReal.ofReal_pow (abs_nonneg _), ← pow_mul]
        exact pow_le_pow_left (hb x) _
    _ ≤ _ := hI
    _ = _ := by congr 3; push_cast; ring

end Dom

namespace Inst
variable (I : Inst.{u} κ)

theorem four_le_n : 4 ≤ I.n := by
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hb : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  unfold n; nlinarith
theorem X_nonneg (x : I.Ω) : 0 ≤ I.X x := by
  exact stackNorm_nonneg _ _
theorem sum_read_le (x : I.Ω) (ϑ : I.Θ) : √(∑ s, ‖I.S.read (x s) ϑ‖ ^ 2) ≤ I.X x * ‖ϑ‖ := by
  exact stack_le _ _ _
theorem read_le (x : I.Ω) (s : Pt κ.K I.b) (ϑ : I.Θ) : ‖I.S.read (x s) ϑ‖ ≤ I.X x * ‖ϑ‖ := by
  refine le_trans ?_ (I.sum_read_le x ϑ)
  rw [← Real.sqrt_sq (norm_nonneg (I.S.read (x s) ϑ))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => ‖I.S.read (x s) ϑ‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ s))
theorem measurable_read : Measurable fun q : I.Z × I.Θ => I.S.read q.1 q.2 := by
  exact I.S.measurable_read_uncurry
theorem measurable_run (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.run x k t B := by
  exact I.S.measurable_run k B t
theorem run_update (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) (s : Pt κ.K I.b)
    (hs : s.1 = k ∨ s ∈ B) (z : I.Z) : I.run (Function.update x s z) k t B = I.run x k t B := by
  refine I.S.run_congr (fun p _ => Iff.rfl) (fun p hp hpB => ?_) t
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  exact hs.elim hp hpB
theorem run_insert_same (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) (r : Pt κ.K I.b)
    (hr : r.1 = k) : I.run x k t (insert r B) = I.run x k t B := by
  refine I.S.run_congr (fun p hp => ?_) (fun p _ _ => rfl) t
  have hne : p ≠ r := by rintro rfl; exact hp hr
  simp [hne]

end Inst

end CVNet

namespace CVNet
universe u
section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- The `K`-fold procedure of `T` training steps. -/
noncomputable def GDSpec.toCV (S : GDSpec Z Θ E K b) (T : ℕ) : CVArray Z K b where
  φ := S.phi T
  reads := by
    intro k B B' x x' hB hx
    funext ζ
    simp only [GDSpec.phi, GDSpec.par, S.run_congr hB hx T]
  meas := by
    intro k B
    have h1 : Measurable fun q : (Pt K b → Z) × Z => S.par q.1 k B T :=
      ((S.measurable_run k B T).comp measurable_fst).fst
    have h2 := S.measurable_read_uncurry.comp (measurable_snd.prodMk h1)
    have h3 := S.meas_score.comp (measurable_snd.prodMk h2)
    exact h3
end

variable {κ : Const}
/-- The `K`-fold procedure of an instance. -/
noncomputable def Inst.cv (I : Inst.{u} κ) : CVArray I.Z κ.K I.b := I.S.toCV κ.T

theorem X_dom : Dom (ι := fun _ : Inst.{u} κ => Unit) (fun I _ x => I.X x) (1 / 2) := by
  intro p ε hε
  refine ⟨Real.toNNReal (κ.Cp p), fun I _ => ?_⟩
  have hX : AEMeasurable (fun x : I.Ω => I.X x) I.law := by
    have h1 := (I.hyp.op_int 1).aestronglyMeasurable.aemeasurable
    simp only [pow_one] at h1
    exact h1
  obtain ⟨g, hg, hfg, hae⟩ := exists_measurable_majorant hX.ennreal_ofReal
  refine ⟨g, hg, fun x => by rw [abs_of_nonneg (I.X_nonneg x)]; exact hfg x, ?_⟩
  have hCp : 0 ≤ κ.Cp p := zero_le_one.trans (κ.one_le_Cp _)
  have hsq : √((κ.K : ℝ) * I.b) ^ p = I.n ^ ((p : ℝ) * (1 / 2)) := by
    change √I.n ^ p = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast I.n_pos.le]
    congr 1; ring
  calc ∫⁻ x, g x ^ p ∂I.law = ∫⁻ x, ENNReal.ofReal (I.X x ^ p) ∂I.law := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx, ENNReal.ofReal_pow (I.X_nonneg x)]
    _ = ENNReal.ofReal (∫ x, I.X x ^ p ∂I.law) :=
        (ofReal_integral_eq_lintegral_ofReal (I.hyp.op_int p)
          (ae_of_all _ fun x => pow_nonneg (I.X_nonneg x) _)).symm
    _ ≤ ENNReal.ofReal (κ.Cp p * √((κ.K : ℝ) * I.b) ^ p) := ENNReal.ofReal_le_ofReal (I.hyp.op_mom p)
    _ = Real.toNNReal (κ.Cp p) * ENNReal.ofReal (I.n ^ ((p : ℝ) * (1 / 2))) := by
        rw [hsq, ENNReal.ofReal_mul hCp]; rfl
    _ ≤ _ := I.bd_mono _ (by linarith)

end CVNet
