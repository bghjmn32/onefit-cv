import CVNet.Score.MaxMoments
import CVNet.Score.RiskDeterministic
/-! # Grouped bounds of first and second order for the risks -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

theorem A2_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (fun I p x => I.A2 x p.1 p.2) 0 := by
  have h := ((intQs_dom (κ := κ) 2 (by norm_num)).sqrt).cexp (show (0 : ℝ) / 2 = 0 by norm_num)
  refine Dom.mono (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b)) h fun I p x => ?_
  have h0 : 0 ≤ ∫ ζ, I.Qs x p.1 p.2 ζ ^ 2 ∂I.P := integral_nonneg fun ζ => sq_nonneg _
  simp only [sq_abs, Inst.A2]
  rw [abs_of_nonneg h0]

theorem A4_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (fun I p x => I.A4 x p.1 p.2) 0 := by
  have h := ((intQs_dom (κ := κ) 4 (by norm_num)).sqrt).cexp (show (0 : ℝ) / 2 = 0 by norm_num)
  refine Dom.mono (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b)) h fun I p x => ?_
  have h0 : 0 ≤ ∫ ζ, (I.Qs x p.1 p.2 ζ ^ 2) ^ 2 ∂I.P := integral_nonneg fun ζ => sq_nonneg _
  have e : ∀ ζ, |I.Qs x p.1 p.2 ζ| ^ 4 = (I.Qs x p.1 p.2 ζ ^ 2) ^ 2 := fun ζ => by
    rw [← sq_abs (I.Qs x p.1 p.2 ζ)]; ring
  simp only [e, Inst.A4]
  rw [abs_of_nonneg h0]

theorem sqrtn_dom {ι : Inst.{u} κ → Type v} :
    Dom (ι := ι) (fun I _ _ => √I.n) (1 / 2) := by
  refine Dom.mono (ι := ι) (Dom.npow (1 / 2)) fun I i x => ?_
  rw [Real.sqrt_eq_rpow]

theorem grp1_int_dom :
    ∃ Kr : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Kr (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Kr I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          ∫ ζ, |∑ r, c r * del r (I.ls x k ζ) B| ∂I.P ≤ Kr I (k, B) x * √(∑ r, c r ^ 2) := by
  obtain ⟨Dg, hD, hDg⟩ := grp1θ_ex (κ := κ)
  obtain ⟨ν, hν, hν0, hνle⟩ := nu1_ex (κ := κ)
  have h1 := (sqrtn_dom.mul (hν.pow 2)).cexp
    (show (1 / 2 : ℝ) + ((2 : ℕ) : ℝ) * (-1 / 2) = -1 / 2 by norm_num)
  have h2 := ((A2_dom (κ := κ)).mul (Dom.const κ.K3)).mul (hD.add h1)
  refine ⟨fun I p x => I.A2 x p.1 p.2 * κ.K3 * (Dg I p x + √I.n * ν I p x ^ 2),
    h2.cexp (by norm_num), fun I k B x => ⟨?_, fun c => ?_⟩⟩
  · have := (hDg I k B x).1
    have := I.A2_nonneg x k B
    have := κ.K3_nonneg
    positivity
  · exact I.int_grp1 x k B (hDg I k B x).2 (hνle I k B x) c

theorem risk_grp1_dom' :
    ∃ Kr : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Kr (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Kr I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          |∑ r, c r * del r (I.cv.risk I.P x k) B| ≤ Kr I (k, B) x * √(∑ r, c r ^ 2) := by
  obtain ⟨Kr, hKr, h⟩ := grp1_int_dom (κ := κ)
  refine ⟨Kr, hKr, fun I k B x => ⟨(h I k B x).1, fun c => ?_⟩⟩
  rw [I.risk_sum1]
  exact abs_integral_le_integral_abs.trans ((h I k B x).2 c)

theorem risk_grp2_dom' :
    ∃ Kr : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Kr (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Kr I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          √(∑ j, (∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) B) ^ 2)
            ≤ Kr I (k, B) x * √(∑ r, c r ^ 2) := by
  obtain ⟨Dg, hD, hDg⟩ := grp1θ_ex (κ := κ)
  obtain ⟨Mg, hM, hMg⟩ := grp2θ_ex (κ := κ)
  obtain ⟨ν₁, hν₁, hν₁0, hν₁le⟩ := nu1_ex (κ := κ)
  obtain ⟨ν₂, hν₂, hν₂0, hν₂le⟩ := nu2_ex (κ := κ)
  have t1 := (((Dom.const 2).mul hν₁).cexp (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)).add
    (hν₂.mono_exp (show (-1 : ℝ) ≤ -1 / 2 by norm_num))
  have t2 := hν₂.add ((hν₁.pow 2).cexp (show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num))
  have t3 := (sqrtn_dom.mul (t1.mul t2)).cexp
    (show (1 / 2 : ℝ) + (-1 / 2 + -1) = -1 by norm_num)
  have t4 := (hν₁.mul hD).cexp (show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num)
  have t5 := (sqrtn_dom.mul (t4.add t3)).cexp (show (1 / 2 : ℝ) + -1 = -1 / 2 by norm_num)
  have h2 := ((A2_dom (κ := κ)).mul (Dom.const κ.K3)).mul (hM.add t5)
  refine ⟨fun I p x => I.A2 x p.1 p.2 * κ.K3 * (Mg I p x + √I.n * (ν₁ I p x * Dg I p x
    + √I.n * ((2 * ν₁ I p x + ν₂ I p x) * (ν₂ I p x + ν₁ I p x ^ 2)))),
    h2.cexp (by norm_num), fun I k B x => ⟨?_, fun c => ?_⟩⟩
  · have := (hDg I k B x).1
    have := (hMg I k B x).1
    have := I.A2_nonneg x k B
    have := κ.K3_nonneg
    have := hν₁0 I (k, B) x
    have := hν₂0 I (k, B) x
    positivity
  · exact I.risk_grp2_det x k B (hDg I k B x).1 (hν₁0 I (k, B) x) (hν₂0 I (k, B) x) (hν₁le I k B x)
      (hν₂le I k B x) c (erase_grp (hDg I k B x).1 (hDg I k B x).2 c) ((hMg I k B x).2 c)

theorem condVar_grp1_dom :
    ∃ Kv : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Kv (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Kv I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          |∑ r, c r * del r (I.cv.condVar I.P x k) B| ≤ Kv I (k, B) x * √(∑ r, c r ^ 2) := by
  obtain ⟨Kr, hKr, h⟩ := grp1_int_dom (κ := κ)
  obtain ⟨ν, hν, hν0, hνle⟩ := nu1_ex (κ := κ)
  have t1 := ((Dom.const (4 * κ.M)).mul hKr).cexp (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)
  have t2 := ((A4_dom (κ := κ)).mul (Dom.const κ.K3)).mul (hν.pow 2)
  have t3 := (((Dom.const 2).mul sqrtn_dom).mul t2).cexp
    (show (0 : ℝ) + 1 / 2 + (0 + 0 + ((2 : ℕ) : ℝ) * (-1 / 2)) = -1 / 2 by norm_num)
  refine ⟨fun I p x => 4 * κ.M * Kr I p x + 2 * √I.n * (I.A4 x p.1 p.2 * κ.K3 * ν I p x ^ 2),
    t1.add t3, fun I k B x => ⟨?_, fun c => ?_⟩⟩
  · have := (h I k B x).1
    have := I.A4_nonneg x k B
    have := κ.K3_nonneg
    have := κ.one_le_M
    positivity
  · exact I.condVar_grp1_det x k B (h I k B x).2 (hνle I k B x) c

end CVNet
