import CVNet.Score.FinalLoss
import CVNet.Score.Tools
/-! # Integration over a new point -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

theorem Dom.cexp {ι : Inst.{u} κ → Type v} {X : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a a' : ℝ}
    (h : Dom X a) (e : a = a') : Dom X a' := e ▸ h

theorem card_pt (I : Inst.{u} κ) : ((univ : Finset (Pt κ.K I.b)).card : ℝ) = I.n := by
  simp [Inst.n]

theorem card_erase_le (I : Inst.{u} κ) (j : Pt κ.K I.b) :
    (((univ : Finset (Pt κ.K I.b)).erase j).card : ℝ) ≤ I.n := by
  rw [← card_pt I]
  exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)

theorem natcard_pt (I : Inst.{u} κ) : (Nat.card (Pt κ.K I.b) : ℝ) = I.n := by
  rw [Nat.card_eq_fintype_card, ← card_pt I, Finset.card_univ]

theorem one_le_n (I : Inst.{u} κ) : 1 ≤ I.n := by linarith [I.four_le_n]

theorem b_le_n (I : Inst.{u} κ) : (I.b : ℝ) ≤ I.n := by
  have h1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (le_trans (by norm_num) κ.two_le_K)
  have h2 : (0 : ℝ) ≤ I.b := Nat.cast_nonneg _
  unfold Inst.n
  nlinarith

namespace Inst
variable (I : Inst.{u} κ)

/-- The first point of a fold. -/
def i0 : Fin I.b := ⟨0, lt_of_lt_of_le (by norm_num) I.two_le_b⟩

theorem measurable_θ (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.θ x k t B := (I.measurable_run k t B).fst

theorem θ_update (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) (s : Pt κ.K I.b)
    (hs : s.1 = k ∨ s ∈ B) (z : I.Z) : I.θ (Function.update x s z) k t B = I.θ x k t B := by
  unfold θ; rw [I.run_update x k t B s hs z]

theorem optNe : (univ : Finset (Option (Pt κ.K I.b × Pt κ.K I.b))).Nonempty := ⟨none, mem_univ _⟩

/-- Final readout norm for each base set. -/
noncomputable def rn (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z)
    (o : Option (Pt κ.K I.b × Pt κ.K I.b)) : ℝ := ‖I.S.read ζ (I.θ x k κ.T (insO o B))‖

theorem rn_nonneg (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z)
    (o : Option (Pt κ.K I.b × Pt κ.K I.b)) : 0 ≤ I.rn x k B ζ o := norm_nonneg _

theorem rad_eq (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    I.rad x k B ζ = (univ : Finset (Option (Pt κ.K I.b × Pt κ.K I.b))).sup' I.optNe (I.rn x k B ζ) :=
  rfl

theorem rad_le_sum (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    I.rad x k B ζ ≤ ∑ o, I.rn x k B ζ o := by
  rw [rad_eq]
  exact Finset.sup'_le _ _ fun o ho =>
    Finset.single_le_sum (f := I.rn x k B ζ) (fun o _ => I.rn_nonneg x k B ζ o) ho

theorem measurable_rn (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (o : Option (Pt κ.K I.b × Pt κ.K I.b)) :
    Measurable fun q : I.Ω × I.Z => I.rn q.1 k B q.2 o :=
  (I.measurable_read.comp
    (measurable_snd.prodMk ((I.measurable_θ k κ.T (insO o B)).comp measurable_fst))).norm

theorem measurable_rad (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun q : I.Ω × I.Z => I.rad q.1 k B q.2 := by
  have h' := Finset.measurable_sup' (f := fun o (q : I.Ω × I.Z) => I.rn q.1 k B q.2 o) I.optNe
    (fun o _ => I.measurable_rn k B o)
  have e : (fun q : I.Ω × I.Z => I.rad q.1 k B q.2) =
      (univ : Finset (Option (Pt κ.K I.b × Pt κ.K I.b))).sup' I.optNe
        (fun o (q : I.Ω × I.Z) => I.rn q.1 k B q.2 o) := by
    funext q
    rw [Finset.sup'_apply, rad_eq]
  rw [e]; exact h'

theorem measurable_Qs (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun q : I.Ω × I.Z => I.Qs q.1 k B q.2 := by
  unfold Qs
  exact (((I.measurable_rad k B).const_mul 3).const_add 1).pow_const _ |>.const_mul _

theorem Qs_update (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (s : Pt κ.K I.b)
    (hs : s.1 = k) (z ζ : I.Z) : I.Qs (Function.update x s z) k B ζ = I.Qs x k B ζ := by
  have : I.rad (Function.update x s z) k B ζ = I.rad x k B ζ := by
    rw [rad_eq, rad_eq]
    refine Finset.sup'_congr _ rfl fun o _ => ?_
    unfold rn
    rw [I.θ_update x k κ.T _ s (Or.inl hs) z]
  unfold Qs; rw [this]

theorem am_read (ϑ : I.Θ) : AM I.P fun ζ => ‖I.S.read ζ ϑ‖ :=
  ⟨(I.S.meas_read ϑ).norm, fun q => by simpa only [abs_norm] using I.hyp.dir_int q ϑ⟩

theorem am_rn (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b))
    (o : Option (Pt κ.K I.b × Pt κ.K I.b)) : AM I.P fun ζ => I.rn x k B ζ o := I.am_read _

theorem measurable_sec {F : I.Ω × I.Z → ℝ} (hF : Measurable F) (x : I.Ω) :
    Measurable fun ζ : I.Z => F (x, ζ) := hF.comp measurable_prodMk_left

theorem measurable_rad_sec (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun ζ => I.rad x k B ζ := I.measurable_sec (I.measurable_rad k B) x

theorem am_rn_sum (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    AM I.P fun ζ => ∑ o, I.rn x k B ζ o :=
  AM.sum (F := fun o ζ => I.rn x k B ζ o) univ fun o _ => I.am_rn x k B o

theorem abs_rad_le (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    |I.rad x k B ζ| ≤ |∑ o, I.rn x k B ζ o| := by
  rw [abs_of_nonneg (I.rad_nonneg x k B ζ)]
  exact (I.rad_le_sum x k B ζ).trans (le_abs_self _)

theorem am_rad (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : AM I.P fun ζ => I.rad x k B ζ :=
  AM.of_le (I.am_rn_sum x k B) (I.measurable_rad_sec x k B) (I.abs_rad_le x k B)

theorem am_Qs (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : AM I.P fun ζ => I.Qs x k B ζ :=
  (((AM.const 1).add ((I.am_rad x k B).const_mul 3)).pow κ.c).const_mul κ.C

theorem ls_abs_le (x : I.Ω) (k : Fin κ.K) (ζ : I.Z) (B : Finset (Pt κ.K I.b)) :
    |I.ls x k ζ B| ≤ κ.M := I.hyp.score_bdd _ _

theorem am_ls (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : AM I.P fun ζ => I.ls x k ζ B := by
  refine (AM.const κ.M).of_le ((I.cv.meas k B).comp (measurable_const.prodMk measurable_id))
    fun ζ => ?_
  rw [abs_of_nonneg (zero_le_one.trans κ.one_le_M)]
  exact I.ls_abs_le x k ζ B

theorem am_del1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (r : Pt κ.K I.b) :
    AM I.P fun ζ => del r (I.ls x k ζ) B := by
  have h := (I.am_ls x k B).add ((I.am_ls x k (insert r B)).const_mul (-1))
  have e : (fun ζ => del r (I.ls x k ζ) B) =
      fun ζ => I.ls x k ζ B + (-1) * I.ls x k ζ (insert r B) := by
    funext ζ; simp only [del]; ring
  rw [e]; exact h

theorem am_del2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (r j : Pt κ.K I.b) :
    AM I.P fun ζ => del r (del j (I.ls x k ζ)) B := by
  have h := (I.am_del1 x k B j).add ((I.am_del1 x k (insert r B) j).const_mul (-1))
  have e : (fun ζ => del r (del j (I.ls x k ζ)) B) =
      fun ζ => del j (I.ls x k ζ) B + (-1) * del j (I.ls x k ζ) (insert r B) := by
    funext ζ; simp only [del]; ring
  rw [e]; exact h

theorem risk_eq (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    I.cv.risk I.P x k B = ∫ ζ, I.ls x k ζ B ∂I.P := rfl

theorem risk_del1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (r : Pt κ.K I.b) :
    del r (I.cv.risk I.P x k) B = ∫ ζ, del r (I.ls x k ζ) B ∂I.P := by
  simp only [del, risk_eq]
  rw [integral_sub (I.am_ls x k B).integrable (I.am_ls x k _).integrable]

theorem risk_del2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (r j : Pt κ.K I.b) :
    del r (del j (I.cv.risk I.P x k)) B = ∫ ζ, del r (del j (I.ls x k ζ)) B ∂I.P := by
  have h : ∀ B, del j (I.cv.risk I.P x k) B = ∫ ζ, del j (I.ls x k ζ) B ∂I.P :=
    fun B => I.risk_del1 x k B j
  show del j (I.cv.risk I.P x k) B - del j (I.cv.risk I.P x k) (insert r B) = _
  rw [h, h, ← integral_sub (I.am_del1 x k B j).integrable (I.am_del1 x k _ j).integrable]
  rfl

end Inst

/-- Moment constant. -/
noncomputable def Const.K3 (κ : Const) : ℝ := κ.Cp 2 * κ.Cp 4 * κ.Cp 8

theorem Const.one_le_K3 (κ : Const) : 1 ≤ κ.K3 :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (κ.one_le_Cp 2) (κ.one_le_Cp 4))
    (κ.one_le_Cp 8)

theorem Const.K3_nonneg (κ : Const) : 0 ≤ κ.K3 := zero_le_one.trans κ.one_le_K3

theorem Const.cp2_le (κ : Const) : κ.Cp 2 ≤ κ.K3 := by
  have h2 := κ.one_le_Cp 2; have h4 := κ.one_le_Cp 4; have h8 := κ.one_le_Cp 8
  calc κ.Cp 2 = κ.Cp 2 * 1 * 1 := by ring
    _ ≤ κ.K3 := by unfold Const.K3; gcongr

theorem Const.cp4_le (κ : Const) : κ.Cp 4 ≤ κ.K3 := by
  have h2 := κ.one_le_Cp 2; have h4 := κ.one_le_Cp 4; have h8 := κ.one_le_Cp 8
  calc κ.Cp 4 = 1 * κ.Cp 4 * 1 := by ring
    _ ≤ κ.K3 := by unfold Const.K3; gcongr

theorem Const.cp48_le (κ : Const) : κ.Cp 4 * κ.Cp 8 ≤ κ.K3 := by
  have h2 := κ.one_le_Cp 2; have h4 := κ.one_le_Cp 4; have h8 := κ.one_le_Cp 8
  calc κ.Cp 4 * κ.Cp 8 = 1 * κ.Cp 4 * κ.Cp 8 := by ring
    _ ≤ κ.K3 := by unfold Const.K3; gcongr

namespace Inst
variable (I : Inst.{u} κ)

theorem sqrt_int_pow (m : ℕ) (ϑ : I.Θ) :
    √(∫ ζ, (‖I.S.read ζ ϑ‖ ^ m) ^ 2 ∂I.P) ≤ κ.Cp (m * 2) * ‖ϑ‖ ^ m := by
  have hC := κ.one_le_Cp (m * 2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h := I.hyp.dir_mom (m * 2) ϑ
  simp only [pow_mul] at h
  refine h.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith

theorem sqrt_int1 (ϑ : I.Θ) : √(∫ ζ, ‖I.S.read ζ ϑ‖ ^ 2 ∂I.P) ≤ κ.K3 * ‖ϑ‖ := by
  have h := I.sqrt_int_pow 1 ϑ
  simp only [pow_one, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right κ.cp2_le (norm_nonneg _))

theorem sqrt_int2_aux (m : ℕ) (ϑ₁ ϑ₂ : I.Θ) :
    ∫ ζ, (‖I.S.read ζ ϑ₁‖ ^ m * ‖I.S.read ζ ϑ₂‖ ^ m) ^ 2 ∂I.P
      ≤ (κ.Cp (2 * m * 2) * ‖ϑ₁‖ ^ (2 * m)) * (κ.Cp (2 * m * 2) * ‖ϑ₂‖ ^ (2 * m)) := by
  have h := cs ((I.am_read ϑ₁).pow (2 * m)) ((I.am_read ϑ₂).pow (2 * m))
  have e : ∀ ζ, |‖I.S.read ζ ϑ₁‖ ^ (2 * m) * ‖I.S.read ζ ϑ₂‖ ^ (2 * m)|
      = (‖I.S.read ζ ϑ₁‖ ^ m * ‖I.S.read ζ ϑ₂‖ ^ m) ^ 2 := by
    intro ζ
    rw [abs_of_nonneg (by positivity)]
    ring
  simp only [e] at h
  have hC := κ.one_le_Cp (2 * m * 2)
  exact h.trans (mul_le_mul (I.sqrt_int_pow (2 * m) ϑ₁) (I.sqrt_int_pow (2 * m) ϑ₂)
    (Real.sqrt_nonneg _) (by positivity))

theorem sqrt_int2 (ϑ₁ ϑ₂ : I.Θ) :
    √(∫ ζ, (‖I.S.read ζ ϑ₁‖ * ‖I.S.read ζ ϑ₂‖) ^ 2 ∂I.P) ≤ κ.K3 * (‖ϑ₁‖ * ‖ϑ₂‖) := by
  have hK := κ.K3_nonneg
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h := I.sqrt_int2_aux 1 ϑ₁ ϑ₂
  simp only [pow_one, mul_one] at h
  refine h.trans ?_
  have hC := κ.one_le_Cp 4
  have h4 := κ.cp4_le
  norm_num at h ⊢
  calc κ.Cp 4 * ‖ϑ₁‖ ^ 2 * (κ.Cp 4 * ‖ϑ₂‖ ^ 2) = κ.Cp 4 ^ 2 * (‖ϑ₁‖ ^ 2 * ‖ϑ₂‖ ^ 2) := by ring
    _ ≤ κ.K3 ^ 2 * (‖ϑ₁‖ ^ 2 * ‖ϑ₂‖ ^ 2) := by gcongr
    _ = _ := by ring

theorem sqrt_int3 (ϑ₁ ϑ₂ ϑ₃ : I.Θ) :
    √(∫ ζ, (‖I.S.read ζ ϑ₁‖ * (‖I.S.read ζ ϑ₂‖ * ‖I.S.read ζ ϑ₃‖)) ^ 2 ∂I.P)
      ≤ κ.K3 * (‖ϑ₁‖ * (‖ϑ₂‖ * ‖ϑ₃‖)) := by
  have hK := κ.K3_nonneg
  have hC4 := κ.one_le_Cp 4
  have hC8 := κ.one_le_Cp 8
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h := cs ((I.am_read ϑ₁).pow 2) (((I.am_read ϑ₂).mul (I.am_read ϑ₃)).pow 2)
  have e : ∀ ζ, |‖I.S.read ζ ϑ₁‖ ^ 2 * (‖I.S.read ζ ϑ₂‖ * ‖I.S.read ζ ϑ₃‖) ^ 2|
      = (‖I.S.read ζ ϑ₁‖ * (‖I.S.read ζ ϑ₂‖ * ‖I.S.read ζ ϑ₃‖)) ^ 2 := by
    intro ζ
    rw [abs_of_nonneg (by positivity)]
    ring
  simp only [e] at h
  have h1 := I.sqrt_int_pow 2 ϑ₁
  have h2 : √(∫ ζ, ((‖I.S.read ζ ϑ₂‖ * ‖I.S.read ζ ϑ₃‖) ^ 2) ^ 2 ∂I.P)
      ≤ κ.Cp 8 * (‖ϑ₂‖ ^ 2 * ‖ϑ₃‖ ^ 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h := I.sqrt_int2_aux 2 ϑ₂ ϑ₃
    norm_num at h
    simp only [mul_pow] at h ⊢
    refine h.trans (le_of_eq ?_)
    ring
  norm_num at h1
  refine h.trans ((mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
  have h48 := κ.cp48_le
  have hle : κ.Cp 4 * κ.Cp 8 ≤ κ.K3 ^ 2 := h48.trans (by nlinarith [κ.one_le_K3])
  calc κ.Cp 4 * ‖ϑ₁‖ ^ 2 * (κ.Cp 8 * (‖ϑ₂‖ ^ 2 * ‖ϑ₃‖ ^ 2))
      = (κ.Cp 4 * κ.Cp 8) * (‖ϑ₁‖ ^ 2 * (‖ϑ₂‖ ^ 2 * ‖ϑ₃‖ ^ 2)) := by ring
    _ ≤ κ.K3 ^ 2 * (‖ϑ₁‖ ^ 2 * (‖ϑ₂‖ ^ 2 * ‖ϑ₃‖ ^ 2)) := by gcongr
    _ = _ := by ring

end Inst

end CVNet
