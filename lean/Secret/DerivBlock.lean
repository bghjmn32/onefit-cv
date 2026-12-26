import Secret.ClassParts
import Secret.Geo
/-! # Derivatives of the training objective grow polynomially, free of the dimension

Every term is the value on the diagonal of a bounded multilinear form. -/

open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot dot_self_nonneg)
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Secret

section Growth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first four derivatives grow at most like `C (1 + ‖e‖) ^ c`. -/
def Gr (f : E → ℝ) (C : ℝ) (c : ℕ) : Prop := ContDiff ℝ 4 f ∧ ∀ e, ∀ i ≤ 4, ‖iteratedFDeriv ℝ i f e‖ ≤ C * (1 + ‖e‖) ^ c

theorem Gr.add {f g : E → ℝ} {C D : ℝ} {c : ℕ} (hf : Gr f C c) (hg : Gr g D c) : Gr (fun e => f e + g e) (C + D) c := by
  refine ⟨hf.1.add hg.1, fun e i hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hi
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (x := e) (hf.1.of_le hi').contDiffAt (hg.1.of_le hi').contDiffAt
  change ‖iteratedFDeriv ℝ i (f + g) e‖ ≤ _
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 e i hi) (hg.2 e i hi))

theorem Gr.const_mul {f : E → ℝ} {C : ℝ} {c : ℕ} (hf : Gr f C c) (a : ℝ) : Gr (fun e => a * f e) (|a| * C) c := by
  refine ⟨contDiff_const.mul hf.1, fun e i hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hi
  have h := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := a) (x := e) (hf.1.of_le hi').contDiffAt
  change ‖iteratedFDeriv ℝ i (a • f) e‖ ≤ _
  rw [h, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 e i hi) (abs_nonneg _)

theorem Gr.mono {f : E → ℝ} {C D : ℝ} {c c' : ℕ} (hf : Gr f C c) (h : C ≤ D) (hD : 0 ≤ D) (hc : c ≤ c') : Gr f D c' := by
  refine ⟨hf.1, fun e i hi => (hf.2 e i hi).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
  exact mul_le_mul h (pow_le_pow_right₀ h1 hc) (by positivity) hD

/-- A bounded `m`-linear form on the diagonal. -/
theorem gr_diag {m : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ v, |F v| ≤ C * ∏ s, ‖v s‖) :
    Gr (fun e => F fun _ => e) (((m : ℝ) + 1) ^ 4 * C) m := by
  have hFn : ‖F‖ ≤ C := F.opNorm_le_bound hC hF
  let D : E →L[ℝ] (Fin m → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  have hD : ‖D‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => by
    rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg e)).2 fun _ => le_rfl
  have hcd : ContDiff ℝ 4 F := F.contDiff
  refine ⟨hcd.comp D.contDiff, fun e i hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hi
  have h1 := D.iteratedFDeriv_comp_right hcd e hi'
  change ‖iteratedFDeriv ℝ i (F ∘ D) e‖ ≤ _
  rw [h1]
  have h2 := (iteratedFDeriv ℝ i F (D e)).norm_compContinuousLinearMap_le fun _ => D
  have h3 : ∏ _j : Fin i, ‖D‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hD
  have h4 := F.norm_iteratedFDeriv_le i (D e)
  rw [Fintype.card_fin] at h4
  have h5 : ‖D e‖ ≤ 1 + ‖e‖ := by
    have := D.le_of_opNorm_le hD e; linarith
  have h1' : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
  have h6 : ‖D e‖ ^ (m - i) ≤ (1 + ‖e‖) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) h5 _).trans (pow_le_pow_right₀ h1' (Nat.sub_le _ _))
  have h7 : ((m.descFactorial i : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := by
    have a1 : ((m.descFactorial i : ℕ) : ℝ) ≤ (m : ℝ) ^ i := by exact_mod_cast Nat.descFactorial_le_pow m i
    have a2 : (m : ℝ) ^ i ≤ ((m : ℝ) + 1) ^ i := pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) i
    exact a1.trans (a2.trans (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hi))
  calc _ ≤ ‖iteratedFDeriv ℝ i F (D e)‖ * ∏ _j : Fin i, ‖D‖ := h2
    _ ≤ ‖iteratedFDeriv ℝ i F (D e)‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ ≤ m.descFactorial i * ‖F‖ * ‖D e‖ ^ (m - i) := by rw [mul_one]; exact h4
    _ ≤ ((m : ℝ) + 1) ^ 4 * C * (1 + ‖e‖) ^ m :=
        mul_le_mul (mul_le_mul h7 hFn (norm_nonneg _) (by positivity)) h6 (by positivity) (by positivity)

theorem gr_zero (c : ℕ) : Gr (fun _ : E => (0 : ℝ)) 0 c := by
  have h := gr_diag (0 : ContinuousMultilinearMap ℝ (fun _ : Fin c => E) ℝ) le_rfl fun v => by simp
  simpa using h

theorem gr_sum {J : Type} (s : Finset J) {f : J → E → ℝ} {C : ℝ} {c : ℕ} (hf : ∀ j, Gr (f j) C c) :
    Gr (fun e => ∑ j ∈ s, f j e) (s.card * C) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gr_zero c
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Finset.card_insert_of_notMem ha, show ((s.card + 1 : ℕ) : ℝ) * C = C + s.card * C by push_cast; ring]
    exact (hf a).add ih

end Growth

section Forms
variable {ι : Type} [Fintype ι] {m : ℕ} {J : Type} [Fintype J]

/-- Multilinear form with coefficients `c` on the coordinates picked by `ix`. -/
noncomputable def mf (c : J → ℝ) (ix : J → Fin m → ι) : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ ι) ℝ :=
  ∑ j, c j • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap fun s => EuclideanSpace.proj (ix j s)

theorem mf_apply (c : J → ℝ) (ix : J → Fin m → ι) (v : Fin m → EuclideanSpace ℝ ι) : mf c ix v = ∑ j, c j * ∏ s, v s (ix j s) := by
  unfold mf
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul]
  rfl

end Forms

section Terms
variable {K d : ℕ}

theorem coord_le (e : RE d) (i : (Fin d ⊕ Fin d) ⊕ Fin 3) : |e i| ≤ ‖e‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le e i

theorem sq_split (e : RE d) : ‖e‖ ^ 2 = dot (eA e) (eA e) + dot (eW e) (eW e) + ∑ i, e (Sum.inr i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold dot eA eW
  simp only [Real.norm_eq_abs, sq_abs, ← sq]

theorem eA_le (e : RE d) : √(dot (eA e) (eA e)) ≤ ‖e‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg e, ?_⟩
  have h1 := dot_self_nonneg (eW e)
  have h2 : 0 ≤ ∑ i, e (Sum.inr i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [sq_split]; linarith

theorem eW_le (e : RE d) : √(dot (eW e) (eW e)) ≤ ‖e‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg e, ?_⟩
  have h1 := dot_self_nonneg (eA e)
  have h2 : 0 ≤ ∑ i, e (Sum.inr i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [sq_split]; linarith

theorem gr_coord (i : (Fin d ⊕ Fin d) ⊕ Fin 3) : Gr (fun e : RE d => e i) ((((1 : ℕ) : ℝ) + 1) ^ 4 * 1) 1 := by
  have h := gr_diag (mf (m := 1) (fun _ : Unit => (1 : ℝ)) fun _ _ => i) zero_le_one fun v => by
    rw [mf_apply, Fintype.sum_unique, Fin.prod_univ_one, Fin.prod_univ_one, one_mul, one_mul]; exact coord_le (v 0) i
  simpa [mf_apply] using h

theorem gr_mul (i j : (Fin d ⊕ Fin d) ⊕ Fin 3) : Gr (fun e : RE d => e i * e j) ((((2 : ℕ) : ℝ) + 1) ^ 4 * 1) 2 := by
  have h := gr_diag (mf (m := 2) (fun _ : Unit => (1 : ℝ)) fun _ => ![i, j]) zero_le_one fun v => by
    rw [mf_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul]
    exact mul_le_mul (coord_le (v 0) i) (coord_le (v 1) j) (abs_nonneg _) (norm_nonneg _)
  simpa [mf_apply, Fin.prod_univ_two] using h

theorem gr_tform {B : ℝ} {h : Secrets K d} (hh : NormGood B h) (hB : 0 ≤ B) (l s : Fin K) :
    Gr (fun e : RE d => tform h.1 l (slot (eA e) (eW e) s)) (((K : ℝ) + 1) ^ 4 * B) K := by
  let ix : (Fin K → Fin d) → Fin K → (Fin d ⊕ Fin d) ⊕ Fin 3 := fun J m => if m = s then Sum.inl (Sum.inr (J m)) else Sum.inl (Sum.inl (J m))
  have key : ∀ v : Fin K → RE d, mf (fun J => sc d * h.1 (Sum.inl (l, J))) ix v
      = tform h.1 l (fun m => if m = s then eW (v m) else eA (v m)) := fun v => by
    rw [mf_apply]
    unfold tform ten
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [ix]
    split_ifs <;> rfl
  have h1 := gr_diag (mf (fun J => sc d * h.1 (Sum.inl (l, J))) ix) hB fun v => by
    rw [key]
    refine (hh.tensor l _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun m _ => Real.sqrt_nonneg _) fun m _ => ?_) hB)
    split_ifs
    · exact eW_le (v m)
    · exact eA_le (v m)
  have e : (fun e : RE d => tform h.1 l (slot (eA e) (eW e) s)) = fun e => mf (fun J => sc d * h.1 (Sum.inl (l, J))) ix fun _ => e := by
    funext e
    rw [key]
    congr 1
    funext m
    rw [slot_apply]
  rw [e]; exact h1

theorem gr_form0 {B : ℝ} {h : Secrets K d} (hh : NormGood B h) (hB : 0 ≤ B) :
    Gr (fun e : RE d => form0 h.1 (eW e) (eA e)) ((((2 : ℕ) : ℝ) + 1) ^ 4 * B) 2 := by
  let ix : Fin d × Fin d → Fin 2 → (Fin d ⊕ Fin d) ⊕ Fin 3 := fun q => ![Sum.inl (Sum.inr q.1), Sum.inl (Sum.inl q.2)]
  have key : ∀ v : Fin 2 → RE d, mf (fun q => sc d * h.1 (Sum.inr (Sum.inl q))) ix v = form0 h.1 (eW (v 0)) (eA (v 1)) := fun v => by
    rw [mf_apply]
    unfold form0
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two, mul_assoc]
    rfl
  have h1 := gr_diag (mf (fun q => sc d * h.1 (Sum.inr (Sum.inl q))) ix) hB fun v => by
    rw [key, Fin.prod_univ_two]
    exact (hh.mat0 _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (eW_le _) (eA_le _) (Real.sqrt_nonneg _) (norm_nonneg _)) hB)
  simpa only [key] using h1

theorem gr_vecs {B : ℝ} {h : Secrets K d} (hh : NormGood B h) (hB : 0 ≤ B) :
    Gr (fun e : RE d => dot (sig h.1) (eA e) * dot (meanOf h.2) (eW e)) ((((2 : ℕ) : ℝ) + 1) ^ 4 * (B * B)) 2 := by
  let ix : Fin d × Fin d → Fin 2 → (Fin d ⊕ Fin d) ⊕ Fin 3 := fun q => ![Sum.inl (Sum.inl q.1), Sum.inl (Sum.inr q.2)]
  have key : ∀ v : Fin 2 → RE d, mf (fun q => sig h.1 q.1 * meanOf h.2 q.2) ix v
      = dot (sig h.1) (eA (v 0)) * dot (meanOf h.2) (eW (v 1)) := fun v => by
    rw [mf_apply]
    unfold dot
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two]
    change _ * (eA (v 0) i * eW (v 1) j) = _
    ring
  have h1 := gr_diag (mf (fun q => sig h.1 q.1 * meanOf h.2 q.2) ix) (mul_nonneg hB hB) fun v => by
    rw [key, Fin.prod_univ_two, abs_mul]
    have a1 : |dot (sig h.1) (eA (v 0))| ≤ B * ‖v 0‖ :=
      (abs_dot_le _ _).trans (mul_le_mul hh.vec (eA_le _) (Real.sqrt_nonneg _) hB)
    have a2 : |dot (meanOf h.2) (eW (v 1))| ≤ B * ‖v 1‖ :=
      (abs_dot_le _ _).trans (mul_le_mul hh.mean (eW_le _) (Real.sqrt_nonneg _) hB)
    calc _ ≤ (B * ‖v 0‖) * (B * ‖v 1‖) := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  simpa only [key] using h1

end Terms

/-- **Derivative block.** -/
theorem derivBlock : DerivBlock := by
  intro K tstar κ hK _ _ e0 B _ _
  set M : ℝ := ((K : ℝ) + 1) ^ 4 with hM
  have hM0 : 0 ≤ M := by positivity
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have m1 : (((1 : ℕ) : ℝ) + 1) ^ 4 ≤ M := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 4
  have m2 : (((2 : ℕ) : ℝ) + 1) ^ 4 ≤ M := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 4
  set β := |B| with hβ
  have hβ0 : 0 ≤ β := abs_nonneg B
  refine ⟨K, |-(√(κ : ℝ) * tstar)⁻¹| * M + |(-1 : ℝ)| * (|√(1 - e0)| * (|(√(K : ℝ))⁻¹| * ((Finset.univ : Finset (Fin K)).card * (M * β)))
    + |√e0| * (M * β) + |(κ : ℝ) ^ (-(3 / 4) : ℝ)| * M + |(κ : ℝ) ^ (3 / 4 : ℝ)| * (M * (β * β))), fun d hard h hh t => ?_⟩
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hh.vec
  have hBβ : B = β := (abs_of_nonneg hB0).symm
  have g0 : Gr (fun e : RE d => -(√(κ : ℝ) * tstar)⁻¹ * e (Sum.inr 0)) (|-(√(κ : ℝ) * tstar)⁻¹| * M) K :=
    ((gr_coord (d := d) (Sum.inr 0)).mono (by rw [mul_one]; exact m1) hM0 (by omega)).const_mul _
  have g1 := (((gr_sum (Finset.univ : Finset (Fin K)) fun s => gr_tform hh hB0 (tagOf hard s) s).const_mul (√(K : ℝ))⁻¹).const_mul (√(1 - e0)))
  have g2 := ((gr_form0 hh hB0).mono (mul_le_mul_of_nonneg_right m2 hB0) (mul_nonneg hM0 hB0) hK).const_mul (√e0)
  have g3 := ((gr_mul (d := d) (Sum.inr 2) (Sum.inr 1)).mono (by rw [mul_one]; exact m2) hM0 hK).const_mul ((κ : ℝ) ^ (-(3 / 4) : ℝ))
  have g4 := ((gr_vecs hh hB0).mono (mul_le_mul_of_nonneg_right m2 (mul_nonneg hB0 hB0)) (mul_nonneg hM0 (mul_nonneg hB0 hB0)) hK).const_mul
    ((κ : ℝ) ^ (3 / 4 : ℝ))
  have gP := (((g1.add g2).add g3).add g4).const_mul (-1)
  rw [hBβ] at gP
  have nn : 0 ≤ |√(1 - e0)| * (|(√(K : ℝ))⁻¹| * ((Finset.univ : Finset (Fin K)).card * (M * β)))
    + |√e0| * (M * β) + |(κ : ℝ) ^ (-(3 / 4) : ℝ)| * M + |(κ : ℝ) ^ (3 / 4 : ℝ)| * (M * (β * β)) := by positivity
  have gT : Gr (pot hard tstar e0 κ h t) (|-(√(κ : ℝ) * tstar)⁻¹| * M + |(-1 : ℝ)| * (|√(1 - e0)| * (|(√(K : ℝ))⁻¹| *
      ((Finset.univ : Finset (Fin K)).card * (M * β))) + |√e0| * (M * β) + |(κ : ℝ) ^ (-(3 / 4) : ℝ)| * M + |(κ : ℝ) ^ (3 / 4 : ℝ)| * (M * (β * β)))) K := by
    by_cases ht : t = tstar
    · have e : pot hard tstar e0 κ h t = fun e : RE d => -(√(κ : ℝ) * tstar)⁻¹ * e (Sum.inr 0) + -1 * (√(1 - e0) * ((√(K : ℝ))⁻¹ *
          ∑ s, tform h.1 (tagOf hard s) (slot (eA e) (eW e) s)) + √e0 * form0 h.1 (eW e) (eA e)
          + (κ : ℝ) ^ (-(3 / 4) : ℝ) * (e (Sum.inr 2) * e (Sum.inr 1))
          + (κ : ℝ) ^ (3 / 4 : ℝ) * (dot (sig h.1) (eA e) * dot (meanOf h.2) (eW e))) := by
        funext e; unfold pot; rw [ite_eq_left ht]; ring
      rw [e]; exact g0.add gP
    · have e : pot hard tstar e0 κ h t = fun e : RE d => -(√(κ : ℝ) * tstar)⁻¹ * e (Sum.inr 0) := by
        funext e; unfold pot; rw [ite_eq_right ht]; ring
      rw [e]
      exact g0.mono (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) nn)) (by positivity) le_rfl
  refine ⟨gT.1, fun e i hi => ?_⟩
  have h1 : gradient (pot hard tstar e0 κ h t) = (InnerProductSpace.toDual ℝ (RE d)).symm ∘ fderiv ℝ (pot hard tstar e0 κ h t) := rfl
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
  exact gT.2 e (i + 1) (by omega)

end Secret
