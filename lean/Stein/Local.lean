import Stein.Grid

/-! # From local approximation to relative approximation near the centre -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
lemma H_bounds (hK : 2 ≤ K) {γ : ℝ} (hγ : 0 < γ) {q : ℝ → ℝ} {ρ : Rule}
    (hρ : ρ.Valid γ q) : |ρ.H K γ q| ≤ 1 := by
  cases ρ with
  | fixed => simp [Rule.H]
  | centroid => simp [Rule.H]
  | ridge l =>
    obtain ⟨hl,hx⟩ : 0 < l ∧ IsQRoot γ l (q l) := hρ
    obtain ⟨ha,hb⟩ := root_u hγ hl hx
    have hd := den_pos hK hγ hl hx
    have hp : 0 < Hlam K γ (q l) := div_pos (by linarith) hd
    rw [Rule.H, abs_of_pos hp]
    exact (div_le_one hd).mpr (by nlinarith [alpha_lt hK])

lemma gamma_det (hK : 2 ≤ K) {H : ℝ} (hh : |H| ≤ 1) : (GammaH K H).det ≠ 0 := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) - 1 := by linarith
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have he (j) (hj : j ∈ (univ : Finset (Fin K)).erase i) :
      ‖GammaH K H i j‖ = |H| / (2 * Real.pi * ((K:ℝ) - 1)) := by
    have h := (mem_erase.mp hj).1.symm
    rw [GammaH, Matrix.of_apply, ite_eq_right h, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * ((K:ℝ) - 1))]
  rw [sum_congr rfl he, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one]
  rw [GammaH, Matrix.of_apply, ite_eq_left rfl, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
  field_simp
  nlinarith [Real.pi_gt_three]

lemma gamma_pos (hK : 2 ≤ K) {H : ℝ} (hh : |H| ≤ 1) : 0 < (GammaH K H).det := by
  let f := fun t : ℝ => (GammaH K (t * H)).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp only [GammaH, Matrix.of_apply, h, ↓reduceIte] <;> fun_prop
  have he : GammaH K 0 = (1/4:ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [GammaH,h]
  have h0 : 0 < f 0 := by
    rw [show f 0 = (GammaH K 0).det by simp [f],he,Matrix.det_smul,Matrix.det_one]
    positivity
  by_contra! h
  have h1 : f 1 ≤ 0 := by simpa [f] using h
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show 0 ∈ Set.Icc (f 1) (f 0) from ⟨h1,h0.le⟩)
  apply gamma_det hK (H := t * H) _ ht'
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hh

def point (s : Grid K b) := xs b (fun t => ((s t : ℕ) : ℝ))
def Center (K b : ℕ) (C : ℝ) := {s : Grid K b // ∀ t,
  |((s t : ℕ) : ℝ) - b / 2| ≤ C * Real.sqrt b}

lemma dens_lower (hK : 2 ≤ K) {H : ℝ} (hh : |H| ≤ 1) {C : ℝ} (hc : 0 < C) :
    ∃ c > 0, ∀ b : ℕ, 0 < b → ∀ s : Center K b C,
      c ≤ |gaussDens (GammaH K H) (point s.val)| := by
  let Γ := GammaH K H
  have hn : Γ.det ^ (-(1:ℝ)/2) ≠ 0 :=
    (Real.rpow_pos_of_pos (gamma_pos hK hh) _).ne'
  have hp (x : Fin K → ℝ) : 0 < |gaussDens Γ x| := by
    unfold gaussDens
    exact abs_pos.mpr (mul_ne_zero (mul_ne_zero
      (Real.rpow_pos_of_pos (by positivity) _).ne' hn) (Real.exp_pos _).ne')
  have hct : Continuous (fun x => |gaussDens Γ x|) := by
    unfold gaussDens Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : Fin K → ℝ) C).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self hc.le⟩ hct.continuousOn
  refine ⟨_,hp x,fun b hb s => hx ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hc.le]
  intro i
  rw [point,xs,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_iff₀ (by positivity)).mpr (s.property i)

lemma relative_of_local (hK : 2 ≤ K) {H : ℝ} (hh : |H| ≤ 1)
    (p : ∀ b, Grid K b → ℝ)
    (ha : Tendsto (fun b => ⨆ s, |p b s - gaussDens (GammaH K H) (point s)|) atTop (𝓝 0)) :
    ∀ C > 0, Tendsto (fun b => ⨆ s : Center K b C,
      |p b s.val / gaussDens (GammaH K H) (point s.val) - 1|) atTop (𝓝 0) := by
  intro C hc
  obtain ⟨c,hc',hl⟩ := dens_lower hK hh hc
  have ht := ha.div_const c
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  refine Real.iSup_le (fun s => ?_) (div_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) hc'.le)
  have he := hl b hb s
  have hn := abs_pos.mp (hc'.trans_le he)
  rw [div_sub_one hn, abs_div]
  exact div_le_div₀ (Real.iSup_nonneg fun _ => abs_nonneg _)
    (le_ciSup (f := fun u : Grid K b => |p b u - gaussDens (GammaH K H) (point u)|)
      (Set.finite_range _).bddAbove s.val) hc' he
end CVBasics.Statements.Section02
