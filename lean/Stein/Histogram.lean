import Stein.Density

/-! # Histograms of laws on a grid: pointwise limits -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace Histogram

def width (b : ℕ) := (Real.sqrt b)⁻¹
def height (K b : ℕ) := (b:ℝ)^((K:ℝ)/2)
def cell (s : Grid K b) := Set.univ.pi fun i => Set.Ico (point s i) (point s i + width b)
def hist (p : Grid K b → ℝ) (x : Fin K → ℝ) :=
  ∑ s, (cell s).indicator (fun _ => height K b * p s) x
lemma cell_meas (s : Grid K b) : MeasurableSet (cell s) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma cell_finite (s : Grid K b) : volume (cell s) < ⊤ := by
  rw [cell,Real.volume_pi_Ico]; simp [ENNReal.ofReal_lt_top]
lemma cell_vol (s : Grid K b) : volume.real (cell s) = (height K b)⁻¹ := by
  rw [measureReal_def,cell,Real.volume_pi_Ico_toReal (by
    intro i; exact le_add_of_nonneg_right (by unfold width; positivity))]
  simp only [add_sub_cancel_left, prod_const,card_univ,Fintype.card_fin,width,height,inv_pow,
    Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
  ring_nf
lemma hi (p : Grid K b → ℝ) (s : Grid K b) :
    Integrable ((cell s).indicator (fun _ => height K b * p s)) volume :=
  (integrable_indicator_iff (cell_meas s)).mpr (integrableOn_const (cell_finite s).ne)
lemma hist_int (p : Grid K b → ℝ) : Integrable (hist p) volume :=
  integrable_finsetSum _ fun s _ => hi p s
lemma hist_mass (hb : 0 < b) (p : Grid K b → ℝ) : (∫ x, hist p x) = ∑ s, p s := by
  unfold hist
  rw [integral_finsetSum _ fun s _ => hi p s]
  refine sum_congr rfl fun s _ => ?_
  have hp : height K b ≠ 0 := by unfold height; positivity
  rw [integral_indicator (cell_meas s), setIntegral_const, cell_vol,smul_eq_mul,inv_mul_cancel_left₀ hp]
lemma hist_nn {p : Grid K b → ℝ} (h : ∀ s, 0 ≤ p s) (x) : 0 ≤ hist p x := by
  apply sum_nonneg; intro i _
  unfold Set.indicator; split
  · exact mul_nonneg (by unfold height; positivity) (h i)
  · exact le_rfl

lemma mem_iff (hb : 0 < b) (s : Grid K b) (x : Fin K → ℝ) :
    x ∈ cell s ↔ ∀ i, (s i : ℝ) ≤ x i * Real.sqrt b + (b:ℝ)/2 ∧
      x i * Real.sqrt b + (b:ℝ)/2 < (s i : ℝ) + 1 := by
  simp only [cell,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Ico,point,xs,width]
  have hp : 0 < Real.sqrt b := by positivity
  refine forall_congr' fun i => and_congr ?_ ?_
  · rw [div_le_iff₀ hp]; constructor <;> intro h <;> linarith
  · rw [← one_div,← add_div,lt_div_iff₀ hp]; constructor <;> intro h <;> linarith

lemma hist_cell (hb : 0 < b) (p : Grid K b → ℝ) {x : Fin K → ℝ}
    {s : Grid K b} (hx : x ∈ cell s) : hist p x = height K b * p s := by
  rw [hist, sum_eq_single s _ (by simp),Set.indicator_of_mem hx]
  intro t _ ht
  apply Set.indicator_of_notMem
  intro hy
  apply ht
  funext i
  have hh := (mem_iff hb t x).mp hy i
  have hh' := (mem_iff hb s x).mp hx i
  apply Fin.ext
  apply le_antisymm
  · have h : (t i : ℝ) < (s i : ℝ) + 1 := hh.1.trans_lt hh'.2
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  · have h : (s i : ℝ) < (t i : ℝ) + 1 := hh'.1.trans_lt hh.2
    exact Nat.le_of_lt_succ (by exact_mod_cast h)

lemma cells_eventually (x : Fin K → ℝ) : ∀ᶠ b in atTop, ∃ s : Grid K b, x ∈ cell s := by
  have ht : Tendsto (fun b : ℕ => Real.sqrt b) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * ‖x‖)),eventually_gt_atTop 0] with b h hb
  have hp : 0 < Real.sqrt b := by positivity
  let y := fun i => x i * Real.sqrt b + (b:ℝ)/2
  have hy (i) : 0 ≤ y i ∧ y i ≤ (b:ℝ) := by
    have hh := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
    rw [Real.norm_eq_abs,abs_le] at hh
    unfold y
    constructor
    · nlinarith [Real.sq_sqrt (Nat.cast_nonneg b),mul_nonneg
        (show 0 ≤ Real.sqrt b + 2*x i by linarith) hp.le]
    · nlinarith [Real.sq_sqrt (Nat.cast_nonneg b),mul_nonneg
        (show 0 ≤ Real.sqrt b - 2*x i by linarith) hp.le]
  let s : Grid K b := fun i => ⟨⌊y i⌋₊, (Nat.floor_lt (hy i).1).mpr
    ((hy i).2.trans_lt (by push_cast; linarith))⟩
  exact ⟨s,(mem_iff hb s x).mpr fun i => ⟨Nat.floor_le (hy i).1,Nat.lt_floor_add_one (y i)⟩⟩

lemma hist_limit (p : ∀ b, Grid K b → ℝ) {g : (Fin K → ℝ) → ℝ} (hc : Continuous g)
    (hl : Tendsto (fun b => ⨆ s, |height K b * p b s - g (point s)|) atTop (𝓝 0)) (x) :
    Tendsto (fun b => hist (p b) x) atTop (𝓝 (g x)) := by
  classical
  let s (b : ℕ) : Grid K b := if h : ∃ t : Grid K b, x ∈ cell t then h.choose else fun _ => 0
  have hs : ∀ᶠ b in atTop, x ∈ cell (s b) := by
    filter_upwards [cells_eventually x] with b h
    simpa [s,h] using h.choose_spec
  have hw : Tendsto width atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hx : Tendsto (fun b => point (s b)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
    filter_upwards [hs] with b h
    apply (pi_norm_le_iff_of_nonneg (by unfold width; positivity : 0 ≤ width b)).mpr
    intro i
    have hh := h i (Set.mem_univ _)
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hh.1,hh.2]
  have he : Tendsto (fun b => hist (p b) x - g (point (s b))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [hs,eventually_gt_atTop 0] with b h hb
    rw [sub_zero, Real.norm_eq_abs,hist_cell hb _ h]
    exact le_ciSup (f := fun t => |height K b * p b t - g (point t)|)
      (Set.finite_range _).bddAbove (s b)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using he.add ((hc.tendsto x).comp hx)
end Histogram
end CVBasics.Statements.Section02
