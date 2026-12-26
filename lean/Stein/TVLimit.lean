import Stein.GridLimit

/-! # Limit of the total variation, from local approximation -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Histogram

def pm (r : MomentRule d Ξ) (ν : Measure Ξ) [IsProbabilityMeasure ν] (s : Grid K b) :=
  (r.cv (K := K) (b := b) (stdRow d) ν).tableLaw.real (countIs (asNat s))

lemma pm_sum (r : MomentRule d Ξ) (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    ∑ s : Grid K b, pm r ν s = 1 := by
  let P := Table.tableLaw K b d ν (liftRule r)
  have he (s : Grid K b) :
      pm r ν s = ∑ e ∈ univ.filter (fun e : Binary K b => indexOf e = s), P.real {e} := by
    rw [pm,count_transport,sum_measureReal_singleton]
    unfold P Table.tableLaw
    rw [measureReal_def,measureReal_def, Measure.map_apply (Table.measurable_table _)
      (Finset.finite_toSet _).measurableSet]
    congr 2
    ext ω
    simp [Table.counts_eq_tableCount, funext_iff, Fin.ext_iff, asNat,indexOf]
  simp_rw [he]
  rw [sum_fiberwise, sum_measureReal_singleton,coe_univ,probReal_univ]

def LocalApprox (K : ℕ) {d : ℕ → ℕ} (r : ∀ b, MomentRule (d b) Unit) (H : ℝ) :=
  Tendsto (fun b => ⨆ s : Grid K b,
    |height K b * pm (r b) (Measure.dirac ()) s - gaussDens (GammaH K H) (point s)|) atTop (𝓝 0)

lemma rule_nonneg (hK : 2 ≤ K) {γ : ℝ} (hγ : 0 < γ) {q : ℝ → ℝ} {ρ : Rule}
    (hρ : ρ.Valid γ q) : 0 ≤ ρ.H K γ q := by
  cases ρ with
  | fixed => exact le_rfl
  | centroid => exact zero_le_one
  | ridge l =>
    obtain ⟨hl,hx⟩ : 0 < l ∧ IsQRoot γ l (q l) := hρ
    exact div_nonneg (sub_nonneg.mpr (root_u hγ hl hx).2.le) (den_pos hK hγ hl hx).le

lemma rule_l1 {d : ℕ → ℕ} (r : ∀ b, MomentRule (d b) Unit)
    (hK : 2 ≤ K) {H : ℝ} (h₀ : 0 ≤ H) (h₁ : |H| ≤ 1) (hl : LocalApprox K r H) :
    Integrable (gaussDens (GammaH K H)) volume ∧ Tendsto
    (fun b => ∫ x, |hist (pm (K := K) (b := b) (r b) (Measure.dirac ())) x -
        gaussDens (GammaH K H) x|) atTop (𝓝 0) := by
  have hd := gamma_pos hK h₁
  have hn := dens_one (gamma_psd hK h₀ ((le_abs_self _).trans h₁)) hd
  refine ⟨?_,l1_limit _ (dens_cont _) ?_ hn (fun _ _ => measureReal_nonneg)
    (fun _ => pm_sum _ _) hl⟩
  · by_contra hi; rw [integral_undef hi] at hn; norm_num at hn
  · intro x; unfold gaussDens; positivity

theorem item2_tv_of_local (K : ℕ) (hK : 2 ≤ K) (γ : ℝ) (hγ : 0 < γ) (q : ℝ → ℝ) (ρ₀ ρ₁ : Rule)
    (hρ₀ : ρ₀.Valid γ q) (hρ₁ : ρ₁.Valid γ q) (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) (_hA5 : RatioA5 K d γ)
    (u : ∀ b, Row (d b)) (hu : ∀ b, ‖u b‖ = 1)
    (hl₀ : LocalApprox K (fun b => ρ₀.toMoment (hd b) (u b) (hu b)) (ρ₀.H K γ q))
    (hl₁ : LocalApprox K (fun b => ρ₁.toMoment (hd b) (u b) (hu b)) (ρ₁.H K γ q)) :
    let T := (1 / 2 : ℝ) * ∫ x : Fin K → ℝ, |gaussDens (GammaH K (ρ₀.H K γ q)) x -
      gaussDens (GammaH K (ρ₁.H K γ q)) x|
    Tendsto (fun b => tvN00 (ρ₀.cv K b (hd b) (u b) (hu b)).tableLaw
      (ρ₁.cv K b (hd b) (u b) (hu b)).tableLaw) atTop (𝓝 T) ∧ T < 1 := by
  intro T
  let r₀ := fun b => ρ₀.toMoment (hd b) (u b) (hu b)
  let r₁ := fun b => ρ₁.toMoment (hd b) (u b) (hu b)
  have ha := rule_l1 r₀ hK (rule_nonneg hK hγ hρ₀) (H_bounds hK hγ hρ₀) hl₀
  have hb := rule_l1 r₁ hK (rule_nonneg hK hγ hρ₁) (H_bounds hK hγ hρ₁) hl₁
  let p₀ := fun b => pm (K:=K) (b:=b) (r₀ b) (Measure.dirac ())
  let p₁ := fun b => pm (K:=K) (b:=b) (r₁ b) (Measure.dirac ())
  have ht := (grid_limit p₀ p₁ ha.1 hb.1 ha.2 hb.2).div_const 2
  have ht' : Tendsto (fun b => tvN00 (ρ₀.cv K b (hd b) (u b) (hu b)).tableLaw
      (ρ₁.cv K b (hd b) (u b) (hu b)).tableLaw) atTop (𝓝 T) := by
    unfold T
    rw [one_div, inv_mul_eq_div]
    exact ht.congr' (Eventually.of_forall fun b =>
      (grid_tv (K:=K) (b:=b) (r₀ b) (r₁ b) (Measure.dirac ()) (Measure.dirac ())).symm)
  obtain ⟨δ,hδ,he⟩ := uniform_mass K hK
  have ht'' : T ≤ 1 - δ := by
    apply le_of_tendsto ht'
    filter_upwards [he] with b h
    obtain ⟨ν,hν,h⟩ := h
    exact tvN00_le_one_sub_of_sharesMass ⟨ν,h _ (hd b) Unit (Measure.dirac ()) (r₀ b),
      h _ (hd b) Unit (Measure.dirac ()) (r₁ b),hν⟩
  exact ⟨ht', by linarith⟩
end CVBasics.Statements.Section02
