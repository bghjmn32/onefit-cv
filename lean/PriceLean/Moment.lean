import PriceLean.RidgeRef
/-! # Polynomials in Gaussian coordinates: integrability, Stein's identity, moments -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Integrable to every order. -/
def AllLp {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : Measure Ω) : Prop := ∀ p : ℝ≥0, MemLp f p μ

namespace AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

lemma const [IsFiniteMeasure μ] (c : ℝ) : AllLp (fun _ : Ω => c) μ := fun _ => memLp_const c
lemma add (hf : AllLp f μ) (hg : AllLp g μ) : AllLp (fun x => f x + g x) μ := fun p => (hf p).add (hg p)
lemma neg (hf : AllLp f μ) : AllLp (fun x => -f x) μ := fun p => (hf p).neg
lemma const_mul (c : ℝ) (hf : AllLp f μ) : AllLp (fun x => c * f x) μ := fun p => (hf p).const_mul c
lemma mul (hf : AllLp f μ) (hg : AllLp g μ) : AllLp (fun x => f x * g x) μ := fun p => by
  have h1 := hf (2 * p)
  have h2 := hg (2 * p)
  have : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := ⟨by
    push_cast
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul, ENNReal.inv_two_add_inv_two,
      one_mul]⟩
  exact h1.mul h2
lemma pow [IsFiniteMeasure μ] (hf : AllLp f μ) (n : ℕ) : AllLp (fun x => f x ^ n) μ := by
  induction n with
  | zero => simpa using const (μ := μ) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf
lemma sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i ∈ s, AllLp (f i) μ) :
    AllLp (fun x => ∑ i ∈ s, f i x) μ := fun p => memLp_finsetSum _ fun i hi => h i hi p
lemma integrable (hf : AllLp f μ) : Integrable f μ := memLp_one_iff_integrable.1 (by simpa using hf 1)
lemma two (hf : AllLp f μ) : MemLp f 2 μ := by simpa using hf 2
lemma comp {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {g : Ω → Ω'} {f : Ω' → ℝ} (hf : AllLp f ν)
    (hg : MeasurePreserving g μ ν) : AllLp (fun x => f (g x)) μ := fun p => (hf p).comp_measurePreserving hg

end AllLp

lemma allLp_id : AllLp (fun x : ℝ => x) (gaussianReal 0 1) := fun p => memLp_id_gaussianReal p

lemma allLp_coord {ι : Type*} [Fintype ι] (i : ι) : AllLp (fun h : ι → ℝ => h i) (stdG ι) :=
  allLp_id.comp (stdG_eval i)

lemma hasDerivAt_pdf (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have e : gaussianPDFReal 0 1 = fun x => (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := rfl
  rw [e]
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have h := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine HasDerivAt.congr_deriv h ?_
    show -(((2 : ℕ) : ℝ) * (x - 0) ^ (2 - 1) * 1) / (2 * ((1 : ℝ≥0) : ℝ)) = -x
    rw [NNReal.coe_one]; push_cast; ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹
  convert h2 using 1
  ring

lemma integrable_pdf {g : ℝ → ℝ} (h : Integrable g (gaussianReal 0 1)) :
    Integrable fun x => gaussianPDFReal 0 1 x * g x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h

lemma stein_one {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hf : Integrable f (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1)) (hx : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := gaussianPDFReal 0 1) (u' := f')
    (v' := fun x => -x * gaussianPDFReal 0 1 x) (fun x _ => hd x) (fun x _ => hasDerivAt_pdf x)
    ((integrable_pdf hx).neg.congr (ae_of_all _ fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    ((integrable_pdf hf').congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((integrable_pdf hf).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x) = -∫ x, f x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  rw [e1, h, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

section Coord
variable {K b : ℕ}

theorem stein_coord (p : Pt K b) {F F' : (Pt K b → ℝ) → ℝ} (hF : AllLp F (stdG (Pt K b)))
    (hF' : AllLp F' (stdG (Pt K b)))
    (hd : ∀ h t, HasDerivAt (fun t => F (Function.update h p t)) (F' (Function.update h p t)) t) :
    ∫ h, h p * F h ∂stdG (Pt K b) = ∫ h, F' h ∂stdG (Pt K b) := by
  have mp : MeasurePreserving (fun q : (Pt K b → ℝ) × ℝ => Function.update q.1 p q.2)
    ((stdG (Pt K b)).prod (gaussianReal 0 1)) (stdG (Pt K b)) := update_mp (gaussianReal 0 1) p
  have tr : ∀ {G : (Pt K b → ℝ) → ℝ}, Integrable G (stdG (Pt K b)) → ∫ h, G h ∂stdG (Pt K b)
      = ∫ h, ∫ t, G (Function.update h p t) ∂gaussianReal 0 1 ∂stdG (Pt K b) ∧
      ∀ᵐ h ∂stdG (Pt K b), Integrable (fun t => G (Function.update h p t)) (gaussianReal 0 1) := by
    intro G hG
    have hG' : AEStronglyMeasurable G (((stdG (Pt K b)).prod (gaussianReal 0 1)).map
        fun q => Function.update q.1 p q.2) := by rw [mp.map_eq]; exact hG.aestronglyMeasurable
    have e : ∫ h, G h ∂stdG (Pt K b) = ∫ q, G (Function.update q.1 p q.2) ∂((stdG (Pt K b)).prod (gaussianReal 0 1)) := by
      rw [← integral_map mp.measurable.aemeasurable hG', mp.map_eq]
    have i2 : Integrable (fun q : (Pt K b → ℝ) × ℝ => G (Function.update q.1 p q.2))
        ((stdG (Pt K b)).prod (gaussianReal 0 1)) := (mp.integrable_comp hG.aestronglyMeasurable).2 hG
    exact ⟨by rw [e, integral_prod _ i2], i2.prod_right_ae⟩
  have h1 := tr ((allLp_coord p).mul hF).integrable
  have h2 := tr hF'.integrable
  have h3 := tr hF.integrable
  rw [h1.1, h2.1]
  refine integral_congr_ae ?_
  filter_upwards [h1.2, h2.2, h3.2] with h i1 i2 i3
  simp only [Function.update_self] at i1 ⊢
  exact stein_one (hd h) i3 i2 i1

end Coord

/-- The `j`-th moment of a standard normal. -/
noncomputable def gM (j : ℕ) : ℝ := ∫ x, x ^ j ∂gaussianReal 0 1

lemma gM_zero : gM 0 = 1 := by simp [gM]
lemma gM_one : gM 1 = 0 := by simp [gM]
lemma gM_add_two (j : ℕ) : gM (j + 2) = (j + 1) * gM j := by
  unfold gM
  have h := stein_one (f := fun x => x ^ (j + 1)) (f' := fun x => (j + 1 : ℝ) * x ^ j)
    (fun x => by simpa using hasDerivAt_pow (j + 1) x) (allLp_id.pow _).integrable
    ((allLp_id.pow _).const_mul _).integrable (allLp_id.mul (allLp_id.pow _)).integrable
  rw [integral_const_mul] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

lemma gM_even_pos (i : ℕ) : 0 < gM (2 * i) := by
  induction i with
  | zero => rw [mul_zero, gM_zero]; exact one_pos
  | succ i ih => rw [show 2 * (i + 1) = 2 * i + 2 by ring, gM_add_two]; positivity

/-- Mixed moment `E[x^k (r x + √(1-r²) y)^l]` of independent standard normals `x, y`. -/
noncomputable def jm (r : ℝ) (k l : ℕ) : ℝ :=
  ∫ q : ℝ × ℝ, q.1 ^ k * (r * q.1 + √(1 - r ^ 2) * q.2) ^ l ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

theorem jm_eq (r : ℝ) (k l : ℕ) :
    jm r k l = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * r ^ i * √(1 - r ^ 2) ^ (l - i) * gM (k + i) * gM (l - i) := by
  unfold jm
  have e : ∀ q : ℝ × ℝ, q.1 ^ k * (r * q.1 + √(1 - r ^ 2) * q.2) ^ l
      = ∑ i ∈ Finset.range (l + 1), ((l.choose i : ℝ) * r ^ i * √(1 - r ^ 2) ^ (l - i)) * (q.1 ^ (k + i) * q.2 ^ (l - i)) := by
    intro q
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, pow_add]; ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (((allLp_id.pow (k + i)).integrable.mul_prod
    (allLp_id.pow (l - i)).integrable).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ (k + i)) (fun x : ℝ => x ^ (l - i))]
  unfold gM; ring

lemma unit_mp (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun (γ : ι → Unit → ℝ) i => γ i ()) (gaussCoord ι Unit) (stdG ι) :=
  measurePreserving_pi (fun _ : ι => stdG Unit) (fun _ => gaussianReal 0 1) fun _ => stdG_eval ()

lemma measurable_lins {ι κ τ : Type*} [Fintype ι] [Fintype κ] (w : τ → ι → κ → ℝ) :
    Measurable fun (γ : ι → κ → ℝ) t => lin (w t) γ := Measurable.of_eval fun _t => measurable_lin _

theorem pair_moment {ι : Type*} [Fintype ι] {c d : ι → ℝ} {r : ℝ} (hc : ∑ i, c i * c i = 1) (hd : ∑ i, d i * d i = 1)
    (hcd : ∑ i, c i * d i = r) (k l : ℕ) :
    ∫ h, (∑ i, c i * h i) ^ k * (∑ i, d i * h i) ^ l ∂stdG ι = jm r k l := by
  have r1 : r ^ 2 ≤ 1 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c d
    simp only [pow_two] at this
    rw [hc, hd, hcd] at this
    nlinarith
  have hs : √(1 - r ^ 2) * √(1 - r ^ 2) = 1 - r ^ 2 := Real.mul_self_sqrt (by linarith)
  let u : Fin 2 → ι → Unit → ℝ := ![fun i _ => c i, fun i _ => d i]
  let v : Fin 2 → Fin 2 → Unit → ℝ := ![fun i _ => ![1, 0] i, fun i _ => ![r, √(1 - r ^ 2)] i]
  have hg : ∀ s t, ip (u s) (u t) = ip (v s) (v t) := by
    intro s t
    have hdc : ∑ i, d i * c i = r := by rw [← hcd]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    fin_cases s <;> fin_cases t <;>
      simp [u, v, ip, hcd, hdc, Fin.sum_univ_two, ← pow_two]
    · simp only [pow_two]; exact hc
    · simp only [pow_two] at hs ⊢; rw [hd, hs]; ring
  have key := map_lin_eq_of_ip_eq u v hg
  have mf : Measurable fun x : Fin 2 → ℝ => x 0 ^ k * x 1 ^ l := by fun_prop
  have e1 : ∫ h, (∑ i, c i * h i) ^ k * (∑ i, d i * h i) ^ l ∂stdG ι
      = ∫ x, x 0 ^ k * x 1 ^ l ∂((gaussCoord ι Unit).map fun γ t => lin (u t) γ) := by
    rw [integral_map (measurable_lins u).aemeasurable mf.aestronglyMeasurable, ← (unit_mp ι).map_eq,
      integral_map (unit_mp ι).measurable.aemeasurable (by fun_prop)]
    simp [u, lin]
  have e2 : jm r k l = ∫ x, x 0 ^ k * x 1 ^ l ∂((gaussCoord (Fin 2) Unit).map fun γ t => lin (v t) γ) := by
    have m2 : MeasurePreserving (fun x : Fin 2 → ℝ => (x 0, x 1)) (stdG (Fin 2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      measurePreserving_finTwoArrow (gaussianReal 0 1)
    rw [integral_map (measurable_lins v).aemeasurable mf.aestronglyMeasurable]
    unfold jm
    rw [← (m2.comp (unit_mp (Fin 2))).map_eq, integral_map (m2.comp (unit_mp (Fin 2))).measurable.aemeasurable (by fun_prop)]
    simp [v, lin, Fin.sum_univ_two]
  rw [e1, e2, key]

end PriceOfTable
