import PolyPrice.PathLower
import CVNet.DeployedMeas
/-! # The deployed model on the hard pair

The rule of the hard pair (`specC`), run once on all `K b` points, has the same closed form as its fold models: the averages over the
training points of the fold are replaced by averages over the whole sample (`all_eqC`, `ra_eq`).
Its risk is `ta = λ · (mean of the labels)` up to `O(1/H)`, and so is the average fold risk, because the mean of the labels is the average
of its fold versions. `pair_gap`: `√n E|R(f_n) - R̄| ≤ C / H`, with `C` free of the sample size `b`, on both populations.

The lengths of the deployed parameters come from the length moments `len_mom` of a cross-validation with one more fold: the model of the
last fold of `K + 1` is trained on exactly `K b` points. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

/-! ## Closed form -/
section
variable {m r d K b T : ℕ}

/-- The `w` of the deployed model: the mean of `B` over the whole sample. -/
noncomputable def Wa (x : Pt K b → Zp m r d) : Fs m r d := wS ((K : ℝ) * b) univ x
/-- The `v` of the deployed model. -/
noncomputable def Va (x : Pt K b → Zp m r d) : Fs m r d := vS ((K : ℝ) * b) univ x
/-- `λ` times the mean label of the whole sample. -/
noncomputable def ta (lam : ℝ) (x : Pt K b → Zp m r d) : ℝ := lam * pS ((K : ℝ) * b) univ x

/-- The parameters of the run on the whole sample, without the clock. -/
noncomputable def ra (x : Pt K b → Zp m r d) : ℕ → Tp m r d
  | 0 => mkT 0 0 (fun _ => 1) 0
  | t + 1 => ra x t - (if t < stp r then (1 : ℝ) else 0) • (((K : ℝ) * b)⁻¹ • ∑ a,
      ContinuousLinearMap.adjoint (rdP (x a)) (gradP (rdP (x a) (ra x t))))

lemma ra_succ (x : Pt K b → Zp m r d) (t : ℕ) : ra x (t + 1) = ra x t - (if t < stp r then (1 : ℝ) else 0) • (((K : ℝ) * b)⁻¹ • ∑ a,
    ContinuousLinearMap.adjoint (rdP (x a)) (gradP (rdP (x a) (ra x t)))) := rfl

/-- After `stp r` steps: `w = stp r · Wa`, `v = Va`, `q = 1`, `p = stp r · (mean label)`. -/
theorem ra_eq (hr : 1 ≤ r) (x : Pt K b → Zp m r d) {t : ℕ} (ht : stp r ≤ t) :
    ra x t = st ((K : ℝ) * b) univ x (stp r) 1 := by
  have h0 : ra x 0 = st ((K : ℝ) * b) univ x 0 0 := by rw [st_zero]; rfl
  have h1 : ra x 1 = st ((K : ℝ) * b) univ x 1 (0 ^ (r - 1)) := by
    rw [ra_succ, ite_eq_left (stp_pos r), h0, st_step, zero_add]
  have h2 : ra x (stp r) = st ((K : ℝ) * b) univ x (stp r) 1 := by
    by_cases hr1 : r = 1
    · have e : stp r = 1 := by simp [stp, hr1]
      have e0 : (0 : ℝ) ^ (r - 1) = 1 := by rw [show r - 1 = 0 by omega, pow_zero]
      rw [e0] at h1
      rw [e, h1]; norm_num
    · have e : stp r = 2 := by simp [stp, hr1]
      have e0 : (0 : ℝ) ^ (r - 1) = 0 := zero_pow (by omega)
      rw [e0] at h1
      rw [e, ra_succ, ite_eq_left (by omega), h1, st_step, one_pow]
      norm_num
  induction t, ht using Nat.le_induction with
  | base => exact h2
  | succ n hn ih => rw [ra_succ, ite_eq_right (by omega), zero_smul, sub_zero, ih]

lemma all_succC (hK : 2 ≤ K) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (θ₀ : Tc m r d) (t : ℕ) :
    ((specC H tau lam m r d K b T).wrun (specC H tau lam m r d K b T).allWt θ₀ x (t + 1)).1
      = ((specC H tau lam m r d K b T).wrun (specC H tau lam m r d K b T).allWt θ₀ x t).1
        - ((K : ℝ) * b)⁻¹ • ∑ a, ContinuousLinearMap.adjoint (rdC (x a)) (gradC (rdC (x a)
          ((specC H tau lam m r d K b T).wrun (specC H tau lam m r d K b T).allWt θ₀ x t).1)) := by
  have e : ∀ s, (specC H tau lam m r d K b T).allWt t s = ((K : ℝ) * b)⁻¹ :=
    fun s => GDSpec.allWt_fullBatch _ hK (fun _ _ _ => rfl) t s
  rw [Finset.smul_sum]
  simp only [GDSpec.wrun, GDSpec.stp, e]
  simp only [specC, GDSpec.psi, one_smul, zero_smul, zero_add, sub_zero]

/-- **The run on the whole sample**: the clock shows `t`, the other parameters are `ra`. -/
theorem all_eqC (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (k : Fin K) (t : ℕ) :
    ((specC H tau lam m r d K b T).wrun (specC H tau lam m r d K b T).allWt ((specC H tau lam m r d K b T).init k) x t).1
      = app (ra (fun p => (x p).1) t) t := by
  have hn : ((K : ℝ) * b) ≠ 0 := (nr_pos hK hb).ne'
  induction t with
  | zero =>
    show app (mkT 0 0 (fun _ => 1) 0) 0 = app _ ((0 : ℕ) : ℝ)
    rw [Nat.cast_zero]; rfl
  | succ t ih =>
    rw [all_succC hK, ih, ra_succ]
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = ra (fun p => (x p).1) t := ⟨_, rfl⟩
    rw [← hθ]
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_sub_left, real_inner_smul_left, sum_inner, inner_xl (app θ _), inner_xl (app _ _)]
    simp only [inner_adjC, drp_app, clk_app]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      mul_sub, inv_mul_cancel_left₀ hn]
    push_cast
    ring

/-- **The loss of the deployed model at a new point.** -/
theorem lossC_all (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (H tau lam : ℝ) (hT : stp r ≤ T) (x : Pt K b → Zc m r d T) (k : Fin K)
    (ζ : Zc m r d T) :
    (specC H tau lam m r d K b T).score ζ ((specC H tau lam m r d K b T).read ζ
        ((specC H tau lam m r d K b T).wrun (specC H tau lam m r d K b T).allWt ((specC H tau lam m r d K b T).init k) x T).1)
      = sq H (Yf tau (Wa fun p => (x p).1) (Va fun p => (x p).1) ζ.1 + ta lam fun p => (x p).1) := by
  have hc : ((stp r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (stp_pos r).ne'
  rw [all_eqC hK hb]
  show scoreC H tau lam T ζ (rdC ζ (app _ _)) = _
  rw [rdC_app, drp_app, clk_app, scoreC_last, ra_eq hr _ hT, scoreP, poly_rdP lam hc]
  rfl

/-- The mean label of the whole sample is the average of the fold means. -/
lemma ta_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (lam : ℝ) (x : Pt K b → Zp m r d) : (∑ k, tx lam k x) / (K : ℝ) = ta lam x := by
  have e : ∀ k : Fin K, tx lam k x = lam * tk k fun a => (x a).2.2.2 := fun k => by
    unfold tx pS; rw [trainPts_empty]; rfl
  have h := mean_tk hK hb fun a : Pt K b => (x a).2.2.2
  simp only [e]
  rw [← Finset.mul_sum, mul_div_assoc, div_eq_inv_mul, h]
  rfl

end

/-! ## A squashed symmetric score has mean close to its shift -/

lemma sq_mean_near {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {Y : Z → ℝ} (mY : Measurable Y)
    (oY : Mo P Y) (sym : P.map (fun ζ => -Y ζ) = P.map Y) {H : ℝ} (hH : 0 < H) (t : ℝ) :
    |∫ ζ, sq H (Y ζ + t) ∂P - t| ≤ 2 * |t| * (∫ ζ, Y ζ ^ 2 ∂P) / H ^ 2 + 2 * t ^ 2 / H := by
  have flip : ∀ {φ : ℝ → ℝ}, Measurable φ → ∫ ζ, φ (-Y ζ) ∂P = ∫ ζ, φ (Y ζ) ∂P := by
    intro φ hφ
    have h1 := integral_map (μ := P) (φ := Y) (f := φ) mY.aemeasurable hφ.aestronglyMeasurable
    have h2 := integral_map (μ := P) (φ := fun ζ => -Y ζ) (f := φ) mY.neg.aemeasurable hφ.aestronglyMeasurable
    rw [sym] at h2
    exact h2.symm.trans h1
  have zero : ∫ ζ, Y ζ ∂P = 0 := by
    have h := flip (φ := fun y => y) measurable_id
    simp only [integral_neg] at h
    linarith
  have oG : ∀ c : ℝ, Mo P fun ζ => psi H (c * Y ζ + t) := by
    intro c
    have e : (fun ζ => psi H (c * Y ζ + t)) = fun ζ => sq H (c * Y ζ + t) - (c * Y ζ + t) := rfl
    have mc : Measurable fun ζ => c * Y ζ + t := (mY.const_mul c).add_const _
    rw [e]
    exact (BM.mo ⟨(measurable_sq H).comp mc, H, fun ζ => abs_sq_le hH _⟩).sub ((oY.cmul c).add (Mo.const _))
  have g1 : Integrable (fun ζ => psi H (Y ζ + t)) P := by simpa using (oG 1).int
  have g2 : Integrable (fun ζ => psi H (-Y ζ + t)) P := by simpa using (oG (-1)).int
  have mp : Measurable fun y : ℝ => psi H (y + t) := by
    have : Measurable (psi H) := (measurable_sq H).sub measurable_id
    exact this.comp (measurable_id.add_const _)
  have e1 := flip mp
  have i4 : Integrable (fun ζ => Y ζ + t) P := oY.int.add (integrable_const _)
  have e2 : ∫ ζ, sq H (Y ζ + t) ∂P - t = (∫ ζ, (psi H (Y ζ + t) + psi H (-Y ζ + t)) ∂P) / 2 := by
    have e3 : ∫ ζ, sq H (Y ζ + t) ∂P = ∫ ζ, psi H (Y ζ + t) ∂P + t := by
      have e4 : ∀ ζ, sq H (Y ζ + t) = psi H (Y ζ + t) + (Y ζ + t) := fun ζ => by unfold psi; ring
      simp only [e4]
      rw [integral_add g1 i4, integral_add oY.int (integrable_const _), zero, integral_const, probReal_univ, one_smul, zero_add]
    rw [integral_add g1 g2, e1, e3]; ring
  have i2 : Integrable (fun ζ => 4 * |t| / H ^ 2 * Y ζ ^ 2 + 4 * t ^ 2 / H) P := ((oY.pow 2).int.const_mul _).add (integrable_const _)
  rw [e2, abs_div, abs_two, div_le_iff₀ two_pos]
  refine abs_integral_le_integral_abs.trans ((integral_mono (g1.add g2).abs i2 fun ζ => ?_).trans (le_of_eq ?_))
  · show |psi H (Y ζ + t) + psi H (-Y ζ + t)| ≤ 4 * |t| / H ^ 2 * Y ζ ^ 2 + 4 * t ^ 2 / H
    refine (abs_psi_pair_le hH _ _).trans (le_of_eq ?_); ring
  · rw [integral_add ((oY.pow 2).int.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]; ring

/-! ## One more fold: the lengths of the deployed parameters -/
section
variable {Z : Type*} [MeasurableSpace Z] {m r d K b : ℕ}

/-- Forget the last of `K + 1` blocks. -/
def dropL (x : Pt (K + 1) b → Z) : Pt K b → Z := fun a => x (a.1.castSucc, a.2)

lemma mp_dropL (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (dropL : (Pt (K + 1) b → Z) → Pt K b → Z) (sampleLaw (K + 1) b P) (sampleLaw K b P) := by
  have m1 : Measurable (dropL : (Pt (K + 1) b → Z) → Pt K b → Z) := Measurable.of_eval fun a => measurable_pi_apply _
  refine ⟨m1, ?_⟩
  unfold sampleLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply m1 (MeasurableSet.univ_pi hs)]
  have h : (dropL : (Pt (K + 1) b → Z) → Pt K b → Z) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi fun a : Pt (K + 1) b => Fin.lastCases (motive := fun _ => Set Z) Set.univ (fun k => s (k, a.2)) a.1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, dropL]
    constructor
    · rintro h ⟨k, j⟩
      induction k using Fin.lastCases with
      | last => simp
      | cast k => simpa using h (k, j)
    · rintro h ⟨k, j⟩
      simpa using h (k.castSucc, j)
  rw [h, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_castSucc]
  simp

/-- A sum over the points outside the last fold is a sum over the first `K` blocks. -/
lemma sum_last (F : Pt (K + 1) b → ℝ) :
    ∑ a ∈ univ.filter (fun a : Pt (K + 1) b => a.1 ≠ Fin.last K), F a = ∑ a : Pt K b, F (a.1.castSucc, a.2) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin K, k.castSucc ≠ Fin.last K := fun k => (Fin.castSucc_lt_last k).ne
  simp [h1]

/-- The ratio of the two normalisations: `c² = d / (K b)`. -/
noncomputable def cr0 (K b d : ℕ) : ℝ := ((K : ℝ) * b)⁻¹ / cw (K + 1) b d

lemma cr0_spec (hK : 1 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (hdn : (d : ℝ) ≤ (K : ℝ) * b) :
    ((K : ℝ) * b)⁻¹ = cr0 K b d * cw (K + 1) b d ∧ 0 ≤ cr0 K b d ∧ cr0 K b d ≤ 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : 0 < (K : ℝ) * b := by positivity
  have eL : Lr (K + 1) b = (K : ℝ) * b := by unfold Lr; push_cast; ring
  have hc : cw (K + 1) b d = (√((K : ℝ) * b))⁻¹ * (√(d : ℝ))⁻¹ := by unfold cw; rw [eL]
  have hc0 : 0 < cw (K + 1) b d := by rw [hc]; positivity
  refine ⟨(div_mul_cancel₀ _ hc0.ne').symm, div_nonneg (by positivity) hc0.le, ?_⟩
  unfold cr0
  rw [div_le_one hc0, hc, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc √((K : ℝ) * b) * √(d : ℝ) ≤ √((K : ℝ) * b) * √((K : ℝ) * b) := by gcongr
    _ = (K : ℝ) * b := Real.mul_self_sqrt hn.le

variable (hd : Bool) (kap : ℝ)

lemma Wa_drop (hc : ((K : ℝ) * b)⁻¹ = cr0 K b d * cw (K + 1) b d) (f : Fl (K + 1) b m r d) (i : Sl m r) :
    Wa (dropL (smp hd kap f)) i = fun j => cr0 K b d * wk f (Fin.last K) i j := by
  funext j
  show ((K : ℝ) * b)⁻¹ * ∑ a : Pt K b, f.1.2.1 i (a.1.castSucc, a.2) j
    = cr0 K b d * (cw (K + 1) b d * ∑ a ∈ univ.filter (fun a : Pt (K + 1) b => a.1 ≠ Fin.last K), f.1.2.1 i a j)
  rw [sum_last fun a => f.1.2.1 i a j, hc, mul_assoc]

lemma Va_drop (hc : ((K : ℝ) * b)⁻¹ = cr0 K b d * cw (K + 1) b d) (f : Fl (K + 1) b m r d) (i : Sl m r) :
    Va (dropL (smp hd kap f)) i = fun j => cr0 K b d ^ r * vk f (Fin.last K) i j := by
  funext j
  have hr : 1 ≤ r := by have := i.2.2; omega
  show ((K : ℝ) * b)⁻¹ * ∑ a : Pt K b, f.2.1 i.1 (a.1.castSucc, a.2) * (∏ s' ∈ univ.erase i.2,
      dot (f.1.1 (i.1, s') (a.1.castSucc, a.2)) (Wa (dropL (smp hd kap f)) (i.1, s'))) * f.1.1 i (a.1.castSucc, a.2) j
    = cr0 K b d ^ r * (cw (K + 1) b d * ∑ a ∈ univ.filter (fun a : Pt (K + 1) b => a.1 ≠ Fin.last K),
      f.2.1 i.1 a * (∏ s' ∈ univ.erase i.2, yy f i.1 s' (Fin.last K) a) * f.1.1 (i.1, i.2) a j)
  rw [sum_last fun a => f.2.1 i.1 a * (∏ s' ∈ univ.erase i.2, yy f i.1 s' (Fin.last K) a) * f.1.1 (i.1, i.2) a j]
  have e : ∀ a : Pt K b, ∏ s' ∈ univ.erase i.2, dot (f.1.1 (i.1, s') (a.1.castSucc, a.2)) (Wa (dropL (smp hd kap f)) (i.1, s'))
      = cr0 K b d ^ (r - 1) * ∏ s' ∈ univ.erase i.2, yy f i.1 s' (Fin.last K) (a.1.castSucc, a.2) := by
    intro a
    have e1 : ∀ s', dot (f.1.1 (i.1, s') (a.1.castSucc, a.2)) (Wa (dropL (smp hd kap f)) (i.1, s'))
        = cr0 K b d * yy f i.1 s' (Fin.last K) (a.1.castSucc, a.2) := fun s' => by
      rw [Wa_drop hd kap hc, dot_smul_right, dot_comm]; rfl
    simp only [e1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [e]
  have e2 : ∀ a : Pt K b, f.2.1 i.1 (a.1.castSucc, a.2) * (cr0 K b d ^ (r - 1) * ∏ s' ∈ univ.erase i.2,
      yy f i.1 s' (Fin.last K) (a.1.castSucc, a.2)) * f.1.1 i (a.1.castSucc, a.2) j
      = cr0 K b d ^ (r - 1) * (f.2.1 i.1 (a.1.castSucc, a.2) * (∏ s' ∈ univ.erase i.2,
      yy f i.1 s' (Fin.last K) (a.1.castSucc, a.2)) * f.1.1 (i.1, i.2) (a.1.castSucc, a.2) j) := fun a => by
    show _ = cr0 K b d ^ (r - 1) * (_ * f.1.1 i (a.1.castSucc, a.2) j)
    ring
  simp only [e2]
  rw [← Finset.mul_sum, hc]
  have e3 : cr0 K b d ^ r = cr0 K b d ^ (r - 1) * cr0 K b d := by rw [← pow_succ]; congr 1; omega
  rw [e3]; ring

end

end PolyPrice.Train
