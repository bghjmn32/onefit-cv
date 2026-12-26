import Secret.ReadSq
import Secret.Basic
import CVNet.Nondeg.GaussianFeatures
import PriceLean.Moment
import PriceLean.Held
/-! # Moments of the read-out, with constants free of the fold size

The two pointwise bounds of `Secret.ReadSq` are combined with the even moments of one Gaussian
coordinate and with the moments of the operator norm of a Gaussian data matrix. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw stackNorm feat_op)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot measurable_dot₂)
open PriceOfTable (AllLp gM)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- Integrals of a composition with a measure-preserving map. -/
theorem mp_int {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {g : A → B} (m : MeasurePreserving g μ ν)
    {F : B → ℝ} (hF : Integrable F ν) : Integrable (fun a => F (g a)) μ ∧ ∫ a, F (g a) ∂μ = ∫ y, F y ∂ν := by
  refine ⟨m.integrable_comp_of_integrable hF, ?_⟩
  have h : AEStronglyMeasurable F (μ.map g) := by rw [m.map_eq]; exact hF.aestronglyMeasurable
  rw [← integral_map m.measurable.aemeasurable h, m.map_eq]

/-! ### One Gaussian coordinate -/

/-- Even moments of a linear form of standard normals. -/
theorem dot_moment (w : Fin d → ℝ) (q : ℕ) : Integrable (fun g => (dot w g ^ 2) ^ q) (gs (Fin d)) ∧
    ∫ g, (dot w g ^ 2) ^ q ∂gs (Fin d) = dot w w ^ q * gM (2 * q) := by
  have hs : √(dot w w) ^ 2 = dot w w := Real.sq_sqrt (dot_self_nonneg w)
  have h1 : (gs (Fin d)).map (dot w) = (gaussianReal 0 1).map fun t => √(dot w w) * t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    refine (NetPrice.map_dot_one w).trans ?_
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (dot_self_nonneg w)]
    exact hs.symm
  have mf : Measurable fun t : ℝ => (t ^ 2) ^ q := by fun_prop
  have e : ∀ t : ℝ, ((√(dot w w) * t) ^ 2) ^ q = dot w w ^ q * t ^ (2 * q) := fun t => by
    rw [mul_pow, hs, mul_pow, pow_mul]
  have i0 : Integrable (fun t : ℝ => dot w w ^ q * t ^ (2 * q)) (gaussianReal 0 1) := ((PriceOfTable.allLp_id.pow (2 * q)).const_mul _).integrable
  refine ⟨?_, ?_⟩
  · have h2 : Integrable (fun t : ℝ => (t ^ 2) ^ q) ((gs (Fin d)).map (dot w)) := by
      rw [h1, integrable_map_measure mf.aestronglyMeasurable (by fun_prop)]
      simp only [Function.comp_def, e]
      exact i0
    exact (integrable_map_measure mf.aestronglyMeasurable (measurable_dot w).aemeasurable).1 h2
  · have h2 : ∫ g, (dot w g ^ 2) ^ q ∂gs (Fin d) = ∫ t, (t ^ 2) ^ q ∂(gs (Fin d)).map (dot w) :=
      (integral_map (measurable_dot w).aemeasurable mf.aestronglyMeasurable).symm
    rw [h2, h1, integral_map (by fun_prop) mf.aestronglyMeasurable]
    simp only [e]
    rw [integral_const_mul]
    rfl

/-! ### The operator norm of a Gaussian data matrix -/

theorem measurable_emb : Measurable (emb (d := d)) := by
  unfold emb
  exact (WithLp.measurable_toLp 2 _).prodMk measurable_const

/-- Law of a standard normal vector as a sample of the library's data type. -/
noncomputable def gP (d : ℕ) : Measure (CVNet.Smp d) := (gs (Fin d)).map emb

instance : IsProbabilityMeasure (gP d) := (Measure.isProbabilityMeasure_map_iff measurable_emb.aemeasurable).2 inferInstance

theorem gP_subG : CVNet.SubG 2 (gP d) := by
  intro u hu
  have m : Measurable fun z : CVNet.Smp d => ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / 2 ^ 2)) := by fun_prop
  have e : ∀ g : Fin d → ℝ, (inner ℝ (emb g).1 u : ℝ) = dot (fun i => u i) g := fun g => inner_emb g fun i => u i
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (t ^ 2 / 2 ^ 2)) := by fun_prop
  have h3 := lintegral_map (μ := gs (Fin d)) hf (measurable_dot fun i => u i)
  have hv : dot (fun i => u i) (fun i => u i) ≤ 1 := by
    rw [← norm_toLp_sq]; exact pow_le_one₀ (norm_nonneg _) hu
  unfold gP
  rw [lintegral_map m measurable_emb]
  simp only [e]
  rw [← h3, NetPrice.map_dot_one, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact CVNet.nd_lintegral_exp_sq_gaussian _ (by rw [Real.coe_toNNReal _ (dot_self_nonneg _)]; exact hv)

theorem mp_emb1 : MeasurePreserving (fun (ξ : Pt K b → Raw d) p => emb (ξ p).1) (sampleLaw K b (pop 0)) (sampleLaw K b (gP d)) :=
  measurePreserving_pi _ _ fun _ => (⟨measurable_emb, rfl⟩ : MeasurePreserving emb (gs (Fin d)) (gP d)).comp
    (measurePreserving_fst (μ := gs (Fin d)) (ν := gs (Fin d)))

theorem mp_emb2 : MeasurePreserving (fun (ξ : Pt K b → Raw d) p => emb (ξ p).2) (sampleLaw K b (pop 0)) (sampleLaw K b (gP d)) :=
  measurePreserving_pi _ _ fun _ => (⟨measurable_emb, rfl⟩ : MeasurePreserving emb (gs (Fin d)) (gP d)).comp
    (measurePreserving_snd (μ := gs (Fin d)) (ν := gs (Fin d)))

/-- Constant in the moments of the operator norm. -/
noncomputable def cOp (κ q : ℕ) : ℝ := 16 ^ q * (2 ^ q * (1 + q.factorial) * (2 * κ + 1) ^ q)

theorem op_moment {κ : ℕ} (hκ : 1 ≤ κ) (q : ℕ) (hn : 1 ≤ (K : ℝ) * b) (hd : (d : ℝ) ≤ κ * ((K : ℝ) * b)) :
    Integrable (fun x : Pt K b → CVNet.Smp d => (feat_op x ^ 2) ^ q) (sampleLaw K b (gP d)) ∧
      ∫ x : Pt K b → CVNet.Smp d, (feat_op x ^ 2) ^ q ∂sampleLaw K b (gP d) ≤ cOp κ q * (√((K : ℝ) * b) ^ 2) ^ q := by
  obtain ⟨hi, hle⟩ := CVNet.feat_op_moment (K := K) (b := b) (C₀ := κ) (by exact_mod_cast hκ) q (gP_subG (d := d)) hn hd
  have e : ∀ x : Pt K b → CVNet.Smp d, (feat_op x ^ 2) ^ q = 16 ^ q * (feat_op x ^ 2 / (4 * 2 ^ 2)) ^ q := fun x => by
    rw [← mul_pow]; congr 1; ring
  simp only [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Real.sq_sqrt (by linarith)]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_)
  unfold cOp
  rw [mul_pow (2 * (κ : ℝ) + 1)]
  ring

/-! ### From second-power bounds to all moments -/

theorem add_pow_le_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) : (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have h1 : 0 ≤ x ^ q := pow_nonneg hx q
  have h2 : 0 ≤ y ^ q := pow_nonneg hy q
  rcases le_total x y with h | h
  · refine (pow_le_pow_left₀ (by positivity) (show x + y ≤ 2 * y by linarith) q).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · refine (pow_le_pow_left₀ (by positivity) (show x + y ≤ 2 * x by linarith) q).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- If `X²` is at most a constant times `r²` plus three variables whose `q`-th moments are of
order `r^{2q}`, then the `q`-th moment of `X` is of order `r^q`. -/
theorem pow_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X U1 U2 U3 : Ω → ℝ} (mX : Measurable X)
    (h1 : ∀ ω, 0 ≤ U1 ω) (h2 : ∀ ω, 0 ≤ U2 ω) (h3 : ∀ ω, 0 ≤ U3 ω) (_h0 : ∀ ω, 0 ≤ X ω) {A r M : ℝ} (hA : 1 ≤ A) (hr : 0 ≤ r) (q : ℕ)
    (hle : ∀ ω, X ω ^ 2 ≤ A * (r ^ 2 + U1 ω + U2 ω) + U3 ω)
    (m1 : Integrable (fun ω => U1 ω ^ q) μ ∧ ∫ ω, U1 ω ^ q ∂μ ≤ M * (r ^ 2) ^ q)
    (m2 : Integrable (fun ω => U2 ω ^ q) μ ∧ ∫ ω, U2 ω ^ q ∂μ ≤ M * (r ^ 2) ^ q)
    (m3 : Integrable (fun ω => U3 ω ^ q) μ ∧ ∫ ω, U3 ω ^ q ∂μ ≤ M * (r ^ 2) ^ q) :
    Integrable (fun ω => X ω ^ q) μ ∧ ∫ ω, X ω ^ q ∂μ ≤ √((4 * A) ^ q * (1 + 3 * M)) * r ^ q := by
  have hA0 : 0 ≤ A := by linarith
  have hr2 : 0 ≤ (r ^ 2) ^ q := by positivity
  have hp : ∀ ω, (X ω ^ q) ^ 2 ≤ (4 * A) ^ q * ((r ^ 2) ^ q + U1 ω ^ q + (U2 ω ^ q + U3 ω ^ q)) := fun ω => by
    have u1 := h1 ω
    have u2 := h2 ω
    have u3 := h3 ω
    have e1 : X ω ^ 2 ≤ A * ((r ^ 2 + U1 ω) + (U2 ω + U3 ω)) := by nlinarith [hle ω]
    calc (X ω ^ q) ^ 2 = (X ω ^ 2) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (A * ((r ^ 2 + U1 ω) + (U2 ω + U3 ω))) ^ q := pow_le_pow_left₀ (sq_nonneg _) e1 q
      _ = A ^ q * ((r ^ 2 + U1 ω) + (U2 ω + U3 ω)) ^ q := mul_pow _ _ _
      _ ≤ A ^ q * (2 ^ q * (2 ^ q * ((r ^ 2) ^ q + U1 ω ^ q) + 2 ^ q * (U2 ω ^ q + U3 ω ^ q))) := by
          refine mul_le_mul_of_nonneg_left ((add_pow_le_two (by positivity) (by positivity) q).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add (add_pow_le_two (sq_nonneg _) u1 q) (add_pow_le_two u2 u3 q)) (by positivity)
      _ = (4 * A) ^ q * ((r ^ 2) ^ q + U1 ω ^ q + (U2 ω ^ q + U3 ω ^ q)) := by
          rw [show (4 : ℝ) * A = 2 * 2 * A by ring, mul_pow, mul_pow]; ring
  have j1 : Integrable (fun ω => (r ^ 2) ^ q + U1 ω ^ q) μ := (integrable_const _).add m1.1
  have j2 : Integrable (fun ω => U2 ω ^ q + U3 ω ^ q) μ := m2.1.add m3.1
  have iR : Integrable (fun ω => (4 * A) ^ q * ((r ^ 2) ^ q + U1 ω ^ q + (U2 ω ^ q + U3 ω ^ q))) μ := (j1.add j2).const_mul _
  have mq : Measurable fun ω => X ω ^ q := mX.pow_const q
  have i2 : Integrable (fun ω => (X ω ^ q) ^ 2) μ := by
    refine iR.mono' (mq.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp ω
  have l2 : MemLp (fun ω => X ω ^ q) 2 μ := (memLp_two_iff_integrable_sq mq.aestronglyMeasurable).2 i2
  refine ⟨l2.integrable one_le_two, ?_⟩
  have b2 : ∫ ω, (X ω ^ q) ^ 2 ∂μ ≤ (4 * A) ^ q * (1 + 3 * M) * (r ^ q) ^ 2 := by
    refine (integral_mono i2 iR hp).trans ?_
    rw [integral_const_mul, integral_add j1 j2, integral_add (integrable_const _) m1.1, integral_add m2.1 m3.1, integral_const,
      probReal_univ, one_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : (r ^ q) ^ 2 = (r ^ 2) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]; linarith [m1.2, m2.2, m3.2]
  have b1 : (∫ ω, X ω ^ q ∂μ) ^ 2 ≤ (4 * A) ^ q * (1 + 3 * M) * (r ^ q) ^ 2 := (PriceOfTable.sq_integral_le l2).trans b2
  have hq : 0 ≤ r ^ q := pow_nonneg hr q
  refine (Real.le_sqrt_of_sq_le b1).trans (le_of_eq ?_)
  rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq, mul_comm]

/-! ### The block -/

/-- Common moment constant. -/
noncomputable def cMo (κ : ℕ) (B : ℝ) (q : ℕ) : ℝ := (1 + B ^ 2) ^ q * (gM (2 * q) + cOp κ q)

theorem cMo_ge {κ : ℕ} {B : ℝ} {q : ℕ} {s c : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 + B ^ 2) (hc0 : 0 ≤ c) (hc : c ≤ gM (2 * q) + cOp κ q) :
    s ^ q * c ≤ cMo κ B q :=
  mul_le_mul (pow_le_pow_left₀ hs hs1 q) hc hc0 (by positivity)

/-- **Moments of the read-out.** -/
theorem readMomentBlock : ReadMomentBlock := by
  intro K κ hK hκ B
  have hg : ∀ q, 0 ≤ gM (2 * q) := fun q => (PriceOfTable.gM_even_pos q).le
  have hc : ∀ q, 0 ≤ cOp κ q := fun q => by unfold cOp; positivity
  have hB : 0 ≤ B ^ 2 := sq_nonneg B
  refine ⟨fun q => √((4 * (2 + 2 * B ^ 2)) ^ q * (1 + 3 * cMo κ B q)), fun b hb h hh q => ⟨fun ϑ => ?_, ?_⟩⟩
  · -- one example, one direction
    have mz : Measurable fun z : Raw (dim K b κ) => ((fun j => meanOf h.2 j + z.1 j, z.2) : Raw (dim K b κ)) := by fun_prop
    have mr : Measurable fun z : Raw (dim K b κ) => ‖readC h.1 z ϑ‖ := (measurable_readC h.1 ϑ).norm
    have mr1 : Measurable fun z : Raw (dim K b κ) => ‖readC h.1 ((fun j => meanOf h.2 j + z.1 j, z.2) : Raw (dim K b κ)) ϑ‖ := mr.comp mz
    have hp := norm_par_sq ϑ
    have ha := dot_self_nonneg (fstP ϑ)
    have hw := dot_self_nonneg (sndP ϑ)
    have key : ∀ (v : Fin (dim K b κ) → ℝ) {s : ℝ}, 0 ≤ s → s ≤ 1 + B ^ 2 → dot v v ≤ s * ‖ϑ‖ ^ 2 →
        dot v v ^ q * gM (2 * q) ≤ cMo κ B q * (‖ϑ‖ ^ 2) ^ q := fun v s h1 h2 h3 => by
      have h4 := pow_le_pow_left₀ (dot_self_nonneg v) h3 q
      rw [mul_pow] at h4
      calc dot v v ^ q * gM (2 * q) ≤ s ^ q * (‖ϑ‖ ^ 2) ^ q * gM (2 * q) := mul_le_mul_of_nonneg_right h4 (hg q)
        _ = s ^ q * gM (2 * q) * (‖ϑ‖ ^ 2) ^ q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (cMo_ge h1 h2 (hg q) (by linarith [hc q])) (by positivity)
    have f1 : ∀ v : Fin (dim K b κ) → ℝ, Integrable (fun z : Raw (dim K b κ) => (dot v z.1 ^ 2) ^ q) (pop 0) ∧
        ∫ z : Raw (dim K b κ), (dot v z.1 ^ 2) ^ q ∂pop 0 = dot v v ^ q * gM (2 * q) := fun v => by
      have h1 := mp_int (measurePreserving_fst (μ := gs (Fin (dim K b κ))) (ν := gs (Fin (dim K b κ)))) (dot_moment v q).1
      exact ⟨h1.1, h1.2.trans (dot_moment v q).2⟩
    have f2 : ∀ v : Fin (dim K b κ) → ℝ, Integrable (fun z : Raw (dim K b κ) => (dot v z.2 ^ 2) ^ q) (pop 0) ∧
        ∫ z : Raw (dim K b κ), (dot v z.2 ^ 2) ^ q ∂pop 0 = dot v v ^ q * gM (2 * q) := fun v => by
      have h1 := mp_int (measurePreserving_snd (μ := gs (Fin (dim K b κ))) (ν := gs (Fin (dim K b κ)))) (dot_moment v q).1
      exact ⟨h1.1, h1.2.trans (dot_moment v q).2⟩
    have P := pow_moment (μ := pop (0 : Fin (dim K b κ) → ℝ)) mr1 (fun z => sq_nonneg (dot (fstP ϑ) z.1)) (fun z => sq_nonneg (dot (sndP ϑ) z.1))
      (fun z => sq_nonneg (dot (hvec h.1 (fstP ϑ)) z.2)) (fun z => norm_nonneg _) (A := 2 + 2 * B ^ 2) (r := ‖ϑ‖) (M := cMo κ B q) (by linarith)
      (norm_nonneg ϑ) q (fun z => read_sq_le hh z ϑ)
      ⟨(f1 _).1, (f1 _).2.le.trans (key _ zero_le_one (by linarith) (by linarith))⟩
      ⟨(f1 _).1, (f1 _).2.le.trans (key _ zero_le_one (by linarith) (by linarith))⟩
      ⟨(f2 _).1, (f2 _).2.le.trans (key _ hB (by linarith) ((hvec_le hh _).trans (mul_le_mul_of_nonneg_left (by linarith) hB)))⟩
    rw [pop_eq_map (meanOf h.2)]
    exact ⟨(integrable_map_measure (mr.pow_const q).aestronglyMeasurable mz.aemeasurable).2 P.1,
      (integral_map mz.aemeasurable (mr.pow_const q).aestronglyMeasurable).le.trans P.2⟩
  · -- the whole sample
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have hn : 1 ≤ (K : ℝ) * b := by nlinarith
    have hd : ((dim K b κ : ℕ) : ℝ) ≤ κ * ((K : ℝ) * b) := by
      unfold dim
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (Nat.cast_nonneg _)
    have mr : Measurable fun x : Pt K b → Raw (dim K b κ) => stackNorm (readC h.1) x :=
      CVNet.feat_measurable_stackNorm _ fun ϑ => (measurable_readC h.1 ϑ).norm
    have mz : Measurable fun ξ : Pt K b → Raw (dim K b κ) => shift h.2 ξ := measurable_shift.comp (measurable_const.prodMk measurable_id)
    have hO := op_moment (K := K) (b := b) (d := dim K b κ) hκ q hn hd
    have m1 := mp_int (mp_emb1 (K := K) (b := b) (d := dim K b κ)) hO.1
    have m2 := mp_int (mp_emb2 (K := K) (b := b) (d := dim K b κ)) hO.1
    have g1 : Integrable (fun ξ : Pt K b → Raw (dim K b κ) => (feat_op (fun p => emb (ξ p).1) ^ 2) ^ q) (sampleLaw K b (pop 0)) ∧
        ∫ ξ : Pt K b → Raw (dim K b κ), (feat_op (fun p => emb (ξ p).1) ^ 2) ^ q ∂sampleLaw K b (pop 0) ≤ cOp κ q * (√((K : ℝ) * b) ^ 2) ^ q :=
      ⟨m1.1, m1.2.le.trans hO.2⟩
    have g2 : Integrable (fun ξ : Pt K b → Raw (dim K b κ) => (feat_op (fun p => emb (ξ p).2) ^ 2) ^ q) (sampleLaw K b (pop 0)) ∧
        ∫ ξ : Pt K b → Raw (dim K b κ), (feat_op (fun p => emb (ξ p).2) ^ 2) ^ q ∂sampleLaw K b (pop 0) ≤ cOp κ q * (√((K : ℝ) * b) ^ 2) ^ q :=
      ⟨m2.1, m2.2.le.trans hO.2⟩
    have hr2 : 0 ≤ (√((K : ℝ) * b) ^ 2) ^ q := by positivity
    have k1 : cOp κ q ≤ cMo κ B q := by
      have := cMo_ge (κ := κ) (B := B) (q := q) zero_le_one (by linarith) (hc q) (by linarith [hg q])
      simpa using this
    have k3 : (B ^ 2) ^ q * cOp κ q ≤ cMo κ B q := cMo_ge hB (by linarith) (hc q) (by linarith [hg q])
    have P := pow_moment (μ := sampleLaw K b (pop (0 : Fin (dim K b κ) → ℝ))) (mr.comp mz) (fun ξ => sq_nonneg (feat_op fun p => emb (ξ p).1))
      (fun ξ => sq_nonneg (feat_op fun p => emb (ξ p).1)) (fun ξ => mul_nonneg hB (sq_nonneg (feat_op fun p => emb (ξ p).2)))
      (fun ξ => CVNet.stackNorm_nonneg _ _) (A := 2 + 2 * B ^ 2) (r := √((K : ℝ) * b)) (M := cMo κ B q) (by linarith)
      (Real.sqrt_nonneg _) q (fun ξ => stack_sq_le hh ξ)
      ⟨g1.1, g1.2.trans (mul_le_mul_of_nonneg_right k1 hr2)⟩ ⟨g1.1, g1.2.trans (mul_le_mul_of_nonneg_right k1 hr2)⟩
      ⟨by simp only [mul_pow (B ^ 2)]; exact g2.1.const_mul _, by
        simp only [mul_pow (B ^ 2)]
        rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left g2.2 (by positivity)).trans ?_
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k3 hr2⟩
    rw [sampleLaw_eq_map]
    exact ⟨(integrable_map_measure (mr.pow_const q).aestronglyMeasurable mz.aemeasurable).2 P.1,
      (integral_map mz.aemeasurable (mr.pow_const q).aestronglyMeasurable).le.trans P.2⟩

end Secret
