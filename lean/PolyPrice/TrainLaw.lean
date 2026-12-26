import PolyPrice.TrainRule
import NetPrice.Law
/-! # Law of the sample and flat coordinates -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

section
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]

lemma pi_reindex (μ : Measure X) [IsProbabilityMeasure μ] (e : κ ≃ ι) :
    (Measure.pi fun _ : ι => μ).map (fun f k => f (e k)) = Measure.pi fun _ : κ => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have m : Measurable fun (f : ι → X) k => f (e k) := by fun_prop
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have h : (fun (f : ι → X) k => f (e k)) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => s (e.symm i) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i; simpa using h (e.symm i)
    · intro h k; simpa using h (e k)
  rw [h, Measure.pi_pi]
  exact e.symm.prod_comp fun k => μ (s k)

lemma pi_curry (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι × κ => μ).map (fun f i j => f (i, j)) = Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ := by
  have h := Measure.infinitePi_map_curry (ι := ι) (κ := κ) (fun _ _ => μ)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

lemma pi_swap (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map (fun f j i => f i j)
      = Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ := by
  have m1 : Measurable fun (f : ι × κ → X) i j => f (i, j) := by fun_prop
  have m2 : Measurable fun (f : ι → κ → X) j i => f i j := by fun_prop
  have m3 : Measurable fun (f : κ × ι → X) i j => f (i, j) := by fun_prop
  have m4 : Measurable fun (f : ι × κ → X) (p : κ × ι) => f (Equiv.prodComm κ ι p) := by fun_prop
  rw [← pi_curry (ι := ι) (κ := κ), Measure.map_map m2 m1, ← pi_curry (ι := κ) (κ := ι),
    ← pi_reindex μ (Equiv.prodComm κ ι), Measure.map_map m3 m4]
  rfl

lemma mp_swap (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (f : ι → κ → X) j i => f i j) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ) := ⟨by fun_prop, pi_swap μ⟩

lemma mp_unzip {Y : Type*} [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : MeasurePreserving (fun G : ι → X × Y => ((fun i => (G i).1), fun i => (G i).2))
      (Measure.pi fun _ : ι => μ.prod ν) ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν)) :=
  ⟨(Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)), map_unzip μ ν⟩

end

section
variable {m r d K b : ℕ}

/-- Law of the slot features inside one sample: independent standard normals. -/
noncomputable def FM (m r d : ℕ) : Measure (Fs m r d) := Measure.pi fun _ : Sl m r => gs (Fin d)

instance (m r d : ℕ) : IsProbabilityMeasure (FM m r d) := by unfold FM; infer_instance

/-- Law of the raw variables `((A, (B, B')), (g, (ξ, ζ)))` of one sample: independent standard
normals. -/
noncomputable def rawP (m r d : ℕ) : Measure (Zp m r d) :=
  ((FM m r d).prod ((FM m r d).prod (FM m r d))).prod ((gs (Fin m)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))

instance (m r d : ℕ) : IsProbabilityMeasure (rawP m r d) := by unfold rawP; infer_instance

/-- Builds a sample from the raw variables: on the hard population (`true`) the evaluation
features are `B`, on the easy one the independent copy `B'`; `ρ = κ ξ + √(1-κ²) ζ`. -/
noncomputable def mkP (hd : Bool) (kap : ℝ) (q : Zp m r d) : Zp m r d :=
  ((q.1.1, (q.1.2.1, if hd then q.1.2.1 else q.1.2.2)),
    (q.2.1, (q.2.2.1, kap * q.2.2.1 + √(1 - kap ^ 2) * q.2.2.2)))

lemma measurable_mkP (hd : Bool) (kap : ℝ) : Measurable (mkP hd kap : Zp m r d → Zp m r d) := by
  have hB : Measurable fun q : Zp m r d => q.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hB' : Measurable fun q : Zp m r d => q.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable fun q : Zp m r d => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz : Measurable fun q : Zp m r d => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have he : Measurable fun q : Zp m r d => if hd then q.1.2.1 else q.1.2.2 := by
    cases hd
    · exact hB'
    · exact hB
  exact ((measurable_fst.comp measurable_fst).prodMk (hB.prodMk he)).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (hx.prodMk ((hx.const_mul _).add (hz.const_mul _))))

/-- The populations: `popP true` is hard, `popP false` is easy. -/
noncomputable def popP (hd : Bool) (kap : ℝ) (m r d : ℕ) : Measure (Zp m r d) := (rawP m r d).map (mkP hd kap)

instance (hd : Bool) (kap : ℝ) : IsProbabilityMeasure (popP hd kap m r d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mkP hd kap).aemeasurable).2 inferInstance

/-- Raw variables of the point `p` inside the flat coordinates. -/
def atP (f : Fl K b m r d) (p : Pt K b) : Zp m r d :=
  ((fun i => f.1.1 i p, (fun i => f.1.2.1 i p, fun i => f.1.2.2 i p)), (fun h => f.2.1 h p, (f.2.2.1 p, f.2.2.2 p)))

/-- Builds the whole sample from the flat coordinates. -/
noncomputable def smp (hd : Bool) (kap : ℝ) (f : Fl K b m r d) (p : Pt K b) : Zp m r d := mkP hd kap (atP f p)

lemma measurable_atP (p : Pt K b) : Measurable fun f : Fl K b m r d => atP f p := by
  have e : ∀ {g : Fl K b m r d → Ft K b m r d}, Measurable g → Measurable fun f => fun i => g f i p := fun hg =>
    Measurable.of_eval fun i => (measurable_pi_apply p).comp ((measurable_pi_apply i).comp hg)
  have e1 : Measurable fun f : Fl K b m r d => fun h => f.2.1 h p :=
    Measurable.of_eval fun h => (measurable_pi_apply p).comp
      ((measurable_pi_apply h).comp (measurable_fst.comp measurable_snd))
  exact ((e (measurable_fst.comp measurable_fst)).prodMk
    ((e (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (e (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk
    (e1.prodMk (((measurable_pi_apply p).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_pi_apply p).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

lemma measurable_smp (hd : Bool) (kap : ℝ) : Measurable (smp hd kap : Fl K b m r d → Pt K b → Zp m r d) :=
  Measurable.of_eval fun p => (measurable_mkP hd kap).comp (measurable_atP p)

/-- Rearranges raw variables that are i.i.d. over the points so that the slots come first. -/
def unz (q : Pt K b → Zp m r d) : Fl K b m r d :=
  ((fun i p => (q p).1.1 i, (fun i p => (q p).1.2.1 i, fun i p => (q p).1.2.2 i)),
    (fun h p => (q p).2.1 h, (fun p => (q p).2.2.1, fun p => (q p).2.2.2)))

lemma mp_unz : MeasurePreserving (unz : (Pt K b → Zp m r d) → Fl K b m r d) (Measure.pi fun _ : Pt K b => rawP m r d)
    (flM K b m r d) := by
  have s1 : MeasurePreserving (fun (f : Pt K b → Fs m r d) i p => f p i) (Measure.pi fun _ : Pt K b => FM m r d)
      (ftM K b m r d) := mp_swap (ι := Pt K b) (κ := Sl m r) (gs (Fin d))
  have s2 : MeasurePreserving (fun (f : Pt K b → Fin m → ℝ) i p => f p i) (Measure.pi fun _ : Pt K b => gs (Fin m))
      (Measure.pi fun _ : Fin m => gs (Pt K b)) := mp_swap (ι := Pt K b) (κ := Fin m) (gaussianReal 0 1)
  have t0 := mp_unzip (ι := Pt K b) ((FM m r d).prod ((FM m r d).prod (FM m r d)))
    ((gs (Fin m)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have t1 := mp_unzip (ι := Pt K b) (FM m r d) ((FM m r d).prod (FM m r d))
  have t2 := mp_unzip (ι := Pt K b) (FM m r d) (FM m r d)
  have t3 := mp_unzip (ι := Pt K b) (gs (Fin m)) ((gaussianReal 0 1).prod (gaussianReal 0 1))
  have t4 := mp_unzip (ι := Pt K b) (gaussianReal 0 1) (gaussianReal 0 1)
  exact ((((s1.prod ((s1.prod s1).comp t2)).comp t1).prod ((s2.prod t4).comp t3)).comp t0)

theorem map_smp (hd : Bool) (kap : ℝ) :
    (flM K b m r d).map (smp hd kap) = sampleLaw K b (popP hd kap m r d) := by
  have h1 : sampleLaw K b (popP hd kap m r d) = (Measure.pi fun _ : Pt K b => rawP m r d).map
      (fun q p => mkP hd kap (q p)) := by
    unfold sampleLaw popP
    have s1 : ∀ _ : Pt K b, SigmaFinite ((rawP m r d).map (mkP hd kap)) := fun _ => by
      have : IsProbabilityMeasure ((rawP m r d).map (mkP hd kap)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_mkP hd kap).aemeasurable).2 inferInstance
      infer_instance
    exact (Measure.pi_map_pi (μ := fun _ : Pt K b => rawP m r d) (f := fun _ => mkP hd kap)
      fun _ => (measurable_mkP hd kap).aemeasurable).symm
  rw [h1, ← mp_unz.map_eq, Measure.map_map (measurable_smp hd kap) mp_unz.measurable]
  rfl

/-- Score at a new point (or at a point of the table) before squashing and without `λ p`:
`(1/√((r+1)m)) ∑_h [g^h ∏_s ⟨w,A⟩ + ∑_s ⟨v,Bᵉ⟩] + τ ξ`. -/
noncomputable def Yf (tau : ℝ) (W V : Fs m r d) (z : Zp m r d) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (z.2.1 h * ∏ s, dot (W (h, s)) (z.1.1 (h, s)) + ∑ s, dot (V (h, s)) (z.1.2.2 (h, s)))
    + tau * z.2.2.1

/-- The parameter `w` of fold `k`. -/
noncomputable def wk (f : Fl K b m r d) (k : Fin K) : Fs m r d := fun i => wv (cw K b d) (f.1.2.1 i) k
/-- The parameter `v` of fold `k`. -/
noncomputable def vk (f : Fl K b m r d) (k : Fin K) : Fs m r d := fun i => vv f i.1 i.2 k

lemma cw_eq (hK : 2 ≤ K) (hb : 1 ≤ b) : cw K b ((K - 1) * b) = (Lr K b)⁻¹ := by
  have hL := Lr_pos hK hb
  have e : (((K - 1) * b : ℕ) : ℝ) = Lr K b := by
    unfold Lr
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [cw, e, ← mul_inv, Real.mul_self_sqrt hL.le]

lemma poly_rdP (lam : ℝ) {c : ℝ} (hc : c ≠ 0) (tau L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) (z : Zp m r d) :
    poly lam c (rdP z (st L S x c 1)) + tau * z.2.2.1 = Yf tau (wS L S x) (vS L S x) z + lam * pS L S x := by
  have h1 : ∀ i, (rdP z (st L S x c 1)).ofLp (oAw i) = c * dot (wS L S x i) (z.1.1 i) := fun i => by
    show dot (z.1.1 i) (fun j => c * wS L S x i j) = _
    rw [dot_smul_right, dot_comm]
  have h2 : ∀ i, (rdP z (st L S x c 1)).ofLp (oBv i) = dot (vS L S x i) (z.1.2.2 i) := fun i => by
    show dot (z.1.2.2 i) (fun j => 1 * vS L S x i j) = _
    rw [dot_smul_right, one_mul, dot_comm]
  have h3 : ∀ h, (rdP z (st L S x c 1)).ofLp (oGq h) = z.2.1 h := fun h => by
    show z.2.1 h * 1 = _
    rw [mul_one]
  have h4 : (rdP z (st L S x c 1)).ofLp oPp = c * pS L S x := rfl
  unfold poly Yf
  simp only [h1, h2, h3, h4, inv_mul_cancel_left₀ hc]
  ring

lemma wS_smp (hcw : cw K b d = (Lr K b)⁻¹) (hd : Bool) (kap : ℝ) (f : Fl K b m r d) (k : Fin K) :
    wS (Lr K b) (GDSpec.trainPts k ∅) (smp hd kap f) = wk f k := by
  rw [trainPts_empty]
  funext i j
  unfold wS wk wv
  rw [hcw]
  rfl

lemma vS_smp (hcw : cw K b d = (Lr K b)⁻¹) (hd : Bool) (kap : ℝ) (f : Fl K b m r d) (k : Fin K) :
    vS (Lr K b) (GDSpec.trainPts k ∅) (smp hd kap f) = vk f k := by
  funext i j
  unfold vS vk vv
  rw [wS_smp hcw, trainPts_empty, hcw]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  exact Finset.prod_congr rfl fun s' _ => dot_comm _ _

lemma pS_smp (hd : Bool) (kap : ℝ) (f : Fl K b m r d) (k : Fin K) :
    pS (Lr K b) (GDSpec.trainPts k ∅) (smp hd kap f) = tk k (rh kap f) := by
  rw [trainPts_empty]; rfl

theorem phi_eq (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) {T : ℕ}
    (hT : stp r ≤ T) (f : Fl K b m r d) (k : Fin K) (z : Zp m r d) :
    ((specP H tau lam m r d K b).toCV T).φ (smp hd kap f) k ∅ z
      = sq H (Yf tau (wk f k) (vk f k) z + lam * tk k (rh kap f)) := by
  have h0 : ((specP H tau lam m r d K b).toCV T).φ (smp hd kap f) k ∅ z
      = scoreP H tau lam z (rdP z ((specP H tau lam m r d K b).par (smp hd kap f) k ∅ T)) := rfl
  have hc : ((stp r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (stp_pos r).ne'
  rw [h0, par_eq hr H tau lam _ k ∅ hT, scoreP, poly_rdP lam hc, wS_smp hcw, vS_smp hcw, pS_smp]

lemma Yf_smp (tau lam kap : ℝ) (hd : Bool) (f : Fl K b m r d) (p : Pt K b) :
    Yf tau (wk f p.1) (vk f p.1) (smp hd kap f p) + lam * tk p.1 (rh kap f) = tab hd tau lam kap f p := by
  cases hd <;> rfl

theorem loss_eq (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) {T : ℕ}
    (hT : stp r ≤ T) (f : Fl K b m r d) (p : Pt K b) :
    ((specP H tau lam m r d K b).toCV T).loss (smp hd kap f) p ∅ = sq H (tab hd tau lam kap f p) := by
  rw [← Yf_smp]
  exact phi_eq hr hcw H tau lam hd kap hT f p.1 _

end
end PolyPrice.Train
