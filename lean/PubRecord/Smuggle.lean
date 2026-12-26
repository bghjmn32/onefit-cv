import PubRecord.PublishRec
import PubRecord.Board
/-! # A consistent standard error with unlimited digits can carry the whole record -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- Two columns of a training record as a pair of numbers on `Pt K b` (entries that are not
sources are included for brevity; the variance reads only the sources). -/
abbrev Cols (K b : ℕ) : Type := Pt K b → ℝ × ℝ

theorem exists_pack (K b : ℕ) : ∃ (en : Cols K b → ℝ) (de : ℝ → Cols K b), Measurable en ∧ Measurable de ∧
    (∀ c, 0 < en c ∧ en c < 1) ∧ ∀ c, de (en c) = c := by
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real (Cols K b)
  have m : Measurable fun c => Real.sigmoid (f c) := Real.sigmoid_strictMono.monotone.measurable.comp hf.measurable
  have inj : Function.Injective fun c => Real.sigmoid (f c) := Real.sigmoid_strictMono.injective.comp hf.injective
  obtain ⟨de, md, hd⟩ := (m.measurableEmbedding inj).exists_measurable_extend measurable_id fun _ => ⟨fun _ => (0, 0)⟩
  exact ⟨_, de, m, md, fun c => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, fun c => congrFun hd c⟩

/-- One published number: `v` truncated to a multiple of `1/M`, with `r ∈ (0,1)` stored in the
lower digits. For `M = 10^d` the first `d` decimals are those of `v`. -/
noncomputable def pack (M : ℕ) (v r : ℝ) : ℝ := (⌊v * M⌋ + r) / M

lemma pack_near {M : ℕ} (hM : 0 < M) (v : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : |pack M v r - v| ≤ 1 / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have e : pack M v r - v = (⌊v * M⌋ + r - v * M) / M := by unfold pack; field_simp
  rw [e, abs_div, abs_of_pos hm]
  refine div_le_div_of_nonneg_right ?_ hm.le
  have a := Int.floor_le (v * M)
  have b := Int.lt_floor_add_one (v * M)
  rw [abs_le]; constructor <;> linarith

lemma pack_fract {M : ℕ} (hM : 0 < M) (v : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Int.fract (pack M v r * M) = r := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : pack M v r * M = ⌊v * M⌋ + r := by unfold pack; field_simp
  rw [e, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨h0.le, h1⟩]

/-- Recovers a record from a loss column and two columns of numbers. -/
def unpack {K b : ℕ} (a : Fin K → Finset (Fin b)) (ℓ : Pt K b → ℝ) (c : Cols K b) : Rec a where
  loss := ℓ
  be i := (c i).1
  al i := (c i).2

section
variable {κ : Const} (I : Inst.{u} κ)

/-- The two training-record columns `(β_p, α_p)` of a run. -/
noncomputable def cols (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b)) (e : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) : Cols κ.K I.b :=
  fun p => (∑ j ∈ srcPts a, sg (e j) * I.S.dtil κ.T w all x a p j, ∑ j ∈ srcPts a, sg (e j) * I.S.dtil κ.T w all x a j p)

lemma measurable_cols (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b)) (e : Pt κ.K I.b → Bool) : Measurable (cols I w all a e) := by
  have m := tbl_measurable_dtil I w all a
  exact Measurable.of_eval fun p => (Finset.measurable_fun_sum _ fun j _ => (m p j).const_mul _).prodMk
    (Finset.measurable_fun_sum _ fun j _ => (m j p).const_mul _)

/-- The number published by a run: within `1/M` of its own `V̂`, with the two record columns
stored in the lower digits. -/
noncomputable def packed (M : ℕ) (en : Cols κ.K I.b → ℝ) (h : ℕ) (w : ℝ) (all : Bool) {𝒰 : Type v}
    (q : (Pt κ.K I.b → I.Z) × (Draw κ.K I.b × 𝒰)) : ℝ :=
  pack M (I.Vtr h w all q.2.1.1 q.2.1.2 q.1) (en (cols I w all q.2.1.1 q.2.1.2 q.1))

lemma measurable_packed (M : ℕ) {en : Cols κ.K I.b → ℝ} (men : Measurable en) (h : ℕ) (w : ℝ) (all : Bool) (𝒰 : Type v) [MeasurableSpace 𝒰] :
    Measurable (packed I M en h w all (𝒰 := 𝒰)) := by
  refine measurable_draw (fun (d : Draw κ.K I.b) x => pack M (I.Vtr h w all d.1 d.2 x) (en (cols I w all d.1 d.2 x))) fun d => ?_
  have m1 : Measurable fun x => ((⌊I.Vtr h w all d.1 d.2 x * M⌋ : ℤ) : ℝ) :=
    measurable_from_top.comp (Int.measurable_floor.comp ((measurable_Vtr I h w all d.1 d.2).mul_const _))
  exact (m1.add (men.comp (measurable_cols I w all d.1 d.2))).div_const _
end

section
variable {K b T₁ T₂ : ℕ} (M : ℕ) (de : ℝ → Cols K b) (a : Fin K → Finset (Fin b))

/-- The record of the first learner recovered from what is published. -/
noncomputable def readA (r : PubIn K b T₁ T₂) : Rec a := unpack a (r.1.1 (Fin.last T₁)) (de (Int.fract (r.2.1 * M)))
/-- The record of the second learner recovered from what is published. -/
noncomputable def readB (r : PubIn K b T₁ T₂) : Rec a := unpack a (r.1.2 (Fin.last T₂)) (de (Int.fract (r.2.2 * M)))

variable {de}

lemma measurable_readMean (_hde : Measurable de) :
    Measurable fun r : PubIn K b T₁ T₂ => (readA M de a r).mean (readB M de a r) := by
  unfold Rec.mean readA readB unpack
  fun_prop

lemma measurable_readHalf (hde : Measurable de) (h : ℕ) (z : ℝ) :
    Measurable fun r : PubIn K b T₁ T₂ => (readA M de a r).half (readB M de a r) h z := by
  have m1 : Measurable fun r : PubIn K b T₁ T₂ => de (Int.fract (r.2.1 * M)) :=
    hde.comp (measurable_fract.comp (measurable_snd.fst.mul_const _))
  have m2 : Measurable fun r : PubIn K b T₁ T₂ => de (Int.fract (r.2.2 * M)) :=
    hde.comp (measurable_fract.comp (measurable_snd.snd.mul_const _))
  have b1 : ∀ i : Pt K b, Measurable fun r : PubIn K b T₁ T₂ => (de (Int.fract (r.2.1 * M)) i).1 := fun i => ((measurable_pi_apply i).comp m1).fst
  have b2 : ∀ i : Pt K b, Measurable fun r : PubIn K b T₁ T₂ => (de (Int.fract (r.2.1 * M)) i).2 := fun i => ((measurable_pi_apply i).comp m1).snd
  have b3 : ∀ i : Pt K b, Measurable fun r : PubIn K b T₁ T₂ => (de (Int.fract (r.2.2 * M)) i).1 := fun i => ((measurable_pi_apply i).comp m2).fst
  have b4 : ∀ i : Pt K b, Measurable fun r : PubIn K b T₁ T₂ => (de (Int.fract (r.2.2 * M)) i).2 := fun i => ((measurable_pi_apply i).comp m2).snd
  have c1 : Measurable fun r : PubIn K b T₁ T₂ => ∑ i : ↥(srcPts a),
      ((de (Int.fract (r.2.1 * M)) i).1 - (de (Int.fract (r.2.2 * M)) i).1) * ((de (Int.fract (r.2.1 * M)) i).2 - (de (Int.fract (r.2.2 * M)) i).2) :=
    Finset.measurable_fun_sum _ fun i _ => ((b1 i).sub (b3 i)).mul ((b2 i).sub (b4 i))
  have c2 : Measurable fun r : PubIn K b T₁ T₂ => (∑ k : Fin K, (∑ i : Fin b, ((r.1.1 (Fin.last T₁) (k, i) - r.1.2 (Fin.last T₂) (k, i))
      - (∑ u : Fin b, (r.1.1 (Fin.last T₁) (k, u) - r.1.2 (Fin.last T₂) (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K := by fun_prop
  exact (((c2.add ((c1.const_mul _).div_const _)).div_const _).sqrt).const_mul z

variable (de) in
/-- The interval reported by the analyst: average difference of the two loss columns, plus or
minus the half-width computed from the decoded records. -/
noncomputable def packSet (𝒰 : Type v) (h : ℕ) (z : ℝ) : Set ((PubIn K b T₁ T₂ × (Draw K b × 𝒰)) × ℝ) :=
  Between (fun r => (readA M de r.2.1.1 r.1).mean (readB M de r.2.1.1 r.1) - (readA M de r.2.1.1 r.1).half (readB M de r.2.1.1 r.1) h z)
    (fun r => (readA M de r.2.1.1 r.1).mean (readB M de r.2.1.1 r.1) + (readA M de r.2.1.1 r.1).half (readB M de r.2.1.1 r.1) h z)

lemma measurableSet_packSet (hde : Measurable de) (𝒰 : Type v) [MeasurableSpace 𝒰] (h : ℕ) (z : ℝ) :
    MeasurableSet (packSet (T₁ := T₁) (T₂ := T₂) M de 𝒰 h z) := by
  refine measurableSet_between
    (measurable_draw (fun (d : Draw K b) (r : PubIn K b T₁ T₂) => (readA M de d.1 r).mean (readB M de d.1 r) - (readA M de d.1 r).half (readB M de d.1 r) h z)
      fun d => (measurable_readMean M d.1 hde).sub (measurable_readHalf M d.1 hde h z))
    (measurable_draw (fun (d : Draw K b) (r : PubIn K b T₁ T₂) => (readA M de d.1 r).mean (readB M de d.1 r) + (readA M de d.1 r).half (readB M de d.1 r) h z)
      fun d => (measurable_readMean M d.1 hde).add (measurable_readHalf M d.1 hde h z))
end

lemma drawn_real {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {K b h : ℕ} (hb : h ≤ b) {𝒰 : Type v} [MeasurableSpace 𝒰]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (Ev : Draw K b → Set X) (mE : ∀ r, MeasurableSet (Ev r)) :
    (μ.prod ((drawLaw K b h).prod ν)).real {q | q.1 ∈ Ev q.2.1} = srcMean h fun a => signMean fun e => μ.real (Ev (a, e)) := by
  have := isProb_drawLaw (K := K) hb
  have mS : MeasurableSet {r : X × Draw K b | r.1 ∈ Ev r.2} := by
    have m : Measurable fun r : X × Draw K b => (Ev r.2).indicator (fun _ => (1 : ℝ≥0∞)) r.1 :=
      measurable_from_prod_countable_left fun w => measurable_const.indicator (mE w)
    have e : {r : X × Draw K b | r.1 ∈ Ev r.2} = (fun r : X × Draw K b => (Ev r.2).indicator (fun _ => (1 : ℝ≥0∞)) r.1) ⁻¹' {1} := by
      ext r
      by_cases hr : r.1 ∈ Ev r.2 <;> simp [hr]
    rw [e]; exact m (measurableSet_singleton _)
  have mp : MeasurePreserving (fun q : X × (Draw K b × 𝒰) => (q.1, q.2.1)) (μ.prod ((drawLaw K b h).prod ν)) (μ.prod (drawLaw K b h)) :=
    (MeasurePreserving.id μ).prod measurePreserving_fst
  have h1 : (μ.prod ((drawLaw K b h).prod ν)) {q | q.1 ∈ Ev q.2.1}
      = (∑ a ∈ srcs K b h, ∑ e : Pt K b → Bool, μ (Ev (a, e))) / ((srcs K b h).card * 2 ^ (K * b)) := by
    rw [← lintegral_drawLaw (fun r => μ (Ev r))]
    refine (mp.measure_preimage mS.nullMeasurableSet).trans ?_
    exact Measure.prod_apply_symm mS
  rw [measureReal_def, h1, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.2 fun e _ => measure_ne_top _ _]
  unfold srcMean signMean
  rw [← Finset.sum_div, div_div, mul_comm]
  congr 1
  exact sum_congr rfl fun a _ => ENNReal.toReal_sum fun e _ => measure_ne_top _ _

section
variable {κ : Const} {b : ℕ} (D : Pair κ b)

/-- The numbers published by the two learners (`packed`): the estimates are still accurate to
`1/M`, and their lower digits hold the learner's own training record. They depend on the data,
the learner's own trajectories and the public draw, not on the population. -/
noncomputable def Pair.packedSE (M : ℕ) (en : Cols κ.K b → ℝ) (h : ℕ) (w : ℝ) (all : Bool) {𝒰 : Type v}
    (q : (Pt κ.K b → D.Z) × (Draw κ.K b × 𝒰)) : ℝ × ℝ :=
  (packed D.i₁H M en h w all q, packed D.i₂H M en h w all q)

variable {D} {M : ℕ} {en : Cols κ.K b → ℝ} {de : ℝ → Cols κ.K b}

lemma packed_cover_hard (hM : 0 < M) (h01 : ∀ c, 0 < en c ∧ en c < 1) (hd : ∀ c, de (en c) = c) {h : ℕ} (hb : h ≤ b) (w : ℝ) (all : Bool)
    (z : ℝ) (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    toldCover D.hard ((drawLaw κ.K b h).prod ν) (D.packedSE M en h w all) (packSet M de 𝒰 h z) = recCover D.hard h w all z := by
  rw [recCover_hit, ← drawn_real D.hard.law hb ν (fun r => hit D.hard h w all z r.1 r.2) fun r => measurableSet_hit D.hard h w all z r.1 r.2]
  unfold toldCover
  refine congrArg _ (Set.ext fun q => ?_)
  have e1 : readA M de q.2.1.1 (told D.hard (D.packedSE M en h w all) q).1 = recA D.hard w all q.2.1.1 q.2.1.2 q.1 := by
    unfold readA
    have : de (Int.fract ((told D.hard (D.packedSE M en h w all) q).1.2.1 * M)) = cols D.i₁H w all q.2.1.1 q.2.1.2 q.1 := by
      refine (congrArg de (pack_fract hM _ (h01 _).1 (h01 _).2)).trans (hd _)
    rw [this]; rfl
  have e2 : readB M de q.2.1.1 (told D.hard (D.packedSE M en h w all) q).1 = recB D.hard w all q.2.1.1 q.2.1.2 q.1 := by
    unfold readB
    have : de (Int.fract ((told D.hard (D.packedSE M en h w all) q).1.2.2 * M)) = cols D.i₂H w all q.2.1.1 q.2.1.2 q.1 := by
      refine (congrArg de (pack_fract hM _ (h01 _).1 (h01 _).2)).trans (hd _)
    rw [this]; rfl
  show (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
  rw [← e1, ← e2]
  exact Iff.rfl

lemma packed_cover_easy (hM : 0 < M) (h01 : ∀ c, 0 < en c ∧ en c < 1) (hd : ∀ c, de (en c) = c) {h : ℕ} (hb : h ≤ b) (w : ℝ) (all : Bool)
    (z : ℝ) (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    toldCover D.easy ((drawLaw κ.K b h).prod ν) (D.packedSE M en h w all) (packSet M de 𝒰 h z) = recCover D.easy h w all z := by
  rw [recCover_hit, ← drawn_real D.easy.law hb ν (fun r => hit D.easy h w all z r.1 r.2) fun r => measurableSet_hit D.easy h w all z r.1 r.2]
  unfold toldCover
  refine congrArg _ (Set.ext fun q => ?_)
  have e1 : readA M de q.2.1.1 (told D.easy (D.packedSE M en h w all) q).1 = recA D.easy w all q.2.1.1 q.2.1.2 q.1 := by
    unfold readA
    have : de (Int.fract ((told D.easy (D.packedSE M en h w all) q).1.2.1 * M)) = cols D.i₁H w all q.2.1.1 q.2.1.2 q.1 := by
      refine (congrArg de (pack_fract hM _ (h01 _).1 (h01 _).2)).trans (hd _)
    rw [this]; rfl
  have e2 : readB M de q.2.1.1 (told D.easy (D.packedSE M en h w all) q).1 = recB D.easy w all q.2.1.1 q.2.1.2 q.1 := by
    unfold readB
    have : de (Int.fract ((told D.easy (D.packedSE M en h w all) q).1.2.2 * M)) = cols D.i₂H w all q.2.1.1 q.2.1.2 q.1 := by
      refine (congrArg de (pack_fract hM _ (h01 _).1 (h01 _).2)).trans (hd _)
    rw [this]; rfl
  show (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
  rw [← e1, ← e2]
  exact Iff.rfl

lemma packed_size_easy (hM : 0 < M) (h01 : ∀ c, 0 < en c ∧ en c < 1) (hd : ∀ c, de (en c) = c) {h : ℕ} (hb : h ≤ b) (w : ℝ) (all : Bool)
    (z : ℝ) (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    toldSize D.easy ((drawLaw κ.K b h).prod ν) (D.packedSE M en h w all) (packSet M de 𝒰 h z) = recWidth D.easy h w all z := by
  have := isProb_drawLaw (K := κ.K) hb
  obtain ⟨G, hG⟩ : ∃ G : (Pt κ.K b → D.Z) × Draw κ.K b → ℝ≥0∞,
    G = fun r => ENNReal.ofReal (2 * (recA D.easy w all r.2.1 r.2.2 r.1).half (recB D.easy w all r.2.1 r.2.2 r.1) h z) := ⟨_, rfl⟩
  have mG : Measurable G := by
    rw [hG]
    refine measurable_from_prod_countable_left fun d => ?_
    have e : (fun x : Pt κ.K b → D.Z => ENNReal.ofReal (2 * (recA D.easy w all d.1 d.2 x).half (recB D.easy w all d.1 d.2 x) h z))
        = fun x => ENNReal.ofReal (2 * (z * √(D.easy.toInstDiff.Vtr h w all d.1 d.2 x / D.easy.toInstDiff.n))) :=
      funext fun x => by rw [half_eq D.easy h w all z d.1 d.2 x]
    show Measurable fun x : Pt κ.K b → D.Z => ENNReal.ofReal (2 * (recA D.easy w all d.1 d.2 x).half (recB D.easy w all d.1 d.2 x) h z)
    rw [e]
    exact ((((measurable_Vtr D.easy.toInstDiff h w all d.1 d.2).div_const _).sqrt.const_mul z).const_mul 2).ennreal_ofReal
  have mp : MeasurePreserving (fun q : (Pt κ.K b → D.Z) × (Draw κ.K b × 𝒰) => (q.1, q.2.1))
      (D.easy.law.prod ((drawLaw κ.K b h).prod ν)) (D.easy.law.prod (drawLaw κ.K b h)) :=
    (MeasurePreserving.id D.easy.law).prod measurePreserving_fst
  have pt : ∀ q : (Pt κ.K b → D.Z) × (Draw κ.K b × 𝒰),
      volume {t : ℝ | (told D.easy (D.packedSE M en h w all) q, t) ∈ packSet M de 𝒰 h z} = G (q.1, q.2.1) := fun q => by
    have e1 : readA M de q.2.1.1 (told D.easy (D.packedSE M en h w all) q).1 = recA D.easy w all q.2.1.1 q.2.1.2 q.1 := by
      unfold readA
      have : de (Int.fract ((told D.easy (D.packedSE M en h w all) q).1.2.1 * M)) = cols D.i₁H w all q.2.1.1 q.2.1.2 q.1 := by
        refine (congrArg de (pack_fract hM _ (h01 _).1 (h01 _).2)).trans (hd _)
      rw [this]; rfl
    have e2 : readB M de q.2.1.1 (told D.easy (D.packedSE M en h w all) q).1 = recB D.easy w all q.2.1.1 q.2.1.2 q.1 := by
      unfold readB
      have : de (Int.fract ((told D.easy (D.packedSE M en h w all) q).1.2.2 * M)) = cols D.i₂H w all q.2.1.1 q.2.1.2 q.1 := by
        refine (congrArg de (pack_fract hM _ (h01 _).1 (h01 _).2)).trans (hd _)
      rw [this]; rfl
    unfold packSet
    rw [volume_between, hG]
    show ENNReal.ofReal _ = ENNReal.ofReal (2 * (recA D.easy w all q.2.1.1 q.2.1.2 q.1).half (recB D.easy w all q.2.1.1 q.2.1.2 q.1) h z)
    rw [← e1, ← e2]
    have key : ∀ m x : ℝ, m + x - (m - x) = 2 * x := fun m x => by ring
    exact congrArg ENNReal.ofReal (key _ _)
  unfold toldSize
  rw [lintegral_congr pt, mp.lintegral_comp mG, lintegral_prod_symm _ mG.aemeasurable, lintegral_drawLaw, hG]
  rfl
end

theorem public_record_digits_matter (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) {r : ℝ} (hr0 : 0 < r) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b) (en : ∀ b, Cols κ.K b → ℝ), 0 < δ ∧ (∀ b, Measurable (en b)) ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Own c ϖ ε) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
        OwnPays.{v} (D b hb) α δ (√(1 + c) - ε) r h w all ∧
        ∀ M : ℕ, 0 < M → ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          Measurable ((D b hb).packedSE M (en b) h w all (𝒰 := 𝒰)) ∧
          (∀ q : (Pt κ.K b → (D b hb).Z) × (Draw κ.K b × 𝒰),
            |((D b hb).packedSE M (en b) h w all q).1 - (D b hb).i₁H.Vtr h w all q.2.1.1 q.2.1.2 q.1| ≤ 1 / M ∧
            |((D b hb).packedSE M (en b) h w all q).2 - (D b hb).i₂H.Vtr h w all q.2.1.1 q.2.1.2 q.1| ≤ 1 / M) ∧
          ∃ C : Set ((PubIn κ.K b κ.T κ.T × (Draw κ.K b × 𝒰)) × ℝ), MeasurableSet C ∧
            1 - α - ε ≤ toldCover (D b hb).hard ((drawLaw κ.K b h).prod ν) ((D b hb).packedSE M (en b) h w all) C ∧
            1 - α - ε ≤ toldCover (D b hb).easy ((drawLaw κ.K b h).prod ν) ((D b hb).packedSE M (en b) h w all) C ∧
            toldSize (D b hb).easy ((drawLaw κ.K b h).prod ν) ((D b hb).packedSE M (en b) h w all) C
              ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α) := by
  obtain ⟨κ, hκK, hκT, δ, D, hδ, hD, H⟩ := public_record_numbers_not_errors.{v} K T hK hT hα hα1 hε hc0 hcc hcϖ hϖ1 hr0
  choose en de men mde h01 hd using fun b => exists_pack κ.K b
  refine ⟨κ, hκK, hκT, δ, D, en, hδ, men, hD, fun ρ hρ => ?_⟩
  obtain ⟨N, hN⟩ := H ρ hρ
  refine ⟨N, fun b hb h w all hNb hr => ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := hN b hb h w all hNb hr
  have hhb := (hr.range hρ (le_trans one_le_two hb)).2
  refine ⟨a0, fun M hM 𝒰 _ ν _ => ⟨(measurable_packed (D b hb).i₁H M (men b) h w all 𝒰).prodMk (measurable_packed (D b hb).i₂H M (men b) h w all 𝒰),
    fun q => ⟨pack_near hM _ (h01 b _).1 (h01 b _).2, pack_near hM _ (h01 b _).1 (h01 b _).2⟩,
    packSet M (de b) 𝒰 h (zq (α / 2)), measurableSet_packSet M (mde b) 𝒰 h _, ?_, ?_, ?_⟩⟩
  · rw [packed_cover_hard hM (h01 b) (hd b) hhb]; exact a1
  · rw [packed_cover_easy hM (h01 b) (hd b) hhb]; exact a2
  · rw [packed_size_easy hM (h01 b) (hd b) hhb]; exact a3

end PubRecord
