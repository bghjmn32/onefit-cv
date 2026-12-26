import ZO.Main01
/-! # The construction as a classification problem -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- A classification rule: a function from inputs to labels determined by the multiset of the
training sample. There is no random seed, and the order of the training points does not matter. -/
abbrev Clf (X : Type*) := Multiset (X × Bool) → X → Bool

/-- The misclassification loss: 1 for a wrong label, 0 for a correct one. -/
def err01 {X : Type*} (f : Clf X) : Rule (X × Bool) := fun S z => if f S z.1 = z.2 then 0 else 1

lemma err01_two {X : Type*} (f : Clf X) (S : Multiset (X × Bool)) (z : X × Bool) : err01 f S z = 0 ∨ err01 f S z = 1 := by
  unfold err01; split_ifs <;> simp

/-- The input space. -/
abbrev Inp (N : ℕ) := (Bool × Bool) × Dat N

open Classical in
/-- The classification rule: seeing the label bit `u`, it reports `!u` when `errR = 1` and `u`
otherwise. -/
noncomputable def clf (K N : ℕ) (q p δ : ℝ) : Clf (Inp N) := fun S x =>
  if errR K x.1.1 q p δ (S.map fun z => z.1.2) x.2 = 1 then !x.1.2 else x.1.2

/-- A fair coin. -/
noncomputable def coin : Measure Bool := uniformOn (univ : Set Bool)
instance : IsProbabilityMeasure coin := isProbabilityMeasure_uniformOn finite_univ univ_nonempty

/-- Embeds (label, data) into the population `m`. -/
def emb {N : ℕ} (m : Bool) (w : Bool × Dat N) : Inp N × Bool := (((m, w.1), w.2), w.1)

lemma measurable_emb {N : ℕ} (m : Bool) : Measurable (emb (N := N) m) := by unfold emb; fun_prop

/-- The population `m`: fair labels, data with law `datLaw`; `m` true = hard, `m` false = easy. -/
noncomputable def pop (N : ℕ) (m : Bool) : Measure (Inp N × Bool) := (coin.prod (datLaw N)).map (emb m)

instance {N : ℕ} [NeZero N] (m : Bool) : IsProbabilityMeasure (pop N m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_emb m).aemeasurable).2 inferInstance

section
variable {K b N : ℕ}

lemma err_emb (q p δ : ℝ) (m : Bool) (S : Multiset (Inp N × Bool)) (w : Bool × Dat N) :
    err01 (clf K N q p δ) S (emb m w) = errR K m q p δ (S.map fun z => z.1.2) w.2 := by
  unfold err01 clf emb
  dsimp only
  rcases errR_01 K m q p δ (S.map fun z => z.1.2) w.2 with h | h
  · rw [h]; simp
  · rw [h]; cases w.1 <;> simp

variable [NeZero N] {q δ : ℝ}

lemma measurable_out' (m : Bool) (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    Measurable fun x : Pt K b → Dat N =>
      (lossTable (errR K m q (pp K b q) δ) x, foldRisk (errR K m q (pp K b q) δ) (datLaw N) x) := by
  have h := measurable_out (K := K) (b := b) (N := N) m q0 q1 d0 d1
  have h2 : Measurable fun x : Pt K b → Dat N => ((fun i => (x i).1, fun i => (x i).2) : (Pt K b → Fin N) × (Pt K b → Rnd N)) := by
    fun_prop
  have e : (fun x : Pt K b → Dat N => (lossTable (errR K m q (pp K b q) δ) x, foldRisk (errR K m q (pp K b q) δ) (datLaw N) x))
      = (fun w : (Pt K b → Fin N) × (Pt K b → Rnd N) => (lossTable (errR K m q (pp K b q) δ) (mkS w.1 w.2),
          foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS w.1 w.2)))
        ∘ fun x : Pt K b → Dat N => ((fun i => (x i).1, fun i => (x i).2) : (Pt K b → Fin N) × (Pt K b → Rnd N)) := by
    funext x
    have hx : mkS (fun i => (x i).1) (fun i => (x i).2) = x := rfl
    show _ = (lossTable (errR K m q (pp K b q) δ) (mkS (fun i => (x i).1) (fun i => (x i).2)),
      foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS (fun i => (x i).1) (fun i => (x i).2)))
    rw [hx]
  rw [e]
  exact h.comp h2

/-- Takes the data part. -/
def dat (x : Pt K b → Inp N × Bool) : Pt K b → Dat N := fun i => (x i).1.2

lemma measurable_dat : Measurable (dat (K := K) (b := b) (N := N)) := by unfold dat; fun_prop

lemma train_dat (x : Pt K b → Inp N × Bool) (k : Fin K) :
    (trainSet x k).map (fun z => z.1.2) = trainSet (dat x) k := by
  unfold trainSet; rw [Multiset.map_map]; rfl

lemma emb_me (m : Bool) : MeasurableEmbedding (emb (N := N) m) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun z : Inp N × Bool => (z.2, z.1.2)) (measurable_emb m) ?_
    (by fun_prop) (fun w => rfl)
  have e : range (emb (N := N) m) = {z : Inp N × Bool | z.1.1.1 = m} ∩ {z | z.1.1.2 = z.2} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(z.2, z.1.2), ?_⟩
      obtain ⟨⟨⟨a, u⟩, d⟩, y⟩ := z
      simp only [mem_ofPred_eq] at h1 h2
      subst h1; subst h2; rfl
  rw [e]
  have m1 : Measurable fun z : Inp N × Bool => z.1.1.1 := by fun_prop
  have m2 : Measurable fun z : Inp N × Bool => z.1.1.2 := by fun_prop
  exact (measurableSet_eq_fun m1 measurable_const).inter (measurableSet_eq_fun m2 measurable_snd)

lemma risk_wrap (m : Bool) (p : ℝ) (x : Pt K b → Inp N × Bool) (k : Fin K) :
    foldRisk (err01 (clf K N q p δ)) (pop N m) x k = foldRisk (errR K m q p δ) (datLaw N) (dat x) k := by
  unfold foldRisk pop
  rw [(emb_me m).integral_map]
  simp_rw [err_emb, train_dat]
  rw [integral_fun_snd (μ := coin) (ν := datLaw N) (fun d => errR K m q p δ (trainSet (dat x) k) d), probReal_univ, one_smul]

lemma measurable_table (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    Measurable (lossTable (K := K) (b := b) (err01 (clf K N q (pp K b q) δ))) := by
  classical
  refine Measurable.of_eval fun i => ?_
  have T : ∀ m : Bool, Measurable fun x : Pt K b → Inp N × Bool => lossTable (errR K m q (pp K b q) δ) (dat x) i := fun m =>
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_out' (K := K) (b := b) (N := N) m q0 q1 d0 d1))).comp measurable_dat
  have mm1 : Measurable fun x : Pt K b → Inp N × Bool => (x i).1.1.1 := by fun_prop
  have mu1 : Measurable fun x : Pt K b → Inp N × Bool => (x i).1.1.2 := by fun_prop
  have my1 : Measurable fun x : Pt K b → Inp N × Bool => (x i).2 := by fun_prop
  have E : Measurable fun x : Pt K b → Inp N × Bool =>
      errR K (x i).1.1.1 q (pp K b q) δ ((trainSet x i.1).map fun z => z.1.2) (x i).1.2 := by
    have e : (fun x : Pt K b → Inp N × Bool =>
        errR K (x i).1.1.1 q (pp K b q) δ ((trainSet x i.1).map fun z => z.1.2) (x i).1.2)
        = fun x => if (x i).1.1.1 = true then lossTable (errR K true q (pp K b q) δ) (dat x) i
            else lossTable (errR K false q (pp K b q) δ) (dat x) i := by
      funext x
      rw [train_dat]
      cases h : (x i).1.1.1
      · rw [ite_eq_right (by simp)]; rfl
      · rw [ite_eq_left rfl]; rfl
    rw [e]
    exact Measurable.ite (measurableSet_eq_fun mm1 measurable_const) (T true) (T false)
  have C : Measurable fun x : Pt K b → Inp N × Bool => clf K N q (pp K b q) δ (trainSet x i.1) (x i).1 := by
    unfold clf
    exact Measurable.ite (measurableSet_eq_fun E measurable_const) (Measurable.of_discrete.comp mu1) mu1
  show Measurable fun x : Pt K b → Inp N × Bool => err01 (clf K N q (pp K b q) δ) (trainSet x i.1) (x i)
  unfold err01
  exact Measurable.ite (measurableSet_eq_fun C my1) measurable_const measurable_const

lemma measurable_risk (m : Bool) (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    Measurable (foldRisk (K := K) (b := b) (err01 (clf K N q (pp K b q) δ)) (pop N m)) := by
  have e : foldRisk (K := K) (b := b) (err01 (clf K N q (pp K b q) δ)) (pop N m)
      = fun x => foldRisk (errR K m q (pp K b q) δ) (datLaw N) (dat x) := by
    funext x k; exact risk_wrap m _ x k
  rw [e]
  exact (measurable_snd.comp (measurable_out' (K := K) (b := b) (N := N) m q0 q1 d0 d1)).comp measurable_dat

theorem fullLaw_wrap (m : Bool) (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    fullLaw K b (err01 (clf K N q (pp K b q) δ)) (pop N m) = fullLaw K b (errR K m q (pp K b q) δ) (datLaw N) := by
  have h1 : MeasurePreserving (fun (w : Pt K b → Bool × Dat N) i => emb m (w i)) (sampleLaw K b (coin.prod (datLaw N)))
      (sampleLaw K b (pop N m)) := measurePreserving_pi _ _ fun _ => ⟨measurable_emb m, rfl⟩
  have h2 : MeasurePreserving (fun (w : Pt K b → Bool × Dat N) i => (w i).2) (sampleLaw K b (coin.prod (datLaw N)))
      (sampleLaw K b (datLaw N)) := measurePreserving_pi _ _ fun _ => measurePreserving_snd
  unfold fullLaw
  rw [← h1.map_eq, ← h2.map_eq,
    Measure.map_map ((measurable_table q0 q1 d0 d1).prodMk (measurable_risk m q0 q1 d0 d1)) h1.measurable,
    Measure.map_map (measurable_out' m q0 q1 d0 d1) h2.measurable]
  congr 1
  funext w
  refine Prod.ext ?_ ?_
  · funext i
    show err01 (clf K N q (pp K b q) δ) (trainSet (fun i => emb m (w i)) i.1) (emb m (w i)) = _
    rw [err_emb, train_dat]
    rfl
  · funext k
    exact risk_wrap m _ _ k

theorem real2_wrap (hK : 2 ≤ K) (hb : 0 < b) (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    Real2 K b q δ (((K * b : ℕ) : ℝ) ^ 2 / N) (err01 (clf K N q (pp K b q) δ)) (pop N false) (pop N true) where
  meas := measurable_table q0 q1 d0 d1
  two := err01_two _
  risk0 := measurable_risk false q0 q1 d0 d1
  risk1 := measurable_risk true q0 q1 d0 d1
  tv0 := by rw [fullLaw_wrap false q0 q1 d0 d1]; exact transfer hK hb false q0 q1 d0 d1
  tv1 := by rw [fullLaw_wrap true q0 q1 d0 d1]; exact transfer hK hb true q0 q1 d0 d1

end

end PriceOfTable.ZO
