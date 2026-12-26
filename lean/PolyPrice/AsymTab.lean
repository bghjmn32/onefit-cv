import PolyPrice.AsymRule
/-! # The star-shaped training rule: formulas for parameters and loss tables -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {m r d b M T : ℕ}

/-- Copies the feature of every slot to its `r` blocks. -/
def dup (z : Zc m r d T) : Zc m (r * r) d T :=
  (((fun i : Sl m (r * r) => z.1.1.1 (i.1, sl i.2), (fun i : Sl m (r * r) => z.1.1.2.1 (i.1, sl i.2),
    fun i : Sl m (r * r) => z.1.1.2.2 (i.1, sl i.2))), z.1.2), z.2)

lemma measurable_dup : Measurable (dup : Zc m r d T → Zc m (r * r) d T) := by
  unfold dup
  fun_prop

/-- Parameter indices (without the clock): the original ones and one label block for every step. -/
abbrev Iy (m r d : ℕ) := Ix m (r * r) d ⊕ Fin r
/-- Parameter space (without the clock). -/
abbrev Ty (m r d : ℕ) := EuclideanSpace ℝ (Iy m r d)
/-- Parameter space. -/
abbrev Tz (m r d : ℕ) := Xl (Iy m r d)

/-- Main part of the parameters. -/
noncomputable def mnP (θ : Ty m r d) : Tp m (r * r) d := WithLp.toLp 2 fun i => θ.ofLp (.inl i)
/-- Label blocks of the parameters. -/
def lbP (θ : Ty m r d) (u : Fin r) : ℝ := θ.ofLp (.inr u)
/-- Assembles the parameters from the main part and the label blocks. -/
noncomputable def mkY (θ : Tp m (r * r) d) (l : Fin r → ℝ) : Ty m r d := WithLp.toLp 2 (Sum.elim θ.ofLp l)

@[simp] lemma mnP_mkY (θ : Tp m (r * r) d) (l : Fin r → ℝ) : mnP (mkY θ l) = θ := rfl
@[simp] lemma lbP_mkY (θ : Tp m (r * r) d) (l : Fin r → ℝ) : lbP (mkY θ l) = l := rfl

lemma inner_y (θ θ' : Ty m r d) : inner ℝ θ θ' = inner ℝ (mnP θ) (mnP θ') + ∑ u, lbP θ u * lbP θ' u := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun u _ => ?_)
  exact mul_comm (θ'.ofLp (.inr u)) (θ.ofLp (.inr u))

/-- Readout of a sample (without the clock), linear: every block reads the feature of its own
slot; the label blocks read `ρ·l_u` and `l_u`. -/
noncomputable def rdY (z : Zc m r d T) : Ty m r d →ₗ[ℝ] Ey m r where
  toFun θ := WithLp.toLp 2 (Sum.elim (rdP (dup z).1 (mnP θ)).ofLp (Sum.elim (fun u => z.1.2.2.2 * lbP θ u) (lbP θ)))
  map_add' θ θ' := by
    refine PiLp.ext fun o => ?_
    rcases o with o | u | u
    · have h : rdP (dup z).1 (mnP (θ + θ')) = rdP (dup z).1 (mnP θ) + rdP (dup z).1 (mnP θ') := by rw [← map_add]; rfl
      exact congrArg (fun e : Ep m (r * r) => e.ofLp o) h
    · exact mul_add z.1.2.2.2 (lbP θ u) (lbP θ' u)
    · rfl
  map_smul' c θ := by
    refine PiLp.ext fun o => ?_
    rcases o with o | u | u
    · have h : rdP (dup z).1 (mnP (c • θ)) = c • rdP (dup z).1 (mnP θ) := by rw [← map_smul]; rfl
      exact congrArg (fun e : Ep m (r * r) => e.ofLp o) h
    · exact mul_left_comm z.1.2.2.2 c (lbP θ u)
    · rfl

/-- The readout map: the readings above together with the clock. -/
noncomputable def rdA (z : Zc m r d T) : Tz m r d →L[ℝ] Ez m r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => app (rdY z (drp θ)) (clk θ)
      map_add' := fun θ θ' => by rw [map_add, map_add, map_add, app_add]
      map_smul' := fun s θ => by rw [map_smul, map_smul, map_smul, smul_eq_mul, app_smul]; rfl }

lemma rdA_app (z : Zc m r d T) (θ : Tz m r d) : rdA z θ = app (rdY z (drp θ)) (clk θ) := rfl

lemma measurable_rdY (θ : Ty m r d) : Measurable fun z : Zc m r d T => rdY z θ := by
  have h1 : Measurable fun z : Zc m r d T => (rdP (dup z).1 (mnP θ) : Ep m (r * r)) :=
    ((measurable_rdP (mnP θ)).comp measurable_fst).comp measurable_dup
  have h2 : Measurable fun z : Zc m r d T =>
      (Sum.elim (rdP (dup z).1 (mnP θ)).ofLp (Sum.elim (fun u => z.1.2.2.2 * lbP θ u) (lbP θ)) : Oy m r → ℝ) := by
    refine Measurable.of_eval fun o => ?_
    rcases o with o | u | u
    · exact (EuclideanSpace.proj o : Ep m (r * r) →L[ℝ] ℝ).continuous.measurable.comp h1
    · exact (show Measurable fun z : Zc m r d T => z.1.2.2.2 by fun_prop).mul_const _
    · exact measurable_const
  exact (PiLp.continuous_toLp 2 _).measurable.comp h2

/-- The polynomial used to score the model with fold `k` held out. Central model: `m^{-1/2} ∑_h
e_{gq} ∏_s e_{Aw}`; leaf model `s + 1`: `m^{-1/2} ∑_h e_{Bv}^{hs}`; plus `λ ∑_u e_l`. The sample
weights that entered when writing are divided out here. -/
noncomputable def polA (M : ℕ) (lam : ℝ) (k : Fin (r + 1)) (e : Ey m r) : ℝ :=
  (√(m : ℝ))⁻¹ * ∑ h, ((if k = 0 then e.ofLp (.inl (oGq h)) * ∏ s, ((om M s.succ)⁻¹ * e.ofLp (.inl (oAw (h, ix s (tim k s)))))
      else 0) + ∑ j, if k = (sl j).succ ∧ (tm j : ℕ) = 0 then e.ofLp (.inl (oBv (h, j))) else 0)
    + lam * ∑ u, (om M (ord k u))⁻¹ * e.ofLp (.inr (.inr u))

/-- The score for the clock reading `n`. -/
noncomputable def scA (H tau lam : ℝ) (M T n : ℕ) (z : Zc m r d T) (e : Ey m r) : ℝ :=
  if (dec r M T n).2 = T then sq H (polA M lam (dec r M T n).1 e + tau * z.1.2.2.1)
  else if h : (dec r M T n).2 < T then sq H (z.2 ⟨(dec r M T n).2, h⟩) else 0

/-- Evaluation score, selected by the reading of the clock: step `T` shows `f_H(polynomial + τ
ξ)`, a step `t < T` shows only `f_H(ξ^{(t)})`. -/
noncomputable def scoreA (H tau lam : ℝ) (M T : ℕ) (z : Zc m r d T) (e : Ez m r) : ℝ :=
  ∑ n ∈ range (Nc r M T), gate n (clk e) * scA H tau lam M T n z (drp e)

lemma scoreA_code (H tau lam : ℝ) (z : Zc m r d T) (e : Ey m r) (k : Fin (r + 1)) {t : ℕ} (ht : t ≤ T) :
    scoreA H tau lam M T z (app e (code M k t : ℕ)) = scA H tau lam M T (code M k t) z e := by
  unfold scoreA
  rw [clk_app, drp_app, Finset.sum_eq_single (code M k t)]
  · rw [gate_nat, ite_eq_left rfl, one_mul]
  · intro n _ hn
    rw [gate_nat, ite_eq_right (fun h => hn h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (code_lt M k ht)) h

lemma scoreA_last (H tau lam : ℝ) (hM : T * r < M) (hT : r ≤ T) (z : Zc m r d T) (e : Ey m r) (k : Fin (r + 1)) :
    scoreA H tau lam M T z (app e (code M k T : ℕ)) = sq H (polA M lam k e + tau * z.1.2.2.1) := by
  rw [scoreA_code H tau lam z e k le_rfl]
  unfold scA
  rw [dec_last hM hT k]
  exact ite_eq_left rfl

lemma scoreA_early (H tau lam : ℝ) (hM : T * r < M) (z : Zc m r d T) (e : Ey m r) (k : Fin (r + 1)) (t : Fin T) :
    scoreA H tau lam M T z (app e (code M k t : ℕ)) = sq H (z.2 t) := by
  rw [scoreA_code H tau lam z e k t.2.le]
  unfold scA
  have h : (dec r M T (code M k t)).2 = t := (dec_code hM k t.2.le).1
  rw [ite_eq_right (by rw [h]; exact t.2.ne), dite_eq_left (by rw [h]; exact t.2)]
  have h' : (⟨(dec r M T (code M k t)).2, by rw [h]; exact t.2⟩ : Fin T) = t := Fin.ext h
  rw [h']

lemma temperate_polA (M : ℕ) (lam : ℝ) (k : Fin (r + 1)) : (polA M lam k : Ey m r → ℝ).HasTemperateGrowth := by
  unfold polA
  refine Function.HasTemperateGrowth.fun_add ((Function.HasTemperateGrowth.const _).fun_mul
    (Function.HasTemperateGrowth.sum fun h _ => Function.HasTemperateGrowth.fun_add ?_ ?_))
    ((Function.HasTemperateGrowth.const _).fun_mul (Function.HasTemperateGrowth.sum fun u _ =>
      (Function.HasTemperateGrowth.const _).fun_mul (temp_proj (Sum.inr (Sum.inr u) : Oy m r))))
  · split_ifs
    · exact (temp_proj (Sum.inl (oGq h) : Oy m r)).fun_mul (temperate_prod _ fun s =>
        (Function.HasTemperateGrowth.const _).fun_mul (temp_proj (Sum.inl (oAw (h, ix s (tim k s))) : Oy m r)))
    · exact Function.HasTemperateGrowth.const _
  · refine Function.HasTemperateGrowth.sum fun j _ => ?_
    split_ifs
    · exact temp_proj (Sum.inl (oBv (h, j)) : Oy m r)
    · exact Function.HasTemperateGrowth.const _

lemma measurable_scA (H tau lam : ℝ) (M n : ℕ) :
    Measurable fun q : Zc m r d T × Ey m r => scA H tau lam M T n q.1 q.2 := by
  unfold scA
  split_ifs with h1 h2
  · have a1 : Measurable fun q : Zc m r d T × Ey m r => polA M lam (dec r M T n).1 q.2 :=
      (temperate_polA M lam _).1.continuous.measurable.comp measurable_snd
    have a2 : Measurable fun q : Zc m r d T × Ey m r => q.1.1.2.2.1 := by fun_prop
    exact (measurable_sq H).comp (a1.add (a2.const_mul tau))
  · exact (measurable_sq H).comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
  · exact measurable_const

lemma measurable_scoreA (H tau lam : ℝ) :
    Measurable (Function.uncurry (scoreA H tau lam M T : Zc m r d T → Ez m r → ℝ)) := by
  have h : Measurable fun q : Zc m r d T × Ez m r =>
      ∑ n ∈ range (Nc r M T), gate n (clk q.2) * scA H tau lam M T n q.1 (drp q.2) := by
    refine Finset.measurable_fun_sum _ fun n _ => Measurable.mul ?_ ?_
    · have a : Measurable fun e : Ez m r => gate n (clk e) :=
        (temperate_gate n).1.continuous.measurable.comp (clk (ι := Oy m r)).continuous.measurable
      exact a.comp measurable_snd
    · have a2 : Measurable (drp : Ez m r → Ey m r) := (drp (ι := Oy m r)).continuous.measurable
      have a3 : Measurable fun q : Zc m r d T × Ez m r => ((q.1, drp q.2) : Zc m r d T × Ey m r) :=
        measurable_fst.prodMk (a2.comp measurable_snd)
      exact Measurable.comp (g := fun q : Zc m r d T × Ey m r => scA H tau lam M T n q.1 q.2)
        (f := fun q : Zc m r d T × Ez m r => ((q.1, drp q.2) : Zc m r d T × Ey m r))
        (measurable_scA H tau lam M n) a3
  exact h

/-- Training rule: mini-batch gradient descent shared by the `K` folds. Batches are fixed by
sample index and the weight of a sample depends only on its own fold (`wtA`); one initial value
for all folds, step size 1, no momentum, no decay. -/
noncomputable def specA (H tau lam : ℝ) (m r d b M T : ℕ) : GDSpec (Zc m r d T) (Tz m r d) (Ez m r) (r + 1) b where
  read := rdA
  grad _ := gradA m r M T
  score := scoreA H tau lam M T
  init _ := app (mkY (mkT 0 0 (fun _ => 1) 0) 0) 0
  keep _ := 1
  mom _ := 0
  lr _ := 1
  ext _ := 0
  wt := wtA M b
  meas_read θ := (measurable_app (clk θ)).comp (measurable_rdY (drp θ))
  meas_grad := (temperate_gradA m r M T).1.continuous.measurable.comp measurable_snd
  meas_score := measurable_scoreA H tau lam

lemma par_succA (H tau lam : ℝ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) :
    (specA H tau lam m r d b M T).par x k ∅ (t + 1) = (specA H tau lam m r d b M T).par x k ∅ t
      - (Lr (r + 1) b)⁻¹ • ∑ a ∈ GDSpec.trainPts k ∅, wtA M b k t a •
        ContinuousLinearMap.adjoint (rdA (x a)) (gradA m r M T (rdA (x a) ((specA H tau lam m r d b M T).par x k ∅ t))) := by
  simp only [GDSpec.par, GDSpec.run, GDSpec.gsum, specA, one_smul, zero_smul, zero_add, sub_zero, Lr]

lemma sum_bat {k l : Fin (r + 1)} (hl : l ≠ k) (w : ℝ) (F : Pt (r + 1) b → ℝ) :
    ∑ a ∈ GDSpec.trainPts k ∅, (if a.1 = l then w else 0) * F a = w * ∑ i, F (l, i) := by
  have h : (GDSpec.trainPts (b := b) k ∅) = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext p; simp [GDSpec.trainPts]
  rw [h, Finset.sum_product, Finset.sum_eq_single l]
  · simp [Finset.mul_sum]
  · intro l' _ hl'
    simp [hl']
  · intro h'; exact absurd (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩) h'

/-- Average of the feature `B` over fold `l`. -/
noncomputable def fmB (x : Pt (r + 1) b → Zc m r d T) (l : Fin (r + 1)) (i : Sl m r) : Fin d → ℝ :=
  fun j => (b : ℝ)⁻¹ * ∑ a, (x (l, a)).1.1.2.1 i j

/-- The learnt direction `W^{hs}`: average of `B^{hs}` over the leaf fold `s + 1`. -/
noncomputable def WX (x : Pt (r + 1) b → Zc m r d T) (i : Sl m r) : Fin d → ℝ := fmB x i.2.succ i

/-- The direction `v^{hs}` learnt by the leaf model `s + 1`: average of `g^h (∏_{s' ≠ s}
⟨A^{hs'}, W^{hs'}⟩) A^{hs}` over the central fold. -/
noncomputable def VX (x : Pt (r + 1) b → Zc m r d T) (i : Sl m r) : Fin d → ℝ :=
  fun j => (b : ℝ)⁻¹ * ∑ a, ((x (0, a)).1.2.1 i.1 * ∏ s' ∈ univ.erase i.2, dot ((x (0, a)).1.1.1 (i.1, s')) (WX x (i.1, s')))
    * (x (0, a)).1.1.1 i j

/-- The `w` blocks of the parameters at step `t`: the column written at step `u < t` is the
average of the feature `B` over the batch of that step, times the sample weight of that fold. -/
noncomputable def wsA (M : ℕ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) (i : Sl m (r * r)) : Fin d → ℝ :=
  fun j => if (tm i.2 : ℕ) < t then om M (ord k (tm i.2)) * fmB x (ord k (tm i.2)) (i.1, sl i.2) j else 0

/-- What step `r - 1` writes into the `v` blocks (used by the leaf models; the central model
writes it too but does not read it when scoring). -/
noncomputable def gX (M : ℕ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (i : Sl m (r * r)) : Fin d → ℝ :=
  fun j => om M (bat k (r - 1)) * ((b : ℝ)⁻¹ * ∑ a, ((x (bat k (r - 1), a)).1.2.1 i.1 * ∏ s' ∈ univ.erase (sl i.2),
      ((om M s'.succ)⁻¹ * dot ((x (bat k (r - 1), a)).1.1.1 (i.1, s'))
        (wsA M x k (r - 1) (i.1, ix s' (pos (hist k (r - 1)) (r - 1) s')))))
    * (x (bat k (r - 1), a)).1.1.1 (i.1, sl i.2) j)

/-- The `v` blocks of the parameters at step `t`. -/
noncomputable def vsA (M : ℕ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) (i : Sl m (r * r)) : Fin d → ℝ :=
  open Classical in
  fun j => if r ≤ t ∧ (∀ u < r - 1, bat k u ≠ (sl i.2).succ) ∧ (tm i.2 : ℕ) = 0 then gX M x k i j else 0

/-- The label blocks of the parameters at step `t`: the sum of `ρ` over the batch of step `u <
t`, divided by `L` and multiplied by the sample weight of that fold. -/
noncomputable def lsA (M : ℕ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) (u : Fin r) : ℝ :=
  if (u : ℕ) < t then om M (ord k u) * (((r : ℝ) * b)⁻¹ * ∑ a, (x (ord k u, a)).1.2.2.2) else 0

/-- The parameters at step `t` (without the clock). -/
noncomputable def stA (M : ℕ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) : Ty m r d :=
  mkY (mkT (wsA M x k t) (vsA M x k t) (fun _ => 1) 0) (lsA M x k t)

lemma vsA_lt {t : ℕ} (ht : t < r) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (i : Sl m (r * r)) :
    vsA M x k t i = 0 := by
  funext j
  unfold vsA
  rw [ite_eq_right (fun h => by omega)]
  rfl

lemma wsA_lt {t : ℕ} (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) {i : Sl m (r * r)} (h : (tm i.2 : ℕ) < t) :
    wsA M x k t i = fun j => om M (ord k (tm i.2)) * fmB x (ord k (tm i.2)) (i.1, sl i.2) j := by
  funext j
  unfold wsA
  rw [ite_eq_left h]

lemma wsA_ge {t : ℕ} (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) {i : Sl m (r * r)} (h : ¬ (tm i.2 : ℕ) < t) :
    wsA M x k t i = 0 := by
  funext j
  unfold wsA
  rw [ite_eq_right h]; rfl

lemma stA_zero (hr : 0 < r) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) :
    stA M x k 0 = mkY (mkT 0 0 (fun _ => 1) 0) 0 := by
  have h1 : wsA M x k 0 = 0 := funext fun i => wsA_ge x k (Nat.not_lt_zero _)
  have h2 : vsA M x k 0 = 0 := funext fun i => vsA_lt hr x k i
  have h3 : lsA M x k 0 = 0 := by
    funext u
    unfold lsA
    rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  unfold stA
  rw [h1, h2, h3]

lemma inner_adjA (hM : T * r < M) (k : Fin (r + 1)) {t : ℕ} (ht : t ≤ T) (z : Zc m r d T) {θ : Ty m r d}
    (h0 : t + 1 = r → ∀ i, pv (mnP θ) i = 0) (u : Tz m r d) :
    inner ℝ (ContinuousLinearMap.adjoint (rdA z) (gradA m r M T (rdA z (app θ (code M k t : ℕ))))) u
      = -(∑ i, alA m t i * dot (z.1.1.2.1 (i.1, sl i.2)) (pw (mnP (drp u)) i))
        - ∑ i : Sl m (r * r), gaA m (hist k t) t i * (z.1.2.1 i.1 * pq (mnP θ) i.1
          * ∏ s' ∈ univ.erase (sl i.2), ((om M s'.succ)⁻¹ * dot (z.1.1.1 (i.1, s'))
              (pw (mnP θ) (i.1, ix s' (pos (hist k t) t s')))))
            * dot (z.1.1.1 (i.1, sl i.2)) (pv (mnP (drp u)) i)
        - ∑ w, beA t w * (z.1.2.2.2 * lbP (drp u) w) - r * M * clk u := by
  have h1 : rdA z (app θ (code M k t : ℕ)) = app (rdY z θ) (code M k t : ℕ) := rfl
  rw [ContinuousLinearMap.adjoint_inner_left, h1, inner_gradA hM k ht]
  · have e1 : ∀ (h : Fin m) (s' t' : Fin r), (rdY z θ).ofLp (Sum.inl (oAw (h, ix s' t')))
        = dot (z.1.1.1 (h, s')) (pw (mnP θ) (h, ix s' t')) := fun h s' t' => by
      show dot (z.1.1.1 (h, sl (ix s' t'))) (pw (mnP θ) (h, ix s' t')) = _
      rw [sl_ix]
    simp only [e1]
    rfl
  · intro ht' i
    show dot ((dup z).1.1.1 i) (pv (mnP θ) i) = 0
    rw [h0 ht']; simp [dot]

lemma dot_zero_left (v : Fin d → ℝ) : dot (0 : Fin d → ℝ) v = 0 := by simp [dot]

lemma wsA_succ (hr : 0 < r) (hb : 1 ≤ b) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) (i : Sl m (r * r))
    (U : Fin d → ℝ) : dot (wsA M x k (t + 1) i) U = dot (wsA M x k t i) U + ((r : ℝ) * b)⁻¹ * (om M (bat k t)
      * ∑ a, alA m t i * dot ((x (bat k t, a)).1.1.2.1 (i.1, sl i.2)) U) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases h : (tm i.2 : ℕ) = t
  · have ht : t < r := h ▸ (tm i.2).2
    have e3 : bat k t = ord k (tm i.2) := by rw [bat_lt k ht]; congr 1; exact Fin.ext h.symm
    have e4 : alA m t i = r := by unfold alA; rw [ite_eq_left h]
    rw [wsA_lt x k (by omega), wsA_ge x k (by omega), e3, e4, dot_smul_left, dot_zero_left, ← Finset.mul_sum]
    unfold fmB
    rw [dot_smul_left, dot_sum_left]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, dot ((x (ord k (tm i.2), a)).1.1.2.1 (i.1, sl i.2)) U := ⟨_, rfl⟩
    have e5 : ∑ a, dot (fun j => (x (ord k (tm i.2), a)).1.1.2.1 (i.1, sl i.2) j) U = S := hS.symm
    rw [e5]
    have h3 : ((r : ℝ) * b)⁻¹ * r = (b : ℝ)⁻¹ := by field_simp
    linear_combination (-(om M (ord k (tm i.2)) * S)) * h3
  · have e4 : alA m t i = 0 := by unfold alA; rw [ite_eq_right h]
    have e1 : wsA M x k (t + 1) i = wsA M x k t i := by
      by_cases h2 : (tm i.2 : ℕ) < t
      · rw [wsA_lt x k h2, wsA_lt x k (by omega)]
      · rw [wsA_ge x k h2, wsA_ge x k (by omega)]
    rw [e1, e4]; simp

lemma vsA_succ (hr : 2 ≤ r) (hb : 1 ≤ b) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) (i : Sl m (r * r))
    (V : Fin d → ℝ) : dot (vsA M x k (t + 1) i) V = dot (vsA M x k t i) V + ((r : ℝ) * b)⁻¹ * (om M (bat k t)
      * ∑ a, gaA m (hist k t) t i * ((x (bat k t, a)).1.2.1 i.1 * 1
          * ∏ s' ∈ univ.erase (sl i.2), ((om M s'.succ)⁻¹ * dot ((x (bat k t, a)).1.1.1 (i.1, s'))
              (wsA M x k t (i.1, ix s' (pos (hist k t) t s'))))) * dot ((x (bat k t, a)).1.1.1 (i.1, sl i.2)) V) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases h : t + 1 = r ∧ (∀ u < t, hist k t u ≠ (sl i.2).succ) ∧ (tm i.2 : ℕ) = 0
  · obtain ⟨h1, h2, h3⟩ := h
    have et : r - 1 = t := by omega
    have h2' : ∀ u < r - 1, bat k u ≠ (sl i.2).succ := fun u hu => by
      have h4 := h2 u (by omega)
      rwa [hist_lt k (by omega)] at h4
    have e1 : vsA M x k (t + 1) i = gX M x k i := by
      funext j; unfold vsA; exact ite_eq_left ⟨by omega, h2', h3⟩
    have e2 : vsA M x k t i = 0 := vsA_lt (by omega) x k i
    have e6 : gaA m (hist k t) t i = r := by unfold gaA; exact ite_eq_left ⟨h1, h2, h3⟩
    rw [e1, e2, e6, dot_zero_left, zero_add]
    unfold gX
    rw [et, dot_smul_left, dot_smul_left, dot_sum_left]
    simp only [dot_smul_left, mul_one, mul_assoc]
    rw [← Finset.mul_sum]
    have h5 : ((r : ℝ) * b)⁻¹ * r = (b : ℝ)⁻¹ := by field_simp
    have h6 : ∀ c S : ℝ, c * ((b : ℝ)⁻¹ * S) = ((r : ℝ) * b)⁻¹ * (c * (r * S)) := fun c S => by
      linear_combination (-(c * S)) * h5
    exact h6 _ _
  · have e6 : gaA m (hist k t) t i = 0 := by unfold gaA; exact ite_eq_right h
    have e1 : vsA M x k (t + 1) i = vsA M x k t i := by
      funext j
      unfold vsA
      by_cases hc : r ≤ t ∧ (∀ u < r - 1, bat k u ≠ (sl i.2).succ) ∧ (tm i.2 : ℕ) = 0
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨a1, a2, a3⟩
        by_cases h4 : r ≤ t
        · exact hc ⟨h4, a2, a3⟩
        · exact h ⟨by omega, fun u hu => by rw [hist_lt k hu]; exact a2 u (by omega), a3⟩
    rw [e1, e6]; simp

lemma lsA_succ (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (t : ℕ) (u : Fin r) :
    lsA M x k (t + 1) u = lsA M x k t u + ((r : ℝ) * b)⁻¹ * (om M (bat k t) * ∑ a, beA t u * (x (bat k t, a)).1.2.2.2) := by
  unfold lsA
  by_cases h : (u : ℕ) = t
  · have ht : t < r := h ▸ u.2
    have e3 : bat k t = ord k u := by rw [bat_lt k ht]; congr 1; exact Fin.ext h.symm
    have e4 : beA t u = 1 := by unfold beA; rw [ite_eq_left h]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), e3, e4]
    simp only [one_mul]
    ring
  · have e4 : beA t u = 0 := by unfold beA; rw [ite_eq_right h]
    rw [e4]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    by_cases h2 : (u : ℕ) < t
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem par_eqA (hr : 2 ≤ r) (hb : 1 ≤ b) (hM : T * r < M) (H tau lam : ℝ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1))
    {t : ℕ} (ht : t ≤ T) : (specA H tau lam m r d b M T).par x k ∅ t = app (stA M x k t) (code M k t : ℕ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hM0 : 0 < M := by omega
  have hL : Lr (r + 1) b = (r : ℝ) * b := by unfold Lr; push_cast; ring
  induction t with
  | zero =>
    show app (mkY (mkT 0 0 (fun _ => 1) 0) 0) 0 = app _ ((code M k 0 : ℕ) : ℝ)
    rw [stA_zero (by omega)]; simp [code]
  | succ t ih =>
    rw [par_succA, ih (by omega)]
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_sub_left, real_inner_smul_left, sum_inner]
    simp only [real_inner_smul_left, wtA_eq]
    rw [sum_bat (bat_ne (by omega) k t)]
    have hadj : ∀ z : Zc m r d T, inner ℝ (ContinuousLinearMap.adjoint (rdA z) (gradA m r M T (rdA z (app (stA M x k t) (code M k t : ℕ))))) u
        = -(∑ i, alA m t i * dot (z.1.1.2.1 (i.1, sl i.2)) (pw (mnP (drp u)) i))
          - ∑ i : Sl m (r * r), gaA m (hist k t) t i * (z.1.2.1 i.1 * pq (mnP (stA M x k t)) i.1
            * ∏ s' ∈ univ.erase (sl i.2), ((om M s'.succ)⁻¹ * dot (z.1.1.1 (i.1, s'))
                (pw (mnP (stA M x k t)) (i.1, ix s' (pos (hist k t) t s')))))
              * dot (z.1.1.1 (i.1, sl i.2)) (pv (mnP (drp u)) i)
          - ∑ w, beA t w * (z.1.2.2.2 * lbP (drp u) w) - r * M * clk u := fun z =>
      inner_adjA hM k (show t ≤ T by omega) z (θ := stA M x k t)
        (fun h i => (vsA_lt (show t < r by omega) x k i : vsA M x k t i = 0)) u
    simp only [hadj]
    rw [inner_xl (app _ _), inner_xl (app _ _), drp_app, drp_app, clk_app, clk_app, inner_y, inner_y, inner_parts, inner_parts,
      code_succ hM0, hL]
    have hW : ∑ i, dot (pw (mnP (stA M x k (t + 1))) i) (pw (mnP (drp u)) i) = ∑ i, dot (pw (mnP (stA M x k t)) i) (pw (mnP (drp u)) i)
        + ((r : ℝ) * b)⁻¹ * (om M (bat k t) * ∑ a, ∑ i, alA m t i * dot ((x (bat k t, a)).1.1.2.1 (i.1, sl i.2)) (pw (mnP (drp u)) i)) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => wsA_succ (by omega) hb x k t i _
    have hV : ∑ i, dot (pv (mnP (stA M x k (t + 1))) i) (pv (mnP (drp u)) i) = ∑ i, dot (pv (mnP (stA M x k t)) i) (pv (mnP (drp u)) i)
        + ((r : ℝ) * b)⁻¹ * (om M (bat k t) * ∑ a, ∑ i : Sl m (r * r), gaA m (hist k t) t i * ((x (bat k t, a)).1.2.1 i.1
          * pq (mnP (stA M x k t)) i.1 * ∏ s' ∈ univ.erase (sl i.2), ((om M s'.succ)⁻¹ * dot ((x (bat k t, a)).1.1.1 (i.1, s'))
              (pw (mnP (stA M x k t)) (i.1, ix s' (pos (hist k t) t s'))))) * dot ((x (bat k t, a)).1.1.1 (i.1, sl i.2)) (pv (mnP (drp u)) i)) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => vsA_succ hr hb x k t i _
    have hP : ∑ w, lbP (stA M x k (t + 1)) w * lbP (drp u) w = ∑ w, lbP (stA M x k t) w * lbP (drp u) w
        + ((r : ℝ) * b)⁻¹ * (om M (bat k t) * ∑ a, ∑ w, beA t w * ((x (bat k t, a)).1.2.2.2 * lbP (drp u) w)) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1 : lbP (stA M x k (t + 1)) w = lsA M x k (t + 1) w := rfl
      have h2 : lbP (stA M x k t) w = lsA M x k t w := rfl
      have h3 : ∑ a, beA t w * ((x (bat k t, a)).1.2.2.2 * lbP (drp u) w)
          = (∑ a, beA t w * (x (bat k t, a)).1.2.2.2) * lbP (drp u) w := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [h1, h2, lsA_succ, h3]
      ring
    have hQ : ∀ h, pq (mnP (stA M x k (t + 1))) h = pq (mnP (stA M x k t)) h := fun _ => rfl
    have hR : pp (mnP (stA M x k (t + 1))) = pp (mnP (stA M x k t)) := rfl
    rw [hW, hV, hP, hR]
    simp only [hQ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ((r : ℝ) * b)⁻¹ * (b * r) = 1 := by field_simp
    linear_combination (M * om M (bat k t) * clk u) * h3

lemma gX_leaf (hr : 2 ≤ r) (x : Pt (r + 1) b → Zc m r d T) {k : Fin (r + 1)} (i : Sl m (r * r)) (hk : k = (sl i.2).succ) :
    gX M x k i = VX x (i.1, sl i.2) := by
  have hk0 : k ≠ 0 := by rw [hk]; exact Fin.succ_ne_zero _
  have e3 : bat k (r - 1) = 0 := by
    rw [bat_lt k (by omega)]; exact ord_last hk0 (show r - 1 + 1 = r by omega)
  have e4 : ∀ a : Fin b, ∏ s' ∈ univ.erase (sl i.2), ((om M s'.succ)⁻¹ * dot ((x (0, a)).1.1.1 (i.1, s'))
        (wsA M x k (r - 1) (i.1, ix s' (pos (hist k (r - 1)) (r - 1) s'))))
      = ∏ s' ∈ univ.erase (sl i.2), dot ((x (0, a)).1.1.1 (i.1, s')) (WX x (i.1, s')) := by
    intro a
    refine Finset.prod_congr rfl fun s' hs' => ?_
    have hs : s' ≠ sl i.2 := Finset.ne_of_mem_erase hs'
    have hk' : s'.succ ≠ k := by rw [hk]; exact fun h => hs (Fin.succ_injective _ h)
    obtain ⟨p1, p2⟩ := pos_hist (k := k) (t := r - 1) (s := s') ⟨tim k s', by have := tim_lt hk0 hk'; omega, ord_tim hk'⟩
    rw [wsA_lt x k (by rw [tm_ix]; exact p1), dot_smul_right]
    simp only [tm_ix, sl_ix, p2]
    rw [inv_mul_cancel_left₀ (om_pos M _).ne']
    rfl
  funext j
  unfold gX VX
  rw [e3, om_zero, one_mul]
  simp only [e4]

/-- The score before squashing, without the sample's own noise and the label average. Central
fold: `m^{-1/2} ∑_h g^h ∏_s ⟨A^{hs}, W^{hs}⟩`; leaf fold `s + 1`: `m^{-1/2} ∑_h ⟨Bᵉ^{hs},
v^{hs}⟩`. -/
noncomputable def YA (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (z : Zc m r d T) : ℝ :=
  (√(m : ℝ))⁻¹ * ∑ h, ((if k = 0 then z.1.2.1 h * ∏ s, dot (z.1.1.1 (h, s)) (WX x (h, s)) else 0)
    + ∑ s, if k = Fin.succ s then dot (z.1.1.2.2 (h, s)) (VX x (h, s)) else 0)

lemma sum_block (F : Fin r → Fin r → ℝ) : ∑ j : Fin (r * r), F (sl j) (tm j) = ∑ s, ∑ t, F s t := by
  rw [← Fintype.sum_prod_type (f := fun q : Fin r × Fin r => F q.1 q.2)]
  exact Equiv.sum_comp finProdFinEquiv.symm fun q : Fin r × Fin r => F q.1 q.2

lemma polA_stA (hr : 2 ≤ r) (lam : ℝ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) {t : ℕ} (ht : r ≤ t) (z : Zc m r d T) :
    polA M lam k (rdY z (stA M x k t)) = YA x k z + lam * tk k fun a => (x a).1.2.2.2 := by
  have h3 : ∑ u, (om M (ord k u))⁻¹ * (rdY z (stA M x k t)).ofLp (Sum.inr (Sum.inr u)) = tk k fun a => (x a).1.2.2.2 := by
    have e : ∀ u : Fin r, (om M (ord k u))⁻¹ * (rdY z (stA M x k t)).ofLp (Sum.inr (Sum.inr u))
        = ((r : ℝ) * b)⁻¹ * ∑ a, (x (ord k u, a)).1.2.2.2 := fun u => by
      show (om M (ord k u))⁻¹ * lsA M x k t u = _
      unfold lsA
      rw [ite_eq_left (by have := u.2; omega), inv_mul_cancel_left₀ (om_pos M _).ne']
    simp only [e]
    rw [← Finset.mul_sum, sum_ord k fun l => ∑ a, (x (l, a)).1.2.2.2]
    unfold tk
    rw [sum_off k fun a => (x a).1.2.2.2]
    have h2 : Lr (r + 1) b = (r : ℝ) * b := by unfold Lr; push_cast; ring
    rw [h2]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l; simp
  unfold polA YA
  rw [h3]
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  · by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left hk]
      have e0 : (rdY z (stA M x k t)).ofLp (Sum.inl (oGq h)) = z.1.2.1 h := by
        show z.1.2.1 h * 1 = _
        rw [mul_one]
      rw [e0]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hs : s.succ ≠ k := by rw [hk]; exact Fin.succ_ne_zero s
      show (om M s.succ)⁻¹ * dot (z.1.1.1 (h, sl (ix s (tim k s)))) (wsA M x k t (h, ix s (tim k s))) = _
      rw [wsA_lt x k (by have := (tm (ix s (tim k s))).2; omega), dot_smul_right]
      simp only [sl_ix, tm_ix, ord_tim hs]
      rw [inv_mul_cancel_left₀ (om_pos M _).ne']
      rfl
    · rw [ite_eq_right hk, ite_eq_right hk]
  · have e1 : ∀ j : Fin (r * r), (if k = (sl j).succ ∧ (tm j : ℕ) = 0 then (rdY z (stA M x k t)).ofLp (Sum.inl (oBv (h, j))) else 0)
        = (fun s t' : Fin r => if k = s.succ ∧ (t' : ℕ) = 0 then dot (z.1.1.2.2 (h, s)) (VX x (h, s)) else 0) (sl j) (tm j) := by
      intro j
      by_cases hj : k = (sl j).succ ∧ (tm j : ℕ) = 0
      · rw [ite_eq_left hj]
        show _ = if k = (sl j).succ ∧ (tm j : ℕ) = 0 then _ else _
        rw [ite_eq_left hj]
        show dot (z.1.1.2.2 (h, sl j)) (vsA M x k t (h, j)) = _
        congr 1
        funext j'
        unfold vsA
        rw [ite_eq_left ⟨ht, fun u _ => by rw [← hj.1]; exact bat_ne (by omega) k u, hj.2⟩]
        exact congrFun (gX_leaf hr x (h, j) hj.1) j'
      · rw [ite_eq_right hj]
        show _ = if k = (sl j).succ ∧ (tm j : ℕ) = 0 then _ else _
        rw [ite_eq_right hj]
    refine (Finset.sum_congr rfl fun j _ => e1 j).trans ((sum_block (fun s t' : Fin r =>
      if k = s.succ ∧ (t' : ℕ) = 0 then dot (z.1.1.2.2 (h, s)) (VX x (h, s)) else 0)).trans ?_)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
    · by_cases hk : k = s.succ <;> simp [hk]
    · intro t' _ ht'
      exact ite_eq_right fun h => ht' (Fin.ext h.2)
    · intro h'; exact absurd (Finset.mem_univ _) h'

theorem phiA_last (hr : 2 ≤ r) (hb : 1 ≤ b) (hT : r ≤ T) (hM : T * r < M) (H tau lam : ℝ) (x : Pt (r + 1) b → Zc m r d T)
    (k : Fin (r + 1)) (z : Zc m r d T) : ((specA H tau lam m r d b M T).toCV T).φ x k ∅ z
      = sq H (YA x k z + lam * tk k (fun a => (x a).1.2.2.2) + tau * z.1.2.2.1) := by
  show scoreA H tau lam M T z (rdA z ((specA H tau lam m r d b M T).par x k ∅ T)) = _
  rw [par_eqA hr hb hM H tau lam x k le_rfl]
  show scoreA H tau lam M T z (app (rdY z (stA M x k T)) (code M k T : ℕ)) = _
  rw [scoreA_last H tau lam hM hT, polA_stA hr lam x k hT z]

theorem phiA_early (hr : 2 ≤ r) (hb : 1 ≤ b) (hM : T * r < M) (H tau lam : ℝ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1))
    (z : Zc m r d T) (t : Fin T) : ((specA H tau lam m r d b M T).toCV t).φ x k ∅ z = sq H (z.2 t) := by
  show scoreA H tau lam M T z (rdA z ((specA H tau lam m r d b M T).par x k ∅ t)) = _
  rw [par_eqA hr hb hM H tau lam x k t.2.le]
  show scoreA H tau lam M T z (app (rdY z (stA M x k t)) (code M k t : ℕ)) = _
  rw [scoreA_early H tau lam hM]

lemma YA_zero (x : Pt (r + 1) b → Zc m r d T) (z : Zc m r d T) :
    YA x 0 z = (√(m : ℝ))⁻¹ * ∑ h, z.1.2.1 h * ∏ s, dot (z.1.1.1 (h, s)) (WX x (h, s)) := by
  unfold YA
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
  intro s _
  exact ite_eq_right (Fin.succ_ne_zero s).symm

lemma YA_succ (x : Pt (r + 1) b → Zc m r d T) (s : Fin r) (z : Zc m r d T) :
    YA x s.succ z = (√(m : ℝ))⁻¹ * ∑ h, dot (z.1.1.2.2 (h, s)) (VX x (h, s)) := by
  unfold YA
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ite_eq_right (Fin.succ_ne_zero s), zero_add, Finset.sum_eq_single s]
  · rw [ite_eq_left rfl]
  · intro s' _ hs'
    exact ite_eq_right fun h => hs' (Fin.succ_injective _ h).symm
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem leaf_sum (hb : 1 ≤ b) (x : Pt (r + 1) b → Zc m r d T) (hx : ∀ p, (x p).1.1.2.2 = (x p).1.1.2.1) (s : Fin r) :
    ∑ i, YA x s.succ (x (s.succ, i)) = ∑ u, YA x 0 (x (0, u)) := by
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  have hL : ∑ i, YA x s.succ (x (s.succ, i)) = (√(m : ℝ))⁻¹ * ∑ h, ∑ i, dot ((x (s.succ, i)).1.1.2.1 (h, s)) (VX x (h, s)) := by
    simp only [YA_succ, hx]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hR : ∑ u, YA x 0 (x (0, u)) = (√(m : ℝ))⁻¹ * ∑ h, ∑ u, (x (0, u)).1.2.1 h * ∏ s, dot ((x (0, u)).1.1.1 (h, s)) (WX x (h, s)) := by
    simp only [YA_zero]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : ∑ i, dot ((x (s.succ, i)).1.1.2.1 (h, s)) (VX x (h, s)) = b * dot (WX x (h, s)) (VX x (h, s)) := by
    unfold WX fmB
    rw [dot_smul_left, dot_sum_left, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  have h2 : dot (WX x (h, s)) (VX x (h, s)) = (b : ℝ)⁻¹ * ∑ u, (x (0, u)).1.2.1 h * ∏ s', dot ((x (0, u)).1.1.1 (h, s')) (WX x (h, s')) := by
    have e : VX x (h, s) = fun j => (b : ℝ)⁻¹ * ∑ a, ((x (0, a)).1.2.1 h
        * ∏ s' ∈ univ.erase s, dot ((x (0, a)).1.1.1 (h, s')) (WX x (h, s'))) * (x (0, a)).1.1.1 (h, s) j := rfl
    rw [dot_comm, e, dot_smul_left, dot_sum_left]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dot_smul_left, mul_assoc, ← Finset.mul_prod_erase univ (fun s' => dot ((x (0, u)).1.1.1 (h, s')) (WX x (h, s'))) (Finset.mem_univ s)]
    ring
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]

end

end PolyPrice.Asym
