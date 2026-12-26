import CVNet.TwoFolds.Width
/-! # Two folds suffice: one forward and one backward pass -/

open MeasureTheory Finset

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- Curvature of step `t` applied to the direction `ϑ`, training points without `G`, evaluated at
the trajectory point `p t`. -/
noncomputable def curvOn (x : Pt K b → Z) (m : Fin K) (p : ℕ → Θ) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts m G, S.wt m t s • (ContinuousLinearMap.adjoint (S.read (x s)))
    (fderiv ℝ (S.grad (x s)) (S.read (x s) (p t)) (S.read (x s) ϑ))

/-- Transpose of this map. -/
noncomputable def curvTOn (x : Pt K b → Z) (m : Fin K) (p : ℕ → Θ) (G : Finset (Pt K b)) (t : ℕ) (u : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts m G, S.wt m t s • (ContinuousLinearMap.adjoint (S.read (x s)))
    ((ContinuousLinearMap.adjoint (fderiv ℝ (S.grad (x s)) (S.read (x s) (p t)))) (S.read (x s) u))

/-- Gradient term of the source `j` at step `t`. -/
noncomputable def forceOn (x : Pt K b → Z) (m : Fin K) (p : ℕ → Θ) (t : ℕ) (j : Pt K b) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • S.wt m t j • (ContinuousLinearMap.adjoint (S.read (x j))) (S.grad (x j) (S.read (x j) (p t)))

/-- Gradient in the parameters of the evaluation loss at the point `i`, taken at the parameter
`θ`. -/
noncomputable def readOn (x : Pt K b → Z) (θ : Θ) (i : Pt K b) : Θ :=
  (ContinuousLinearMap.adjoint (S.read (x i)))
    ((ContinuousLinearMap.adjoint (fderiv ℝ (S.score (x i)) (S.read (x i) θ))) (1 : ℝ))

/-- A forward pass: training linearised along the trajectory `p`, with a forcing `f t` at every
step; step sizes, momentum and weight decay as in training. -/
noncomputable def fwdOn (x : Pt K b → Z) (m : Fin K) (p : ℕ → Θ) (G : Finset (Pt K b)) (f : ℕ → Θ) : ℕ → Θ × Θ
  | 0 => (0, 0)
  | t + 1 =>
    let v := fwdOn x m p G f t
    let g := S.curvOn x m p G t v.1 + f t
    let mo := S.mom t • v.2 + g
    (S.keep t • v.1 - S.lr t • mo - S.ext t • g, mo)

/-- A backward pass from the end point and the direction `ν` along the trajectory `q`; term `r`
is the adjoint (parameters, momentum) after `r` steps. -/
noncomputable def bwdOn (x : Pt K b → Z) (m : Fin K) (q : ℕ → Θ) (G : Finset (Pt K b)) (T : ℕ) (ν : Θ) : ℕ → Θ × Θ
  | 0 => (ν, 0)
  | r + 1 =>
    let v := bwdOn x m q G T ν r
    let t := T - (r + 1)
    (S.keep t • v.1 + S.curvTOn x m q G t (v.2 - (S.lr t + S.ext t) • v.1), S.mom t • (v.2 - S.lr t • v.1))

/-- The signs at the sources of fold `l`, set to zero at points that were not drawn. -/
def signPadOn (Al : Finset (Fin b)) (ε : Fin b → Bool) (u : Fin b) : ℝ := if u ∈ Al then sg (ε u) else 0

/-- The points of fold `m` with position in `A`. -/
def foldPts (K : ℕ) {b : ℕ} (m : Fin K) (A : Finset (Fin b)) : Finset (Pt K b) := univ.filter fun p => p.1 = m ∧ p.2 ∈ A

/-- End point of the forward pass along the trajectory `p` of fold `k`; the forcing is the sum of
the gradients of the `h` sources of fold `l` times their signs. -/
noncomputable def pairFwd (T : ℕ) (k l : Fin K) (x : Pt K b → Z) (Al : Finset (Fin b)) (ε : Fin b → Bool) (p : ℕ → Θ) : Θ :=
  (S.fwdOn x k p (foldPts K l Al) (fun t => ∑ j ∈ Al, sg (ε j) • S.forceOn x k p t (l, j)) T).1

/-- Seed of the backward pass: the readout directions of all of fold `l` with coefficients "signs
extended by zero, then leave-one-out centred". -/
noncomputable def pairSeed (T : ℕ) (l : Fin K) (x : Pt K b → Z) (Al : Finset (Fin b)) (ε : Fin b → Bool) (q : ℕ → Θ) : Θ :=
  ∑ u : Fin b, looCenter (signPadOn Al ε) u • S.readOn x (q T) (l, u)

/-- Multiplier of step `t` given by the backward pass along the trajectory `q` of fold `l`; the
sources of fold `k` are removed from the curvature. -/
noncomputable def pairBwd (T : ℕ) (k l : Fin K) (x : Pt K b → Z) (Ak Al : Finset (Fin b)) (ε : Fin b → Bool) (q : ℕ → Θ)
    (t : ℕ) : Θ :=
  let v := S.bwdOn x l q (foldPts K k Ak) T (S.pairSeed T l x Al ε q) (T - (t + 1))
  v.2 - (S.lr t + S.ext t) • v.1

/-- The two-pass program. Its input: the parameter trajectories `p` (fold `k`) and `q` (fold
`l`), the data, the source sets of the two folds and the signs of fold `l`. -/
noncomputable def twoPass (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (Ak Al : Finset (Fin b)) (ε : Fin b → Bool) (p q : ℕ → Θ) : ℝ :=
  (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
    ∑ i ∈ Ak, looCenter (fun u => inner ℝ (S.readOn x (p T) (k, u)) (S.pairFwd T k l x Al ε p)) i
      * ∑ t ∈ range T, inner ℝ (S.pairBwd T k l x Ak Al ε q t) (S.forceOn x l q t (k, i)))

theorem fwdOn_par (x : Pt K b → Z) (m : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) :
    S.tanF 1 x m G f t = S.fwdOn x m (S.par x m ∅) G f t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [tanF, fwdOn, one_smul, ← ih]; rfl

theorem bwdOn_par (x : Pt K b → Z) (m : Fin K) (G : Finset (Pt K b)) (T : ℕ) (ν : Θ) (r : ℕ) :
    S.adjR 1 x m G T ν r = S.bwdOn x m (S.par x m ∅) G T ν r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [adjR, adjStep, adjOut, bwdOn, one_smul, ← ih]; rfl

theorem remSet_eq_foldPts (a : Fin K → Finset (Fin b)) (l : Fin K) : remSet false a l = foldPts K l (a l) := remSet_false a l

theorem pairFwd_par (T : ℕ) (k l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    S.foldFwd T x a ξ k l = S.pairFwd T k l x (a l) (fun j => ξ (l, j)) (S.par x k ∅) := by
  unfold foldFwd pairFwd
  rw [S.fwdOn_par, remSet_eq_foldPts]
  rfl

theorem pairSeed_par (T : ℕ) (l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    S.foldSeed T x a ξ l = S.pairSeed T l x (a l) (fun j => ξ (l, j)) (S.par x l ∅) := rfl

theorem pairBwd_par (T : ℕ) (k l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (t : ℕ) :
    S.adj 1 x l (remSet false a k) T (S.foldSeed T x a ξ l) t
      = S.pairBwd T k l x (a k) (a l) (fun j => ξ (l, j)) (S.par x l ∅) t := by
  unfold adj pairBwd
  rw [S.bwdOn_par, remSet_eq_foldPts, S.pairSeed_par]
  rfl

theorem ChatPairRad_eq_twoPass (T h : ℕ) {k l : Fin K} (hkl : k ≠ l) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    S.ChatPairRad T h k l x a ξ
      = S.twoPass T h k l x (a k) (a l) (fun j => ξ (l, j)) (S.par x k ∅) (S.par x l ∅) := by
  unfold ChatPairRad twoPass
  refine congrArg (fun u : ℝ => (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) * u)) ?_
  refine sum_congr rfl fun i _ => ?_
  rw [S.fold_fwd T x a ξ hkl i, S.fold_bwd T x a ξ hkl i, S.pairFwd_par]
  simp only [S.pairBwd_par]
  rfl

theorem fwdOn_congr (x : Pt K b → Z) (m : Fin K) (G : Finset (Pt K b)) {p p' f f' : ℕ → Θ} (T : ℕ) (hp : ∀ t < T, p t = p' t)
    (hf : ∀ t < T, f t = f' t) : S.fwdOn x m p G f T = S.fwdOn x m p' G f' T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (fun s hs => hp s (hs.trans t.lt_succ_self)) fun s hs => hf s (hs.trans t.lt_succ_self)
    have h2 : ∀ ϑ, S.curvOn x m p G t ϑ = S.curvOn x m p' G t ϑ := fun ϑ => by unfold curvOn; rw [hp t t.lt_succ_self]
    simp only [fwdOn, h1, h2, hf t t.lt_succ_self]

theorem bwdOn_congr (x : Pt K b → Z) (m : Fin K) (G : Finset (Pt K b)) {q q' : ℕ → Θ} {T : ℕ} (ν : Θ) (hq : ∀ t < T, q t = q' t)
    (r : ℕ) (hr : r ≤ T) : S.bwdOn x m q G T ν r = S.bwdOn x m q' G T ν r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 : ∀ u, S.curvTOn x m q G (T - (r + 1)) u = S.curvTOn x m q' G (T - (r + 1)) u := fun u => by
      unfold curvTOn; rw [hq _ (by omega)]
    simp only [bwdOn, h1, h2]

theorem twoPass_congr (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (Ak Al : Finset (Fin b)) (ε : Fin b → Bool) {p p' q q' : ℕ → Θ}
    (hp : ∀ t ≤ T, p t = p' t) (hq : ∀ t ≤ T, q t = q' t) :
    S.twoPass T h k l x Ak Al ε p q = S.twoPass T h k l x Ak Al ε p' q' := by
  have h1 : ∀ t < T, ∀ j, S.forceOn x k p t j = S.forceOn x k p' t j := fun t ht j => by unfold forceOn; rw [hp t ht.le]
  have h2 : ∀ t < T, ∀ j, S.forceOn x l q t j = S.forceOn x l q' t j := fun t ht j => by unfold forceOn; rw [hq t ht.le]
  have h3 : S.pairFwd T k l x Al ε p = S.pairFwd T k l x Al ε p' := by
    unfold pairFwd
    rw [S.fwdOn_congr x k _ T (fun t ht => hp t ht.le) fun t ht => sum_congr rfl fun j _ => by rw [h1 t ht]]
  have h4 : S.pairSeed T l x Al ε q = S.pairSeed T l x Al ε q' := by unfold pairSeed; rw [hq T le_rfl]
  have h5 : ∀ t, S.pairBwd T k l x Ak Al ε q t = S.pairBwd T k l x Ak Al ε q' t := fun t => by
    unfold pairBwd
    rw [h4, S.bwdOn_congr x l _ _ (fun t ht => hq t ht.le) (T - (t + 1)) (Nat.sub_le _ _)]
  unfold twoPass
  rw [h3, hp T le_rfl]
  simp only [h5]
  refine congrArg (fun u : ℝ => (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) * u)) ?_
  refine sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun t ht => ?_)
  rw [h2 t (mem_range.1 ht)]

theorem twoPass_other (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (Ak Al : Finset (Fin b)) (ε : Fin b → Bool) (p q : ℕ → Θ)
    (init' : Fin K → Θ) (wt' : Fin K → ℕ → Pt K b → ℝ) (hk : wt' k = S.wt k) (hl : wt' l = S.wt l) :
    ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).twoPass T h k l x Ak Al ε p q = S.twoPass T h k l x Ak Al ε p q := by
  have c1 : ∀ (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ),
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).curvOn x k p G t ϑ = S.curvOn x k p G t ϑ := fun G t ϑ => by
    unfold curvOn; simp only [hk]
  have c2 : ∀ (G : Finset (Pt K b)) (t : ℕ) (u : Θ),
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).curvTOn x l q G t u = S.curvTOn x l q G t u := fun G t u => by
    unfold curvTOn; simp only [hl]
  have f1 : ∀ (t : ℕ) (j : Pt K b),
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).forceOn x k p t j = S.forceOn x k p t j := fun t j => by
    unfold forceOn; simp only [hk]
  have f2 : ∀ (t : ℕ) (j : Pt K b),
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).forceOn x l q t j = S.forceOn x l q t j := fun t j => by
    unfold forceOn; simp only [hl]
  have g1 : ∀ (G : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ),
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).fwdOn x k p G f t = S.fwdOn x k p G f t := fun G f t => by
    induction t with
    | zero => rfl
    | succ t ih => simp only [fwdOn, ih, c1]
  have g2 : ∀ (G : Finset (Pt K b)) (ν : Θ) (r : ℕ),
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).bwdOn x l q G T ν r = S.bwdOn x l q G T ν r := fun G ν r => by
    induction r with
    | zero => rfl
    | succ r ih => simp only [bwdOn, ih, c2]
  unfold twoPass pairFwd pairBwd
  simp only [f1, f2, g1, g2]
  rfl

theorem ChatPair_other (T h : ℕ) {k l : Fin K} (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool)
    (init' : Fin K → Θ) (wt' : Fin K → ℕ → Pt K b → ℝ) (ik : init' k = S.init k) (il : init' l = S.init l)
    (hk : wt' k = S.wt k) (hl : wt' l = S.wt l) :
    ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).ChatPair T h k l x a = S.ChatPair T h k l x a ∧
    ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).ChatPairRad T h k l x a ξ = S.ChatPairRad T h k l x a ξ := by
  have e : ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).only k l = S.only k l := by
    unfold only
    congr 1
    · funext m
      by_cases hm : m = k ∨ m = l
      · rw [ite_eq_left hm, ite_eq_left hm]
        rcases hm with rfl | rfl
        · exact ik
        · exact il
      · rw [ite_eq_right hm, ite_eq_right hm]
    · funext m t s
      by_cases hm : m = k ∨ m = l
      · rw [ite_eq_left hm, ite_eq_left hm]
        rcases hm with rfl | rfl
        · exact congrFun (congrFun hk t) s
        · exact congrFun (congrFun hl t) s
      · rw [ite_eq_right hm, ite_eq_right hm]
  have d : ∀ (i j : Pt K b), (i.1 = k ∨ i.1 = l) →
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).dcen T x a i j = S.dcen T x a i j := fun i j hi => by
    rw [← GDSpec.only_dcen _ T x a hi j, e, S.only_dcen T x a hi j]
  have d1 : ∀ i j : Fin b, ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).dcen T x a (k, i) (l, j)
      = S.dcen T x a (k, i) (l, j) := fun i j => d (k, i) (l, j) (Or.inl rfl)
  have d2 : ∀ i j : Fin b, ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).dcen T x a (l, j) (k, i)
      = S.dcen T x a (l, j) (k, i) := fun i j => d (l, j) (k, i) (Or.inr rfl)
  constructor
  · unfold ChatPair; simp only [d1, d2]
  · unfold ChatPairRad; simp only [d1, d2]

end GDSpec

theorem two_folds_two_pass (S : GDSpec Z Θ E K b) (T h : ℕ) {k l : Fin K} (hkl : k ≠ l) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    S.ChatPairRad T h k l x a ξ
        = S.twoPass T h k l x (a k) (a l) (fun j => ξ (l, j)) (fun t => S.par x k ∅ t) (fun t => S.par x l ∅ t) ∧
    (∀ p p' q q' : ℕ → Θ, (∀ t ≤ T, p t = p' t) → (∀ t ≤ T, q t = q' t) →
      S.twoPass T h k l x (a k) (a l) (fun j => ξ (l, j)) p q = S.twoPass T h k l x (a k) (a l) (fun j => ξ (l, j)) p' q') ∧
    (∀ (init' : Fin K → Θ) (wt' : Fin K → ℕ → Pt K b → ℝ), wt' k = S.wt k → wt' l = S.wt l → ∀ p q : ℕ → Θ,
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).twoPass T h k l x (a k) (a l) (fun j => ξ (l, j)) p q
        = S.twoPass T h k l x (a k) (a l) (fun j => ξ (l, j)) p q) ∧
    (∀ (init' : Fin K → Θ) (wt' : Fin K → ℕ → Pt K b → ℝ), init' k = S.init k → init' l = S.init l → wt' k = S.wt k → wt' l = S.wt l →
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).ChatPair T h k l x a = S.ChatPair T h k l x a ∧
      ({ S with init := init', wt := wt' } : GDSpec Z Θ E K b).ChatPairRad T h k l x a ξ = S.ChatPairRad T h k l x a ξ) :=
  ⟨S.ChatPairRad_eq_twoPass T h hkl x a ξ, fun _ _ _ _ hp hq => S.twoPass_congr T h k l x (a k) (a l) _ hp hq,
    fun init' wt' hk hl p q => S.twoPass_other T h k l x (a k) (a l) _ p q init' wt' hk hl,
    fun init' wt' ik il hk hl => S.ChatPair_other T h x a ξ init' wt' ik il hk hl⟩

end

end CVNet
