import CVNet.TransformerOptimizer
/-! # The Transformer with dropout

One training pass of the network of `tfOut` with random factors at the usual places. `TfNoise c f` holds the factors of one pass:

* `emb p i`: the state after the embedding layer, position `p`, coordinate `i`;
* `att l h p q`: the attention probability of head `h` in block `l` from position `p` to position `q`;
* `res l a p i`: the output of the attention layer (`a = 0`) or of the feed-forward layer (`a = 1`) of block `l`, before it is added to the residual stream;
* `top i`: the state that enters the classifier;
* `lora p j`: the input of the adapted matrices on the LoRA path, `W x + s B A (lora p ⊙ x)`; the index `j` contains the number of the matrix;
* `tok`: a change of the input (masked tokens, dropped words, truncation).

Dropout with rate `r` sets each factor to `0` with probability `r` and to `1 / (1 - r)` otherwise (`dropoutNoise`, `dropoutLaw`).

* `tfNoisyScores`: the network with the factors; `tfNoisyScores_none`: with all factors equal to one it is the network of the other theorems;
* `temperate_tfNoisyScores`: for every choice of the factors the scores are smooth functions of the weights with derivatives of polynomial growth. -/

open MeasureTheory Finset Function

namespace CVNet

/-- The random factors of one training pass. -/
structure TfNoise (c : TfCfg) (f : FtPlan (TfIx c)) where
  tok : TfSide c → TfSide c
  emb : Fin c.N → Fin c.m → ℝ
  att : Fin c.L → Fin c.H → Fin c.N → Fin c.N → ℝ
  res : Fin c.L → Fin 2 → Fin c.N → Fin c.m → ℝ
  top : Fin c.m → ℝ
  lora : Fin c.N → f.Q' → ℝ

/-- No noise: the input is not changed and all factors are one. -/
def TfNoise.none (c : TfCfg) (f : FtPlan (TfIx c)) : TfNoise c f where
  tok s := s
  emb _ _ := 1
  att _ _ _ _ := 1
  res _ _ _ _ := 1
  top _ := 1
  lora _ _ := 1

/-! ## The network -/

section block
variable (c : BlkCfg) {N : ℕ}

/-- Attention score of head `h` between the positions `p` and `q`; `par p` are the weights used at position `p` (they depend on the position through LoRA dropout only). -/
noncomputable def dropS (rot : Fin N → Fin c.k → Fin c.k → ℝ) (par : Fin N → BlkIx c → ℝ) (x : Fin N → Fin c.m → ℝ) (h : Fin c.H) (p q : Fin N) : ℝ :=
  (∑ i, (∑ j, rot p i j * blkQK c (par p) x 0 h p j) * (∑ j, rot q i j * blkQK c (par q) x 1 h q j)) * (√c.k)⁻¹

/-- Attention with dropout of the attention probabilities. -/
noncomputable def dropAtt (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (par : Fin N → BlkIx c → ℝ) (att : Fin c.H → Fin N → Fin N → ℝ) (x : Fin N → Fin c.m → ℝ)
    (p : Fin N) (i : Fin c.m) : ℝ :=
  (∑ h, ∑ j, par p (.out i h j) * ∑ q, att h p q * smax (mask p) (dropS c rot par x h p) q * blkQKV c (par q) x 2 h q j) + par p (.outB i)

/-- One block with dropout. Pre-norm: `y = x + drop(Att(LN₀ x))`, `x' = y + drop(FF(LN₁ y))`; post-norm: `y = LN₀(x + drop(Att x))`, `x' = LN₁(y + drop(FF y))`. -/
noncomputable def dropBlk (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (par : Fin N → BlkIx c → ℝ) (att : Fin c.H → Fin N → Fin N → ℝ)
    (res : Fin 2 → Fin N → Fin c.m → ℝ) (x : Fin N → Fin c.m → ℝ) : Fin N → Fin c.m → ℝ :=
  if c.pre then
    let y := fun p i => x p i + res 0 p i * dropAtt c rot mask par att (fun p => blkNorm c (par p) 0 (x p)) p i
    fun p i => y p i + res 1 p i * blkFF c (par p) (blkNorm c (par p) 1 (y p)) i
  else
    let y := fun p => blkNorm c (par p) 0 fun i => x p i + res 0 p i * dropAtt c rot mask par att x p i
    fun p => blkNorm c (par p) 1 fun i => y p i + res 1 p i * blkFF c (par p) (y p) i

theorem dropBlk_one (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (par : BlkIx c → ℝ) (x : Fin N → Fin c.m → ℝ) :
    dropBlk c rot mask (fun _ => par) (fun _ _ _ => 1) (fun _ _ _ => 1) x = blk c rot mask par x := by
  have h1 : ∀ x : Fin N → Fin c.m → ℝ, dropAtt c rot mask (fun _ => par) (fun _ _ _ => 1) x = blkAtt c rot mask par x := fun x => by
    funext p i
    unfold dropAtt blkAtt
    simp only [one_mul]
    rfl
  unfold dropBlk blk
  simp only [h1, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c} {par : Fin N → BlkIx c → E → ℝ} (hpar : ∀ p ix, (par p ix).HasTemperateGrowth)
include hpar

theorem temperate_dropS (rot : Fin N → Fin c.k → Fin c.k → ℝ) {x : Fin N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (h : Fin c.H) (p q : Fin N) :
    (fun e => dropS c rot (fun p ix => par p ix e) (fun p i => x p i e) h p q).HasTemperateGrowth := by
  have h1 : ∀ (a : Fin 2) (p : Fin N) (i : Fin c.k), (fun e => ∑ j, rot p i j * blkQK c (fun ix => par p ix e) (fun p i => x p i e) a h p j).HasTemperateGrowth := fun a p i =>
    HasTemperateGrowth.sum fun j _ => (HasTemperateGrowth.const (rot p i j)).fun_mul (tok_temperate_blkQK (hpar p) hx a h p j)
  have h2 : (fun e => ∑ i, (∑ j, rot p i j * blkQK c (fun ix => par p ix e) (fun p i => x p i e) 0 h p j)
      * (∑ j, rot q i j * blkQK c (fun ix => par q ix e) (fun p i => x p i e) 1 h q j)).HasTemperateGrowth :=
    HasTemperateGrowth.sum fun i _ => (h1 0 p i).fun_mul (h1 1 q i)
  exact h2.fun_mul (HasTemperateGrowth.const _)

theorem temperate_dropAtt (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (att : Fin c.H → Fin N → Fin N → ℝ) {x : Fin N → Fin c.m → E → ℝ}
    (hx : ∀ p i, (x p i).HasTemperateGrowth) (p : Fin N) (i : Fin c.m) : (fun e => dropAtt c rot mask (fun p ix => par p ix e) att (fun p i => x p i e) p i).HasTemperateGrowth := by
  have h1 : ∀ (h : Fin c.H) (q : Fin N), (fun e => smax (mask p) (dropS c rot (fun p ix => par p ix e) (fun p i => x p i e) h p) q).HasTemperateGrowth := fun h q =>
    tok_temperate_smax (mask p) (g := fun q e => dropS c rot (fun p ix => par p ix e) (fun p i => x p i e) h p q) (fun q => temperate_dropS hpar rot hx h p q) q
  have h2 : ∀ (h : Fin c.H) (j : Fin c.k), (fun e => ∑ q, att h p q * smax (mask p) (dropS c rot (fun p ix => par p ix e) (fun p i => x p i e) h p) q
      * blkQKV c (fun ix => par q ix e) (fun p i => x p i e) 2 h q j).HasTemperateGrowth := fun h j =>
    HasTemperateGrowth.sum fun q _ => ((HasTemperateGrowth.const _).fun_mul (h1 h q)).fun_mul (tok_temperate_blkQKV (hpar q) hx 2 h q j)
  have h3 : ∀ h : Fin c.H, (fun e => ∑ j, par p (.out i h j) e * ∑ q, att h p q * smax (mask p) (dropS c rot (fun p ix => par p ix e) (fun p i => x p i e) h p) q
      * blkQKV c (fun ix => par q ix e) (fun p i => x p i e) 2 h q j).HasTemperateGrowth := fun h => HasTemperateGrowth.sum fun j _ => (hpar p (.out i h j)).fun_mul (h2 h j)
  exact (HasTemperateGrowth.sum fun h _ => h3 h).fun_add (hpar p (.outB i))

theorem temperate_dropBlk (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (att : Fin c.H → Fin N → Fin N → ℝ) (res : Fin 2 → Fin N → Fin c.m → ℝ)
    {x : Fin N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (p : Fin N) (i : Fin c.m) :
    (fun e => dropBlk c rot mask (fun p ix => par p ix e) att res (fun p i => x p i e) p i).HasTemperateGrowth := by
  by_cases hc : c.pre
  · have hy : ∀ p i, (fun e => x p i e + res 0 p i * dropAtt c rot mask (fun p ix => par p ix e) att (fun p => blkNorm c (fun ix => par p ix e) 0 (fun i => x p i e)) p i).HasTemperateGrowth :=
      fun p i => (hx p i).fun_add ((HasTemperateGrowth.const _).fun_mul (temperate_dropAtt hpar rot mask att (x := fun p i e => blkNorm c (fun ix => par p ix e) 0 (fun i => x p i e) i)
        (fun p i => tok_temperate_blkNorm (hpar p) 0 (hx p) i) p i))
    have h2 := (hy p i).fun_add ((HasTemperateGrowth.const (res 1 p i)).fun_mul (tok_temperate_blkFF (hpar p) (fun i => tok_temperate_blkNorm (hpar p) 1 (hy p) i) i))
    simp only [dropBlk, hc, ite_true]
    exact h2
  · have hy : ∀ p i, (fun e => blkNorm c (fun ix => par p ix e) 0 (fun i => x p i e + res 0 p i * dropAtt c rot mask (fun p ix => par p ix e) att (fun p i => x p i e) p i) i).HasTemperateGrowth :=
      fun p i => tok_temperate_blkNorm (hpar p) 0 (fun i => (hx p i).fun_add ((HasTemperateGrowth.const _).fun_mul (temperate_dropAtt hpar rot mask att hx p i))) i
    have h2 := tok_temperate_blkNorm (hpar p) 1 (fun i => (hy p i).fun_add ((HasTemperateGrowth.const (res 1 p i)).fun_mul (tok_temperate_blkFF (hpar p) (hy p) i))) i
    simp only [dropBlk, hc, Bool.false_eq_true, ite_false]
    exact h2

end block

section net
variable (c : TfCfg) {f : FtPlan (TfIx c)}

/-- The state after the first `l` blocks. -/
noncomputable def dropState (ω : TfNoise c f) (mask : Fin c.N → Finset (Fin c.N)) (par : Fin c.N → TfIx c → ℝ) (x : Fin c.N → Fin c.m → ℝ) : ℕ → Fin c.N → Fin c.m → ℝ
  | 0 => x
  | l + 1 => if hl : l < c.L then dropBlk c.toBlkCfg c.rot mask (fun p ix => par p (.blk ⟨l, hl⟩ ix)) (ω.att ⟨l, hl⟩) (ω.res ⟨l, hl⟩) (dropState ω mask par x l) else dropState ω mask par x l

/-- The state at the read position, after the last normalisation (pre-norm) or the pooling layer. -/
noncomputable def dropTop (ω : TfNoise c f) (s : TfSide c) (par : Fin c.N → TfIx c → ℝ) (i : Fin c.m) : ℝ :=
  let g := dropState c ω (fun p => univ.filter fun q => s.2.1 p q) par (fun p i => ω.emb p i * tfIn c s (par p) (fun _ _ => 0) p i) c.L s.2.2
  let g' := if c.pre then tfNorm c (par s.2.2) g else g
  if c.pool then Real.tanh ((∑ j, par s.2.2 (.poolW i j) * g' j) + par s.2.2 (.poolB i)) else g' i

/-- **The classifier with dropout**, score of class `a`. -/
noncomputable def dropOut (ω : TfNoise c f) (s : TfSide c) (par : Fin c.N → TfIx c → ℝ) (a : Fin c.C) : ℝ :=
  (∑ i, par s.2.2 (.headW a i) * (ω.top i * dropTop c ω s par i)) + par s.2.2 (.headB a)

theorem dropOut_none (s : TfSide c) (par : TfIx c → ℝ) (a : Fin c.C) : dropOut c (TfNoise.none c f) s (fun _ => par) a = tfOut c s par (fun _ _ => 0) a := by
  have h1 : ∀ (mask : Fin c.N → Finset (Fin c.N)) (x : Fin c.N → Fin c.m → ℝ) (l : ℕ), dropState c (TfNoise.none c f) mask (fun _ => par) x l = tfState c mask par x l := fun mask x l => by
    induction l with
    | zero => rfl
    | succ l ih =>
      by_cases hl : l < c.L
      · simp only [dropState, tfState, hl, dite_true]
        rw [ih]
        exact dropBlk_one c.toBlkCfg c.rot mask _ _
      · simp only [dropState, tfState, hl, dite_false]
        exact ih
  have h2 : (fun p i => (TfNoise.none c f).emb p i * tfIn c s par (fun _ _ => 0) p i) = tfIn c s par fun _ _ => 0 := by
    funext p i
    exact one_mul _
  have h3 : ∀ i, dropTop c (TfNoise.none c f) s (fun _ => par) i = tfTop c s par (fun _ _ => 0) i := fun i => by
    unfold dropTop tfTop
    simp only [h2, h1]
  unfold dropOut tfOut
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [h3]
  congr 1
  exact one_mul _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c} {par : Fin c.N → TfIx c → E → ℝ} (hpar : ∀ p ix, (par p ix).HasTemperateGrowth)
include hpar

theorem temperate_dropState (ω : TfNoise c f) (mask : Fin c.N → Finset (Fin c.N)) {x : Fin c.N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (l : ℕ) :
    ∀ p i, (fun e => dropState c ω mask (fun p ix => par p ix e) (fun p i => x p i e) l p i).HasTemperateGrowth := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    intro p i
    by_cases hl : l < c.L
    · simp only [dropState, hl, dite_true]
      exact temperate_dropBlk (c := c.toBlkCfg) (par := fun p ix => par p (.blk ⟨l, hl⟩ ix)) (fun p ix => hpar p _) c.rot mask (ω.att ⟨l, hl⟩) (ω.res ⟨l, hl⟩)
        (x := fun p i e => dropState c ω mask (fun p ix => par p ix e) (fun p i => x p i e) l p i) ih p i
    · simp only [dropState, hl, dite_false]
      exact ih p i

theorem temperate_dropTop (ω : TfNoise c f) (s : TfSide c) (i : Fin c.m) : (fun e => dropTop c ω s (fun p ix => par p ix e) i).HasTemperateGrowth := by
  have h0 : ∀ p i, (fun e => ω.emb p i * tfIn c s (fun ix => par p ix e) (fun _ _ => 0) p i).HasTemperateGrowth := fun p i =>
    (HasTemperateGrowth.const _).fun_mul (tok_temperate_tfIn (hpar p) s (x := fun _ _ _ => 0) (fun _ _ => HasTemperateGrowth.const _) p i)
  have h1 : ∀ i, (fun e => dropState c ω (fun p => univ.filter fun q => s.2.1 p q) (fun p ix => par p ix e)
      (fun p i => ω.emb p i * tfIn c s (fun ix => par p ix e) (fun _ _ => 0) p i) c.L s.2.2 i).HasTemperateGrowth := fun i =>
    temperate_dropState hpar ω _ (x := fun p i e => ω.emb p i * tfIn c s (fun ix => par p ix e) (fun _ _ => 0) p i) h0 c.L s.2.2 i
  have h2 : ∀ i, (fun e => (if c.pre then tfNorm c (fun ix => par s.2.2 ix e) (dropState c ω (fun p => univ.filter fun q => s.2.1 p q) (fun p ix => par p ix e)
      (fun p i => ω.emb p i * tfIn c s (fun ix => par p ix e) (fun _ _ => 0) p i) c.L s.2.2)
        else dropState c ω (fun p => univ.filter fun q => s.2.1 p q) (fun p ix => par p ix e)
          (fun p i => ω.emb p i * tfIn c s (fun ix => par p ix e) (fun _ _ => 0) p i) c.L s.2.2) i).HasTemperateGrowth := by
    intro i
    by_cases hc : c.pre
    · simp only [hc, ite_true]
      exact tok_temperate_tfNorm (hpar s.2.2) h1 i
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact h1 i
  by_cases hc : c.pool
  · simp only [dropTop, hc, ite_true]
    exact tg_temperate_tanh.comp (tok_temperate_aff univ (fun j => hpar s.2.2 (.poolW i j)) h2 (hpar s.2.2 (.poolB i)))
  · simp only [dropTop, hc, Bool.false_eq_true, ite_false]
    exact h2 i

theorem temperate_dropOut (ω : TfNoise c f) (s : TfSide c) (a : Fin c.C) : (fun e => dropOut c ω s (fun p ix => par p ix e) a).HasTemperateGrowth :=
  tok_temperate_aff univ (fun i => hpar s.2.2 (.headW a i)) (fun i => (HasTemperateGrowth.const (ω.top i)).fun_mul (temperate_dropTop hpar ω s i)) (hpar s.2.2 (.headB a))

end net

/-! ## Fine-tuning with dropout -/

/-- The weights of the network when the trainable parameters are `u = (B, A, …)`, with the factors `lora j` on the input of the LoRA path: `W x + s B A (lora ⊙ x)`. -/
noncomputable def FtPlan.wtDrop {I : Type} (f : FtPlan I) (lora : f.Q' → ℝ) (w : I → ℝ) (u : f.Ix → ℝ) (ix : I) : ℝ :=
  w ix + (match f.adapt ix with
    | some (i, j) => f.s * ∑ ρ, u (.inl (i, ρ)) * (u (.inr (.inl (ρ, j))) * lora j)
    | none => 0) + ∑ a ∈ f.free ix, u (.inr (.inr a))

theorem FtPlan.wtDrop_one {I : Type} (f : FtPlan I) (w : I → ℝ) (u : f.Ix → ℝ) (ix : I) : f.wtDrop (fun _ => 1) w u ix = f.wt w u ix := by
  unfold FtPlan.wtDrop FtPlan.wt
  rcases f.adapt ix with _ | ⟨i, j⟩
  · rfl
  · simp only [mul_one]

theorem temperate_wtDrop {I : Type} (f : FtPlan I) (lora : f.Q' → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : I → E → ℝ} {u : f.Ix → E → ℝ}
    (hw : ∀ ix, (w ix).HasTemperateGrowth) (hu : ∀ ix, (u ix).HasTemperateGrowth) (ix : I) : (fun e => f.wtDrop lora (fun ix => w ix e) (fun ix => u ix e) ix).HasTemperateGrowth := by
  unfold FtPlan.wtDrop
  refine ((hw ix).fun_add ?_).fun_add (HasTemperateGrowth.sum fun a _ => hu _)
  rcases f.adapt ix with _ | ⟨i, j⟩
  · exact HasTemperateGrowth.const _
  · exact (HasTemperateGrowth.const _).fun_mul (HasTemperateGrowth.sum fun ρ _ => (hu _).fun_mul ((hu _).fun_mul (HasTemperateGrowth.const _)))

section scores
variable (c : TfCfg) (f : FtPlan (TfIx c))

/-- **Score of class `a` in a training pass with the noise `ω`**: input `s`, frozen base `w₀`, trainable parameters `θ`. -/
noncomputable def tfNoisyScores (w₀ : EuclideanSpace ℝ (TfIx c)) (ω : TfNoise c f) (θ : EuclideanSpace ℝ f.Ix) (s : TfSide c) (a : Fin c.C) : ℝ :=
  dropOut c ω (ω.tok s) (fun p => f.wtDrop (ω.lora p) (fun ix => w₀ ix) fun j => θ j) a

/-- Without noise this is the network of the other theorems. -/
theorem tfNoisyScores_none (w₀ : EuclideanSpace ℝ (TfIx c)) (θ : EuclideanSpace ℝ f.Ix) (s : TfSide c) (a : Fin c.C) :
    tfNoisyScores c f w₀ (TfNoise.none c f) θ s a = tfScores c f w₀ θ s a := by
  have h1 : (fun p : Fin c.N => f.wtDrop ((TfNoise.none c f).lora p) (fun ix => w₀ ix) fun j => θ j) = fun _ => f.wt (fun ix => w₀ ix) fun j => θ j :=
    funext fun p => funext fun ix => f.wtDrop_one _ _ ix
  unfold tfNoisyScores tfScores
  rw [h1]
  exact dropOut_none c s _ a

/-- For fixed noise the scores of the network are smooth in the frozen weights and the trained parameters, with derivatives of polynomial growth. -/
theorem temperate_tfNoisyScores (ω : TfNoise c f) (s : TfSide c) (a : Fin c.C) :
    (fun q : EuclideanSpace ℝ (TfIx c) × EuclideanSpace ℝ f.Ix => tfNoisyScores c f q.1 ω q.2 s a).HasTemperateGrowth := by
  have h1 : ∀ ix : TfIx c, (fun q : EuclideanSpace ℝ (TfIx c) × EuclideanSpace ℝ f.Ix => q.1 ix).HasTemperateGrowth := fun ix =>
    ((EuclideanSpace.proj ix : EuclideanSpace ℝ (TfIx c) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (TfIx c)) (EuclideanSpace ℝ f.Ix))).hasTemperateGrowth
  have h2 : ∀ j : f.Ix, (fun q : EuclideanSpace ℝ (TfIx c) × EuclideanSpace ℝ f.Ix => q.2 j).HasTemperateGrowth := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℝ f.Ix →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (TfIx c)) (EuclideanSpace ℝ f.Ix))).hasTemperateGrowth
  exact temperate_dropOut (fun p ix => temperate_wtDrop f (ω.lora p) h1 h2 ix) ω (ω.tok s) a

end scores

/-! ## Dropout -/

/-- The places where dropout acts. -/
inductive DropSite (c : TfCfg) (f : FtPlan (TfIx c))
  | emb (p : Fin c.N) (i : Fin c.m)
  | att (l : Fin c.L) (h : Fin c.H) (p q : Fin c.N)
  | res (l : Fin c.L) (a : Fin 2) (p : Fin c.N) (i : Fin c.m)
  | top (i : Fin c.m)
  | lora (p : Fin c.N) (j : f.Q')

instance (c : TfCfg) (f : FtPlan (TfIx c)) : Finite (DropSite c f) :=
  Finite.of_surjective (fun s : (Fin c.N × Fin c.m) ⊕ (Fin c.L × Fin c.H × Fin c.N × Fin c.N) ⊕ (Fin c.L × Fin 2 × Fin c.N × Fin c.m) ⊕ Fin c.m ⊕ (Fin c.N × f.Q') =>
    match s with
    | .inl (p, i) => DropSite.emb p i
    | .inr (.inl (l, h, p, q)) => .att l h p q
    | .inr (.inr (.inl (l, a, p, i))) => .res l a p i
    | .inr (.inr (.inr (.inl i))) => .top i
    | .inr (.inr (.inr (.inr (p, j)))) => .lora p j) fun d => by
    cases d with
    | emb p i => exact ⟨.inl (p, i), rfl⟩
    | att l h p q => exact ⟨.inr (.inl (l, h, p, q)), rfl⟩
    | res l a p i => exact ⟨.inr (.inr (.inl (l, a, p, i))), rfl⟩
    | top i => exact ⟨.inr (.inr (.inr (.inl i))), rfl⟩
    | lora p j => exact ⟨.inr (.inr (.inr (.inr (p, j)))), rfl⟩

noncomputable instance (c : TfCfg) (f : FtPlan (TfIx c)) : Fintype (DropSite c f) := Fintype.ofFinite _

/-- The rates of dropout: hidden states (embeddings and branch outputs), attention probabilities, input of the classifier, input of the LoRA path. -/
structure DropRates where
  hidden : ℝ
  att : ℝ
  top : ℝ
  lora : ℝ

/-- The rate at a place. -/
def DropRates.rate (r : DropRates) {c : TfCfg} {f : FtPlan (TfIx c)} : DropSite c f → ℝ
  | .emb _ _ => r.hidden
  | .att _ _ _ _ => r.att
  | .res _ _ _ _ => r.hidden
  | .top _ => r.top
  | .lora _ _ => r.lora

/-- **Dropout**: the factor at a place is `0` if the bit of the place is set (dropped) and `1 / (1 - rate)` if not. -/
noncomputable def dropoutNoise (c : TfCfg) (f : FtPlan (TfIx c)) (r : DropRates) (bits : DropSite c f → Bool) : TfNoise c f where
  tok s := s
  emb p i := if bits (.emb p i) then 0 else (1 - r.rate (.emb p i : DropSite c f))⁻¹
  att l h p q := if bits (.att l h p q) then 0 else (1 - r.rate (.att l h p q : DropSite c f))⁻¹
  res l a p i := if bits (.res l a p i) then 0 else (1 - r.rate (.res l a p i : DropSite c f))⁻¹
  top i := if bits (.top i) then 0 else (1 - r.rate (.top i : DropSite c f))⁻¹
  lora p j := if bits (.lora p j) then 0 else (1 - r.rate (.lora p j : DropSite c f))⁻¹

/-- A bit that is set with probability `r`. -/
noncomputable def bitLaw (r : ℝ) : Measure Bool := ENNReal.ofReal r • Measure.dirac true + ENNReal.ofReal (1 - r) • Measure.dirac false

theorem isProbabilityMeasure_bitLaw {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : IsProbabilityMeasure (bitLaw r) := ⟨by
  unfold bitLaw
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h0 (by linarith),
    add_sub_cancel, ENNReal.ofReal_one]⟩

/-- **The law of dropout**: independent bits for every fold, every step and every place, set with the probability given by the rate. -/
noncomputable def dropoutLaw (c : TfCfg) (f : FtPlan (TfIx c)) (r : DropRates) (K T : ℕ) : Measure (Fin K → Fin T → DropSite c f → Bool) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun d => bitLaw (r.rate d)

/-- The rates are probabilities. -/
structure DropRates.Valid (r : DropRates) : Prop where
  hidden : 0 ≤ r.hidden ∧ r.hidden < 1
  att : 0 ≤ r.att ∧ r.att < 1
  top : 0 ≤ r.top ∧ r.top < 1
  lora : 0 ≤ r.lora ∧ r.lora < 1

theorem DropRates.Valid.rate {r : DropRates} (h : r.Valid) {c : TfCfg} {f : FtPlan (TfIx c)} (d : DropSite c f) : 0 ≤ r.rate d ∧ r.rate d < 1 := by
  cases d with
  | emb p i => exact h.hidden
  | att l h' p q => exact h.att
  | res l a p i => exact h.hidden
  | top i => exact h.top
  | lora p j => exact h.lora

/-- For rates in `[0, 1)` the law of dropout is a probability measure. -/
theorem isProbabilityMeasure_dropoutLaw (c : TfCfg) (f : FtPlan (TfIx c)) {r : DropRates} (h : r.Valid) (K T : ℕ) : IsProbabilityMeasure (dropoutLaw c f r K T) := by
  have h1 : ∀ d : DropSite c f, IsProbabilityMeasure (bitLaw (r.rate d)) := fun d => isProbabilityMeasure_bitLaw (h.rate d).1 (h.rate d).2.le
  unfold dropoutLaw
  infer_instance

end CVNet
