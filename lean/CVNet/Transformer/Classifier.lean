import CVNet.Transformer.Block
/-! # The transformer classifier: definition and smoothness -/

open Finset Function

namespace CVNet

/-- Structure of the classifier. `rot`: fixed matrices of the rotary position encoding (or the
identity); `pool`: whether a tanh pooling layer precedes the output. -/
structure TfCfg extends BlkCfg where
  L : ℕ
  N : ℕ
  V : ℕ
  C : ℕ
  pool : Bool
  rot : Fin N → Fin k → Fin k → ℝ

/-- Indices of all weights: word embeddings, position embeddings, gain and bias of the
normalisation after the embedding (post-normalisation) or at the end (pre-normalisation), the
weights of all blocks, the pooling layer, the classification head. -/
inductive TfIx (c : TfCfg)
  | emb (v : Fin c.V) (i : Fin c.m)
  | pos (p : Fin c.N) (i : Fin c.m)
  | gain (i : Fin c.m)
  | shift (i : Fin c.m)
  | blk (l : Fin c.L) (ix : BlkIx c.toBlkCfg)
  | poolW (i j : Fin c.m)
  | poolB (i : Fin c.m)
  | headW (a : Fin c.C) (i : Fin c.m)
  | headB (a : Fin c.C)
  deriving DecidableEq, Fintype

/-- The finite part of an input: vocabulary index at every position, mask (whether `p` sees `q`),
and readout position. -/
abbrev TfSide (c : TfCfg) := (Fin c.N → Fin c.V) × (Fin c.N → Fin c.N → Bool) × Fin c.N

section tf
variable (c : TfCfg)

/-- The normalisation after the embedding or at the end. -/
noncomputable def tfNorm (par : TfIx c → ℝ) (h : Fin c.m → ℝ) (i : Fin c.m) : ℝ :=
  par (.gain i) * (if c.rms then rmsNorm c.δ h i else layerNorm c.δ h i) + par (.shift i)

/-- State after the first `l` blocks. -/
noncomputable def tfState (mask : Fin c.N → Finset (Fin c.N)) (par : TfIx c → ℝ) (x : Fin c.N → Fin c.m → ℝ) :
    ℕ → Fin c.N → Fin c.m → ℝ
  | 0 => x
  | l + 1 => if hl : l < c.L then blk c.toBlkCfg c.rot mask (fun ix => par (.blk ⟨l, hl⟩ ix)) (tfState mask par x l)
      else tfState mask par x l

/-- State before the first block: continuous input plus word embedding plus position embedding,
normalised once in the post-normalisation case. -/
noncomputable def tfIn (s : TfSide c) (par : TfIx c → ℝ) (x : Fin c.N → Fin c.m → ℝ) (p : Fin c.N) (i : Fin c.m) : ℝ :=
  if c.pre then x p i + par (.emb (s.1 p) i) + par (.pos p i)
  else tfNorm c par (fun i => x p i + par (.emb (s.1 p) i) + par (.pos p i)) i

/-- State at the readout position after the final normalisation (pre-normalisation) or the
pooling layer (`pool`). -/
noncomputable def tfTop (s : TfSide c) (par : TfIx c → ℝ) (x : Fin c.N → Fin c.m → ℝ) (i : Fin c.m) : ℝ :=
  let g := tfState c (fun p => univ.filter fun q => s.2.1 p q) par (tfIn c s par x) c.L s.2.2
  let g' := if c.pre then tfNorm c par g else g
  if c.pool then Real.tanh ((∑ j, par (.poolW i j) * g' j) + par (.poolB i)) else g' i

/-- Output for class `a`. -/
noncomputable def tfOut (s : TfSide c) (par : TfIx c → ℝ) (x : Fin c.N → Fin c.m → ℝ) (a : Fin c.C) : ℝ :=
  (∑ i, par (.headW a i) * tfTop c s par x i) + par (.headB a)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c} {par : TfIx c → E → ℝ} (hpar : ∀ ix, (par ix).HasTemperateGrowth)
include hpar

theorem tok_temperate_tfNorm {h : Fin c.m → E → ℝ} (hh : ∀ i, (h i).HasTemperateGrowth) (i : Fin c.m) :
    (fun e => tfNorm c (fun ix => par ix e) (fun i => h i e) i).HasTemperateGrowth := by
  unfold tfNorm
  refine ((hpar _).fun_mul ?_).fun_add (hpar _)
  cases c.rms
  · simpa using tok_temperate_layerNorm c.δ_pos hh i
  · simpa using tok_temperate_rmsNorm c.δ_pos hh i

theorem tok_temperate_tfState (mask : Fin c.N → Finset (Fin c.N)) {x : Fin c.N → Fin c.m → E → ℝ}
    (hx : ∀ p i, (x p i).HasTemperateGrowth) (l : ℕ) :
    ∀ p i, (fun e => tfState c mask (fun ix => par ix e) (fun p i => x p i e) l p i).HasTemperateGrowth := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    intro p i
    by_cases hl : l < c.L
    · simp only [tfState, hl, dite_true]
      exact tok_temperate_blk (c := c.toBlkCfg) (par := fun ix => par (.blk ⟨l, hl⟩ ix)) (fun ix => hpar _) c.rot mask
        (x := fun p i e => tfState c mask (fun ix => par ix e) (fun p i => x p i e) l p i) ih p i
    · simp only [tfState, hl, dite_false]
      exact ih p i

theorem tok_temperate_tfIn (s : TfSide c) {x : Fin c.N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (p : Fin c.N)
    (i : Fin c.m) : (fun e => tfIn c s (fun ix => par ix e) (fun p i => x p i e) p i).HasTemperateGrowth := by
  have h1 : ∀ i, (fun e => x p i e + par (.emb (s.1 p) i) e + par (.pos p i) e).HasTemperateGrowth := fun i =>
    ((hx p i).fun_add (hpar _)).fun_add (hpar _)
  by_cases hc : c.pre
  · simp only [tfIn, hc, ite_true]
    exact h1 i
  · simp only [tfIn, hc, Bool.false_eq_true, ite_false]
    exact tok_temperate_tfNorm hpar h1 i

theorem tok_temperate_tfTop (s : TfSide c) {x : Fin c.N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (i : Fin c.m) :
    (fun e => tfTop c s (fun ix => par ix e) (fun p i => x p i e) i).HasTemperateGrowth := by
  have h1 : ∀ i, (fun e => tfState c (fun p => univ.filter fun q => s.2.1 p q) (fun ix => par ix e)
      (tfIn c s (fun ix => par ix e) (fun p i => x p i e)) c.L s.2.2 i).HasTemperateGrowth := fun i =>
    tok_temperate_tfState hpar _ (x := fun p i e => tfIn c s (fun ix => par ix e) (fun p i => x p i e) p i)
      (fun p i => tok_temperate_tfIn hpar s hx p i) c.L s.2.2 i
  have h2 : ∀ i, (fun e => (if c.pre then tfNorm c (fun ix => par ix e) (tfState c (fun p => univ.filter fun q => s.2.1 p q)
      (fun ix => par ix e) (tfIn c s (fun ix => par ix e) (fun p i => x p i e)) c.L s.2.2)
        else tfState c (fun p => univ.filter fun q => s.2.1 p q) (fun ix => par ix e)
          (tfIn c s (fun ix => par ix e) (fun p i => x p i e)) c.L s.2.2) i).HasTemperateGrowth := by
    intro i
    by_cases hc : c.pre
    · simp only [hc, ite_true]
      exact tok_temperate_tfNorm hpar h1 i
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact h1 i
  by_cases hc : c.pool
  · simp only [tfTop, hc, ite_true]
    exact tg_temperate_tanh.comp (tok_temperate_aff univ (fun j => hpar (.poolW i j)) h2 (hpar (.poolB i)))
  · simp only [tfTop, hc, Bool.false_eq_true, ite_false]
    exact h2 i

theorem tok_temperate_tfOut (s : TfSide c) {x : Fin c.N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (a : Fin c.C) :
    (fun e => tfOut c s (fun ix => par ix e) (fun p i => x p i e) a).HasTemperateGrowth :=
  tok_temperate_aff univ (fun i => hpar (.headW a i)) (fun i => tok_temperate_tfTop hpar s hx i) (hpar (.headB a))

end tf

/-- A fine-tuning plan: which weights get a low-rank adapter and which are trained directly; `I`
indexes all weights. `adapt ix = some (i, j)`: the weight `ix` is entry `(i, j)` of an adapted
matrix (`R'` and `Q'` collect the row and column indices of all adapted matrices, including the
number of the matrix). `free ix`: the trainable coordinates added to the weight `ix` (a finite
set, summed; several weights may share a coordinate, which is weight tying; the empty set means
not trained directly). A weight with `adapt = none` and `free` empty is frozen. `r` is the rank
and `s` the scaling. -/
structure FtPlan (I : Type) where
  R' : Type
  Q' : Type
  J : Type
  [fR : Fintype R']
  [fQ : Fintype Q']
  [fJ : Fintype J]
  r : ℕ
  s : ℝ
  adapt : I → Option (R' × Q')
  free : I → Finset J

attribute [instance] FtPlan.fR FtPlan.fQ FtPlan.fJ

/-- Indices of the trainable parameters: `B`, `A` and the directly trained part. -/
abbrev FtPlan.Ix {I : Type} (f : FtPlan I) := (f.R' × Fin f.r) ⊕ (Fin f.r × f.Q') ⊕ f.J

/-- The weights composed of the frozen base `w` and the trainable parameters `u = (B, A, …)`: `w
+ s B A +` the directly trained part. -/
noncomputable def FtPlan.wt {I : Type} (f : FtPlan I) (w : I → ℝ) (u : f.Ix → ℝ) (ix : I) : ℝ :=
  w ix + (match f.adapt ix with
    | some (i, j) => f.s * ∑ ρ, u (.inl (i, ρ)) * u (.inr (.inl (ρ, j)))
    | none => 0) + ∑ a ∈ f.free ix, u (.inr (.inr a))

theorem tok_temperate_wt {I : Type} (f : FtPlan I) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : I → E → ℝ}
    {u : f.Ix → E → ℝ} (hw : ∀ ix, (w ix).HasTemperateGrowth) (hu : ∀ ix, (u ix).HasTemperateGrowth) (ix : I) :
    (fun e => f.wt (fun ix => w ix e) (fun ix => u ix e) ix).HasTemperateGrowth := by
  unfold FtPlan.wt
  refine ((hw ix).fun_add ?_).fun_add (HasTemperateGrowth.sum fun a _ => hu _)
  rcases f.adapt ix with _ | ⟨i, j⟩
  · exact HasTemperateGrowth.const _
  · exact (HasTemperateGrowth.const _).fun_mul (HasTemperateGrowth.sum fun ρ _ => (hu _).fun_mul (hu _))

/-- Full fine-tuning: no adapters, every weight is trained directly. -/
def FtPlan.full (I : Type) [Fintype I] : FtPlan I where
  R' := Empty
  Q' := Empty
  J := I
  r := 0
  s := 0
  adapt _ := none
  free ix := {ix}

theorem FtPlan.full_wt {I : Type} [Fintype I] (w : I → ℝ) (u : (FtPlan.full I).Ix → ℝ) (ix : I) :
    (FtPlan.full I).wt w u ix = w ix + u (.inr (.inr ix)) := by
  simp [FtPlan.wt, FtPlan.full]

end CVNet
