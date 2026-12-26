import CVNet.Transformer.Smoothness
/-! # Transformer blocks: definition and closure properties -/

open Finset Function

namespace CVNet

/-- Structure of one block: width `m`, number `H` of heads, dimension `k` per head, feed-forward
width `w`, stabiliser `δ` of the normalisation, pre- or post-normalisation, LayerNorm or RMSNorm,
whether queries and keys pass through another RMSNorm (`qk`, as in Qwen3), activation function. -/
structure BlkCfg where
  m : ℕ
  H : ℕ
  k : ℕ
  w : ℕ
  δ : ℝ
  δ_pos : 0 < δ
  pre : Bool
  rms : Bool
  qk : Bool
  act : ℝ → ℝ
  act_temp : act.HasTemperateGrowth

/-- Weight indices of one block: Q, K, V with their biases, the output projection of the
attention with its bias, the three feed-forward matrices with their biases (the first passes
through the activation, the second is the gate, the third is the output), gain and bias of the
two normalisations, and the gains of the RMSNorm of queries and keys (shared by the heads). -/
inductive BlkIx (c : BlkCfg)
  | qkv (a : Fin 3) (h : Fin c.H) (i : Fin c.k) (j : Fin c.m)
  | qkvB (a : Fin 3) (h : Fin c.H) (i : Fin c.k)
  | out (i : Fin c.m) (h : Fin c.H) (j : Fin c.k)
  | outB (i : Fin c.m)
  | ff (a : Fin 2) (u : Fin c.w) (j : Fin c.m)
  | ffB (a : Fin 2) (u : Fin c.w)
  | ffO (i : Fin c.m) (u : Fin c.w)
  | ffOB (i : Fin c.m)
  | gain (a : Fin 2) (i : Fin c.m)
  | shift (a : Fin 2) (i : Fin c.m)
  | qkG (a : Fin 2) (i : Fin c.k)
  deriving DecidableEq, Fintype

section block
variable (c : BlkCfg) {N : ℕ}

/-- Normalisation with gain and bias; `a = 0, 1` are the two places inside a block. -/
noncomputable def blkNorm (par : BlkIx c → ℝ) (a : Fin 2) (h : Fin c.m → ℝ) (i : Fin c.m) : ℝ :=
  par (.gain a i) * (if c.rms then rmsNorm c.δ h i else layerNorm c.δ h i) + par (.shift a i)

/-- Q, K, V of head `h` (`a = 0, 1, 2`). -/
noncomputable def blkQKV (par : BlkIx c → ℝ) (x : Fin N → Fin c.m → ℝ) (a : Fin 3) (h : Fin c.H) (p : Fin N) (i : Fin c.k) : ℝ :=
  (∑ j, par (.qkv a h i j) * x p j) + par (.qkvB a h i)

/-- The query (`a = 0`) and the key (`a = 1`) that enter the attention score; with `qk` they pass
through an RMSNorm with gain inside every head. -/
noncomputable def blkQK (par : BlkIx c → ℝ) (x : Fin N → Fin c.m → ℝ) (a : Fin 2) (h : Fin c.H) (p : Fin N) (i : Fin c.k) : ℝ :=
  if c.qk then par (.qkG a i) * rmsNorm c.δ (fun i => blkQKV c par x a.castSucc h p i) i else blkQKV c par x a.castSucc h p i

/-- Attention scores of head `h`: query and key are multiplied by the fixed matrix `rot p`
(rotary position encoding, or the identity), and their inner product is divided by `√k`. -/
noncomputable def blkS (rot : Fin N → Fin c.k → Fin c.k → ℝ) (par : BlkIx c → ℝ) (x : Fin N → Fin c.m → ℝ) (h : Fin c.H)
    (p q : Fin N) : ℝ :=
  (∑ i, (∑ j, rot p i j * blkQK c par x 0 h p j) * (∑ j, rot q i j * blkQK c par x 1 h q j)) * (√c.k)⁻¹

/-- Output of multi-head attention; `mask p` is the set of tokens visible to token `p`. -/
noncomputable def blkAtt (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (par : BlkIx c → ℝ)
    (x : Fin N → Fin c.m → ℝ) (p : Fin N) (i : Fin c.m) : ℝ :=
  (∑ h, ∑ j, par (.out i h j) * ∑ q, smax (mask p) (blkS c rot par x h p) q * blkQKV c par x 2 h q j) + par (.outB i)

/-- Feed-forward layer `W₃ (φ(W₁ x + b₁) ⊙ (W₂ x + b₂)) + b₃`; with `W₂ = 0` and `b₂ = 1` it has
no gate. -/
noncomputable def blkFF (par : BlkIx c → ℝ) (x : Fin c.m → ℝ) (i : Fin c.m) : ℝ :=
  (∑ u, par (.ffO i u) * (c.act ((∑ j, par (.ff 0 u j) * x j) + par (.ffB 0 u)) * ((∑ j, par (.ff 1 u j) * x j) + par (.ffB 1 u))))
    + par (.ffOB i)

/-- One block. Pre-normalisation: `y = x + Att(LN₀ x)`, `x' = y + FF(LN₁ y)`. Post-normalisation:
`y = LN₀(x + Att x)`, `x' = LN₁(y + FF y)`. -/
noncomputable def blk (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) (par : BlkIx c → ℝ)
    (x : Fin N → Fin c.m → ℝ) : Fin N → Fin c.m → ℝ :=
  if c.pre then
    let y := fun p i => x p i + blkAtt c rot mask par (fun p => blkNorm c par 0 (x p)) p i
    fun p i => y p i + blkFF c par (blkNorm c par 1 (y p)) i
  else
    let y := fun p => blkNorm c par 0 fun i => x p i + blkAtt c rot mask par x p i
    fun p => blkNorm c par 1 fun i => y p i + blkFF c par (y p) i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tok_temperate_aff {κ : Type*} (s : Finset κ) {f g : κ → E → ℝ} {b : E → ℝ} (hf : ∀ j, (f j).HasTemperateGrowth)
    (hg : ∀ j, (g j).HasTemperateGrowth) (hb : b.HasTemperateGrowth) :
    (fun e => (∑ j ∈ s, f j e * g j e) + b e).HasTemperateGrowth :=
  (HasTemperateGrowth.sum fun j _ => (hf j).fun_mul (hg j)).fun_add hb

variable {c} {par : BlkIx c → E → ℝ} (hpar : ∀ ix, (par ix).HasTemperateGrowth)
include hpar

theorem tok_temperate_blkNorm (a : Fin 2) {h : Fin c.m → E → ℝ} (hh : ∀ i, (h i).HasTemperateGrowth) (i : Fin c.m) :
    (fun e => blkNorm c (fun ix => par ix e) a (fun i => h i e) i).HasTemperateGrowth := by
  unfold blkNorm
  refine ((hpar _).fun_mul ?_).fun_add (hpar _)
  cases c.rms
  · simpa using tok_temperate_layerNorm c.δ_pos hh i
  · simpa using tok_temperate_rmsNorm c.δ_pos hh i

theorem tok_temperate_blkQKV {x : Fin N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (a : Fin 3) (h : Fin c.H)
    (p : Fin N) (i : Fin c.k) : (fun e => blkQKV c (fun ix => par ix e) (fun p i => x p i e) a h p i).HasTemperateGrowth :=
  tok_temperate_aff univ (fun j => hpar (.qkv a h i j)) (fun j => hx p j) (hpar (.qkvB a h i))

theorem tok_temperate_blkQK {x : Fin N → Fin c.m → E → ℝ} (hx : ∀ p i, (x p i).HasTemperateGrowth) (a : Fin 2) (h : Fin c.H)
    (p : Fin N) (i : Fin c.k) : (fun e => blkQK c (fun ix => par ix e) (fun p i => x p i e) a h p i).HasTemperateGrowth := by
  unfold blkQK
  cases c.qk
  · simpa using tok_temperate_blkQKV hpar hx a.castSucc h p i
  · simpa using (hpar (.qkG a i)).fun_mul (tok_temperate_rmsNorm c.δ_pos (fun i => tok_temperate_blkQKV hpar hx a.castSucc h p i) i)

theorem tok_temperate_blkS (rot : Fin N → Fin c.k → Fin c.k → ℝ) {x : Fin N → Fin c.m → E → ℝ}
    (hx : ∀ p i, (x p i).HasTemperateGrowth) (h : Fin c.H) (p q : Fin N) :
    (fun e => blkS c rot (fun ix => par ix e) (fun p i => x p i e) h p q).HasTemperateGrowth := by
  have h1 : ∀ (a : Fin 2) (p : Fin N) (i : Fin c.k),
      (fun e => ∑ j, rot p i j * blkQK c (fun ix => par ix e) (fun p i => x p i e) a h p j).HasTemperateGrowth := fun a p i =>
    HasTemperateGrowth.sum fun j _ => (HasTemperateGrowth.const (rot p i j)).fun_mul (tok_temperate_blkQK hpar hx a h p j)
  have h2 : (fun e => ∑ i, (∑ j, rot p i j * blkQK c (fun ix => par ix e) (fun p i => x p i e) 0 h p j)
      * (∑ j, rot q i j * blkQK c (fun ix => par ix e) (fun p i => x p i e) 1 h q j)).HasTemperateGrowth :=
    HasTemperateGrowth.sum fun i _ => (h1 0 p i).fun_mul (h1 1 q i)
  exact h2.fun_mul (HasTemperateGrowth.const _)

theorem tok_temperate_blkAtt (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) {x : Fin N → Fin c.m → E → ℝ}
    (hx : ∀ p i, (x p i).HasTemperateGrowth) (p : Fin N) (i : Fin c.m) :
    (fun e => blkAtt c rot mask (fun ix => par ix e) (fun p i => x p i e) p i).HasTemperateGrowth := by
  have h1 : ∀ (h : Fin c.H) (q : Fin N),
      (fun e => smax (mask p) (blkS c rot (fun ix => par ix e) (fun p i => x p i e) h p) q).HasTemperateGrowth := fun h q =>
    tok_temperate_smax (mask p) (g := fun q e => blkS c rot (fun ix => par ix e) (fun p i => x p i e) h p q)
      (fun q => tok_temperate_blkS hpar rot hx h p q) q
  have h2 : ∀ (h : Fin c.H) (j : Fin c.k),
      (fun e => ∑ q, smax (mask p) (blkS c rot (fun ix => par ix e) (fun p i => x p i e) h p) q
        * blkQKV c (fun ix => par ix e) (fun p i => x p i e) 2 h q j).HasTemperateGrowth := fun h j =>
    HasTemperateGrowth.sum fun q _ => (h1 h q).fun_mul (tok_temperate_blkQKV hpar hx 2 h q j)
  have h3 : ∀ h : Fin c.H, (fun e => ∑ j, par (.out i h j) e * ∑ q, smax (mask p)
      (blkS c rot (fun ix => par ix e) (fun p i => x p i e) h p) q
        * blkQKV c (fun ix => par ix e) (fun p i => x p i e) 2 h q j).HasTemperateGrowth := fun h =>
    HasTemperateGrowth.sum fun j _ => (hpar (.out i h j)).fun_mul (h2 h j)
  exact (HasTemperateGrowth.sum fun h _ => h3 h).fun_add (hpar (.outB i))

theorem tok_temperate_blkFF {x : Fin c.m → E → ℝ} (hx : ∀ i, (x i).HasTemperateGrowth) (i : Fin c.m) :
    (fun e => blkFF c (fun ix => par ix e) (fun i => x i e) i).HasTemperateGrowth := by
  have h1 : ∀ (a : Fin 2) (u : Fin c.w), (fun e => (∑ j, par (.ff a u j) e * x j e) + par (.ffB a u) e).HasTemperateGrowth :=
    fun a u => tok_temperate_aff univ (fun j => hpar (.ff a u j)) hx (hpar (.ffB a u))
  exact tok_temperate_aff univ (fun u => hpar (.ffO i u)) (fun u => (c.act_temp.comp (h1 0 u)).fun_mul (h1 1 u)) (hpar (.ffOB i))

theorem tok_temperate_blk (rot : Fin N → Fin c.k → Fin c.k → ℝ) (mask : Fin N → Finset (Fin N)) {x : Fin N → Fin c.m → E → ℝ}
    (hx : ∀ p i, (x p i).HasTemperateGrowth) (p : Fin N) (i : Fin c.m) :
    (fun e => blk c rot mask (fun ix => par ix e) (fun p i => x p i e) p i).HasTemperateGrowth := by
  by_cases hc : c.pre
  · have hy : ∀ p i, (fun e => x p i e + blkAtt c rot mask (fun ix => par ix e)
        (fun p => blkNorm c (fun ix => par ix e) 0 (fun i => x p i e)) p i).HasTemperateGrowth := fun p i =>
      (hx p i).fun_add (tok_temperate_blkAtt hpar rot mask (x := fun p i e => blkNorm c (fun ix => par ix e) 0 (fun i => x p i e) i)
        (fun p i => tok_temperate_blkNorm hpar 0 (hx p) i) p i)
    have h2 := (hy p i).fun_add (tok_temperate_blkFF hpar (fun i => tok_temperate_blkNorm hpar 1 (hy p) i) i)
    simp only [blk, hc, ite_true]
    exact h2
  · have hy : ∀ p i, (fun e => blkNorm c (fun ix => par ix e) 0 (fun i => x p i e + blkAtt c rot mask (fun ix => par ix e)
        (fun p i => x p i e) p i) i).HasTemperateGrowth := fun p i =>
      tok_temperate_blkNorm hpar 0 (fun i => (hx p i).fun_add (tok_temperate_blkAtt hpar rot mask hx p i)) i
    have h2 := tok_temperate_blkNorm hpar 1 (fun i => (hy p i).fun_add (tok_temperate_blkFF hpar (hy p) i)) i
    simp only [blk, hc, Bool.false_eq_true, ite_false]
    exact h2

end block

end CVNet
