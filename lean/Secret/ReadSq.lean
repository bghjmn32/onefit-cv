import Secret.ClassParts
import Secret.Geo
import CVNet.DataMoments.OperatorNorm
/-! # Pointwise bounds for the read-out

At one example the squared length of the read-out is at most a constant times the squared length
of the parameters plus three squared inner products of centred Gaussian vectors with fixed
vectors. Summed over the sample, the squared norm of the stacked read-outs is at most a constant
times the sample size plus the squared operator norms of the two centred data matrices. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw stackNorm feat_op)
open NetPrice (gs dot dot_comm dot_self_nonneg dot_add_left)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- The vector `Ĥ a` with `form1 y x' a = ⟨Ĥ a, x'⟩`. -/
noncomputable def hvec (y : Hid K d → ℝ) (a : Fin d → ℝ) : Fin d → ℝ :=
  fun i => sc d * ∑ j, y (Sum.inr (Sum.inr (Sum.inl (i, j)))) * a j

theorem form1_eq (y : Hid K d → ℝ) (w a : Fin d → ℝ) : form1 y w a = dot (hvec y a) w := by
  unfold form1 hvec dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dot_sq_le' (u v : Fin d → ℝ) : dot u v ^ 2 ≤ dot u u * dot v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  simp only [sq] at h ⊢
  exact h

/-- The second hidden matrix has operator norm at most `B`. -/
theorem hvec_le {B : ℝ} {h : Secrets K d} (hh : NormGood B h) (a : Fin d → ℝ) :
    dot (hvec h.1 a) (hvec h.1 a) ≤ B ^ 2 * dot a a := by
  set v := hvec h.1 a with hv
  have h1 := hh.mat1 v a
  rw [form1_eq, ← hv, abs_of_nonneg (dot_self_nonneg v)] at h1
  have hs := Real.mul_self_sqrt (dot_self_nonneg v)
  have ha := Real.mul_self_sqrt (dot_self_nonneg a)
  set s := √(dot v v) with hs'
  set t := √(dot a a) with ht'
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← hs, ← h0, zero_mul, ← ha]; positivity
  · have h2 : s ≤ B * t := by
      refine le_of_mul_le_mul_left ?_ h0
      rw [hs]; linarith
    have h3 : s * s ≤ (B * t) * (B * t) := mul_le_mul h2 h2 hs0 (hs0.trans h2)
    rw [← hs, ← ha]; linarith

theorem meanOf_sq_le {B : ℝ} {h : Secrets K d} (hh : NormGood B h) : dot (meanOf h.2) (meanOf h.2) ≤ B ^ 2 := by
  have h1 := hh.mean
  have h2 := Real.mul_self_sqrt (dot_self_nonneg (meanOf h.2))
  have h3 : 0 ≤ √(dot (meanOf h.2) (meanOf h.2)) := Real.sqrt_nonneg _
  nlinarith

theorem norm_par_sq (θ : Par d) : ‖θ‖ ^ 2 = dot (fstP θ) (fstP θ) + dot (sndP θ) (sndP θ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp only [dot, fstP, sndP, sq]

theorem norm_readC_sq (y : Hid K d → ℝ) (z : Raw d) (θ : Par d) :
    ‖readC y z θ‖ ^ 2 = ‖θ‖ ^ 2 + (dot z.1 (fstP θ) ^ 2 + dot z.1 (sndP θ) ^ 2 + form1 y z.2 (fstP θ) ^ 2) := by
  rw [readC_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **Read-out at one example.** -/
theorem read_sq_le {B : ℝ} {h : Secrets K d} (hh : NormGood B h) (g : Raw d) (θ : Par d) :
    ‖readC h.1 ((fun j => meanOf h.2 j + g.1 j, g.2) : Raw d) θ‖ ^ 2
      ≤ (2 + 2 * B ^ 2) * (‖θ‖ ^ 2 + dot (fstP θ) g.1 ^ 2 + dot (sndP θ) g.1 ^ 2) + dot (hvec h.1 (fstP θ)) g.2 ^ 2 := by
  have key : ∀ a : Fin d → ℝ, dot (fun j => meanOf h.2 j + g.1 j) a ^ 2 ≤ 2 * (B ^ 2 * dot a a) + 2 * dot a g.1 ^ 2 := fun a => by
    have h1 := (dot_sq_le' (meanOf h.2) a).trans (mul_le_mul_of_nonneg_right (meanOf_sq_le hh) (dot_self_nonneg a))
    rw [dot_add_left, dot_comm g.1 a]
    nlinarith [sq_nonneg (dot (meanOf h.2) a - dot a g.1)]
  have k1 := key (fstP θ)
  have k2 := key (sndP θ)
  rw [norm_readC_sq, form1_eq, norm_par_sq]
  have h3 := dot_self_nonneg (fstP θ)
  have h4 := dot_self_nonneg (sndP θ)
  have h5 : 0 ≤ B ^ 2 * dot (fstP θ) g.1 ^ 2 := by positivity
  have h6 : 0 ≤ B ^ 2 * dot (sndP θ) g.1 ^ 2 := by positivity
  nlinarith

/-- A vector as a sample of the library's data type. -/
noncomputable def emb (g : Fin d → ℝ) : CVNet.Smp d := (WithLp.toLp 2 g, true)

theorem inner_emb (g a : Fin d → ℝ) : (inner ℝ (emb g).1 (WithLp.toLp 2 a) : ℝ) = dot a g := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem norm_toLp_sq (a : Fin d → ℝ) : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d))‖ ^ 2 = dot a a := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => sq _

theorem sum_dot_le (x : Pt K b → Fin d → ℝ) (a : Fin d → ℝ) :
    ∑ p, dot a (x p) ^ 2 ≤ feat_op (fun p => emb (x p)) ^ 2 * dot a a := by
  have h := CVNet.feat_sum_inner_le (fun p => emb (x p)) (WithLp.toLp 2 a)
  simp only [inner_emb, norm_toLp_sq] at h
  exact h

/-- **Stacked read-outs of the whole sample.** -/
theorem stack_sq_le {B : ℝ} {h : Secrets K d} (hh : NormGood B h) (ξ : Pt K b → Raw d) :
    stackNorm (readC h.1) (shift h.2 ξ) ^ 2 ≤ (2 + 2 * B ^ 2) * (√((K : ℝ) * b) ^ 2 + feat_op (fun p => emb (ξ p).1) ^ 2
      + feat_op (fun p => emb (ξ p).1) ^ 2) + B ^ 2 * feat_op (fun p => emb (ξ p).2) ^ 2 := by
  set o1 := feat_op (fun p => emb (ξ p).1) with ho1
  set o2 := feat_op (fun p => emb (ξ p).2) with ho2
  have hn : 0 ≤ (K : ℝ) * b := by positivity
  rw [Real.sq_sqrt hn]
  have h0 : 0 ≤ (2 + 2 * B ^ 2) * ((K : ℝ) * b + o1 ^ 2 + o1 ^ 2) + B ^ 2 * o2 ^ 2 := by positivity
  have hle : stackNorm (readC h.1) (shift h.2 ξ) ≤ √((2 + 2 * B ^ 2) * ((K : ℝ) * b + o1 ^ 2 + o1 ^ 2) + B ^ 2 * o2 ^ 2) := by
    refine CVNet.feat_stackNorm_le _ _ fun θ hθ => Real.sqrt_le_sqrt ?_
    have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
    have ht : ‖θ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hθ
    have hp := norm_par_sq θ
    have ha := dot_self_nonneg (fstP θ)
    have hw := dot_self_nonneg (sndP θ)
    have s1 : ∑ p, dot (fstP θ) (ξ p).1 ^ 2 ≤ o1 ^ 2 :=
      (sum_dot_le (fun p => (ξ p).1) (fstP θ)).trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith))
    have s2 : ∑ p, dot (sndP θ) (ξ p).1 ^ 2 ≤ o1 ^ 2 :=
      (sum_dot_le (fun p => (ξ p).1) (sndP θ)).trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith))
    have s3 : ∑ p, dot (hvec h.1 (fstP θ)) (ξ p).2 ^ 2 ≤ B ^ 2 * o2 ^ 2 := by
      refine (sum_dot_le (fun p => (ξ p).2) (hvec h.1 (fstP θ))).trans ?_
      rw [mul_comm (B ^ 2)]
      refine mul_le_mul_of_nonneg_left ((hvec_le hh _).trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith))) (sq_nonneg _)
    calc ∑ p, ‖readC h.1 (shift h.2 ξ p) θ‖ ^ 2
        ≤ ∑ p, ((2 + 2 * B ^ 2) * (‖θ‖ ^ 2 + dot (fstP θ) (ξ p).1 ^ 2 + dot (sndP θ) (ξ p).1 ^ 2) + dot (hvec h.1 (fstP θ)) (ξ p).2 ^ 2) :=
          Finset.sum_le_sum fun p _ => read_sq_le hh (ξ p) θ
      _ = (2 + 2 * B ^ 2) * ((K : ℝ) * b * ‖θ‖ ^ 2 + ∑ p, dot (fstP θ) (ξ p).1 ^ 2 + ∑ p, dot (sndP θ) (ξ p).1 ^ 2)
          + ∑ p, dot (hvec h.1 (fstP θ)) (ξ p).2 ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hc]
      _ ≤ _ := by
          have h1 : (K : ℝ) * b * ‖θ‖ ^ 2 ≤ K * b := mul_le_of_le_one_right hn ht
          gcongr
  calc _ ≤ √((2 + 2 * B ^ 2) * ((K : ℝ) * b + o1 ^ 2 + o1 ^ 2) + B ^ 2 * o2 ^ 2) ^ 2 := pow_le_pow_left₀ (CVNet.stackNorm_nonneg _ _) hle 2
    _ = _ := Real.sq_sqrt h0

end Secret
