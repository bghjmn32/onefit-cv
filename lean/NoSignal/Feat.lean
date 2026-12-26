import PolyPrice.SlotM

/-! Moments of the inner products of independent standard normal feature vectors. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset NetPrice PolyPrice PriceOfTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

lemma mp_row1 (m : ι) : MeasurePreserving (fun X : ι → Fin p → ℝ => X m) (gaussCoord ι (Fin p))
    (gs (Fin p)) := measurePreserving_eval (fun _ : ι => gs (Fin p)) m

lemma mp_row2 {m m' : ι} (hne : m ≠ m') :
    MeasurePreserving (fun X : ι → Fin p → ℝ => (X m, X m')) (gaussCoord ι (Fin p))
      ((gs (Fin p)).prod (gs (Fin p))) := ⟨by fun_prop, map_pair (gs (Fin p)) hne⟩

lemma int_row1 {g : (Fin p → ℝ) → ℝ} (hg : Mo (gs (Fin p)) g) (m : ι) :
    ∫ X, g (X m) ∂gaussCoord ι (Fin p) = ∫ x, g x ∂gs (Fin p) := mp_int (mp_row1 m) hg.aes

lemma int_row2 {f : (Fin p → ℝ) → ℝ} (hf : Mo (gs (Fin p)) f) {m m' : ι} (hne : m ≠ m') :
    ∫ X, f (X m) * f (X m') ∂gaussCoord ι (Fin p) = (∫ x, f x ∂gs (Fin p)) ^ 2 := by
  have hF : Mo ((gs (Fin p)).prod (gs (Fin p)))
      (fun q : (Fin p → ℝ) × (Fin p → ℝ) => f q.1 * f q.2) := hf.fst.mul hf.snd
  have h := mp_int (mp_row2 (p := p) hne) hF.aes
  have h2 : ∫ q, f q.1 * f q.2 ∂((gs (Fin p)).prod (gs (Fin p))) =
      (∫ x, f x ∂gs (Fin p)) ^ 2 := by rw [integral_prod_mul, sq]
  exact h.trans h2

/-- second moment of a sum of independent copies -/
lemma iid_sum_sq {f : (Fin p → ℝ) → ℝ} (hf : Mo (gs (Fin p)) f) (S : Finset ι) :
    ∫ X, (∑ m ∈ S, f (X m)) ^ 2 ∂gaussCoord ι (Fin p) =
      #S * ∫ x, f x ^ 2 ∂gs (Fin p) + #S * (#S - 1) * (∫ x, f x ∂gs (Fin p)) ^ 2 := by
  have hrow : ∀ m : ι, Mo (gaussCoord ι (Fin p)) (fun X => f (X m)) := fun m => hf.pi m
  have e : ∀ X : ι → Fin p → ℝ, (∑ m ∈ S, f (X m)) ^ 2 = ∑ m ∈ S, ∑ m' ∈ S, f (X m) * f (X m') := by
    intro X; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun m _ => (Mo.sum S fun m' => (hrow m).mul (hrow m')).int]
  have h1 : ∀ m ∈ S, ∫ X, ∑ m' ∈ S, f (X m) * f (X m') ∂gaussCoord ι (Fin p) =
      ∫ x, f x ^ 2 ∂gs (Fin p) + (#S - 1) * (∫ x, f x ∂gs (Fin p)) ^ 2 := by
    intro m hm
    rw [integral_finsetSum _ fun m' _ => ((hrow m).mul (hrow m')).int, ← add_sum_erase S _ hm]
    have h2 : ∫ X, f (X m) * f (X m) ∂gaussCoord ι (Fin p) = ∫ x, f x ^ 2 ∂gs (Fin p) := by
      rw [← int_row1 (hf.pow 2) m]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      show f (X m) * f (X m) = f (X m) ^ 2
      ring
    have h3 : ∑ m' ∈ S.erase m, ∫ X, f (X m) * f (X m') ∂gaussCoord ι (Fin p) =
        (#S - 1) * (∫ x, f x ∂gs (Fin p)) ^ 2 := by
      rw [sum_congr rfl fun m' hm' => int_row2 hf (mem_erase.1 hm').1.symm, sum_const,
        card_erase_of_mem hm, nsmul_eq_mul, Nat.cast_sub (card_pos.2 ⟨m, hm⟩)]
      simp
    rw [h2, h3]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  ring

lemma int_dot_mul (u v : Fin p → ℝ) : ∫ x, dot u x * dot v x ∂gs (Fin p) = dot u v := by
  have e : ∀ x : Fin p → ℝ, dot u x * dot v x =
      1 / 2 * dot (fun i => u i + v i) x ^ 2 - (1 / 2 * dot u x ^ 2 + 1 / 2 * dot v x ^ 2) := by
    intro x; rw [dot_add_left]; ring
  simp_rw [e]
  rw [integral_sub (((mo_dot _).pow 2).cmul _).int ((((mo_dot _).pow 2).cmul _).add
      (((mo_dot _).pow 2).cmul _)).int,
    integral_add (((mo_dot _).pow 2).cmul _).int (((mo_dot _).pow 2).cmul _).int,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_dot_sq, integral_dot_sq,
    integral_dot_sq, dot_add_left, dot_add_right, dot_add_right, dot_comm v u]
  ring

lemma int_dot_mul_sq_le (u v : Fin p → ℝ) :
    ∫ x, (dot u x * dot v x) ^ 2 ∂gs (Fin p) ≤ m4 * ((dot u u ^ 2 + dot v v ^ 2) / 2) := by
  have h1 : ∫ x, (dot u x * dot v x) ^ 2 ∂gs (Fin p) ≤
      ∫ x, (1 / 2 * dot u x ^ 4 + 1 / 2 * dot v x ^ 4) ∂gs (Fin p) := by
    refine integral_mono (((mo_dot u).mul (mo_dot v)).pow 2).int
      ((((mo_dot u).pow 4).cmul _).add (((mo_dot v).pow 4).cmul _)).int fun x => ?_
    show (dot u x * dot v x) ^ 2 ≤ 1 / 2 * dot u x ^ 4 + 1 / 2 * dot v x ^ 4
    nlinarith [sq_nonneg (dot u x ^ 2 - dot v x ^ 2)]
  refine h1.trans (le_of_eq ?_)
  rw [integral_add (((mo_dot u).pow 4).cmul _).int (((mo_dot v).pow 4).cmul _).int,
    integral_const_mul, integral_const_mul, integral_dot_four, integral_dot_four]
  ring

/-! ### splitting off one row -/

/-- resampling row `i` -/
lemma integral_split (i : ι) {F : (ι → Fin p → ℝ) → ℝ} (hF : Mo (gaussCoord ι (Fin p)) F) :
    ∫ X, F X ∂gaussCoord ι (Fin p) =
      ∫ x, (∫ X, F (Function.update X i x) ∂gaussCoord ι (Fin p)) ∂gs (Fin p) := by
  have h : MeasurePreserving (fun q : (ι → Fin p → ℝ) × (Fin p → ℝ) => Function.update q.1 i q.2)
      ((gaussCoord ι (Fin p)).prod (gs (Fin p))) (gaussCoord ι (Fin p)) :=
    mp_update (S := ι) (gs (Fin p)) i
  have h1 := mp_int h hF.aes
  have h2 : Integrable (fun q : (ι → Fin p → ℝ) × (Fin p → ℝ) => F (Function.update q.1 i q.2))
      ((gaussCoord ι (Fin p)).prod (gs (Fin p))) := h.integrable_comp_of_integrable hF.int
  rw [← h1]
  exact integral_prod_symm _ h2

lemma mo_dot_rows (i j : ι) : Mo (gaussCoord ι (Fin p)) (fun X => dot (X i) (X j)) :=
  Mo.dotm (fun a => mo_gc i a) fun a => mo_gc j a

/-- `E (∑_{j ∈ S} ⟨X_i, X_j⟩² - L p)²` -/
lemma second_moment_v {i : ι} {S : Finset ι} (hi : i ∉ S) :
    ∫ X, (∑ j ∈ S, (dot (X i) (X j) ^ 2 - p)) ^ 2 ∂gaussCoord ι (Fin p) =
      #S * c4 * ((p : ℝ) ^ 2 + c4 * p) + (#S : ℝ) ^ 2 * (c4 * p) := by
  have hF : Mo (gaussCoord ι (Fin p)) (fun X => (∑ j ∈ S, (dot (X i) (X j) ^ 2 - (p:ℝ))) ^ 2) :=
    (Mo.sum S fun j => ((mo_dot_rows i j).pow 2).sub (Mo.const _)).pow 2
  rw [integral_split i hF]
  have h1 : ∀ x : Fin p → ℝ, ∫ X, (∑ j ∈ S, (dot (Function.update X i x i)
      (Function.update X i x j) ^ 2 - (p:ℝ))) ^ 2 ∂gaussCoord ι (Fin p) =
      #S * c4 * dot x x ^ 2 + (#S : ℝ) ^ 2 * (dot x x - p) ^ 2 := by
    intro x
    have e : ∀ X : ι → Fin p → ℝ, (∑ j ∈ S, (dot (Function.update X i x i)
        (Function.update X i x j) ^ 2 - (p:ℝ))) ^ 2 =
        (∑ j ∈ S, (fun z => dot x z ^ 2 - (p:ℝ)) (X j)) ^ 2 := by
      intro X
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_self, Function.update_of_ne hne]
    simp_rw [e]
    have hf : Mo (gs (Fin p)) (fun z => dot x z ^ 2 - (p:ℝ)) := ((mo_dot x).pow 2).sub (Mo.const _)
    rw [iid_sum_sq hf]
    have h2 : ∫ z, (dot x z ^ 2 - (p:ℝ)) ∂gs (Fin p) = dot x x - p := by
      rw [integral_sub ((mo_dot x).pow 2).int (integrable_const _), integral_dot_sq]; simp
    have h3 : ∫ z, (dot x z ^ 2 - (p:ℝ)) ^ 2 ∂gs (Fin p) =
        c4 * dot x x ^ 2 + (dot x x - p) ^ 2 := by
      have e3 : ∀ z : Fin p → ℝ, (dot x z ^ 2 - (p:ℝ)) ^ 2 =
          dot x z ^ 4 - (2 * p * dot x z ^ 2 - (p:ℝ) ^ 2) := fun z => by ring
      simp_rw [e3]
      rw [integral_sub ((mo_dot x).pow 4).int ((((mo_dot x).pow 2).cmul _).sub (Mo.const _)).int,
        integral_sub (((mo_dot x).pow 2).cmul _).int (integrable_const _), integral_const_mul,
        integral_dot_sq, integral_dot_four, m4_eq]
      simp
      ring
    rw [h2, h3]
    ring
  simp_rw [h1]
  rw [integral_add ((mo_len.pow 2).cmul _).int (((mo_len.sub (Mo.const _)).pow 2).cmul _).int,
    integral_const_mul, integral_const_mul, integral_len4]
  have := (integral_normsq (Fin p)).2
  rw [Fintype.card_fin] at this
  rw [this, Fintype.card_fin]

/-- `E ∑_{j ∈ S} ⟨X_i, X_j⟩⁴` -/
lemma fourth_moment_row {i : ι} {S : Finset ι} (hi : i ∉ S) :
    ∫ X, ∑ j ∈ S, dot (X i) (X j) ^ 4 ∂gaussCoord ι (Fin p) =
      #S * m4 * ((p : ℝ) ^ 2 + c4 * p) := by
  rw [integral_finsetSum _ fun j _ => ((mo_dot_rows i j).pow 4).int]
  have h1 : ∀ j ∈ S, ∫ X, dot (X i) (X j) ^ 4 ∂gaussCoord ι (Fin p) =
      m4 * ((p : ℝ) ^ 2 + c4 * p) := by
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [integral_split i ((mo_dot_rows i j).pow 4)]
    have e : ∀ x : Fin p → ℝ, ∫ X, dot (Function.update X i x i) (Function.update X i x j) ^ 4
        ∂gaussCoord ι (Fin p) = m4 * dot x x ^ 2 := by
      intro x
      simp_rw [Function.update_self, Function.update_of_ne hne]
      exact row_four x j
    simp_rw [e]
    rw [integral_const_mul, integral_len4, Fintype.card_fin]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  ring

/-- `E (∑_{m ∈ S} ⟨X_i, X_m⟩⟨X_j, X_m⟩)²` for two rows outside `S` -/
lemma second_moment_N {i j : ι} (hij : i ≠ j) {S : Finset ι} (hi : i ∉ S) (hj : j ∉ S) :
    ∫ X, (∑ m ∈ S, dot (X i) (X m) * dot (X j) (X m)) ^ 2 ∂gaussCoord ι (Fin p) ≤
      #S * m4 * ((p : ℝ) ^ 2 + c4 * p) + (#S : ℝ) ^ 2 * p := by
  have hm4 : 0 ≤ m4 := by linarith [one_le_m4]
  have hF : Mo (gaussCoord ι (Fin p)) (fun X => (∑ m ∈ S, dot (X i) (X m) * dot (X j) (X m)) ^ 2) :=
    (Mo.sum S fun m => (mo_dot_rows i m).mul (mo_dot_rows j m)).pow 2
  rw [integral_split i hF]
  have step1 : ∀ x : Fin p → ℝ, ∫ X, (∑ m ∈ S, dot (Function.update X i x i)
      (Function.update X i x m) * dot (Function.update X i x j) (Function.update X i x m)) ^ 2
      ∂gaussCoord ι (Fin p) =
      ∫ X, (∑ m ∈ S, dot x (X m) * dot (X j) (X m)) ^ 2 ∂gaussCoord ι (Fin p) := by
    intro x
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    show (∑ m ∈ S, dot (Function.update X i x i)
      (Function.update X i x m) * dot (Function.update X i x j) (Function.update X i x m)) ^ 2 =
      (∑ m ∈ S, dot x (X m) * dot (X j) (X m)) ^ 2
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hne : m ≠ i := fun h => hi (h ▸ hm)
    rw [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hij.symm]
  simp_rw [step1]
  have mo2 : ∀ x : Fin p → ℝ, Mo (gaussCoord ι (Fin p))
      (fun X => (∑ m ∈ S, dot x (X m) * dot (X j) (X m)) ^ 2) := fun x =>
    (Mo.sum S fun m => (mo_row x).mul (mo_dot_rows j m)).pow 2
  have step2 : ∀ x : Fin p → ℝ, ∫ X, (∑ m ∈ S, dot x (X m) * dot (X j) (X m)) ^ 2
      ∂gaussCoord ι (Fin p) ≤ #S * (m4 * ((dot x x ^ 2 + ((p : ℝ) ^ 2 + c4 * p)) / 2)) +
        (#S : ℝ) ^ 2 * dot x x := by
    intro x
    rw [integral_split j (mo2 x)]
    have e : ∀ x' : Fin p → ℝ, ∫ X, (∑ m ∈ S, dot x (Function.update X j x' m) *
        dot (Function.update X j x' j) (Function.update X j x' m)) ^ 2 ∂gaussCoord ι (Fin p) ≤
        #S * (m4 * ((dot x x ^ 2 + dot x' x' ^ 2) / 2)) + (#S : ℝ) ^ 2 * dot x x' ^ 2 := by
      intro x'
      have e1 : ∀ X : ι → Fin p → ℝ, (∑ m ∈ S, dot x (Function.update X j x' m) *
          dot (Function.update X j x' j) (Function.update X j x' m)) ^ 2 =
          (∑ m ∈ S, (fun z => dot x z * dot x' z) (X m)) ^ 2 := by
        intro X
        congr 1
        refine sum_congr rfl fun m hm => ?_
        have hne : m ≠ j := fun h => hj (h ▸ hm)
        rw [Function.update_self, Function.update_of_ne hne]
      simp_rw [e1]
      rw [iid_sum_sq ((mo_dot x).mul (mo_dot x')), int_dot_mul]
      have h1 := int_dot_mul_sq_le x x'
      have h2 : (0:ℝ) ≤ #S := by positivity
      have h3 : (#S : ℝ) * (#S - 1) * dot x x' ^ 2 ≤ (#S : ℝ) ^ 2 * dot x x' ^ 2 := by
        nlinarith [sq_nonneg (dot x x'), mul_nonneg h2 (sq_nonneg (dot x x'))]
      have h4 := mul_le_mul_of_nonneg_left h1 h2
      linarith
    have hi1 : Mo (gs (Fin p)) (fun x' => #S * (m4 * ((dot x x ^ 2 + dot x' x' ^ 2) / 2)) +
        (#S : ℝ) ^ 2 * dot x x' ^ 2) := by
      have h := (((((Mo.const (μ := gs (Fin p)) (dot x x ^ 2)).add (mo_len.pow 2)).cmul (1/2)).cmul
        m4).cmul (#S : ℝ)).add (((mo_dot x).pow 2).cmul ((#S : ℝ) ^ 2))
      intro q
      refine (h q).ae_eq (ae_of_all _ fun x' => ?_)
      ring
    calc _ ≤ ∫ x', (#S * (m4 * ((dot x x ^ 2 + dot x' x' ^ 2) / 2)) +
          (#S : ℝ) ^ 2 * dot x x' ^ 2) ∂gs (Fin p) :=
          integral_mono_of_nonneg (ae_of_all _ fun x' => integral_nonneg fun X => sq_nonneg _)
            hi1.int (ae_of_all _ e)
      _ = _ := by
          have e2 : ∀ x' : Fin p → ℝ, #S * (m4 * ((dot x x ^ 2 + dot x' x' ^ 2) / 2)) +
              (#S : ℝ) ^ 2 * dot x x' ^ 2 = #S * (m4 * (dot x x ^ 2 / 2)) +
              (#S * m4 / 2 * dot x' x' ^ 2 + (#S : ℝ) ^ 2 * dot x x' ^ 2) := fun x' => by ring
          simp_rw [e2]
          rw [integral_add (integrable_const _) (((mo_len.pow 2).cmul _).add
              (((mo_dot x).pow 2).cmul _)).int,
            integral_add ((mo_len.pow 2).cmul _).int (((mo_dot x).pow 2).cmul _).int,
            integral_const, integral_const_mul, integral_const_mul, integral_dot_sq, integral_len4,
            Fintype.card_fin, probReal_univ, one_smul]
          ring
  have hi2 : Mo (gs (Fin p)) (fun x => #S * (m4 * ((dot x x ^ 2 + ((p : ℝ) ^ 2 + c4 * p)) / 2)) +
      (#S : ℝ) ^ 2 * dot x x) := by
    have h := ((((mo_len (ι := Fin p)).pow 2).add (Mo.const ((p : ℝ) ^ 2 + c4 * p))).cmul
      ((#S : ℝ) * m4 / 2)).add (mo_len.cmul ((#S : ℝ) ^ 2))
    intro q
    refine (h q).ae_eq (ae_of_all _ fun x => ?_)
    ring
  calc _ ≤ ∫ x, (#S * (m4 * ((dot x x ^ 2 + ((p : ℝ) ^ 2 + c4 * p)) / 2)) +
        (#S : ℝ) ^ 2 * dot x x) ∂gs (Fin p) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun X => sq_nonneg _)
          hi2.int (ae_of_all _ step2)
    _ = _ := by
        have e2 : ∀ x : Fin p → ℝ, #S * (m4 * ((dot x x ^ 2 + ((p : ℝ) ^ 2 + c4 * p)) / 2)) +
            (#S : ℝ) ^ 2 * dot x x = #S * (m4 * (((p : ℝ) ^ 2 + c4 * p) / 2)) +
            (#S * m4 / 2 * dot x x ^ 2 + (#S : ℝ) ^ 2 * dot x x) := fun x => by ring
        simp_rw [e2]
        rw [integral_add (integrable_const _) (((mo_len.pow 2).cmul _).add
            (mo_len.cmul _)).int,
          integral_add ((mo_len.pow 2).cmul _).int (mo_len.cmul _).int,
          integral_const, integral_const_mul, integral_const_mul, integral_len4,
          (integral_dot_self (Fin p)).2, Fintype.card_fin, probReal_univ, one_smul]
        ring

end NoSignal
