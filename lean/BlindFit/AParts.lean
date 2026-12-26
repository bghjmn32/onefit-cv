import BlindFit.Iface
import EchoFit.Keep
/-! # The conditions and the two parts of the variance, written with the losses, the risks and finite averages -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BlindFit

namespace BlkA
variable {N K b : ℕ}

theorem rows_eq_card (x : Fin K × Fin b → Fin N) (k : Fin K) (B : Finset (Fin K × Fin b)) (c : Fin N) :
    rows x k B c = ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B ∧ x p = c).card : ℝ) := by
  unfold rows
  rw [Finset.sum_boole, Finset.filter_filter]
  congr 2
  exact Finset.filter_congr fun p _ => and_assoc

theorem risk_eq (G : Tab N) (x : Fin K × Fin b → Fin N) (k : Fin K) : (look K b G).risk (unifPt N) x k ∅
    = (∑ a, Real.sin (fit ((K : ℝ) * b) G (rows x k ∅) a)) / N := integral_unifPt _

theorem Dn_eq (G : Tab N) : (look K b G).Dn (unifPt N) = (∑ k, ∫ x, (∑ a, (Real.sin (fit ((K : ℝ) * b) G (rows x k ∅) a)
    - (look K b G).risk (unifPt N) x k ∅) ^ 2) / N ∂CVNet.sampleLaw K b (unifPt N)) / K := by
  unfold CVNet.CVArray.Dn
  refine congrArg (fun s : ℝ => s / K) (Finset.sum_congr rfl fun k _ => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => integral_unifPt _)

section
variable [NeZero N]

theorem Cn_eq_cov (G : Tab N) : (look K b G).Cn (unifPt N) = (∑ i : Fin K × Fin b, ∑ j : Fin K × Fin b, if i.1 = j.1 then 0 else
    ∫ x, (look K b G).J (unifPt N) x i ∅ * (look K b G).J (unifPt N) x j ∅ ∂CVNet.sampleLaw K b (unifPt N)) / ((K : ℝ) * b) := by
  have hM : ∀ x k B ζ, |(look K b G).φ x k B ζ| ≤ 1 := fun x k B ζ => Real.abs_sin_le_one _
  rw [(look K b G).Cn_eq (unifPt N) hM]
  refine congrArg (fun s : ℝ => s / ((K : ℝ) * b))
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : i.1 = j.1
  · simp [h]
  · simp only [h, ite_false]; exact ((look K b G).integral_J_mul_diff (unifPt N) hM h).symm

/-- The conditions, written with the losses `e`, the risks `R` and the two parts `D`, `C` of the variance. -/
theorem conditions_spelled (hK : 2 ≤ K) (hb : 1 ≤ b) (G : Tab N) {n ℓ : ℝ} {PX : Measure (Fin K × Fin b → Fin N)}
    (T : EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1 ℓ b) (hn : n = (K : ℝ) * b)
    (hPX : PX = CVNet.sampleLaw K b (unifPt N))
    {e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ}
    {R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ} {D C : (Fin N → Fin N → ℝ) → ℝ}
    (he : ∀ G x B i, e G x B i = (look K b G).loss x i B) (hR : ∀ G x k, R G x k = (look K b G).risk (unifPt N) x k ∅)
    (hD : ∀ G, D G = (look K b G).Dn (unifPt N)) (hC : ∀ G, C G = (look K b G).Cn (unifPt N)) :
    D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
      ∃ good : Set (Fin K × Fin b → Fin N), 1 - 1 / n ^ 8 ≤ PX.real good ∧ ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ b →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e G x B i - e G x (insert j B) i| ≤ ℓ / √n) ∧
        ∀ (k : Fin K) (a : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              a j * (e G x B (k, i) - e G x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), a j' *
                (e G x B (k, i) - e G x (insert j B) (k, i) - e G x (insert j' B) (k, i)
                  + e G x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 := by
  subst hn hPX
  have hs := (CVNet.s2_decomp hK hb (unifPt N) (look K b G) T.bdd).1
  have h4 := T.prob
  rw [probReal_compl_eq_one_sub T.measurable_good] at h4
  rw [hD, hC, ← hs]
  simp only [he, hR]
  refine ⟨rfl, T.nondeg, T.good, by linarith, fun x hx B hB => ⟨fun i j hij => T.entry x hx i j B hij hB, fun k a => ?_⟩⟩
  exact ⟨T.first x hx k B hB a, T.second x hx k B hB a⟩

omit [NeZero N] in
/-- Translation of the models and the training sets, training sets given by multiplicities. -/
theorem translate {n : ℝ} (hn : n = (K : ℝ) * b) {f : (Fin N → Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ}
    (hf : ∀ G w a, f G w a = (∑ c, w c * G a c) / √n)
    {W : (Fin K × Fin b → Fin N) → Fin K → Finset (Fin K × Fin b) → Fin N → ℝ}
    (hW : ∀ x k B c, W x k B c = ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B ∧ x p = c).card : ℝ)) :
    (∀ G w, f G w = fit ((K : ℝ) * b) G w) ∧ ∀ x k B, W x k B = rows x k B := by
  subst hn
  exact ⟨fun G w => funext fun a => hf G w a, fun x k B => funext fun c => by rw [hW, rows_eq_card]⟩

/-- The two parts of the variance from their formulas. `F G x k` is the model of fold `k`. -/
theorem parts_spelled {n : ℝ} {PX : Measure (Fin K × Fin b → Fin N)} (hn : n = (K : ℝ) * b)
    (hPX : PX = CVNet.sampleLaw K b (unifPt N))
    {F : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → Fin N → ℝ}
    (hF : ∀ G x k, F G x k = fit ((K : ℝ) * b) G (rows x k ∅))
    {e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ}
    {R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ} {D C : (Fin N → Fin N → ℝ) → ℝ}
    (he : ∀ G x B i, e G x B i = (look K b G).loss x i B) (hR : ∀ G x k, R G x k = (∑ a, Real.sin (F G x k a)) / N)
    (hD : ∀ G, D G = (∑ k, ∫ x, (∑ a, (Real.sin (F G x k a) - R G x k) ^ 2) / N ∂PX) / K)
    (hC : ∀ G, C G = (∑ i, ∑ j, if i.1 = j.1 then 0 else
      ∫ x, (e G x ∅ i - R G x i.1) * (e G x ∅ j - R G x j.1) ∂PX) / n) :
    (∀ G x k, R G x k = (look K b G).risk (unifPt N) x k ∅) ∧ (∀ G, D G = (look K b G).Dn (unifPt N)) ∧
      ∀ G, C G = (look K b G).Cn (unifPt N) := by
  subst hn hPX
  have hR' : ∀ G x k, R G x k = (look K b G).risk (unifPt N) x k ∅ := fun G x k => by rw [hR, risk_eq]; simp only [hF]
  refine ⟨hR', fun G => ?_, fun G => ?_⟩
  · rw [hD, Dn_eq]; simp only [hF, hR']
  · rw [hC, Cn_eq_cov]; simp only [he, hR']; rfl

end

end BlkA

end BlindFit
