import PriceLean.OnePage
import PriceLean.Worst
/-! # Proofs of the statements in `OnePage` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OnePage
open PriceOfTable (zq zq_eq_iff zq_pos_iff)

section Match
variable {K b : ℕ}

lemma mu_match (hK : 2 ≤ K) (hb : 1 ≤ b) : mu K b = PriceOfTable.mu K b := (PriceOfTable.mu_eq_count hK hb).symm

lemma z_match {α z : ℝ} (hα : 0 < α) (hα1 : α < 1) (hz : Phi z = 1 - α / 2) : z = zq (α / 2) :=
  ((zq_eq_iff (by linarith) (by linarith)).2 hz).symm

lemma inClass_iff {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)] {ℓ : ∀ m, Rule (Z m)}
    {P : ∀ m, Measure (Z m)} : InClass K b ℓ P ↔ PriceOfTable.InClass K b ℓ P :=
  ⟨fun h => ⟨h.prob, h.size, h.two, fun m => (h.square m).meas, fun m => (h.square m).loss, h.posD, h.posS,
      h.consistent, h.normal⟩,
    fun h => ⟨h.prob, h.size, h.two, fun m => ⟨h.meas m, h.sq m⟩, h.posD, h.posS, h.consistent, h.normal⟩⟩

/-- The two definitions of a method agree. -/
def Method.toT (M : Method K) : PriceOfTable.TableOnly K where
  seed := M.Seed
  mSeed := M.mSeed
  law := M.law
  probLaw := M.prob
  region := M.region
  meas := M.meas

/-- The converse direction. -/
def ofT (M : PriceOfTable.TableOnly K) : Method K where
  Seed := M.seed
  mSeed := M.mSeed
  law := M.law
  prob := M.probLaw
  region := M.region
  meas := M.meas

lemma valid_iff (M : Method K) (α : ℝ) : M.Valid α ↔ M.toT.Valid α :=
  ⟨fun h b Z mZ ℓ P hc => h b Z mZ ℓ P (inClass_iff.2 hc), fun h b Z mZ ℓ P hc => h b Z mZ ℓ P (inClass_iff.1 hc)⟩

lemma cost_iff (M : Method K) (α lam : ℝ) : M.Cost (zq (α / 2)) lam ↔ M.toT.CostLe α lam :=
  ⟨fun h b Z mZ ℓ P hc => h b Z mZ ℓ P (inClass_iff.2 hc), fun h b Z mZ ℓ P hc => h b Z mZ ℓ P (inClass_iff.1 hc)⟩

lemma costEasy_iff (M : Method K) (α lam : ℝ) : M.CostEasy (zq (α / 2)) lam ↔ M.toT.CostLeEasy α lam :=
  ⟨fun h b Z mZ ℓ P hc => h b Z mZ ℓ P (inClass_iff.2 hc), fun h b Z mZ ℓ P hc => h b Z mZ ℓ P (inClass_iff.1 hc)⟩

end Match

theorem finitePrice : FinitePrice := by
  intro K b hK hb α z η hα hα1 hz hη
  obtain rfl := z_match hα hα1 hz
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := PriceOfTable.price_constant hK hb hα hα1 hη
  obtain ⟨P₀, P₁, p0, p1, r0, r1, d0, d1, c0, tv, cov, low⟩ := H 1 one_pos
  refine ⟨Z, mZ, ℓ, P₀, P₁, p0, p1, ⟨hℓ, r0.loss⟩, ⟨hℓ, r1.loss⟩, d0, d1, c0, fun S hS => ?_, ?_,
    fun U mU ν hν lo hi mlo mhi hcov => ?_⟩
  · have h := tv S hS
    unfold PriceOfTable.tableLaw at h
    rwa [map_measureReal_apply hℓ hS, map_measureReal_apply hℓ hS] at h
  · refine cov.trans (le_of_eq ?_)
    have e : PriceOfTable.plainWidth ((K : ℝ) * b) α 1 / 2 = zq (α / 2) * √(1 / ((K : ℝ) * b)) := by
      unfold PriceOfTable.plainWidth; ring
    rw [e]; rfl
  · let I : Set (((Ix K b → ℝ) × U) × ℝ) := {y | lo y.1 ≤ y.2 ∧ y.2 ≤ hi y.1}
    have mI : MeasurableSet I := PriceOfTable.measurableSet_band mlo mhi
    have hcov' : 1 - α ≤ PriceOfTable.coverage K b ℓ P₁ ν I := by unfold PriceOfTable.coverage; exact hcov
    have h := low U mU ν hν I mI hcov'
    rw [mu_match hK hb]
    refine h.trans (le_of_eq ?_)
    unfold PriceOfTable.meanWidth
    exact lintegral_congr fun q => PriceOfTable.volume_band (lo (table ℓ q.1, q.2)) (hi (table ℓ q.1, q.2))

theorem covarianceRange : CovarianceRange := by
  intro K b hK hb
  rw [mu_match hK hb]
  have h1 := PriceOfTable.mu_isLeast hK hb
  have h2 := PriceOfTable.neg_one_isGreatest hK hb
  exact ⟨⟨fun Z mZ ℓ P hP hs => h1.1 Z mZ ℓ P hP hs.meas hs.loss,
      fun κ hκ => h1.2 fun Z mZ ℓ P hP hm hl => hκ Z mZ ℓ P hP ⟨hm, hl⟩⟩,
    ⟨fun Z mZ ℓ P hP hs => h2.1 Z mZ ℓ P hP hs.meas hs.loss,
      fun κ hκ => h2.2 fun Z mZ ℓ P hP hm hl => hκ Z mZ ℓ P hP ⟨hm, hl⟩⟩⟩

theorem exactPrice : ExactPrice := by
  intro K hK α z hα hα1 hz
  obtain rfl := z_match hα hα1 hz
  refine ⟨⟨ofT (PriceOfTable.widened K α), fun b hb T u r => ?_, (valid_iff _ α).2 (PriceOfTable.widened_valid hK hα hα1),
    (cost_iff _ α _).2 (PriceOfTable.widened_cost hK hα hα1)⟩, fun M lam hV hC =>
      PriceOfTable.cost_lower hK hα hα1 M.toT ((valid_iff M α).1 hV) ((costEasy_iff M α lam).1 hC)⟩
  have e : PriceOfTable.plainWidth ((K : ℝ) * b) α (varHat T) / 2 = zq (α / 2) * √(varHat T / ((K : ℝ) * b)) := by
    unfold PriceOfTable.plainWidth; ring
  rw [mu_match hK hb, ← e]
  exact Iff.rfl

theorem worstCoverage : WorstCoverage := by
  intro K hK α z hα hα1 hz
  obtain rfl := z_match hα hα1 hz
  obtain ⟨h1, Z, mZ, ℓ, P₀, P₁, c0, c1, d0, d1, -, tv, w0, w1⟩ := PriceOfTable.usual_worst hK hα hα1
  refine ⟨fun b Z mZ ℓ P hc => h1 b Z mZ ℓ P (inClass_iff.1 hc),
    fun m => m + 2, Z, mZ, ℓ, P₀, P₁, inClass_iff.2 c0, inClass_iff.2 c1, d0, d1, fun m S hS => ?_, w0, w1⟩
  have h := tv m S hS
  unfold PriceOfTable.tableLaw at h
  rwa [map_measureReal_apply (c0.meas m) hS, map_measureReal_apply (c0.meas m) hS] at h

theorem fiveFold : FiveFold :=
  ⟨PriceOfTable.sqrt_muLim_five, fun b hb => by
    rw [mu_match (by norm_num) hb]; exact PriceOfTable.muLim_le_mu (by norm_num) hb⟩

end OnePage
