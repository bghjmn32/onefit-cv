import OpenInterp.RatioI
/-! # Admissible constants: part C of the proof -/
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

open CovC

/-- **Admissible constants**: for many data points there are constants that satisfy `Valid`, whose limit experiment is the
reference experiment, whose factor `C / D` is close to `r_K(x)` and whose conditional variance is close to `(D + C) / n`. -/
theorem consts : Consts := by
  intro K x ε hK hx hε _
  have ev := Metric.tendsto_nhds.1 (ratioS_sqrt_tendsto (K := K) (by omega) hx) (ε / 2) (by linarith)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop 1))
  refine ⟨b₀, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hb₀ b hb
  rw [Real.dist_eq] at h1
  have hL := Lr_pos (by omega : 2 ≤ K) h2
  obtain ⟨π, hs, hv, hst, hc, hss⟩ := exists_prmI hK h2 (s := √(x / Lr K b)) (δ := ε / 2)
    (Real.sqrt_pos.2 (by positivity)) (by linarith)
  refine ⟨h2, π, π.bet K b, π.gam K b, π.ss K b, hv, IPrm.ref_of_star hst hK h2 hv, ?_, ?_⟩
  · have a1 := abs_le.1 hc
    have a2 := abs_lt.1 h1
    rw [abs_le]; constructor <;> linarith
  · have D0 := IPrm.D_posC (K := K) (b := b) hv.σ₀_pos
    have G0 := GI_pos (K := K) (b := b) hv.s₀_pos
    have C0 : 0 ≤ π.C K b := by
      show 0 ≤ π.θ ^ 2 * (Lr K b * GI K b π.s₀)
      positivity
    have X0 : 0 ≤ (π.D K b + π.C K b) / ((K : ℝ) * b) := by positivity
    refine le_trans ?_ hss
    exact mul_le_mul_of_nonneg_right (by linarith) X0

end OpenInterp
#print axioms OpenInterp.consts
