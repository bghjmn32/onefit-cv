import CVNet.Design.SourceVariance
import CVNet.Design.SignVariance
import CVNet.Design.FrobeniusBound
/-! # Combinatorics of sources and signs -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem src_var {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (q : Pt K b → Pt K b → ℝ) :
    srcMean h (fun a => (((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j)
        - ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j) ^ 2)
      ≤ 4 * K * K * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j ^ 2 :=
  dsg_src_var hh hb q

theorem sign_var (A : Finset (Pt K b)) (M : Pt K b → Pt K b → ℝ) :
    signMean (fun e => ((∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i))
        - ∑ i ∈ A, ∑ j ∈ A, M i j * M j i) ^ 2)
      ≤ 2 * ∑ j ∈ A, ∑ j' ∈ A, (∑ i ∈ A, M j i * M i j') ^ 2 :=
  dsg_sign_var A M

theorem frob_le (a : Fin K → Finset (Fin b)) (M : Pt K b → Pt K b → ℝ) (hM : ∀ i j : Pt K b, i.1 = j.1 → M i j = 0) :
    ∑ j ∈ srcPts a, ∑ j' ∈ srcPts a, (∑ i ∈ srcPts a, M j i * M i j') ^ 2
      ≤ (K : ℝ) ^ 2 * ∑ k : Fin K, ∑ l : Fin K, ∑ i ∈ a k, ∑ i' ∈ a k,
          (∑ j ∈ a l, M (k, i) (l, j) * M (k, i') (l, j)) ^ 2 :=
  have _ := hM
  dsg_frob_le a M

end CVNet
