import EchoFit.BMean
import EchoFit.DSecond
/-! # The second of the two fits, without hypotheses -/

set_option linter.concreteInstances false

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

/-- **The second of the two fits**, with the tail bounds and the expansion of the average put in. -/
theorem blockSecond' (A₁ : ℕ) (A₀ lo hi : ℝ) : BlockSecond A₁ A₀ lo hi := blockSecond A₁ A₀ lo hi (blockTail A₁) (blockMean A₁ A₀)

end EchoFit
