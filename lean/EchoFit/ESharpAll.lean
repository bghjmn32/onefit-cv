import EchoFit.BMean
import EchoFit.BMove
import EchoFit.ESharp
/-! # The sharp error of the first-order prediction, without assumptions on other blocks -/

set_option linter.concreteInstances false

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

/-- **Sharp error of the first-order prediction**, with no assumption left. -/
theorem blockSharp' (A₁ : ℕ) (A₀ lo hi : ℝ) : BlockSharp A₁ A₀ lo hi :=
  blockSharp A₁ A₀ lo hi blockMove (blockMean A₁ A₀) (BlkB.kappa_lip A₁ A₀)

end EchoFit
