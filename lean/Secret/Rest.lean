import Secret.CovBlock
import Secret.PostBlock
import Secret.ConjBlock
import Secret.RecordBlock
import Secret.ReadoutBlock
import Secret.NormBlock
import Secret.RawBlock
import Secret.DerivBlock
import Secret.MomentGlue
import Secret.DiagBlock
import Secret.ReadMoment
import Secret.SizeBlock
import Secret.CrossBlock
/-! # A training objective kept secret at one step: the theorem for the linear margin loss

`statement_linear` has no hypotheses. All pieces are proved in the other files of this folder. -/

namespace Secret

/-- **The law of the released record, for the linear margin loss.** No hypotheses: on the hard
family the scaled error looks, given everything that is released, like independent normal noise
of variance at least `1 + (1 - e0) μ_K`, while the record has the law of the easy family. -/
theorem lawBlock_linear : LawBlock fun _ x => x := lawBlock_id conjBlock posteriorBlock covBlock rawBlock

/-- **Moments of the error, for the linear margin loss.** No hypotheses: for most hidden constants
`D_n` is close to `1`, and `C_n` is close to `μ_K` on the hard and to `0` on the easy family. -/
theorem momentBlock_linear : MomentBlock fun _ x => x := momentBlock_of sizeBlock diagBlock crossBlock

/-- **Class membership, for the linear margin loss.** No hypotheses. -/
theorem classBlock_linear : ClassBlock fun _ x => x := classBlock_of derivBlock readMomentBlock

/-- **Every checkpoint is released and the training objective is kept secret at one step: the full
price remains.** No hypotheses. Fix `K ≥ 2`, `1 ≤ tstar < T`, `α ∈ (0, 1)`, `ε > 0` and `τ > 0`.
There are class constants `Γ`, an integer `κ` and `δ > 0`, all free of the fold size `b`, and for
every large `b` two nonempty families of pairs (training objective, unknown mean `u`), all in the
class of the interval theorem with the constants `Γ`. An example is `(x, x')` with `x ~ N(u, I_d)`,
`x' ~ N(0, I_d)`, `d = κ (K - 1) b`; training is `T` full-batch gradient steps of size one from
zero; the evaluation loss is `⟨x, w⟩`. On both families `|D_n - 1| ≤ ε`; on the easy one
`|C_n| ≤ ε`; on the hard one `|C_n / D_n - μ_K| ≤ ε`.

* Price. The record holds the raw data and folds, all parameters of all `K` models after every
  step, all evaluation losses, all values of the training objective, and all per-example gradients
  and Hessians of it except those of step `tstar`. If a measurable set computed from the record and
  an independent seed contains `R̄` with probability at least `1 - α - δ` on every hard member,
  then on some easy member its expected length is at least `√(1 + μ_K) - ε` times the length
  `2 z √(D_n / n)` of the textbook interval, `z` the upper `α/2` quantile of the standard normal.
* Return of that step. With the gradients and Hessians of step `tstar` added to the record, one
  measurable function of the record gives the intervals of the interval theorem on every member of
  both families: coverage within `ε` of `1 - α`, and length divided by `2 z √(s_n² / n)` within `ε`
  of `1` in mean, for every subset size between `b^τ` and `b^(1-τ)`. -/
theorem statement_linear : Statement fun _ x => x :=
  statement_id (recordBlock fun _ => measurable_id) conjBlock posteriorBlock covBlock rawBlock momentBlock_linear normBlock
    classBlock_linear (readoutBlock fun _ => differentiable_id)

end Secret
