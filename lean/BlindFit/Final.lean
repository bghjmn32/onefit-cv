import BlindFit.AOf
import BlindFit.BRotate
import BlindFit.CTotal
import BlindFit.DFinal
/-! # One look beats every schedule of refits: the theorem without assumptions on the blocks -/

namespace BlindFit

/-- **One look is worth more than any number of refits fixed in advance.** The statement of the interface, with nothing
assumed. -/
theorem headline : Headline := headline_of blockSeen blockMean blockTidy

/-- The same with one class of learners for all numbers of refits up to a bound. -/
theorem headlineUpTo : HeadlineUpTo := headlineUpTo_of blockSeen blockMean blockTidy

end BlindFit
