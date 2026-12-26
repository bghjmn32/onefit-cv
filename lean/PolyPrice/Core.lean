import PolyPrice.LeafH
import PolyPrice.CvCov
import PolyPrice.VarId
/-! # The probabilistic core -/

namespace PolyPrice

theorem core : CoreStmt := core_of leaf_easy leaf_hard cov

end PolyPrice
