import PolyPrice.VarE
import PolyPrice.VarH
/-! # The variance identity -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

theorem var_id : VarStmt := by
  intro K r m b d hK hr hm hb hd tau lam kap _ _
  have hn := (nr_pos hK hb).ne'
  constructor
  · simp only [vr_red hK hb]
    rw [integral_const_mul, var_hard hK hr hm hb hd, inv_mul_cancel_left₀ hn]
  · simp only [vr_red hK hb]
    rw [integral_const_mul, var_easy hK hm hb hd, inv_mul_cancel_left₀ hn]

end PolyPrice
