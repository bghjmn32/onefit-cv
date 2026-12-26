import EchoFit.Limit
import EchoFit.Spell
/-! # Two more fits read the missing term of the cross-validation variance

A `K`-fold procedure with `n = K b` samples has the variance `s² = D_n + C_n`: a within-fold part, which the held-out losses
show, and a cross-fold part, which they do not. Two more models are trained, the second on a training set chosen after the
first has been looked at. One number `Ĉ` read from them estimates `C_n` with a mean error of at most `C ℓ⁵ h^{-1/2}`, for every
group size `30 log (e n) ≤ h ≤ a √n` and every choice of the two tuning constants `lam > 0` and `0 < theta < 1`. The theorems,
none of which assumes anything beyond what its statement says:

* `two_more_fits_spelled`, `two_more_fits_clipped_spelled`: every definition written out;
* `two_more_fits`, `more_rounds`: one round and any number of rounds, for learners whose pairs of folds contribute equally
  (`equalPairs_of_train`, `equalPairs_of_foldSymmetric` give this for learners that treat the folds alike);
* `all_pairs`: every learner, with two more fits for each pair of folds;
* `two_more_fits_uniform`, `all_pairs_uniform`, `two_more_fits_limit`, `two_more_fits_limit_uniform`, `two_more_fits_ceil_sqrt`:
  coverage tends to the nominal level and the ratios of the variances and of the widths tend to one when `ℓ⁵ h^{-1/2}` tends to
  zero. The last one is for the default group size `h = ⌈√n⌉`. -/
