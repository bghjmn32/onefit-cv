import PriceLean.Exact
import PriceLean.Bounded
import PriceLean.BlindClass
import PriceLean.MuShape
import PriceLean.AttainUp
import PriceLean.Aware
import PriceLean.TwoPoint
import PriceLean.Informed
import PriceLean.MemoClass
import PriceLean.Worst
import PriceLean.Gate
import PriceLean.OnePageProof
import PriceLean.RidgePrice
import PriceLean.BridgeNum
import PriceLean.SqPrice
import PriceLean.RidgeClass
import PriceLean.RidgeKnown
import PriceLean.GaussReg
import PriceLean.OnePageRidgeProof
import PriceLean.PairGap
import PriceLean.OnePageTwoClassProof
import PriceLean.OnePageMirrorProof
/-! # Axioms used by the results on learning rules -/
open PriceOfTable
#print axioms tvLe_iff_tvDist
#print axioms bathtub
#print axioms width_lower_bound
#print axioms width_lower_bound_eps
#print axioms interval_width_lower_bound
#print axioms interval_width_lower_bound_real
#print axioms mu_isGreatest
#print axioms mu_eq_count
#print axioms mu_prod
#print axioms muLim_le_mu
#print axioms mu_tendsto
#print axioms one_add_muLim_five
#print axioms sqrt_muLim_five
#print axioms cv_width_lower_bound
#print axioms corollary2_width
#print axioms price_ratio_eq
#print axioms price_ratio_tendsto
#print axioms price_ratio_approach
#print axioms ip_tabV
#print axioms Dn_eq
#print axioms Cn_eq
#print axioms mean_foldRisk
#print axioms table_near
#print axioms joint_near
#print axioms dev_near
#print axioms cover_of_err_near
#print axioms two_point_floor
#print axioms price_of_table_only
#print axioms price_constant
#print axioms five_fold_price
#print axioms cov_not_estimable
#print axioms tendsto_moment_clip
#print axioms cover_unit
#print axioms width_unit
#print axioms bounded_price
#print axioms overlap_eq
#print axioms two_copy
#print axioms diff_nonneg
#print axioms cross_le
#print axioms slope_le_mu
#print axioms mse_eq
#print axioms D0_eq
#print axioms fold_cov_bounds
#print axioms Cn_le_mu
#print axioms mse_le
#print axioms widening_suffices
#print axioms mu_isLeast
#print axioms neg_one_isGreatest
#print axioms widening_isLeast
#print axioms mean_Dhat
#print axioms mean_widened_le
#print axioms price_two_sided
#print axioms chiTail_tendsto
#print axioms Dhat_near
#print axioms ratio_tendsto
#print axioms ratio_approach
#print axioms widened_valid_abs
#print axioms widened_width_abs
#print axioms mean_Dhat_abs
#print axioms widened_valid
#print axioms widened_cost
#print axioms hard_sequences
#print axioms cost_lower
#print axioms price_exact
#print axioms price_isLeast
#print axioms cross_le₂
#print axioms Gam0_sum_le
#print axioms int_pattern
#print axioms two_comb
#print axioms two_diff
#print axioms Cent.cross
#print axioms Cent.lower
#print axioms jensen_outer
#print axioms Held.cent
#print axioms Held.gD0_le
#print axioms blind_bounds_G0
#print axioms blind_bounds
#print axioms blind_bounds_sym
#print axioms blind_bounds_order
#print axioms blind_bounds_split
#print axioms Held.mean_Dhat
#print axioms widened_validB
#print axioms widened_costB
#print axioms InClass.toBlind
#print axioms price_exact_blind
#print axioms price_isLeast_blind
#print axioms mu_two
#print axioms mu_one
#print axioms mu_succ_lt
#print axioms mu_strictAntiOn
#print axioms lower_attained
#print axioms upper_attained
#print axioms aware_bounds
#print axioms aware_attained
#print axioms two_point_cross
#print axioms two_point_nonneg
#print axioms TVLe.pi_fin
#print axioms extra_tables
#print axioms price_many_tables
#print axioms cov_not_estimable_many
#print axioms hard_pair
#print axioms informed_lower
#print axioms price_exact_informed
#print axioms price_isLeast_informed
#print axioms price_full_matrix
#print axioms InClass.memo
#print axioms cost_lower_full
#print axioms price_exact_full
#print axioms price_isLeast_full
#print axioms cond_Dhat_law
#print axioms usual_near
#print axioms tCover_tendsto_seq
#print axioms tCover_tendsto
#print axioms usual_interval_silent
#print axioms usual_lower_abs
#print axioms usual_hard_pair
#print axioms usual_worst
#print axioms usual_lower_blind
#print axioms usual_worst_blind
#print axioms Gate.no_multiplier
#print axioms ridgeFit_lt
#print axioms ridge_Dn
#print axioms ridge_Cn
#print axioms ridge_Cn_mem
#print axioms shift_scaled
#print axioms TVLe.pi_sum
#print axioms smear_tendsto
#print axioms quad_clt
#print axioms isGaussian_rpop
#print axioms rpop_Cn
#print axioms rpop_Dn
#print axioms rjoint_eq
#print axioms ridge_near
#print axioms refTable_same
#print axioms refJ_hard
#print axioms refJ_err
#print axioms ratio_near_two
#print axioms price_ridge
#print axioms brFit_lt
#print axioms brObj_one
#print axioms stein_one
#print axioms stein_coord
#print axioms unit_mp
#print axioms pair_moment
#print axioms gM_add_two
#print axioms jm_eq
#print axioms brV_mean
#print axioms brV_mul
#print axioms kern_brV
#print axioms Kern.exists_gv
#print axioms gen_clt
#print axioms gen_near
#print axioms kTable_same
#print axioms gref_hard
#print axioms gref_err
#print axioms isGaussian_bpop
#print axioms bridge_table
#print axioms bridge_foldRisk
#print axioms bpop_Dn
#print axioms bpop_Cn
#print axioms bjoint_eq
#print axioms brC_pos
#print axioms ratio_near
#print axioms bridge_pair
#print axioms price_bridge
#print axioms brC_formula
#print axioms brC_one
#print axioms brC_three
#print axioms brC_five_seven
#print axioms brC_ten_seventeen
#print axioms sqrt_brC_five
#print axioms sqrt_brC_ten
#print axioms five_fold_bridge
#print axioms ten_fold_bridge
#print axioms perturb
#print axioms gaussCoord_dens
#print axioms perturb_gauss
#print axioms solve_bound
#print axioms sqFit_lt
#print axioms sq_scaled
#print axioms rS_zero
#print axioms Tame.solve
#print axioms Tame.tendsto
#print axioms tame_tab
#print axioms tame_rk
#print axioms sqTab_T
#print axioms sqTar_T
#print axioms sq_near
#print axioms sq_joint
#print axioms sq_Dn
#print axioms sq_Cn
#print axioms isGaussian_spop
#print axioms ridge_core
#print axioms gaussTarget_shift
#print axioms price_sqRidge
#print axioms ref_Dhat_law
#print axioms ref_Dhat_tail
#print axioms gauss_var_near
#print axioms sq_pair
#print axioms usual_tendsto
#print axioms inClass_of_close
#print axioms ridge_sequences
#print axioms ridge_class_lower
#print axioms ridge_class_price
#print axioms ridge_class_exact
#print axioms ridge_usual_worst
#print axioms ridge_Cn_mem
#print axioms ridgeSq_of_gaussian
#print axioms ridge_widen_suffices
#print axioms ridge_multiplier_lower
#print axioms ridge_multiplier_isLeast
#print axioms cover_ratio
#print axioms widenBy_cover
#print axioms widenBy_width
#print axioms cost_lower_of_pair
#print axioms aff_pair
#print axioms aff_class_exact
#print axioms regular_ridge
#print axioms regular_bridge
#print axioms regular_sqRidge
#print axioms NearAff.law_near
#print axioms limit_Dn
#print axioms limit_Cn
#print axioms pair_of_limit
#print axioms LearnerPair.width
#print axioms sqLoss_sc
#print axioms linear_near
#print axioms linear_repr
#print axioms label_near
#print axioms linear_pair_label
#print axioms linear_pair
#print axioms ridge_limit
#print axioms hasDerivAt_sqObj
#print axioms gdGrad_sc
#print axioms gdFit_scaled
#print axioms gdV_zero
#print axioms gd_limit
#print axioms gd_pair
#print axioms coin_map
#print axioms integral_twoClass
#print axioms twoClass_mean_zero
#print axioms sampleLaw_twoClass
#print axioms twoClass_map
#print axioms LearnerPair.twoClass
#print axioms mix_mean_zero
#print axioms signInv_ridge
#print axioms signInv_gd
#print axioms twoClass_pair
#print axioms ridge_twoClass_pair
#print axioms gd_twoClass_pair
#print axioms fam_sequences
#print axioms fam_class_lower
#print axioms fam_class_exact
#print axioms fam_usual_worst
#print axioms ridgeFam_pairs
#print axioms gdFam_pairs
#print axioms mix_ridge_lower
#print axioms mix_gd_lower
#print axioms mix_ridge_exact
#print axioms mix_gd_exact
#print axioms mix_ridge_usual_worst
#print axioms mix_gd_usual_worst
#print axioms gap_of_pair
#print axioms gref_Dhat_law
#print axioms NearId.law_near
#print axioms id_law
#print axioms idlim_Dn
#print axioms idlim_Cn
#print axioms ideal_par
#print axioms ideal_near
#print axioms pairQ_of_ideal
#print axioms mdPot_lt
#print axioms mdFit_one
#print axioms mdDual_scaled
#print axioms md_loss
#print axioms mdU_eq
#print axioms m_res
#print axioms md_point
#print axioms mR_int
#print axioms mirror_near
#print axioms mirror_repr
#print axioms mirror_label
#print axioms margin_sc
#print axioms mirror_accurate
#print axioms Accurate.twoClass
#print axioms mirror_pair
#print axioms signInv_md
#print axioms PairQ.twoClass
#print axioms mirror_twoClass_pair
#print axioms PairQ.width
#print axioms gapQ_of_pair
#print axioms mirror_price
#print axioms famQ_sequences
#print axioms famQ_class_lower
#print axioms famQ_bracket
#print axioms famQ_usual
#print axioms mirrorFam_pairs
#print axioms mix_mirror_bracket
#print axioms OnePage.finitePrice
#print axioms OnePage.covarianceRange
#print axioms OnePage.exactPrice
#print axioms OnePage.worstCoverage
#print axioms OnePage.fiveFold
#print axioms OnePage.ridgePrice
#print axioms OnePage.ridgeExactPrice
#print axioms OnePage.ridgeSilent
#print axioms OnePage.grad_isDeriv
#print axioms OnePage.mix_mean
#print axioms OnePage.twoClassPrice
#print axioms OnePage.twoClassExact
#print axioms OnePage.mirror_step
#print axioms OnePage.mirror_one
#print axioms OnePage.gain_eq
#print axioms OnePage.mirrorPrice
#print axioms OnePage.mirrorNumbers
#print axioms OnePage.mirrorClass
#print axioms OnePage.isMirror_const
#print axioms OnePage.isRidgeOrGD_gd

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (`PriceOfTable).isPrefixOf n || (`OnePage).isPrefixOf n then acc.push n else acc
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  for n in names do
    for a in ← liftCoreM (collectAxioms n) do
      used := used.insert a
      unless ok.contains a do throwError "{n} depends on the disallowed axiom {a}"
  let mods := env.header.moduleNames.filter fun m => (`PriceLean).isPrefixOf m
  logInfo m!"namespace audit: {mods.size} modules, {names.size} constants checked one by one; together they use only {used.toList}"
