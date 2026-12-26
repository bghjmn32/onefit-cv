import ZO.Exact01
import BW.Final01
import BW.ExactBB
/-! # Axioms used by the results for the misclassification loss -/
open PriceOfTable PriceOfTable.ZO PriceOfTable.BW

#print axioms charFun_wsum
#print axioms clt_wsum
#print axioms unif_Icc
#print axioms flat
#print axioms symm_avg
#print axioms hom_mp
#print axioms ZO.cov_any
#print axioms sum_mult_sq
#print axioms zHard_near
#print axioms zEasy_fold
#print axioms risk_exact
#print axioms id_collision
#print axioms transfer
#print axioms close_prob
#print axioms cover_le
#print axioms easy_ge
#print axioms ideal_compare
#print axioms main_ineq
#print axioms width_01
#print axioms base_hard
#print axioms base_easy
#print axioms par_ev
#print axioms jI_sq
#print axioms jI_cov
#print axioms D_side
#print axioms C_side
#print axioms dc_ev
#print axioms ZO.cov_side
#print axioms ZO.cov_hard
#print axioms ZO.cov_easy
#print axioms real2_wrap
#print axioms price_of_real2
#print axioms price_zero_one
#print axioms dist_side
#print axioms Dhat_side
#print axioms inClass_of_side
#print axioms sequences_01
#print axioms cost_lower_01
#print axioms price_exact_01
#print axioms tvLe_pi
#print axioms plant_tv
#print axioms BW.obs_eq
#print axioms vis_tv
#print axioms coll
#print axioms avg_conc
#print axioms risk_conc
#print axioms real_le
#print axioms ideal_le
#print axioms cover_avg
#print axioms width_avg
#print axioms prob_Bad
#print axioms good_member
#print axioms lift_lower
#print axioms measB_clf
#print axioms fam_price
#print axioms lift
#print axioms price_blackbox_01
#print axioms event_member
#print axioms prob_BadU
#print axioms good_memberU
#print axioms member_side
#print axioms lift_gen
#print axioms base_low
#print axioms level_of
#print axioms level_ev
#print axioms triv_D
#print axioms triv_C
#print axioms widened_bb01
#print axioms bb_cost_lower
#print axioms env_exists
#print axioms blackbox_exact_01

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (`PriceOfTable).isPrefixOf n then acc.push n else acc
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  for n in names do
    for a in ← liftCoreM (collectAxioms n) do
      used := used.insert a
      unless ok.contains a do throwError "{n} depends on the disallowed axiom {a}"
  let mods := env.header.moduleNames.filter fun m =>
    (`PriceLean).isPrefixOf m || (`BB).isPrefixOf m || (`ZO).isPrefixOf m || (`BW).isPrefixOf m
  logInfo m!"namespace audit: {mods.size} modules, {names.size} constants checked one by one; together they use only {used.toList}"
