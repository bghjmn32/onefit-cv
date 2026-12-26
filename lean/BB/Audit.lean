import BB.OneLoss
import BB.Plain
/-! # Axioms used by the results in the black-box setting -/
open PriceOfTable PriceOfTable.BB

#print axioms obs_eq_dcd
#print axioms tblOf_dcd
#print axioms shear_mp
#print axioms one_time_pad
#print axioms idx_collision
#print axioms jV_jV
#print axioms jV_eta
#print axioms tV_tV
#print axioms tV_idV
#print axioms idV_idV
#print axioms riskV_sub_sq
#print axioms dltV_sq
#print axioms obs_law_eq
#print axioms joint_law
#print axioms target_gauss
#print axioms bathtub_ge
#print axioms per_index
#print axioms lift_target
#print axioms avg_ineq
#print axioms avg_width
#print axioms gram_eq
#print axioms blackbox_avg_good
#print axioms blackbox_avg
#print axioms blackbox_exists
#print axioms wick4
#print axioms avg_mse
#print axioms mse_le
#print axioms devS_prob
#print axioms typ_prob
#print axioms blackbox_price_explicit
#print axioms cover_prob
#print axioms cover_eventually
#print axioms blackbox_core
#print axioms cover_aff
#print axioms width_aff
#print axioms blackbox_price
#print axioms blackbox_price_bounded
#print axioms cover_tr
#print axioms width_tr
#print axioms BB.Regular.tr
#print axioms BB.Lvl.tr
#print axioms blackbox_price_real
#print axioms ideal_eq
#print axioms freq_prob
#print axioms q_mean
#print axioms q_dhat
#print axioms freq_err
#print axioms freq_dhat
#print axioms cdf_typ
#print axioms dhat_typ
#print axioms good_eventually
#print axioms BB.Lvl.aff
#print axioms inClass_of_lvl
#print axioms level_pack
#print axioms level_pack_real
#print axioms widened_bb
#print axioms plain_bb
#print axioms lower_of_packs
#print axioms bb_lower
#print axioms exact_of_lower
#print axioms blackbox_exact
#print axioms measurable_oneLoss
#print axioms lossOf_tag
#print axioms one_loss_packs
#print axioms cover_of_lvl
#print axioms finite_of_packs
#print axioms blackbox_one_loss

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
  let mods := env.header.moduleNames.filter fun m => (`PriceLean).isPrefixOf m || (`BB).isPrefixOf m
  logInfo m!"namespace audit: {mods.size} modules, {names.size} constants checked one by one; together they use only {used.toList}"
