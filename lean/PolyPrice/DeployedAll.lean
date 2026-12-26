import PolyPrice.DeployedHeadline
import PolyPrice.DeployedCorrected
import PolyPrice.DeployedFixed
import PolyPrice.DeployedTrueWidth
import PolyPrice.DeployedNet
/-! # The statements on the model trained on all the data

* definition: `CVNet.Inst.riskAll`, with `CVNet.GDSpec.run_eq_wrun`, `CVNet.GDSpec.allWt_fullBatch`;
* the two targets differ by `O(1/n)`: `CVNet.deployed_gap`;
* the training trace is kept: `PolyPrice.deployed_read`, `PolyPrice.deployed_true_width`, `PolyPrice.deployed_read_fixed`,
  `PolyPrice.deployed_network`;
* only the loss tables are kept: `PolyPrice.deployed_price`;
* both on one sequence of pairs: `PolyPrice.headline_deployed`;
* the corrected centre: `PolyPrice.deployed_corrected`. -/
