import Lean
import Everything

/-! Prints the names of all theorems of the library (without private and automatically generated
ones), one per line. Used by `scripts/check.sh`. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let own : List Name := [`BB, `BW, `BlindFit, `Bridges, `CVNet, `DoubleDifference, `EchoFit, `Freeze, `FiniteCV, `CVBasics, `Ladder, `LengthBound, `NetPrice, `NoSignal, `OneFit, `OpenInterp, `OpenPrice, `PolyPrice, `PriceLean, `PubRecord, `Reciprocity, `Secret, `Stein, `WorstCase, `ZO]
  for i in [0:env.header.moduleNames.size] do
    if own.contains env.header.moduleNames[i]!.getRoot then
      for c in env.header.moduleData[i]!.constNames do
        if c.isInternalDetail || isPrivateName c then continue
        if let some (.thmInfo _) := env.find? c then IO.println (c.toString (escape := false))
