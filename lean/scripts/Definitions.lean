import Lean
import Headline

/-! Prints, for every theorem of `Headline.lean`, the definitions of this library on which its
statement depends, directly or through other definitions; proofs are not followed. One line per
definition: theorem, definition, module, first line, last line. `TRUST.md` is made from this list.
Run with `lake env lean scripts/Definitions.lean`. -/

open Lean Elab Command

/-- The module of a constant, if it belongs to this library. -/
def moduleOf (own : List Name) (env : Environment) (n : Name) : Option Name := do
  let m := env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!
  if own.contains m.getRoot then some m else none

/-- The constants on which the meaning of a constant depends. -/
def meaning : ConstantInfo → Array Name
  | .thmInfo _ => #[]
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo d => d.type.getUsedConstants ++ d.ctors.toArray
  | .ctorInfo d => d.type.getUsedConstants.push d.induct
  | .recInfo d => #[d.getMajorInduct]
  | c => c.type.getUsedConstants

/-- All constants of the library that can be reached from a list of constants. -/
partial def reach (own : List Name) (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: rest, s =>
    if s.contains n then reach own env rest s else
      match moduleOf own env n, env.find? n with
      | some _, some c => reach own env ((meaning c).toList ++ rest) (s.insert n)
      | _, _ => reach own env rest s

run_cmd do
  let env ← getEnv
  let own : List Name := [`BB, `BW, `BlindFit, `Bridges, `CVNet, `DoubleDifference, `EchoFit, `Freeze, `FiniteCV, `CVBasics, `Ladder, `LengthBound, `NetPrice, `NoSignal, `OneFit, `OpenInterp, `OpenPrice, `PolyPrice, `PriceLean, `PubRecord, `Reciprocity, `Secret, `Stein, `WorstCase, `ZO]
  for t in env.header.moduleData[(env.getModuleIdx? `Headline).get!.toNat]!.constNames do
    unless (`Headline).isPrefixOf t && !t.isInternalDetail do continue
    let some (.thmInfo c) := env.find? t | continue
    let some r ← liftCoreM (findDeclarationRanges? t) | continue
    IO.println s!"THM {t} Headline {r.range.pos.line} {r.range.endPos.line}"
    for n in (reach own env c.type.getUsedConstants.toList {}).toList do
      if let some (.thmInfo _) := env.find? n then continue
      let some r ← liftCoreM (findDeclarationRanges? n) | continue
      IO.println s!"DEF {t} {n} {(moduleOf own env n).get!} {r.range.pos.line} {r.range.endPos.line}"
