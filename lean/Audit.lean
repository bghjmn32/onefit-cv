import Lean
import Everything

/-!
# Axioms used by the whole library

Run with `lake env lean Audit.lean`. This file imports every module of the library. It walks through the types and the proof terms of all
constants of the library and of everything they use, down to the core library, visiting every
constant once and without using cached axiom lists. It fails if an axiom other than the three standard
ones `propext`, `Classical.choice` and `Quot.sound` is reached, or if the library declares an axiom.
-/

open Lean Elab Command

/-- The top-level names of the modules that belong to this library. -/
def ownRoots : List Name := [`BB, `BW, `BlindFit, `Bridges, `CVNet, `DoubleDifference, `EchoFit, `Freeze, `FiniteCV, `CVBasics, `Ladder, `LengthBound, `NetPrice, `NoSignal, `OneFit, `OpenInterp, `OpenPrice, `PolyPrice, `PriceLean, `PubRecord, `Reciprocity, `Secret, `Stein, `WorstCase, `ZO]

/-- All constants that occur in the type or in the body of a constant. -/
def usedBy : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | ci => ci.type.getUsedConstants

/-- Counts modules, constants and theorems, and lists all axioms that are reached. -/
def auditLibrary : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let kenv := env.checked.get
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nmod := 0
  let mut ncon := 0
  let mut nthm := 0
  let mut own : Array Name := #[]
  let mut todo : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if ownRoots.contains env.header.moduleNames[i]!.getRoot then
      nmod := nmod + 1
      for c in env.header.moduleData[i]!.constNames do
        ncon := ncon + 1
        todo := todo.push c
        match kenv.find? c with
        | some (.thmInfo _) => nthm := nthm + 1
        | some (.axiomInfo _) => own := own.push c
        | _ => pure ()
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match kenv.find? c with
    | none => throwError "missing constant {c}"
    | some ci =>
      if ci matches .axiomInfo _ then axs := axs.push c
      for d in usedBy ci do
        unless seen.contains d do todo := todo.push d
  let extra := axs.filter (fun a => !(std.contains a))
  logInfo m!"modules {nmod}, constants {ncon}, theorems {nthm}, axioms declared here {own.size}"
  logInfo m!"constants visited, dependencies included: {seen.size}"
  logInfo m!"axioms reached: {axs.toList}"
  if extra.size > 0 || own.size > 0 then throwError "non-standard axioms: {extra.toList}"

run_cmd auditLibrary
