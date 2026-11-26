module

import Lean.Environment
import Lean.Util.Path
open Lean

/-- Remove the module-specific parts of printed names: `_private.<Module>.0.` prefixes and the `._@.<Module>._hygCtx` macro scopes. -/
def dropThrough (pre sep : String) (s : String) : String :=
  match s.splitOn pre with
  | [] => s
  | h :: rest => h ++ String.join (rest.map fun piece => match piece.splitOn sep with
      | [] => piece
      | _ :: tl => String.intercalate sep tl)

def norm (s : String) : String :=
  let s := dropThrough "_private." ".0." s
  dropThrough "._@." "._hygCtx" s

def show? (e : Option Expr) : String := match e with | some e => norm e.dbgToString | none => "none"

/-- Kernel-level comparison of the definitions of `Challenge` with those of `SccReach`:
every non-theorem constant of Challenge must exist in SccReach with the same type and the same value (structural `==`). -/
public def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {} (loadExts := false)
  let envS ← importModules #[{ module := `SccReach }] {} (loadExts := false)
  let mut n := 0
  let mut bad := 0
  let some idxC := envC.getModuleIdx? `Challenge | throw (IO.userError "Challenge not imported")
  let mut ours : Array (Name × ConstantInfo) := #[]
  for (nm, ci) in envC.constants.toList do
    if envC.getModuleIdxFor? nm == some idxC then ours := ours.push (nm, ci)
  IO.println s!"Challenge declares {ours.size} constants"
  for (nm, ci) in ours do
    if ci.isTheorem then continue
    match envS.find? nm with
    | none => IO.println s!"MISSING {nm}"; bad := bad + 1
    | some cs =>
      n := n + 1
      let okT := ci.type == cs.type || norm ci.type.dbgToString == norm cs.type.dbgToString
      let okV := ci.value? (allowOpaque := true) == cs.value? (allowOpaque := true) || show? (ci.value? (allowOpaque := true)) == show? (cs.value? (allowOpaque := true))
      let okK := ci.isUnsafe == cs.isUnsafe
      let okBody := match ci, cs with
        | .inductInfo a, .inductInfo b => a.ctors == b.ctors && a.numParams == b.numParams && a.isRec == b.isRec
        | _, _ => true
      if !(okT && okV && okK && okBody) then
        IO.println s!"DIFF {nm} type={okT} value={okV}"; bad := bad + 1
        if !okV then
          IO.println s!"  Challenge: {(ci.value? (allowOpaque := true)).map Expr.dbgToString}"
          IO.println s!"  SccReach : {(cs.value? (allowOpaque := true)).map Expr.dbgToString}"
  IO.println s!"checked {n} non-theorem constants; {bad} problems"
  return (if bad == 0 then 0 else 1)
