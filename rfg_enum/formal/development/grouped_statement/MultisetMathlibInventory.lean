module
public import Lean.Elab.ParseImportsFast
public import Lean.Data.Json

@[expose] public section

open Lean

/-- Locate source only inside the explicitly supplied pinned dependency roots. -/
def sourcePath? (paths : Array System.FilePath) (name : Name) :
    IO (Option System.FilePath) := do
  for directory in paths do
    let path := directory / (name.toString.replace "." "/" ++ ".lean")
    if ← path.pathExists then return some path
  return none

/-- Collect imports with Lean's parser, omitting core modules supplied by the toolchain. -/
partial def collect (paths : Array System.FilePath) (name : Name)
    (seen : Std.HashMap Name (Array Name)) : IO (Std.HashMap Name (Array Name)) := do
  if seen.contains name then return seen
  let some path ← sourcePath? paths name | return seen
  let header ← parseImports' (← IO.FS.readFile path) path.toString
  let dependencies := header.imports.map (·.module)
  let mut result := seen.insert name dependencies
  for dependency in dependencies do
    result ← collect paths dependency result
  return result

/-- Resolve the pinned standard-library closure used by the multiset statement. -/
def main : IO Unit := do
  let paths := ((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn ":" |>.toArray.map System.FilePath.mk
  let mut dependencies : Std.HashMap Name (Array Name) := {}
  for name in [`Mathlib.Data.Finsupp.Multiset, `Mathlib.Data.Multiset.Powerset,
      `Mathlib.Data.PNat.Basic, `Mathlib.Algebra.Order.BigOperators.Group.Multiset,
      `Mathlib.SetTheory.Cardinal.Finite, `Mathlib.Data.Nat.Choose.Sum] do
    dependencies ← collect paths name dependencies
  let rows := dependencies.toArray.map fun (name, deps) =>
    Json.mkObj [("name", toJson name.toString),
      ("dependencies", toJson ((deps.filter dependencies.contains).map Name.toString))]
  IO.FS.writeFile "../multiset_mathlib_dependencies.json" (Json.arr rows).pretty
