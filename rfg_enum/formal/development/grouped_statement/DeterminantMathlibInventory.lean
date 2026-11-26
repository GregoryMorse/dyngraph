module
public import Lean.Elab.ParseImportsFast
public import Lean.Data.Json

@[expose] public section
open Lean

def determinantSourcePath? (paths : Array System.FilePath) (name : Name) :
    IO (Option System.FilePath) := do
  for directory in paths do
    let path := directory / (name.toString.replace "." "/" ++ ".lean")
    if ← path.pathExists then return some path
  return none

partial def determinantCollectImports (paths : Array System.FilePath) (name : Name)
    (seen : Std.HashMap Name (Array Name)) : IO (Std.HashMap Name (Array Name)) := do
  if seen.contains name then return seen
  let some path ← determinantSourcePath? paths name | return seen
  let header ← parseImports' (← IO.FS.readFile path) path.toString
  let dependencies := header.imports.map (·.module)
  let mut result := seen.insert name dependencies
  for dependency in dependencies do
    result ← determinantCollectImports paths dependency result
  return result

def main : IO Unit := do
  let paths := ((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn ":" |>.toArray.map System.FilePath.mk
  let mut dependencies : Std.HashMap Name (Array Name) := {}
  for name in [`Mathlib.LinearAlgebra.Matrix.Determinant.Basic,
      `Mathlib.GroupTheory.Perm.Sign] do
    dependencies ← determinantCollectImports paths name dependencies
  let rows := dependencies.toArray.map fun (name,deps) =>
    Json.mkObj [("name",toJson name.toString),
      ("dependencies",toJson ((deps.filter dependencies.contains).map Name.toString))]
  IO.FS.writeFile "../determinant_mathlib_dependencies.json" (Json.arr rows).pretty
