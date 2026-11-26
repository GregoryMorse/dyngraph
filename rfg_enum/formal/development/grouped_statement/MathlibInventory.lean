module
public import Cache.Hashing

@[expose] public section

open Lean Cache IO Hashing
def main : IO Unit := CacheM.run do
  let sp := (← read).srcSearchPath
  let mut roots : Std.HashMap Name System.FilePath := {}
  for name in [`Mathlib.SetTheory.Cardinal.Finite, `Mathlib.Data.Nat.Choose.Sum] do
    roots := roots.insert name (← Lean.findLean sp name)
  let memo ← getHashMemo roots
  let needed ← memo.filterByRootModules roots.keys
  let rows := (memo.depsMap.toArray.filter fun (name,_) => needed.contains name).map fun (name,deps) =>
    Json.mkObj [("name",toJson name.toString),("dependencies",toJson (deps.map Name.toString))]
  IO.FS.writeFile "../mathlib_count_dependencies.json" (Json.arr rows).pretty
