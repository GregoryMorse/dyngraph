module
public import LevelRecursiveGraftConverse

@[expose] public section

/-! Independent original assembly, recursive marked-flat graphs and
escape choices over canonical owner fibers. No graft-validity certificate
appears in these component families. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelPartialRecursiveGraph (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V)
    (root : LevelPartialRoot partition) :=
  LevelMarkedFlatGraph (LevelPartialFiber partition root) (levelPartialFiberRoot partition root)
    (fun vertex => seeds vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
    (levelPartialContentReturn partition ret root)

abbrev LevelPartialRecursiveContents (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V) :=
  ∀ root, LevelPartialRecursiveGraph partition seeds ret root

abbrev LevelPartialRecursiveAssembly (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V) :=
  {assembly : LevelAssemblyData (LevelPartialRoot partition) (LevelPartialFree partition) //
    LevelAssemblySpec assembly (fun root => seeds root.val) (levelPartialAssemblyReturn partition ret) ∧
    (∀ r, ret = some r → ∀ root : LevelPartialRoot partition,
      partition.owner r = some root.val → assembly.focus root = none)}

abbrev LevelPartialRecursiveOwnBits (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V)
    (contents : LevelPartialRecursiveContents partition seeds ret) :=
  {escape : LevelPartialRoot partition → Bool // ∀ root,
    ¬ (∃ vertex : LevelPartialFiber partition root, (∀ r, ret = some r → vertex.val ≠ r) ∧
      (contents root).val (levelPartialFiberRoot partition root) vertex) → escape root = true}

abbrev LevelPartialRecursiveComponents (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) :=
  Sigma (fun assembly : LevelPartialRecursiveAssembly partition seeds ret =>
    Sigma (fun contents : LevelPartialRecursiveContents partition seeds ret =>
      LevelPartialRecursiveOwnBits partition seeds ret contents ×
      LevelFreeEscapeBits (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret)))

def levelPartialRecursiveGraftData (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V)
    (assembly : LevelAssemblyData (LevelPartialRoot partition) (LevelPartialFree partition))
    (contents : LevelPartialRecursiveContents partition seeds ret)
    (own : LevelPartialRoot partition → Bool) (free : LevelPartialFree partition → Bool) :
    LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) where
  assembly := assembly
  root := levelPartialFiberRoot partition
  content := fun root => (contents root).val
  ownEscape := own
  freeEscape := free

def levelPartialRecursiveComponentsData (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V) (components : LevelPartialRecursiveComponents listing partition seeds ret) :
    LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) :=
  levelPartialRecursiveGraftData partition seeds ret components.fst.val components.snd.fst components.snd.snd.1.val components.snd.snd.2.val

end ReducibleFlow.Formal

