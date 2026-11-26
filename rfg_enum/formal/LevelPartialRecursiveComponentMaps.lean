module
public import LevelPartialRecursiveComponentFamilies

@[expose] public section

/-! Build the full original valid decoration from genuinely independent
components, and extract those components from every original decoration. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_partial_recursive_components_spec (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (components : LevelPartialRecursiveComponents listing partition seeds ret) :
    LevelMarkedDecorationSpec listing partition (levelPartialRecursiveComponentsData listing partition seeds ret components) seeds ret :=
  level_recursive_graft_decoration_spec listing partition
    (levelPartialRecursiveComponentsData listing partition seeds ret components) seeds ret nonroot proper
    (fun _ => rfl) covered (fun root => (components.snd.fst root).property)
    components.fst.property.1 components.snd.snd.1.property components.snd.snd.2.property components.fst.property.2

def levelPartialRecursiveComponentsDecoration (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (components : LevelPartialRecursiveComponents listing partition seeds ret) :
    {data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) //
      LevelMarkedDecorationSpec listing partition data seeds ret} :=
  ⟨levelPartialRecursiveComponentsData listing partition seeds ret components,
    level_partial_recursive_components_spec listing partition seeds ret nonroot proper covered components⟩

def levelPartialRecursiveGraphExtract (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)
    (root : LevelPartialRoot partition) : LevelPartialRecursiveGraph partition seeds ret root :=
  ⟨data.content root, by
    have recursive := level_marked_recursive_content_spec listing partition data seeds ret spec root
    change LevelMarkedFlatSpec (data.content root) (data.root root)
      (fun vertex => seeds vertex.val ∧ vertex ≠ data.root root) (levelPartialContentReturn partition ret root) at recursive
    rw [spec.roots root] at recursive
    exact recursive⟩

def levelPartialRecursiveComponentsExtract (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (decoration : {data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) //
      LevelMarkedDecorationSpec listing partition data seeds ret}) :
    LevelPartialRecursiveComponents listing partition seeds ret := by
  let data := decoration.val
  have spec : LevelMarkedDecorationSpec listing partition data seeds ret := decoration.property
  have assembly : LevelAssemblySpec data.assembly (fun root => seeds root.val) (levelPartialAssemblyReturn partition ret) := by
    have original := spec.assembly
    change LevelAssemblySpec data.assembly (fun root => seeds (data.root root).val) (levelPartialAssemblyReturn partition ret) at original
    have allowed : (fun root => seeds (data.root root).val) = (fun root : LevelPartialRoot partition => seeds root.val) := by
      funext root
      rw [spec.roots root]
      rfl
    rw [allowed] at original
    exact original
  have exits : ∀ r, ret = some r → ∀ root : LevelPartialRoot partition,
      partition.owner r = some root.val → data.assembly.focus root = none :=
    fun r returned root member => (spec.physical r returned root member).1
  let contents : LevelPartialRecursiveContents partition seeds ret :=
    fun root => levelPartialRecursiveGraphExtract listing partition data seeds ret spec root
  have own : ∀ root,
      ¬ (∃ vertex : LevelPartialFiber partition root, (∀ r, ret = some r → vertex.val ≠ r) ∧
        (contents root).val (levelPartialFiberRoot partition root) vertex) → data.ownEscape root = true := by
    intro root absent
    apply level_marked_cone_escape_rule listing partition data seeds ret spec root
    rintro ⟨vertex, nonreturn, edge⟩
    apply absent
    refine ⟨vertex, nonreturn, ?_⟩
    change data.content root (levelPartialFiberRoot partition root) vertex
    rw [← spec.roots root]
    exact edge
  exact ⟨⟨data.assembly, assembly, exits⟩, contents, ⟨data.ownEscape, own⟩, ⟨data.freeEscape, spec.freeEscape⟩⟩

end ReducibleFlow.Formal

