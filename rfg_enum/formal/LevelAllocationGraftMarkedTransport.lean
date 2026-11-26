module
public import LevelAllocationGraftDataTransport

@[expose] public section

/-! Original seeded content validity, assembly clauses and free escape
rules are preserved by the actual simultaneous carrier transport. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second
local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val
local notation "roots" => levelAllocationRootLabels listing colors signatures first second
local notation "frees" => levelAllocationFreeLabels listing colors signatures first second
local notation "carrier" => levelAllocationContentLabels listing colors signatures first second

theorem level_allocation_content_seed_transport (root : LevelPartialRoot (target).val.partition)
    (vertex : LevelPartialFiber (source).val.partition ((roots).backward root)) :
    (marks vertex.val ∨ children vertex.val) ↔
    (marks ((carrier root).forward vertex).val ∨ children ((carrier root).forward vertex).val) := by
  change (marks vertex.val ∨ children vertex.val) ↔
    (marks ((labels).val.forward vertex.val) ∨ children ((labels).val.forward vertex.val))
  rw [← level_allocation_labels_global_mark colors first.val second.val labels vertex.val,
    ← level_allocation_labels_global_child colors first.val second.val labels vertex.val]

theorem level_allocation_graft_transport_marked
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) (contents : LevelGraftContentSpec data)
    (marked : ∀ root vertex, marks vertex.val ∨ children vertex.val → T1T2Collapse (data.content root) vertex) :
    ∀ root vertex, marks vertex.val ∨ children vertex.val →
      T1T2Collapse ((levelAllocationGraftDataTransport listing colors signatures first second data).content root) vertex := by
  intro root vertex seed
  let graphLabels := transportedRelationIso (carrier root) (data.content ((roots).backward root))
  have seedBefore := level_allocation_content_seed_transport listing colors signatures first second root ((carrier root).backward vertex)
  rw [(carrier root).right_inverse] at seedBefore
  have original := marked ((roots).backward root) ((carrier root).backward vertex) (seedBefore.mpr seed)
  have moved := iso_hu graphLabels (collapse_hu original)
  change HUreducible (transportedRelation (carrier root) (data.content ((roots).backward root)))
    ((carrier root).forward ((carrier root).backward vertex)) at moved
  rw [(carrier root).right_inverse] at moved
  have strong := graph_iso_strong graphLabels (contents ((roots).backward root)).1
  exact (finite_collapse_iff_hu (levelPartialFiberListing listing (target).val.partition root).elements
    (levelPartialFiberListing listing (target).val.partition root).complete (strong vertex)).mpr moved

theorem level_allocation_graft_transport_assembly
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (valid : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ vertex => marks vertex.val ∨ children vertex.val))
      (levelPartialAssemblyReturn (source).val.partition ret)) :
    LevelAssemblySpec (levelAllocationGraftDataTransport listing colors signatures first second data).assembly
      (levelGraftAllowedRoots (levelAllocationGraftDataTransport listing colors signatures first second data)
        (fun _ vertex => marks vertex.val ∨ children vertex.val)) (levelPartialAssemblyReturn (target).val.partition ret) := by
  have allowed (root : LevelPartialRoot (source).val.partition) :
      levelGraftAllowedRoots (levelAllocationGraftDataTransport listing colors signatures first second data)
        (fun _ vertex => marks vertex.val ∨ children vertex.val) ((roots).forward root) ↔
      levelGraftAllowedRoots data (fun _ vertex => marks vertex.val ∨ children vertex.val) root := by
    change (marks ((labels).val.forward (data.root ((roots).backward ((roots).forward root))).val) ∨
      children ((labels).val.forward (data.root ((roots).backward ((roots).forward root))).val)) ↔
      (marks (data.root root).val ∨ children (data.root root).val)
    rw [(roots).left_inverse]
    rw [← level_allocation_labels_global_mark colors first.val second.val labels (data.root root).val,
      ← level_allocation_labels_global_child colors first.val second.val labels (data.root root).val]
  have transported := level_all_transport_spec roots frees data.assembly _ _
    (levelPartialAssemblyReturn (source).val.partition ret) valid allowed
  rw [level_allocation_assembly_return_transport listing colors signatures first second] at transported
  exact transported

theorem level_allocation_graft_transport_free_escape
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (valid : LevelFreeEscapeRule (levelPartialRootListing listing (source).val.partition) (levelPartialFreeListing listing (source).val.partition)
      data.assembly (levelPartialAssemblyReturn (source).val.partition ret) data.freeEscape) :
    LevelFreeEscapeRule (levelPartialRootListing listing (target).val.partition) (levelPartialFreeListing listing (target).val.partition)
      (levelAllocationGraftDataTransport listing colors signatures first second data).assembly
      (levelPartialAssemblyReturn (target).val.partition ret)
      (levelAllocationGraftDataTransport listing colors signatures first second data).freeEscape := by
  have transported := level_all_transport_free_escape_rule
    (levelPartialRootListing listing (source).val.partition) (levelPartialRootListing listing (target).val.partition)
    (levelPartialFreeListing listing (source).val.partition) (levelPartialFreeListing listing (target).val.partition)
    roots frees data.assembly (levelPartialAssemblyReturn (source).val.partition ret) data.freeEscape valid
  rw [level_allocation_assembly_return_transport listing colors signatures first second] at transported
  exact transported

end ReducibleFlow.Formal

