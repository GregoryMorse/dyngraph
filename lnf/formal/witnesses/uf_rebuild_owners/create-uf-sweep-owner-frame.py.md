from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfSweepForestFrame.lean').read_text()
start=s.index('private theorem seed_frame')
end=s.index('theorem sourceUfSweep_outerForestFrame')
tail=s[start:end].replace('UfSweepPayloadFrame a.heap b.heap parents types','UfSweepOwnerFrame a b').replace('headerPayloadFrame','headerOwnerFrame').replace('outerPayloadFrame','outerOwnerFrame').replace('refl_frame _ _ _','refl_frame _').replace('write_frame (Or.inr rfl) write','write_frame write').replace('write_frame (Or.inl rfl) write','write_frame write')
head='''import LNF.Reducible.SourceUfSweepForestFrame
import LNF.Reducible.SourceUfSeedOwners

/-! Actual sweep steps retain all existing owners while allocating fresh objects.
    Parent/rank and table contents may change. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfSweepOwnerFrame (before after : OwnedHeap) : Prop where
  preserve : StorageLive before → StorageLive after ∧
    ∀ address role, before.owners address = some role → after.owners address = some role

private theorem refl_frame (state : OwnedHeap) : UfSweepOwnerFrame state state :=
  ⟨fun live => ⟨live,fun _ _ h => h⟩⟩

private theorem trans_frame {a b c : OwnedHeap}
    (first : UfSweepOwnerFrame a b) (second : UfSweepOwnerFrame b c) : UfSweepOwnerFrame a c := by
  constructor
  intro live
  have x := first.preserve live
  have y := second.preserve x.1
  exact ⟨y.1,fun address role owned => y.2 address role (x.2 address role owned)⟩

private theorem set_frame {a : OwnedHeap} {b : Heap} {method : NativeGraphSetMethod}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method a.heap receiver value b) :
    UfSweepOwnerFrame a ⟨b,a.owners⟩ :=
  ⟨fun live => ⟨sourceLnfNativeSet_storageLive live run,fun _ _ h => h⟩⟩

private theorem alloc_frame {a b : OwnedHeap} {address : Nat} {role : StorageRole}
    {object : Object} (run : allocateOwned a address role object = some b) : UfSweepOwnerFrame a b := by
  constructor
  intro live
  exact ⟨allocateOwned_live live run,fun _ _ owned => (allocateOwned_old_frame live owned run).2.trans owned⟩

private theorem write_frame {a : OwnedHeap} {b : Heap} {target : Nat} {key : Int} {value : Value}
    (run : dictionaryWrite a.heap (.reference target) key value = some b) : UfSweepOwnerFrame a ⟨b,a.owners⟩ :=
  ⟨fun live => ⟨dictionaryWrite_storageLive live run,fun _ _ h => h⟩⟩

private theorem assign_frame {a b : OwnedHeap} {target : Nat} {name : String} {value : Value}
    (run : ownedTreeAttributeAssign a target name value = some b) : UfSweepOwnerFrame a b := by
  constructor
  intro live
  exact ⟨ownedTreeAttributeAssign_live live run,fun _ _ owned => (ownedTreeAttributeAssign_owners run) ▸ owned⟩

private theorem compression_frame {a b : OwnedHeap} {root item : Nat}
    (run : SourceOfflineDsuCompressionRun root item a b) : UfSweepOwnerFrame a b := by
  induction run with
  | done => exact refl_frame _
  | next read guard assignment write tail ih => exact trans_frame (assign_frame write) ih

private theorem internal_frame {a b : OwnedHeap} {item root : Nat}
    (run : SourceOfflineDsuFindInternalRun item a root b) : UfSweepOwnerFrame a b := by
  cases run with
  | find walk compression => exact compression_frame compression

private theorem find_frame {a b : OwnedHeap} {self : Nat} {key value : Int}
    (run : SourceOfflineDsuFindRun self key a value b) : UfSweepOwnerFrame a b := by
  cases run with
  | find lookup internal valueRead => exact internal_frame internal

private theorem link_frame {a b : OwnedHeap} {root1 root2 : Nat}
    (run : SourceOfflineDsuOrderedLinkRun root1 root2 a b) : UfSweepOwnerFrame a b := by
  cases run with
  | same => exact refl_frame _
  | different guard parent rank1 rank2 ranks => exact assign_frame parent
  | equal guard parent rank1 rank2 ranks increment => exact trans_frame (assign_frame parent) (assign_frame increment)

private theorem union_frame {a b : OwnedHeap} {self : Nat} {key value : Int}
    (run : SourceOfflineDsuOrderedUnionRun self key value a b) : UfSweepOwnerFrame a b := by
  cases run with
  | union lookup1 lookup2 find1 find2 link =>
    exact trans_frame (trans_frame (internal_frame find1) (internal_frame find2)) (link_frame link)

'''
# Remove unused parents parameter throughout adapted tail to avoid synthesis holes.
tail=tail.replace('{parents types self','{types self').replace('{parents types body','{body').replace('{parents types work','{types work').replace('{parents types self','{types self')
# parents is required only for rows and outer, reintroduce where actually used.
tail=tail.replace('{types self : Nat} {head : Int} {nodes : List Int}', '{parents self : Nat} {head : Int} {nodes : List Int}')
tail=tail.replace('theorem sourceUfSweep_outerOwnerFrame {a b : OwnedHeap}\n    {types self pred tree intervals reverse : Nat}', 'theorem sourceUfSweep_outerOwnerFrame {a b : OwnedHeap}\n    {parents types self pred tree intervals reverse : Nat}')
tail=tail.replace('{types self tree intervals work : Nat}','{self tree intervals work : Nat}').replace('{types self tree intervals body work : Nat}','{self tree intervals body work : Nat}').replace('{types work : Nat} {node : Int}','{work : Nat} {node : Int}').replace('{types self pred tree intervals body work : Nat}','{self pred tree intervals body work : Nat}')
(f/'SourceUfSweepOwnerFrame.lean').write_text(head+tail+'end LNF.Reducible.DfsD3\n')
