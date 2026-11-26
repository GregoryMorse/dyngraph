module

public import LNF.Reducible.SourceUfSweepForestFrame
import LNF.Reducible.SourceUfSeedOwners

public section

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

private theorem seed_frame {a b : OwnedHeap} {self tree intervals work : Nat}
    {head : Int} {nodes : List Int} (run : SourceOfflineSeedRun self tree intervals work head nodes a b) :
    UfSweepOwnerFrame a b := by
  induction run with
  | done => exact refl_frame _
  | skip guard tail ih => exact ih
  | add guard find add tail ih => exact trans_frame (trans_frame (find_frame find) (set_frame add)) ih

private theorem enqueue_frame {a b : OwnedHeap} {body work : Nat} {prime head : Int}
    (run : SourceUfSweepEnqueueRun body work prime head a b) : UfSweepOwnerFrame a b := by
  cases run with
  | skip => exact refl_frame _
  | add guard call => exact set_frame call

private theorem scan_frame {a b : OwnedHeap} {self tree intervals body work : Nat}
    {head node : Int} {nodes : List Int} {accepted : Bool}
    (run : SourceUfSweepPredScanRun self tree intervals body work head node nodes a b accepted) :
    UfSweepOwnerFrame a b := by
  induction run with
  | done => exact refl_frame _
  | skip guard tail ih => exact ih
  | reject guard find ancestor => exact find_frame find
  | next guard find ancestor enqueue tail ih =>
    exact trans_frame (trans_frame (find_frame find) (enqueue_frame enqueue)) ih

private theorem pop_frame {a b : OwnedHeap} {work : Nat} {node : Int}
    (run : SourceLnfSetPopRun work a node b) : UfSweepOwnerFrame a b := by
  cases run with
  | pop remove => exact set_frame remove

private theorem work_frame {a b : OwnedHeap} {self pred tree intervals body work : Nat}
    {head : Int} {accepted : Bool}
    (run : SourceUfSweepWorkLoopRun self pred tree intervals body work head a b accepted) :
    UfSweepOwnerFrame a b := by
  induction run with
  | done => exact refl_frame _
  | reject length nonempty pop add enumerate scan =>
    exact trans_frame (trans_frame (pop_frame pop) (set_frame add)) (scan_frame scan)
  | next length nonempty pop add enumerate scan tail ih =>
    exact trans_frame (trans_frame (trans_frame (pop_frame pop) (set_frame add)) (scan_frame scan)) ih

private theorem selfMark_frame {a b : OwnedHeap} {types work : Nat} {head : Int}
    (run : SourceUfSweepSelfMarkRun work types head a b) : UfSweepOwnerFrame a b := by
  cases run with
  | absent => exact refl_frame _
  | present guard remove write => exact trans_frame (set_frame remove) (write_frame write)

private theorem reducibleMark_frame {a b : OwnedHeap} {types work : Nat} {head : Int}
    (run : SourceUfSweepReducibleMarkRun work types head a b) : UfSweepOwnerFrame a b := by
  cases run with
  | empty => exact refl_frame _
  | nonempty guard positive write => exact write_frame write

theorem sourceUfSweep_headerOwnerFrame {a b : OwnedHeap}
    {types self pred tree intervals body : Nat} {head : Int} {accepted : Bool}
    (run : SourceUfSweepHeaderRun self pred tree intervals types head a body b accepted) :
    UfSweepOwnerFrame a b := by
  cases run with
  | header allocateBody enumerate allocateWork seeds markSelf markReducible loop =>
    exact trans_frame (trans_frame (trans_frame (trans_frame (trans_frame
      (alloc_frame allocateBody) (alloc_frame allocateWork)) (seed_frame seeds))
      (selfMark_frame markSelf)) (reducibleMark_frame markReducible)) (work_frame loop)

private theorem rows_frame {a b : OwnedHeap} {parents self : Nat} {head : Int} {nodes : List Int}
    (run : SourceUfSweepUnionRowsRun self parents head nodes a b) : UfSweepOwnerFrame a b := by
  induction run with
  | done => exact refl_frame _
  | next write union tail ih => exact trans_frame (trans_frame (write_frame write) (union_frame union)) ih

theorem sourceUfSweep_outerOwnerFrame {a b : OwnedHeap}
    {parents types self pred tree intervals reverse : Nat} {indices : List Int} {accepted : Bool}
    (run : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices a b accepted) :
    UfSweepOwnerFrame a b := by
  induction run with
  | done => exact refl_frame _
  | skip read guard tail ih => exact ih
  | reject read guard header => exact sourceUfSweep_headerOwnerFrame header
  | next read guard header enumerate unions tail ih =>
    exact trans_frame (trans_frame (sourceUfSweep_headerOwnerFrame header) (rows_frame unions)) ih

end LNF.Reducible.DfsD3
