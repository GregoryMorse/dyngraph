from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfSweepForestFrame.lean').write_text('''import LNF.Reducible.SourceUfSweepDictionaries
import LNF.Reducible.SourceUfNamedFields

/-! Actual sweep frames: dictionaries other than the two written tables and
    existing item value fields survive. Parent/rank mutations remain allowed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfSweepPayloadFrame (before after : Heap) (parents types : Nat) : Prop where
  dictionaries : ∀ address entries order, before address = some (.dictionary entries order) →
    address ≠ parents → address ≠ types → after address = before address
  values : ∀ address value, readAttribute before (.reference address) "value" = some value →
    readAttribute after (.reference address) "value" = some value

private theorem refl_frame (heap : Heap) (parents types : Nat) : UfSweepPayloadFrame heap heap parents types :=
  ⟨by intros; rfl,by intros; assumption⟩

private theorem trans_frame {a b c : Heap} {parents types : Nat}
    (first : UfSweepPayloadFrame a b parents types) (second : UfSweepPayloadFrame b c parents types) :
    UfSweepPayloadFrame a c parents types := by
  constructor
  · intro address entries order typed nonParent nonType
    have middle := first.dictionaries address entries order typed nonParent nonType
    exact (second.dictionaries address entries order (middle.trans typed) nonParent nonType).trans middle
  · intro address value read
    exact second.values address value (first.values address value read)

private theorem set_frame {a b : Heap} {parents types : Nat} {method : NativeGraphSetMethod}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method a receiver value b) :
    UfSweepPayloadFrame a b parents types := by
  have frame := sourceNativeGraphSetRun_nonSetFrame run
  constructor
  · intro address entries order typed _ _
    exact frame address _ typed trivial
  · intro address value read
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType read
    simpa only [readAttribute,frame address _ typed trivial] using read

private theorem alloc_frame {a b : OwnedHeap} {parents types address : Nat} {role : StorageRole}
    {object : Object} (run : allocateOwned a address role object = some b) :
    UfSweepPayloadFrame a.heap b.heap parents types := by
  have frame := allocateOwned_existingObjects run
  constructor
  · intro address entries order typed _ _
    exact frame address _ typed
  · intro address value read
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType read
    exact (existingObjects_attribute frame typed "value").trans read

private theorem write_frame {a b : Heap} {parents types target : Nat} {key : Int} {value : Value}
    (targetTable : target = parents ∨ target = types)
    (run : dictionaryWrite a (.reference target) key value = some b) :
    UfSweepPayloadFrame a b parents types := by
  constructor
  · intro address entries order typed nonParent nonType
    apply dictionaryWrite_addressFrame run
    rcases targetTable with rfl | rfl
    · exact nonParent
    · exact nonType
  · intro address value read
    exact (dictionaryWrite_attribute_read _ _ _ _ _ _ _ run).trans read

private theorem find_frame {a b : OwnedHeap} {parents types self : Nat} {key value : Int}
    (run : SourceOfflineDsuFindRun self key a value b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  constructor
  · intro address entries order typed _ _
    exact sourceUfDsuFind_dictionaryFrame typed run
  · intro address value read
    exact (sourceUfFind_namedFieldFrame (by decide : "value" ≠ "parent") run).trans read

private theorem union_frame {a b : OwnedHeap} {parents types self : Nat} {key value : Int}
    (run : SourceOfflineDsuOrderedUnionRun self key value a b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  constructor
  · intro address entries order typed _ _
    exact sourceUfDsuOrderedUnion_dictionaryFrame typed run
  · intro address value read
    exact (sourceUfOrderedUnion_namedFieldFrame (by decide : "value" ≠ "parent")
      (by decide : "value" ≠ "rank") run).trans read

private theorem seed_frame {a b : OwnedHeap} {parents types self tree intervals work : Nat}
    {head : Int} {nodes : List Int} (run : SourceOfflineSeedRun self tree intervals work head nodes a b) :
    UfSweepPayloadFrame a.heap b.heap parents types := by
  induction run with
  | done => exact refl_frame _ _ _
  | skip guard tail ih => exact ih
  | add guard find add tail ih => exact trans_frame (trans_frame (find_frame find) (set_frame add)) ih

private theorem enqueue_frame {a b : OwnedHeap} {parents types body work : Nat} {prime head : Int}
    (run : SourceUfSweepEnqueueRun body work prime head a b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  cases run with
  | skip => exact refl_frame _ _ _
  | add guard call => exact set_frame call

private theorem scan_frame {a b : OwnedHeap} {parents types self tree intervals body work : Nat}
    {head node : Int} {nodes : List Int} {accepted : Bool}
    (run : SourceUfSweepPredScanRun self tree intervals body work head node nodes a b accepted) :
    UfSweepPayloadFrame a.heap b.heap parents types := by
  induction run with
  | done => exact refl_frame _ _ _
  | skip guard tail ih => exact ih
  | reject guard find ancestor => exact find_frame find
  | next guard find ancestor enqueue tail ih =>
    exact trans_frame (trans_frame (find_frame find) (enqueue_frame enqueue)) ih

private theorem pop_frame {a b : OwnedHeap} {parents types work : Nat} {node : Int}
    (run : SourceLnfSetPopRun work a node b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  cases run with
  | pop remove => exact set_frame remove

private theorem work_frame {a b : OwnedHeap} {parents types self pred tree intervals body work : Nat}
    {head : Int} {accepted : Bool}
    (run : SourceUfSweepWorkLoopRun self pred tree intervals body work head a b accepted) :
    UfSweepPayloadFrame a.heap b.heap parents types := by
  induction run with
  | done => exact refl_frame _ _ _
  | reject length nonempty pop add enumerate scan =>
    exact trans_frame (trans_frame (pop_frame pop) (set_frame add)) (scan_frame scan)
  | next length nonempty pop add enumerate scan tail ih =>
    exact trans_frame (trans_frame (trans_frame (pop_frame pop) (set_frame add)) (scan_frame scan)) ih

private theorem selfMark_frame {a b : OwnedHeap} {parents types work : Nat} {head : Int}
    (run : SourceUfSweepSelfMarkRun work types head a b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  cases run with
  | absent => exact refl_frame _ _ _
  | present guard remove write => exact trans_frame (set_frame remove) (write_frame (Or.inr rfl) write)

private theorem reducibleMark_frame {a b : OwnedHeap} {parents types work : Nat} {head : Int}
    (run : SourceUfSweepReducibleMarkRun work types head a b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  cases run with
  | empty => exact refl_frame _ _ _
  | nonempty guard positive write => exact write_frame (Or.inr rfl) write

theorem sourceUfSweep_headerPayloadFrame {a b : OwnedHeap}
    {parents types self pred tree intervals body : Nat} {head : Int} {accepted : Bool}
    (run : SourceUfSweepHeaderRun self pred tree intervals types head a body b accepted) :
    UfSweepPayloadFrame a.heap b.heap parents types := by
  cases run with
  | header allocateBody enumerate allocateWork seeds markSelf markReducible loop =>
    exact trans_frame (trans_frame (trans_frame (trans_frame (trans_frame
      (alloc_frame allocateBody) (alloc_frame allocateWork)) (seed_frame seeds))
      (selfMark_frame markSelf)) (reducibleMark_frame markReducible)) (work_frame loop)

private theorem rows_frame {a b : OwnedHeap} {parents types self : Nat} {head : Int} {nodes : List Int}
    (run : SourceUfSweepUnionRowsRun self parents head nodes a b) : UfSweepPayloadFrame a.heap b.heap parents types := by
  induction run with
  | done => exact refl_frame _ _ _
  | next write union tail ih => exact trans_frame (trans_frame (write_frame (Or.inl rfl) write) (union_frame union)) ih

theorem sourceUfSweep_outerPayloadFrame {a b : OwnedHeap}
    {parents types self pred tree intervals reverse : Nat} {indices : List Int} {accepted : Bool}
    (run : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices a b accepted) :
    UfSweepPayloadFrame a.heap b.heap parents types := by
  induction run with
  | done => exact refl_frame _ _ _
  | skip read guard tail ih => exact ih
  | reject read guard header => exact sourceUfSweep_headerPayloadFrame header
  | next read guard header enumerate unions tail ih =>
    exact trans_frame (trans_frame (sourceUfSweep_headerPayloadFrame header) (rows_frame unions)) ih

theorem sourceUfSweep_outerForestFrame {a b : OwnedHeap}
    {parents types self pred tree intervals reverse forest : Nat} {indices : List Int} {accepted : Bool}
    {entries : Int → Option Value} {order : List Int}
    (typed : a.heap forest = some (.dictionary entries order))
    (nonParent : forest ≠ parents) (nonType : forest ≠ types)
    (items : ∀ key item, entries key = some (.reference item) →
      readAttribute a.heap (.reference item) "value" = some (.integer key))
    (run : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices a b accepted) :
    b.heap forest = some (.dictionary entries order) ∧
    (∀ key item, entries key = some (.reference item) →
      readAttribute b.heap (.reference item) "value" = some (.integer key)) ∧
    (∀ key item, entries key = some (.reference item) →
      ∃ fields fieldOrder, b.heap item = some (.attributes fields fieldOrder)) := by
  have frame := sourceUfSweep_outerPayloadFrame run
  have values := fun key item entry => frame.values item (.integer key) (items key item entry)
  exact ⟨(frame.dictionaries forest entries order typed nonParent nonType).trans typed,
    values,fun key item entry => ufReadAttribute_beforeType (values key item entry)⟩

end LNF.Reducible.DfsD3
''')
