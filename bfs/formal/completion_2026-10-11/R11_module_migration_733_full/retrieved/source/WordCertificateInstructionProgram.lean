module
public import AddressedMappedPop
public import SparseAccessAllocatorCharge

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordCertificateInstructionProgram
open CertificateHeap
variable {α β γ : Type} [DecidableEq α]

inductive Program (α β : Type) where
  | ret (value : β)
  | heapRead (key : Nat) (cont : Option (Node α) → Program α β)
  | heapWrite (key : Nat) (value : Option (Node α)) (cont : Program α β)
  | cellRead (key : Nat) (cont : Option Nat → Program α β)
  | cellWrite (key : Nat) (value : Option Nat) (cont : Program α β)
  | doneWrite (vertex : α) (value : Nat) (cont : Program α β)
  | parentRead (node : Node α) (cont : Nat → Program α β)
  | bornRead (node : Node α) (cont : Nat → Program α β)
  | dataRead (node : Node α) (cont : Data α → Program α β)
  | nodeStep (value : Option (Node α)) (empty : Program α β) (cont : Node α → Program α β)
  | childrenStep (value : Data α) (other : Program α β) (cont : Nat → Nat → Program α β)
  | childData (child : CertificateRecord.Child α) (cont : Data α → Program α β)
  | branchData (kind : History.Kind α) (time left right : Nat) (cont : Data α → Program α β)
  | packNode (parent born : Nat) (value : Data α) (cont : Node α → Program α β)
  | packPair (done : Nat) (cell : Option Nat) (cont : Nat × Option Nat → Program α β)
  | bufferCons (head : Nat) (tail : List Nat) (cont : List Nat → Program α β)
  | optionNat (value : Option Nat) (cont : Nat → Program α β)
  | allocate (cont : Nat → Program α β)
  | release (handle : Nat) (cont : Program α β)
  | branch (flag : Bool) (yes no : Program α β)

def run : Program α β → AddressedMappedPop.Stores α → β × AddressedMappedPop.Stores α × Nat
  | .ret value,state => (value,state,0)
  | .heapRead key cont,state =>
      let out := run (cont (state.heap key)) state; (out.1,out.2.1,out.2.2+1)
  | .heapWrite key value cont,state =>
      let out := run cont {state with heap:=CertificateHeap.write state.heap key value}; (out.1,out.2.1,out.2.2+1)
  | .cellRead key cont,state =>
      let out := run (cont (state.cell key)) state; (out.1,out.2.1,out.2.2+1)
  | .cellWrite key value cont,state =>
      let out := run cont {state with cell:=CertificateCellMap.put state.cell key value}; (out.1,out.2.1,out.2.2+1)
  | .doneWrite vertex value cont,state =>
      let out := run cont {state with done:=CertificateLeafMap.put state.done vertex value}; (out.1,out.2.1,out.2.2+1)
  | .parentRead node cont,state => let out := run (cont node.parent) state; (out.1,out.2.1,out.2.2+1)
  | .bornRead node cont,state => let out := run (cont node.born) state; (out.1,out.2.1,out.2.2+1)
  | .dataRead node cont,state => let out := run (cont node.data) state; (out.1,out.2.1,out.2.2+6)
  | .nodeStep value empty cont,state =>
      let out := match value with
        | none => run empty state
        | some node => run (cont node) state
      (out.1,out.2.1,out.2.2+1)
  | .childrenStep value other cont,state =>
      let out := match value with
        | .branch _ _ left right => run (cont left right) state
        | .cell _ | .done _ _ => run other state
      (out.1,out.2.1,out.2.2+3)
  | .childData child cont,state =>
      let out := run (cont (CertificateRecord.childData child)) state; (out.1,out.2.1,out.2.2+3)
  | .branchData kind time left right cont,state =>
      let out := run (cont (.branch kind time left right)) state; (out.1,out.2.1,out.2.2+6)
  | .packNode parent born value cont,state =>
      let out := run (cont ⟨parent,born,value⟩) state; (out.1,out.2.1,out.2.2+8)
  | .packPair done cell cont,state => let out := run (cont (done,cell)) state; (out.1,out.2.1,out.2.2+3)
  | .bufferCons head tail cont,state => let out := run (cont (head::tail)) state; (out.1,out.2.1,out.2.2+3)
  | .optionNat value cont,state => let out := run (cont (value.getD 0)) state; (out.1,out.2.1,out.2.2+1)
  | .allocate cont,state =>
      let called := SparseAccessProgram.run SparseAccessAllocator.allocate state.pool
      let out := run (cont called.1) {state with pool:=called.2.1}
      (out.1,out.2.1,out.2.2+called.2.2+1)
  | .release handle cont,state =>
      let called := SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool
      let out := run cont {state with pool:=called.2.1}
      (out.1,out.2.1,out.2.2+called.2.2+1)
  | .branch flag yes no,state =>
      if flag then let out := run yes state; (out.1,out.2.1,out.2.2+1)
      else let out := run no state; (out.1,out.2.1,out.2.2+1)

def bind : Program α β → (β → Program α γ) → Program α γ
  | .ret value,cont => cont value
  | .heapRead key next,cont => .heapRead key fun value => bind (next value) cont
  | .heapWrite key value next,cont => .heapWrite key value (bind next cont)
  | .cellRead key next,cont => .cellRead key fun value => bind (next value) cont
  | .cellWrite key value next,cont => .cellWrite key value (bind next cont)
  | .doneWrite vertex value next,cont => .doneWrite vertex value (bind next cont)
  | .parentRead node next,cont => .parentRead node fun value => bind (next value) cont
  | .bornRead node next,cont => .bornRead node fun value => bind (next value) cont
  | .dataRead node next,cont => .dataRead node fun value => bind (next value) cont
  | .nodeStep value empty next,cont => .nodeStep value (bind empty cont) fun node => bind (next node) cont
  | .childrenStep value other next,cont => .childrenStep value (bind other cont) fun left right => bind (next left right) cont
  | .childData child next,cont => .childData child fun value => bind (next value) cont
  | .branchData kind time left right next,cont => .branchData kind time left right fun value => bind (next value) cont
  | .packNode parent born value next,cont => .packNode parent born value fun node => bind (next node) cont
  | .packPair done cell next,cont => .packPair done cell fun pair => bind (next pair) cont
  | .bufferCons head tail next,cont => .bufferCons head tail fun buffer => bind (next buffer) cont
  | .optionNat value next,cont => .optionNat value fun number => bind (next number) cont
  | .allocate next,cont => .allocate fun value => bind (next value) cont
  | .release handle next,cont => .release handle (bind next cont)
  | .branch flag yes no,cont => .branch flag (bind yes cont) (bind no cont)

theorem run_bind (input : Program α β) (cont : β → Program α γ) (state : AddressedMappedPop.Stores α) :
    run (bind input cont) state=
      let first := run input state
      let second := run (cont first.1) first.2.1
      (second.1,second.2.1,first.2.2+second.2.2) := by
  induction input generalizing state with
  | branch flag yes no ihy ihn => cases flag <;> simp_all [bind,run,Nat.add_assoc,Nat.add_comm]
  | nodeStep value empty next ihe ihn => cases value <;> simp_all [bind,run,Nat.add_assoc,Nat.add_comm]
  | childrenStep value other next ihe ihn => cases value <;> simp_all [bind,run,Nat.add_assoc,Nat.add_comm]
  | _ => simp_all [bind,run,Nat.add_assoc,Nat.add_comm]

end DynamicLexBFS.WordCertificateInstructionProgram
