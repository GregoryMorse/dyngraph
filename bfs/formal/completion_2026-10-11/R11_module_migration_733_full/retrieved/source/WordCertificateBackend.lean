module
public import WordCertificateInstructionProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordCertificateBackend
open CertificateHeap WordCertificateInstructionProgram
variable {α β δ : Type} [DecidableEq α]

structure Contents (α : Type) where
  heap : CertificateHeap.Heap α
  cell : CertificateCellMap.Map
  done : CertificateLeafMap.Map α

structure Backend (α δ : Type) [DecidableEq α] where
  contents : δ → Contents α
  heapLookup : δ → Nat → Option (Node α)
  heapSet : δ → Nat → Option (Node α) → δ
  cellLookup : δ → Nat → Option Nat
  cellSet : δ → Nat → Option Nat → δ
  doneSet : δ → α → Nat → δ
  heap_lookup : ∀ world key,heapLookup world key=(contents world).heap key
  cell_lookup : ∀ world key,cellLookup world key=(contents world).cell key
  heap_set : ∀ world key value,contents (heapSet world key value)=
    {contents world with heap:=CertificateHeap.write (contents world).heap key value}
  cell_set : ∀ world key value,contents (cellSet world key value)=
    {contents world with cell:=CertificateCellMap.put (contents world).cell key value}
  done_set : ∀ world vertex value,contents (doneSet world vertex value)=
    {contents world with done:=CertificateLeafMap.put (contents world).done vertex value}

structure State (δ : Type) where
  world : δ
  pool : SparseIntervalPool.State

def project (backend : Backend α δ) (state : State δ) : AddressedMappedPop.Stores α :=
  ⟨state.pool,(backend.contents state.world).heap,(backend.contents state.world).cell,(backend.contents state.world).done⟩

def run (backend : Backend α δ) : Program α β → State δ → β × State δ × Nat
  | .ret value,state => (value,state,0)
  | .heapRead key cont,state =>
    let out := run backend (cont (backend.heapLookup state.world key)) state
    (out.1,out.2.1,out.2.2+1)
  | .heapWrite key value cont,state =>
    let out := run backend cont {state with world:=backend.heapSet state.world key value}
    (out.1,out.2.1,out.2.2+1)
  | .cellRead key cont,state =>
    let out := run backend (cont (backend.cellLookup state.world key)) state
    (out.1,out.2.1,out.2.2+1)
  | .cellWrite key value cont,state =>
    let out := run backend cont {state with world:=backend.cellSet state.world key value}
    (out.1,out.2.1,out.2.2+1)
  | .doneWrite vertex value cont,state =>
    let out := run backend cont {state with world:=backend.doneSet state.world vertex value}
    (out.1,out.2.1,out.2.2+1)
  | .parentRead node cont,state =>
    let out := run backend (cont node.parent) state;(out.1,out.2.1,out.2.2+1)
  | .bornRead node cont,state =>
    let out := run backend (cont node.born) state;(out.1,out.2.1,out.2.2+1)
  | .dataRead node cont,state =>
    let out := run backend (cont node.data) state;(out.1,out.2.1,out.2.2+6)
  | .nodeStep value empty cont,state =>
    let out := match value with | none => run backend empty state | some node => run backend (cont node) state
    (out.1,out.2.1,out.2.2+1)
  | .childrenStep value other cont,state =>
    let out := match value with
      | .branch _ _ left right => run backend (cont left right) state
      | .cell _ | .done _ _ => run backend other state
    (out.1,out.2.1,out.2.2+3)
  | .childData child cont,state =>
    let out := run backend (cont (CertificateRecord.childData child)) state;(out.1,out.2.1,out.2.2+3)
  | .branchData kind time left right cont,state =>
    let out := run backend (cont (.branch kind time left right)) state;(out.1,out.2.1,out.2.2+6)
  | .packNode parent born value cont,state =>
    let out := run backend (cont ⟨parent,born,value⟩) state;(out.1,out.2.1,out.2.2+8)
  | .packPair done cell cont,state =>
    let out := run backend (cont (done,cell)) state;(out.1,out.2.1,out.2.2+3)
  | .bufferCons head tail cont,state =>
    let out := run backend (cont (head::tail)) state;(out.1,out.2.1,out.2.2+3)
  | .optionNat value cont,state =>
    let out := run backend (cont (value.getD 0)) state;(out.1,out.2.1,out.2.2+1)
  | .allocate cont,state =>
    let called := SparseAccessProgram.run SparseAccessAllocator.allocate state.pool
    let out := run backend (cont called.1) {state with pool:=called.2.1}
    (out.1,out.2.1,out.2.2+called.2.2+1)
  | .release handle cont,state =>
    let called := SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool
    let out := run backend cont {state with pool:=called.2.1}
    (out.1,out.2.1,out.2.2+called.2.2+1)
  | .branch flag yes no,state =>
    let out := if flag then run backend yes state else run backend no state
    (out.1,out.2.1,out.2.2+1)

theorem refinement (backend : Backend α δ) (program : Program α β) (state : State δ) :
    ((run backend program state).1,project backend (run backend program state).2.1,
      (run backend program state).2.2)=WordCertificateInstructionProgram.run program (project backend state) := by
  induction program generalizing state with
  | ret value => rfl
  | heapRead key cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project,backend.heap_lookup] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1))
        (ih (backend.heapLookup state.world key) state)
  | cellRead key cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project,backend.cell_lookup] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1))
        (ih (backend.cellLookup state.world key) state)
  | heapWrite key value cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project,backend.heap_set] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1))
        (ih {state with world:=backend.heapSet state.world key value})
  | cellWrite key value cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project,backend.cell_set] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1))
        (ih {state with world:=backend.cellSet state.world key value})
  | doneWrite vertex value cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project,backend.done_set] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1))
        (ih {state with world:=backend.doneSet state.world vertex value})
  | parentRead node cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ih node.parent state)
  | bornRead node cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ih node.born state)
  | dataRead node cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+6)) (ih node.data state)
  | nodeStep value empty cont ihe ihn =>
    cases value with
    | none =>
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ihe state)
    | some node =>
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ihn node state)
  | childrenStep value other cont ihe ihn =>
    cases value with
    | cell slot | done vertex time =>
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+3)) (ihe state)
    | branch kind time left right =>
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+3)) (ihn left right state)
  | childData child cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+3)) (ih (CertificateRecord.childData child) state)
  | branchData kind time left right cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+6)) (ih (.branch kind time left right) state)
  | packNode parent born value cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+8)) (ih ⟨parent,born,value⟩ state)
  | packPair done cell cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+3)) (ih (done,cell) state)
  | bufferCons head tail cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+3)) (ih (head::tail) state)
  | optionNat value cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ih (value.getD 0) state)
  | allocate cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat =>
        (out.1,out.2.1,out.2.2+(SparseAccessProgram.run SparseAccessAllocator.allocate state.pool).2.2+1))
        (ih (SparseAccessProgram.run SparseAccessAllocator.allocate state.pool).1
          {state with pool:=(SparseAccessProgram.run SparseAccessAllocator.allocate state.pool).2.1})
  | release handle cont ih =>
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun out : β × AddressedMappedPop.Stores α × Nat =>
        (out.1,out.2.1,out.2.2+(SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool).2.2+1))
        (ih {state with pool:=(SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool).2.1})
  | branch flag yes no ihy ihn =>
    cases flag with
    | false =>
      simpa only [run,WordCertificateInstructionProgram.run,Bool.false_eq_true,ite_false] using
        congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ihn state)
    | true =>
      simpa only [run,WordCertificateInstructionProgram.run,ite_true] using
        congrArg (fun out : β × AddressedMappedPop.Stores α × Nat => (out.1,out.2.1,out.2.2+1)) (ihy state)

end DynamicLexBFS.WordCertificateBackend
