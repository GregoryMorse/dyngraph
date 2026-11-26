module
public import WordCertificateBackend

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordCertificateReachable
open CertificateHeap WordCertificateInstructionProgram
variable {α β δ : Type} [DecidableEq α]

structure Ops (α δ : Type) where
  contents : δ → WordCertificateBackend.Contents α
  heapLookup : δ → Nat → Option (Node α)
  heapSet : δ → Nat → Option (Node α) → δ
  cellLookup : δ → Nat → Option Nat
  cellSet : δ → Nat → Option Nat → δ
  doneSet : δ → α → Nat → δ

abbrev State (δ : Type) := WordCertificateBackend.State δ

def project (ops : Ops α δ) (state : State δ) : AddressedMappedPop.Stores α :=
  ⟨state.pool,(ops.contents state.world).heap,(ops.contents state.world).cell,(ops.contents state.world).done⟩

structure Contract (ops : Ops α δ) where
  Good : δ → Prop
  heapReadReady : δ → Nat → Prop
  heapWriteReady : δ → Nat → Option (Node α) → Prop
  cellReadReady : δ → Nat → Prop
  cellWriteReady : δ → Nat → Option Nat → Prop
  doneWriteReady : δ → α → Nat → Prop
  heap_lookup : ∀ world key, Good world → heapReadReady world key →
    ops.heapLookup world key = (ops.contents world).heap key
  cell_lookup : ∀ world key, Good world → cellReadReady world key →
    ops.cellLookup world key = (ops.contents world).cell key
  heap_set : ∀ world key value, Good world → heapWriteReady world key value →
    ops.contents (ops.heapSet world key value) =
      {ops.contents world with heap := CertificateHeap.write (ops.contents world).heap key value} ∧
    Good (ops.heapSet world key value)
  cell_set : ∀ world key value, Good world → cellWriteReady world key value →
    ops.contents (ops.cellSet world key value) =
      {ops.contents world with cell := CertificateCellMap.put (ops.contents world).cell key value} ∧
    Good (ops.cellSet world key value)
  done_set : ∀ world vertex value, Good world → doneWriteReady world vertex value →
    ops.contents (ops.doneSet world vertex value) =
      {ops.contents world with done := CertificateLeafMap.put (ops.contents world).done vertex value} ∧
    Good (ops.doneSet world vertex value)

def run (ops : Ops α δ) : Program α β → State δ → β × State δ × Nat
  | .ret value,state => (value,state,0)
  | .heapRead key cont,state =>
    let out := run ops (cont (ops.heapLookup state.world key)) state
    (out.1,out.2.1,out.2.2+1)
  | .heapWrite key value cont,state =>
    let out := run ops cont {state with world:=ops.heapSet state.world key value}
    (out.1,out.2.1,out.2.2+1)
  | .cellRead key cont,state =>
    let out := run ops (cont (ops.cellLookup state.world key)) state
    (out.1,out.2.1,out.2.2+1)
  | .cellWrite key value cont,state =>
    let out := run ops cont {state with world:=ops.cellSet state.world key value}
    (out.1,out.2.1,out.2.2+1)
  | .doneWrite vertex value cont,state =>
    let out := run ops cont {state with world:=ops.doneSet state.world vertex value}
    (out.1,out.2.1,out.2.2+1)
  | .parentRead node cont,state =>
    let out := run ops (cont node.parent) state;(out.1,out.2.1,out.2.2+1)
  | .bornRead node cont,state =>
    let out := run ops (cont node.born) state;(out.1,out.2.1,out.2.2+1)
  | .dataRead node cont,state =>
    let out := run ops (cont node.data) state;(out.1,out.2.1,out.2.2+6)
  | .nodeStep value empty cont,state =>
    let out := match value with | none => run ops empty state | some node => run ops (cont node) state
    (out.1,out.2.1,out.2.2+1)
  | .childrenStep value other cont,state =>
    let out := match value with
      | .branch _ _ left right => run ops (cont left right) state
      | .cell _ | .done _ _ => run ops other state
    (out.1,out.2.1,out.2.2+3)
  | .childData child cont,state =>
    let out := run ops (cont (CertificateRecord.childData child)) state;(out.1,out.2.1,out.2.2+3)
  | .branchData kind time left right cont,state =>
    let out := run ops (cont (.branch kind time left right)) state;(out.1,out.2.1,out.2.2+6)
  | .packNode parent born value cont,state =>
    let out := run ops (cont ⟨parent,born,value⟩) state;(out.1,out.2.1,out.2.2+8)
  | .packPair done cell cont,state =>
    let out := run ops (cont (done,cell)) state;(out.1,out.2.1,out.2.2+3)
  | .bufferCons head tail cont,state =>
    let out := run ops (cont (head::tail)) state;(out.1,out.2.1,out.2.2+3)
  | .optionNat value cont,state =>
    let out := run ops (cont (value.getD 0)) state;(out.1,out.2.1,out.2.2+1)
  | .allocate cont,state =>
    let called := SparseAccessProgram.run SparseAccessAllocator.allocate state.pool
    let out := run ops (cont called.1) {state with pool:=called.2.1}
    (out.1,out.2.1,out.2.2+called.2.2+1)
  | .release handle cont,state =>
    let called := SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool
    let out := run ops cont {state with pool:=called.2.1}
    (out.1,out.2.1,out.2.2+called.2.2+1)
  | .branch flag yes no,state =>
    let out := if flag then run ops yes state else run ops no state
    (out.1,out.2.1,out.2.2+1)

def Safe (ops : Ops α δ) (laws : Contract ops) : Program α β → State δ → Prop
  | .ret _,_ => True
  | .heapRead key cont,state => laws.heapReadReady state.world key ∧
    Safe ops laws (cont (ops.heapLookup state.world key)) state
  | .heapWrite key value cont,state => laws.heapWriteReady state.world key value ∧
    Safe ops laws cont {state with world := ops.heapSet state.world key value}
  | .cellRead key cont,state => laws.cellReadReady state.world key ∧
    Safe ops laws (cont (ops.cellLookup state.world key)) state
  | .cellWrite key value cont,state => laws.cellWriteReady state.world key value ∧
    Safe ops laws cont {state with world := ops.cellSet state.world key value}
  | .doneWrite vertex value cont,state => laws.doneWriteReady state.world vertex value ∧
    Safe ops laws cont {state with world := ops.doneSet state.world vertex value}
  | .parentRead node cont,state => Safe ops laws (cont node.parent) state
  | .bornRead node cont,state => Safe ops laws (cont node.born) state
  | .dataRead node cont,state => Safe ops laws (cont node.data) state
  | .nodeStep value empty cont,state =>
    match value with | none => Safe ops laws empty state | some node => Safe ops laws (cont node) state
  | .childrenStep value other cont,state =>
    match value with
    | .branch _ _ left right => Safe ops laws (cont left right) state
    | .cell _ | .done _ _ => Safe ops laws other state
  | .childData child cont,state => Safe ops laws (cont (CertificateRecord.childData child)) state
  | .branchData kind time left right cont,state => Safe ops laws (cont (.branch kind time left right)) state
  | .packNode parent born value cont,state => Safe ops laws (cont ⟨parent,born,value⟩) state
  | .packPair done cell cont,state => Safe ops laws (cont (done,cell)) state
  | .bufferCons head tail cont,state => Safe ops laws (cont (head::tail)) state
  | .optionNat value cont,state => Safe ops laws (cont (value.getD 0)) state
  | .allocate cont,state =>
    let called := SparseAccessProgram.run SparseAccessAllocator.allocate state.pool
    Safe ops laws (cont called.1) {state with pool := called.2.1}
  | .release handle cont,state =>
    let called := SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool
    Safe ops laws cont {state with pool := called.2.1}
  | .branch flag yes no,state => if flag then Safe ops laws yes state else Safe ops laws no state

theorem refinement (ops : Ops α δ) (laws : Contract ops) (program : Program α β)
    (state : State δ) (hg : laws.Good state.world) (hs : Safe ops laws program state) :
    ((run ops program state).1,project ops (run ops program state).2.1,(run ops program state).2.2) =
      WordCertificateInstructionProgram.run program (project ops state) ∧
    laws.Good (run ops program state).2.1.world := by
  induction program generalizing state with
  | ret value => exact ⟨rfl,hg⟩
  | heapRead key cont ih =>
    obtain ⟨ready,next⟩ := hs
    have law := laws.heap_lookup state.world key hg ready
    have out := ih (ops.heapLookup state.world key) state hg next
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,law] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | cellRead key cont ih =>
    obtain ⟨ready,next⟩ := hs
    have law := laws.cell_lookup state.world key hg ready
    have out := ih (ops.cellLookup state.world key) state hg next
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,law] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | heapWrite key value cont ih =>
    obtain ⟨ready,next⟩ := hs
    obtain ⟨law,good⟩ := laws.heap_set state.world key value hg ready
    have out := ih {state with world := ops.heapSet state.world key value} good next
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,law] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | cellWrite key value cont ih =>
    obtain ⟨ready,next⟩ := hs
    obtain ⟨law,good⟩ := laws.cell_set state.world key value hg ready
    have out := ih {state with world := ops.cellSet state.world key value} good next
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,law] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | doneWrite vertex value cont ih =>
    obtain ⟨ready,next⟩ := hs
    obtain ⟨law,good⟩ := laws.done_set state.world vertex value hg ready
    have out := ih {state with world := ops.doneSet state.world vertex value} good next
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,law] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | parentRead node cont ih =>
    have out := ih node.parent state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | bornRead node cont ih =>
    have out := ih node.born state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | dataRead node cont ih =>
    have out := ih node.data state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+6)) out.1
  | childData child cont ih =>
    have out := ih (CertificateRecord.childData child) state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+3)) out.1
  | branchData kind time left right cont ih =>
    have out := ih (.branch kind time left right) state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+6)) out.1
  | packNode parent born value cont ih =>
    have out := ih ⟨parent,born,value⟩ state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+8)) out.1
  | packPair done cell cont ih =>
    have out := ih (done,cell) state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+3)) out.1
  | bufferCons head tail cont ih =>
    have out := ih (head::tail) state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+3)) out.1
  | optionNat value cont ih =>
    have out := ih (value.getD 0) state hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+1)) out.1
  | nodeStep value empty cont ihe ihn =>
    cases value with
    | none =>
      have out := ihe state hg hs
      refine ⟨?_,out.2⟩
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
          (result.1,result.2.1,result.2.2+1)) out.1
    | some node =>
      have out := ihn node state hg hs
      refine ⟨?_,out.2⟩
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
          (result.1,result.2.1,result.2.2+1)) out.1
  | childrenStep value other cont ihe ihn =>
    cases value with
    | cell slot | done vertex time =>
      have out := ihe state hg hs
      refine ⟨?_,out.2⟩
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
          (result.1,result.2.1,result.2.2+3)) out.1
    | branch kind time left right =>
      have out := ihn left right state hg hs
      refine ⟨?_,out.2⟩
      simpa only [run,WordCertificateInstructionProgram.run] using
        congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
          (result.1,result.2.1,result.2.2+3)) out.1
  | allocate cont ih =>
    let called := SparseAccessProgram.run SparseAccessAllocator.allocate state.pool
    have out := ih called.1 {state with pool := called.2.1} hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,called] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+called.2.2+1)) out.1
  | release handle cont ih =>
    let called := SparseAccessProgram.run (SparseAccessAllocator.release handle) state.pool
    have out := ih {state with pool := called.2.1} hg hs
    refine ⟨?_,out.2⟩
    simpa only [run,WordCertificateInstructionProgram.run,project,called] using
      congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
        (result.1,result.2.1,result.2.2+called.2.2+1)) out.1
  | branch flag yes no ihy ihn =>
    cases flag with
    | false =>
      have out := ihn state hg hs
      refine ⟨?_,out.2⟩
      simpa only [run,WordCertificateInstructionProgram.run,Bool.false_eq_true,ite_false] using
        congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
          (result.1,result.2.1,result.2.2+1)) out.1
    | true =>
      have out := ihy state hg hs
      refine ⟨?_,out.2⟩
      simpa only [run,WordCertificateInstructionProgram.run,ite_true] using
        congrArg (fun result : β × AddressedMappedPop.Stores α × Nat =>
          (result.1,result.2.1,result.2.2+1)) out.1

def ofLegacy (backend : WordCertificateBackend.Backend α δ) : Ops α δ :=
  ⟨backend.contents,backend.heapLookup,backend.heapSet,backend.cellLookup,backend.cellSet,backend.doneSet⟩

theorem legacy_run (backend : WordCertificateBackend.Backend α δ) (program : Program α β)
    (state : State δ) : run (ofLegacy backend) program state = WordCertificateBackend.run backend program state := by
  induction program generalizing state with
  | branch flag yes no ihy ihn => cases flag <;> simp_all [run,WordCertificateBackend.run,ofLegacy]
  | nodeStep value empty cont ihe ihn => cases value <;> simp_all [run,WordCertificateBackend.run,ofLegacy]
  | childrenStep value other cont ihe ihn => cases value <;> simp_all [run,WordCertificateBackend.run,ofLegacy]
  | _ => simp_all [run,WordCertificateBackend.run,ofLegacy]

end DynamicLexBFS.WordCertificateReachable
