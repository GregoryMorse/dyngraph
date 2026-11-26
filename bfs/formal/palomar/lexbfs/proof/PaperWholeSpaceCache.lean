module
public import PaperWholeSpaceRegistrationPeak

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The observed activation counts
follow the actual reads and branches of the two cached walks. The only
write phase here is the existing at-zero collapse on the returned leaf. -/
namespace DynamicLexBFS.PaperWholeSpaceCache
open History CertificateHeap PaperCertificatePeakProgram

def ascendFrames (heap : Heap Nat) (cutoff : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, tip =>
    match heap tip with
    | none => 1
    | some node => if cutoff ≤ node.born then 1 + ascendFrames heap cutoff fuel node.parent else 1

def descendFrames (heap : Heap Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, tip =>
    match heap tip with
    | some ⟨_, _, .branch _ _ _ right⟩ => 1 + descendFrames heap fuel right
    | _ => 1

def normalizeAlloc (state : LeafMachine.State Nat) (tip : Nat) : Nat :=
  match state.base.certificate.heap tip with
  | some ⟨_, _, .cell 0⟩ =>
    128 + PaperWholeSpaceBoundary.collapseAlloc (CollapseView.ofMachine state.base state.done) tip
  | _ => 128

def normalizePoints (state : LeafMachine.State Nat) (tip : Nat) : List Snapshot :=
  match state.base.certificate.heap tip with
  | some ⟨_, _, .cell 0⟩ => collapse (CollapseView.ofMachine state.base state.done) tip
  | _ => [observe state.base.certificate]

structure Trace where
  scratch : Nat
  nodes : List Snapshot
  output : LeafMachine.State Nat × Nat

def observeCall (previous : OrderCore.State Nat) (tip pivot : Nat) (changed : LeafMachine.State Nat) : Trace :=
  let before := previous.machine.base.certificate
  let after := changed.base.certificate
  let cutoff := (previous.globalOrder.position pivot).getD 0
  let fuel := previous.registered + 3
  let up := PaperActiveCache.ascend before.heap cutoff fuel tip
  let down := PaperActiveCache.descend after.heap fuel up.value
  ⟨128 * (ascendFrames before.heap cutoff fuel tip + descendFrames after.heap fuel up.value) +
      normalizeAlloc changed down.value + 128,
    observe before :: observe after :: normalizePoints changed down.value,
    (PaperActiveCache.normalize changed down.value).value⟩

def active (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (graph : PaperGraphIndex.State Nat) (state : PaperStoredRegistration.State Nat)
    (model : PaperStoredRegistration.Model E r V order state) : Trace :=
  let supported := PaperLexCore.model_supported E r V order state.base model.1
  let changed := PaperActiveStored.update state.base supported ins x y r graph
  observeCall state.base.base.base.core state.tip x changed.value.2.2.1.base.base.core.machine

end DynamicLexBFS.PaperWholeSpaceCache
