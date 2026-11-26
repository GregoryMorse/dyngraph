module
public import PaperCacheWordSuffix

@[expose] public section

namespace DynamicLexBFS.PaperCacheNormSource
open History CertificateHeap

def replaceBase (state : CertificateMachine.State Nat) (tip parent born : Nat) : CertificateMachine.State Nat :=
  ⟨state.partition,⟨write state.certificate.heap tip (some ⟨parent,born,.cell state.nextSlot⟩),state.certificate.next⟩,
    CertificateCellMap.put (CertificateCellMap.put state.cellNode 0 none) state.nextSlot (some tip),state.nextSlot+1⟩

def replaced (state : LeafMachine.State Nat) (tip parent born : Nat) : LeafMachine.State Nat :=
  ⟨replaceBase state.base tip parent born,state.visited,state.done⟩

theorem heap_overwrite (heap : Heap Nat) (i : Nat) (first last : Option (Node Nat)) :
    write (write heap i first) i last=write heap i last := by
  funext q
  by_cases h : q=i <;> simp only [write,h,ite_true,ite_false]

theorem allocated_positive (state : CertificateRecord.State Nat) (tip : Nat) (node : Node Nat)
    (ha : CertificateRecord.StoreBound state) (hr : state.heap tip=some node) : 0<state.next := by
  by_cases hn : 0<state.next
  · exact hn
  · have hz : state.next=0 := by omega
    have hh := ha tip (by omega)
    rw [hr] at hh
    cases hh

theorem zero_state (state : LeafMachine.State Nat) (tip parent born : Nat)
    (hn : 0<state.base.certificate.next) (hr : state.base.certificate.heap tip=some ⟨parent,born,.cell 0⟩) :
    (PaperCacheNormalize.atZero state tip).state=replaced state tip parent born := by
  cases hf : state.base.certificate.next with
  | zero => omega
  | succ fuel =>
    simp only [PaperCacheNormalize.atZero,CollapseView.ofMachine,CollapseView.collapse,
      CertificateCollapse.collapse,hr,hf,CertificateReclaim.clear,CertificateReclaim.eraseRoot,
      CollapseView.join,CollapseView.certificate,CollapseStore.record,heap_overwrite,replaced,replaceBase]

theorem normalize_tip (state : LeafMachine.State Nat) (tip : Nat) :
    (PaperCacheNormalize.normalize state tip).tip=tip := by
  cases hh : state.base.certificate.heap tip with
  | none => simp only [PaperCacheNormalize.normalize,hh]
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | cell slot =>
      by_cases hz : slot=0 <;> simp only [PaperCacheNormalize.normalize,hh,hz,ite_true,ite_false,PaperCacheNormalize.atZero]
    | done v t => simp only [PaperCacheNormalize.normalize,hh]
    | branch k t l r => simp only [PaperCacheNormalize.normalize,hh]

theorem normalize_frames (state : LeafMachine.State Nat) (tip : Nat)
    (ha : CertificateRecord.StoreBound state.base.certificate) :
    let out := (PaperCacheNormalize.normalize state tip).state
    out.base.partition=state.base.partition ∧ out.visited=state.visited ∧ out.done=state.done ∧
      out.base.certificate.next=state.base.certificate.next := by
  cases hh : state.base.certificate.heap tip with
  | none =>
    simp only [PaperCacheNormalize.normalize,hh]
    exact ⟨True.intro,True.intro,True.intro,True.intro⟩
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | cell slot =>
      by_cases hz : slot=0
      · subst slot
        have hs := zero_state state tip parent born (allocated_positive _ tip _ ha hh) hh
        simp only [PaperCacheNormalize.normalize,hh,ite_true]
        rw [hs]
        exact ⟨rfl,rfl,rfl,rfl⟩
      · simp only [PaperCacheNormalize.normalize,hh,ite_eq_right hz]
        exact ⟨True.intro,True.intro,True.intro,True.intro⟩
    | done v t =>
      simp only [PaperCacheNormalize.normalize,hh]
      exact ⟨True.intro,True.intro,True.intro,True.intro⟩
    | branch k t l r =>
      simp only [PaperCacheNormalize.normalize,hh]
      exact ⟨True.intro,True.intro,True.intro,True.intro⟩

end DynamicLexBFS.PaperCacheNormSource
