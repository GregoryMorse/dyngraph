module
public import PaperBoundaryRows

@[expose] public section

/-! Actual row search and constant-depth indexed boundary discovery.
All row payload reads are the costed scans above, not unit-cost callbacks.
The closed slot reader has at most three heap reads and no recursive call. -/
namespace DynamicLexBFS.PaperBoundaryLocate
open PaperVerifierMeter CertificateHeap
variable {α : Type} [DecidableEq α]

def target (state : CollapseView.State α) (pivot : α) (time slot : Nat) : Result (Option Nat) :=
  match state.stores.cell slot with
  | none => ⟨none,64,1⟩
  | some leaf => match state.stores.heap leaf with
    | none => ⟨none,64,2⟩
    | some node =>
      ⟨if BoundaryParent.isBoundary state.stores.heap pivot time node.parent
        then some node.parent else some leaf,64,3⟩

theorem target_refines (state : CollapseView.State α) (pivot : α) (time slot : Nat) :
    (target state pivot time slot).value=(BoundaryLocate.target state pivot time slot).1 ∧
      units (target state pivot time slot) ≤ 128*(BoundaryLocate.target state pivot time slot).2 := by
  cases hc : state.stores.cell slot with
  | none => exact ⟨by simp only [target,BoundaryLocate.target,hc],
      by simp only [target,BoundaryLocate.target,hc,units]; omega⟩
  | some leaf =>
    cases hn : state.stores.heap leaf with
    | none => exact ⟨by simp only [target,BoundaryLocate.target,hc,hn],
        by simp only [target,BoundaryLocate.target,hc,hn,units]; omega⟩
    | some node =>
      cases hb : BoundaryParent.isBoundary state.stores.heap pivot time node.parent <;>
        exact ⟨by simp only [target,BoundaryLocate.target,hc,hn,hb,Bool.false_eq_true,ite_false,ite_true],
          by simp only [target,BoundaryLocate.target,hc,hn,hb,Bool.false_eq_true,ite_false,ite_true,units]; omega⟩

def readEvent (state : CollapseView.State α) (rows : List (Nat × List α))
    (handle : Nat) : Result (Option (MemberLists.CellEvent α)) :=
  match state.stores.heap handle with
  | none => ⟨none,64,1⟩
  | some node => match node.data with
    | .done _ _ => ⟨none,64,1⟩
    | .cell c =>
      let out := PaperBoundaryRows.get c rows
      ⟨some (.unsplit out.value),out.words+64,out.requests+1⟩
    | .branch _ _ left right =>
      match state.stores.heap left,state.stores.heap right with
      | some ⟨_,_,.cell c⟩,some ⟨_,_,.cell d⟩ =>
        let hit := PaperBoundaryRows.get c rows
        let miss := PaperBoundaryRows.get d rows
        ⟨some (.split hit.value miss.value),hit.words+miss.words+64,hit.requests+miss.requests+3⟩
      | _,_ => ⟨none,64,3⟩

omit [DecidableEq α] in
theorem read_refines (state : CollapseView.State α) (rows : List (Nat × List α)) (handle : Nat) :
    (readEvent state rows handle).value=(BoundaryLocate.readEvent state rows handle).1 ∧
      units (readEvent state rows handle) ≤ 256*(BoundaryLocate.readEvent state rows handle).2 := by
  cases hn : state.stores.heap handle with
  | none => exact ⟨by simp only [readEvent,BoundaryLocate.readEvent,hn],
      by simp only [readEvent,BoundaryLocate.readEvent,hn,units]; omega⟩
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | done v t => exact ⟨by simp only [readEvent,BoundaryLocate.readEvent,hn],
        by simp only [readEvent,BoundaryLocate.readEvent,hn,units]; omega⟩
    | cell c =>
      have h := PaperBoundaryRows.get_refines c rows
      refine ⟨by simp only [readEvent,BoundaryLocate.readEvent,hn,h.1],?_⟩
      simp only [readEvent,BoundaryLocate.readEvent,hn,units]
      simp only [units] at h
      omega
    | branch k t left right =>
      simp only [readEvent,BoundaryLocate.readEvent,hn]
      cases hl : state.stores.heap left with
      | none => exact ⟨rfl,by dsimp only [units]; omega⟩
      | some ln =>
        rcases ln with ⟨lp,lb,ld⟩
        cases ld with
        | done v t => exact ⟨rfl,by dsimp only [units]; omega⟩
        | branch k t l r => exact ⟨rfl,by dsimp only [units]; omega⟩
        | cell c =>
          cases hr : state.stores.heap right with
          | none => exact ⟨rfl,by dsimp only [units]; omega⟩
          | some rn =>
            rcases rn with ⟨rp,rb,rd⟩
            cases rd with
            | done v t => exact ⟨rfl,by dsimp only [units]; omega⟩
            | branch k t l r => exact ⟨rfl,by dsimp only [units]; omega⟩
            | cell d =>
              have hh := PaperBoundaryRows.get_refines c rows
              have hm := PaperBoundaryRows.get_refines d rows
              refine ⟨?_,?_⟩
              · dsimp only; rw [hh.1,hm.1]
              · dsimp only [units]
                simp only [units] at hh hm
                omega

def locate (state : CollapseView.State α) (rows : List (Nat × List α))
    (pivot y : α) (time : Nat) : Result (Option (Nat × MemberLists.CellEvent α)) :=
  let found := PaperBoundaryRows.seek y rows
  match found.value with
  | none => ⟨none,found.words+64,found.requests⟩
  | some row =>
    let picked := target state pivot time row.1
    match picked.value with
    | none => ⟨none,found.words+picked.words+64,found.requests+picked.requests⟩
    | some handle =>
      let event := readEvent state rows handle
      ⟨event.value.map (fun e => (handle,e)),found.words+picked.words+event.words+64,
        found.requests+picked.requests+event.requests⟩

theorem locate_refines (state : CollapseView.State α) (rows : List (Nat × List α))
    (pivot y : α) (time : Nat) :
    (locate state rows pivot y time).value=(BoundaryLocate.locate state rows pivot y time).1 ∧
      units (locate state rows pivot y time) ≤ 512*(BoundaryLocate.locate state rows pivot y time).2 := by
  have hs := PaperBoundaryRows.seek_refines y rows
  cases hf : (BoundaryRows.seek y rows).1 with
  | none =>
    refine ⟨by simp only [locate,hs.1,hf,BoundaryLocate.locate],?_⟩
    simp only [locate,hs.1,hf,BoundaryLocate.locate,units]
    simp only [units] at hs
    omega
  | some row =>
    have ht := target_refines state pivot time row.1
    cases hp : (BoundaryLocate.target state pivot time row.1).1 with
    | none =>
      refine ⟨by simp only [locate,hs.1,hf,ht.1,hp,BoundaryLocate.locate],?_⟩
      simp only [locate,hs.1,hf,ht.1,hp,BoundaryLocate.locate,units]
      simp only [units] at hs ht
      omega
    | some handle =>
      have he := read_refines state rows handle
      refine ⟨by simp only [locate,hs.1,hf,ht.1,hp,he.1,BoundaryLocate.locate],?_⟩
      simp only [locate,hs.1,hf,ht.1,hp,BoundaryLocate.locate,units]
      simp only [units] at hs ht he
      omega

/-- Closed nonrecursive slot reader: root and at most two child lookups.
Its returned list contains at most two fixed-size slot identifiers. -/
def slots (state : CollapseView.State α) (handle : Nat) : Result (List Nat) :=
  match state.stores.heap handle with
  | none => ⟨[],64,1⟩
  | some node => match node.data with
    | .done _ _ => ⟨[],64,1⟩
    | .cell c => ⟨[c],64,1⟩
    | .branch _ _ left right =>
      match state.stores.heap left,state.stores.heap right with
      | some ⟨_,_,.cell c⟩,some ⟨_,_,.cell d⟩ => ⟨[c,d],64,3⟩
      | _,_ => ⟨[],64,3⟩

omit [DecidableEq α] in
theorem slots_refines (state : CollapseView.State α) (handle : Nat) :
    (slots state handle).value=(BoundarySlots.read state handle).1 ∧
      units (slots state handle) ≤ 128 := by
  cases hn : state.stores.heap handle with
  | none => exact ⟨by simp only [slots,BoundarySlots.read,hn],
      by simp only [slots,hn,units]; omega⟩
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | done v t => exact ⟨by simp only [slots,BoundarySlots.read,hn],
        by simp only [slots,hn,units]; omega⟩
    | cell c => exact ⟨by simp only [slots,BoundarySlots.read,hn],
        by simp only [slots,hn,units]; omega⟩
    | branch k t left right =>
      simp only [slots,BoundarySlots.read,hn]
      cases hl : state.stores.heap left with
      | none => exact ⟨rfl,by change 67 ≤ 128; decide⟩
      | some ln =>
        rcases ln with ⟨lp,lb,ld⟩
        cases ld with
        | done v t => exact ⟨rfl,by change 67 ≤ 128; decide⟩
        | branch k t l r => exact ⟨rfl,by change 67 ≤ 128; decide⟩
        | cell c =>
          cases hr : state.stores.heap right with
          | none => exact ⟨rfl,by change 67 ≤ 128; decide⟩
          | some rn =>
            rcases rn with ⟨rp,rb,rd⟩
            cases rd <;> exact ⟨rfl,by change 67 ≤ 128; decide⟩

end DynamicLexBFS.PaperBoundaryLocate
