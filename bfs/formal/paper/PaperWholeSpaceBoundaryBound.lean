module
public import PaperWholeSpaceBoundaryLists

@[expose] public section

/-! D4: boundary target reads, local surgery, splicing and named seeding
have derived cumulative temporary allocation bounds on the SAME source calls.
This proves a footprint dependency; persistent and dictionary space still
enter the complete initialized whole-call theorem separately. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryBound
open History CertificateHeap PaperWholeSpacePrepare PaperWholeSpaceBoundary

theorem read_bound (state : CollapseView.State Nat) (rows : Rows) (handle : Nat) :
    readAlloc state rows handle≤128*((BoundaryLocate.readEvent state rows handle).2+1) := by
  cases found : state.stores.heap handle with
  | none => simp only [readAlloc,BoundaryLocate.readEvent,found];omega
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | done v time => simp only [readAlloc,BoundaryLocate.readEvent,found];omega
    | cell c =>
      have actual:=PaperWholeSpaceBoundaryLists.get_bound c rows
      simp only [readAlloc,BoundaryLocate.readEvent,found];omega
    | branch kind time left right =>
      cases leftFound : state.stores.heap left with
      | none => simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound];omega
      | some leftNode =>
        rcases leftNode with ⟨lp,lb,ld⟩
        cases ld with
        | done v t => simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound];omega
        | branch k t l r => simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound];omega
        | cell c =>
          cases rightFound : state.stores.heap right with
          | none => simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound,rightFound];omega
          | some rightNode =>
            rcases rightNode with ⟨rp,rb,rd⟩
            cases rd with
            | done v t => simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound,rightFound];omega
            | branch k t l r => simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound,rightFound];omega
            | cell d =>
              have first:=PaperWholeSpaceBoundaryLists.get_bound c rows
              have second:=PaperWholeSpaceBoundaryLists.get_bound d rows
              simp only [readAlloc,BoundaryLocate.readEvent,found,leftFound,rightFound];omega

theorem locate_bound (state : CollapseView.State Nat) (rows : Rows) (pivot y time : Nat) :
    locateAlloc state rows pivot y time≤128*((BoundaryLocate.locate state rows pivot y time).2+1) := by
  have seek:=PaperWholeSpaceBoundaryLists.seek_bound y rows
  cases found : (BoundaryRows.seek y rows).1 with
  | none => simp only [locateAlloc,BoundaryLocate.locate,found];omega
  | some row =>
    cases picked : (BoundaryLocate.target state pivot time row.1).1 with
    | none => simp only [locateAlloc,BoundaryLocate.locate,found,picked];omega
    | some handle =>
      have read:=read_bound state rows handle
      simp only [locateAlloc,BoundaryLocate.locate,found,picked];omega

theorem clear_bound (fuel i : Nat) (state : CertificateReclaim.Stores Nat) :
    clearAlloc fuel i state≤128*((CertificateReclaim.clear fuel i state).2+1) := by
  induction fuel generalizing i state with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    cases found : state.heap i with
    | none => simp only [clearAlloc,CertificateReclaim.clear,found];omega
    | some node =>
      cases data : node.data with
      | cell c => simp only [clearAlloc,CertificateReclaim.clear,found,data];omega
      | done v time => simp only [clearAlloc,CertificateReclaim.clear,found,data];omega
      | branch kind time left right =>
        have first:=ih left state
        have second:=ih right (CertificateReclaim.clear fuel left state).1
        simp only [clearAlloc,CertificateReclaim.clear,found,data];omega

theorem collapse_bound (state : CollapseView.State Nat) (target : Nat) :
    collapseAlloc state target≤128*((CollapseView.collapse state target).2+1) := by
  cases found : state.stores.heap target with
  | none => simp only [collapseAlloc,CollapseView.collapse,CertificateCollapse.collapse,found];omega
  | some node =>
    have clear:=clear_bound state.nextNode target state.stores
    simp only [collapseAlloc,CollapseView.collapse,CertificateCollapse.collapse,found];omega

theorem surgery_bound (state : CollapseView.State Nat) (target : Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) :
    surgeryAlloc state target ins y event≤128*((BoundaryLocal.surgery state target ins pivot y time event).charge+1) := by
  have edited:=PaperWholeSpaceBoundaryLists.edit_bound ins y event
  have collapsed:=collapse_bound state target
  unfold surgeryAlloc
  cases changed : (BoundaryLists.edit ins y event).1 <;>
    simp only [BoundaryLocal.surgery,changed] <;> omega

theorem slots_positive (state : CollapseView.State Nat) (handle : Nat) :
    1≤(BoundarySlots.read state handle).2 := by
  unfold BoundarySlots.read
  split
  · change 1≤1;omega
  · split
    · change 1≤2;omega
    · change 1≤2;omega
    · split
      · change 1≤6;omega
      · change 1≤4;omega

theorem assemble_bound (state : CollapseView.State Nat) (rows : Rows) (ins : Bool) (pivot y time : Nat) :
    assembleAlloc state rows ins pivot y time≤128*((BoundaryAssemble.assemble state rows ins pivot y time).charge+1) := by
  have located:=locate_bound state rows pivot y time
  cases found : (BoundaryLocate.locate state rows pivot y time).1 with
  | none => simp only [assembleAlloc,BoundaryAssemble.assemble,found];omega
  | some pair =>
    rcases pair with ⟨handle,event⟩
    have changed:=surgery_bound state handle ins pivot y time event
    have spliced:=PaperWholeSpaceBoundaryLists.replace_bound (BoundarySlots.read state handle).1
      (BoundaryLocal.surgery state handle ins pivot y time event).rows rows
    have positive:=slots_positive state handle
    simp only [assembleAlloc,BoundaryAssemble.assemble,found];omega

theorem insert_bound (target : Nat) (xs : List Nat) (state : IndexedCells.State Nat) :
    insertAlloc target xs state=128*xs.length+128 := by
  induction xs generalizing state with
  | nil => exact rfl
  | cons v rest ih =>
    simp only [insertAlloc,List.length_cons,ih]
    omega

theorem seed_size (rows : Rows) (state : IndexedRefinement.State Nat) :
    seedAlloc rows state≤256*(rows.length+mass rows)+128 := by
  induction rows generalizing state with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    rcases row with ⟨slot,C⟩
    have first:=insert_bound slot C state.members
    have tail:=ih (IndexedSeed.appendCell state slot C).1
    have size : mass ((slot,C)::rest)=C.length+mass rest:=rfl
    simp only [seedAlloc,List.length_cons]
    rw [size]
    omega

theorem seed_bound (rows : Rows) (state : IndexedRefinement.State Nat) :
    seedAlloc rows state≤256*((NamedSeed.append rows state).2+1) := by
  have size:=seed_size rows state
  have covered:=PaperBoundaryRebuild.seed_covers rows state
  change rows.length+mass rows≤(NamedSeed.append rows state).2 at covered
  omega

theorem rebuild_bound (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat) (rows : Rows)
    (ins : Bool) (pivot y time : Nat) :
    rebuildAlloc state partition rows ins pivot y time≤256*((BoundarySeed.rebuild state partition rows ins pivot y time).charge+1) := by
  have assembled:=assemble_bound state rows ins pivot y time
  have seeded:=seed_bound (BoundaryAssemble.assemble state rows ins pivot y time).rows partition
  simp only [rebuildAlloc,BoundarySeed.rebuild,BoundarySeed.seed]
  omega

theorem reservation_prefix (initial : Arena) (before after : List Nat) :
    (reserve initial before.sum).words≤(reserve initial (before++after).sum).words := by
  simp only [reserve,List.sum_append]
  omega

end DynamicLexBFS.PaperWholeSpaceBoundaryBound
