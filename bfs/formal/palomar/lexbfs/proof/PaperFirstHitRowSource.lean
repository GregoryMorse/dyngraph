module
public import PaperTreeControllerWord

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitRowSource

def source (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (tree : CircularTree.State Nat) :=
  (PaperFirstHit.step r position T (PaperPrefixView.view position T marked) p v ⟨tree,hit⟩).value

def reference (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (tree : VirtualTree.State Nat) :=
  (VirtualFirstHit.step r position T (PaperPrefixView.view position T marked) p v ⟨tree,hit⟩).1

structure Correct (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (tree : CircularTree.State Nat) (old : VirtualTree.State Nat) : Prop where
  related : CircularFirstHit.Related r (source r position T marked hit p v tree) (reference r position T marked hit p v old)
  valid : VirtualTree.Model r (reference r position T marked hit p v old).tree
  fields : VirtualFirstHit.project r (reference r position T marked hit p v old)=
    (FirstHitStore.step position T (PaperPrefixView.view position T marked) p v (VirtualFirstHit.project r ⟨old,hit⟩)).1
  pivot : (reference r position T marked hit p v old).tree.present p=true
  level : (source r position T marked hit p v tree).tree.level p=tree.level p

theorem root_seen (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked : Nat → Bool)
    (hcut : PrefixVisited.prefixFlag position T r=true) : PaperPrefixView.view position T marked r=true := by
  cases hm : marked r <;> simp only [PaperPrefixView.view,hm,Bool.false_eq_true,ite_false,ite_true,hcut]

theorem shape (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (tree : CircularTree.State Nat) :
    source r position T marked hit p v tree=
      if (PaperPrefixView.view position T marked v || hit v)=true then ⟨tree,hit⟩ else
      if CircularFirstHit.settled r position T tree v=true then ⟨tree,IndexedReach.mark hit v⟩ else
        ⟨PaperTreeControllerSource.assign r tree p v,IndexedReach.mark hit v⟩ := by
  by_cases hg : (PaperPrefixView.view position T marked v || hit v)=true
  · simp only [source,PaperFirstHit.step,ite_eq_left hg]
  · simp only [source,PaperFirstHit.step,ite_eq_right hg,(PaperFirstHit.settled_refines r position T tree v).1]
    by_cases hs : CircularFirstHit.settled r position T tree v=true
    · simp only [ite_eq_left hs]
    · simp only [ite_eq_right hs,PaperTreeControllerSource.assign]

theorem correct (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (tree : CircularTree.State Nat) (old : VirtualTree.State Nat)
    (hr : CircularTree.Related r tree old) (hm : VirtualTree.Model r old)
    (hp : PaperPrefixView.view position T marked p=true) (hpr : p≠r)
    (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : old.present p=true) :
    Correct r position T marked hit p v tree old := by
  let visited := PaperPrefixView.view position T marked
  have hroot := root_seen r position T marked hcut
  have hs := CircularFirstHit.refines r position T visited p v ⟨tree,hit⟩ ⟨old,hit⟩ ⟨hr,rfl⟩ hm hroot
  have original := (PaperFirstHit.step_refines r position T visited p v ⟨tree,hit⟩).1
  have rel : CircularFirstHit.Related r (source r position T marked hit p v tree)
      (reference r position T marked hit p v old) := by rw [source,original];exact hs.1
  have hc := VirtualFirstHit.correct_cost r position T visited p v ⟨old,hit⟩ hm hroot hp hpr hcut hactive
  have active := VirtualFirstHit.pivot_present r position T visited p v ⟨old,hit⟩ hm hroot hp hpr hcut hactive
  have hproj := congrArg (fun s : FirstHitStore.State Nat => s.fields.level p) hc.2.1
  have hframe := FirstHitReady.level_at_visited position T visited p v p (VirtualFirstHit.project r ⟨old,hit⟩) hp
  have frame : (reference r position T marked hit p v old).tree.level p=old.level p := hproj.trans hframe
  exact ⟨rel,hc.1,hc.2.1,active,(congrFun rel.tree.level p).trans (frame.trans (congrFun hr.level p).symm)⟩

theorem frontier (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (tree : CircularTree.State Nat) :
    (source r position T marked hit p v tree).tree.children.nextId≤tree.children.nextId+4 ∧
      (source r position T marked hit p v tree).tree.roots.nextId≤tree.roots.nextId+2 := by
  rw [shape]
  by_cases hg : (PaperPrefixView.view position T marked v || hit v)=true
  · rw [ite_eq_left hg]
    change tree.children.nextId≤tree.children.nextId+4 ∧ tree.roots.nextId≤tree.roots.nextId+2
    exact ⟨by omega,by omega⟩
  · rw [ite_eq_right hg]
    by_cases hs : CircularFirstHit.settled r position T tree v=true
    · rw [ite_eq_left hs]
      change tree.children.nextId≤tree.children.nextId+4 ∧ tree.roots.nextId≤tree.roots.nextId+2
      exact ⟨by omega,by omega⟩
    · rw [ite_eq_right hs];exact PaperTreeControllerSource.assign_frontier r tree p v

def row (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p : Nat) (xs : List Nat) (tree : CircularTree.State Nat) :=
  (PaperFirstHit.row r position T (PaperPrefixView.view position T marked) p xs ⟨tree,hit⟩).value

def referenceRow (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p : Nat) (xs : List Nat) (tree : VirtualTree.State Nat) :=
  (VirtualFirstHitRow.run r position T (PaperPrefixView.view position T marked) p xs ⟨tree,hit⟩).1

structure RowCorrect (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p : Nat) (xs : List Nat) (tree : CircularTree.State Nat) (old : VirtualTree.State Nat) : Prop where
  related : CircularFirstHit.Related r (row r position T marked hit p xs tree) (referenceRow r position T marked hit p xs old)
  valid : VirtualTree.Model r (referenceRow r position T marked hit p xs old).tree
  fields : VirtualFirstHit.project r (referenceRow r position T marked hit p xs old)=
    (FirstHitRow.run position T (PaperPrefixView.view position T marked) p xs (VirtualFirstHit.project r ⟨old,hit⟩)).1
  pivot : (referenceRow r position T marked hit p xs old).tree.present p=true

theorem row_cons (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v : Nat) (xs : List Nat) (tree : CircularTree.State Nat) :
    row r position T marked hit p (v::xs) tree=
      row r position T marked (source r position T marked hit p v tree).hit p xs
        (source r position T marked hit p v tree).tree := rfl

theorem row_correct (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p : Nat) (xs : List Nat) (tree : CircularTree.State Nat) (old : VirtualTree.State Nat)
    (hr : CircularTree.Related r tree old) (hm : VirtualTree.Model r old)
    (hp : PaperPrefixView.view position T marked p=true) (hpr : p≠r)
    (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : old.present p=true) :
    RowCorrect r position T marked hit p xs tree old := by
  let visited := PaperPrefixView.view position T marked
  have hroot := root_seen r position T marked hcut
  have hs := CircularFirstHitRow.refines r position T visited p xs ⟨tree,hit⟩ ⟨old,hit⟩ ⟨hr,rfl⟩ hm hroot hp hpr hcut hactive
  have original := (PaperFirstHit.row_refines r position T visited p xs ⟨tree,hit⟩).1
  have rel : CircularFirstHit.Related r (row r position T marked hit p xs tree)
      (referenceRow r position T marked hit p xs old) := by rw [row,original];exact hs.1
  have hc := VirtualFirstHitRow.correct_cost r position T visited p xs ⟨old,hit⟩ hm hroot hp hpr hcut hactive
  exact ⟨rel,hc.1,hc.2.1,hc.2.2.1⟩

end DynamicLexBFS.PaperFirstHitRowSource
