module
public import PaperTreePrepareWord

@[expose] public section

namespace DynamicLexBFS.PaperTreeControllerSource
open PaperTreeWordState PaperTreeCallGrowth

def reparent (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :=
  (PaperTreeEdits.reparent r tree p v).value

def assign (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :=
  (PaperTreeEdits.assign r tree p v).value

def cleanup (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :=
  (PaperTreeEdits.cleanup r tree v).value

theorem growth_add {a b : Nat} (first middle last : Records)
    (h1 : Growth first middle a) (h2 : Growth middle last b) : Growth first last (a+b) := by
  exact ⟨by have h:=h1.children;have k:=h2.children;omega,
    by have h:=h1.roots;have k:=h2.roots;omega,
    by have h:=h1.scalar;have k:=h2.scalar;omega⟩

theorem reparent_shape (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    reparent r tree p v=PaperTreeReadWord.leveled
      (PaperTreeWordSource.edge true r (PaperTreePrepareSource.prepare r tree v) p v) p v := rfl

theorem reparent_valid (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (p v : Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference)
    (hv : v≠r) (hpv : p≠v) (hp : reference.present p=true) :
    CircularTree.Related r (reparent r tree p v) (VirtualReparent.reparent r reference p v).1 ∧
      VirtualTree.Model r (VirtualReparent.reparent r reference p v).1 ∧
      VirtualTree.fields r (VirtualReparent.reparent r reference p v).1=
        AuxFields.put (VirtualTree.fields r reference) v (some p) (some ((reference.level p).getD 0+1)) := by
  have h := (CircularTreeReparent.reparent_refines r tree reference p v hr hm hv).1
  rw [←(PaperTreeEdits.reparent_refines r tree p v).1] at h
  have semantic := VirtualReparent.reparent_correct_cost r reference p v hm hv hpv hp
  exact ⟨h,semantic.1,semantic.2.1⟩

theorem assign_shape (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    assign r tree p v=if tree.parent v=some p then PaperTreeReadWord.leveled tree p v
      else reparent r tree p v := by
  by_cases h : tree.parent v=some p
  · simp only [assign,PaperTreeEdits.assign,PaperTreeReadWord.leveled,ite_eq_left h]
  · simp only [assign,PaperTreeEdits.assign,reparent,ite_eq_right h]

theorem assign_valid (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (p v : Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference)
    (hv : v≠r) (hpr : p≠r) (hpv : p≠v) (hp : reference.present p=true) :
    CircularTree.Related r (assign r tree p v) (VirtualReparent.assign r reference p v).1 ∧
      VirtualTree.Model r (VirtualReparent.assign r reference p v).1 ∧
      VirtualTree.fields r (VirtualReparent.assign r reference p v).1=
        FirstHitStore.assign (VirtualTree.fields r reference) p v := by
  have h := (CircularTreeReparent.assign_refines r tree reference p v hr hm hv).1
  rw [←(PaperTreeEdits.assign_refines r tree p v).1] at h
  have semantic := VirtualReparent.assign_correct_cost r reference p v hm hv hpr hpv hp
  exact ⟨h,semantic.1,semantic.2.1⟩

theorem cleanup_shape (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :
    cleanup r tree v=PaperTreeWordSource.node false r (PaperTreePrepareSource.prepare r tree v) v := rfl

theorem cleanup_valid (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (v : Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference)
    (hv : v≠r) (hleaf : ∀ w,reference.parent w≠some v) :
    CircularTree.Related r (cleanup r tree v) (VirtualCleanupStep.erase r reference v).1 ∧
      VirtualCleanupStep.Correct r reference v (VirtualCleanupStep.erase r reference v).1 := by
  have h := (CircularCleanupStep.refines r tree reference v hr hm hv).1
  rw [←(PaperTreeEdits.cleanup_refines r tree v).1] at h
  exact ⟨h,(VirtualCleanupStep.correct_cost r reference v hm hv hleaf).1⟩

theorem prepared_leaf (r : Nat) (reference : VirtualTree.State Nat) (v : Nat)
    (hv : v≠r) (hleaf : ∀ w,reference.parent w≠some v)
    (prepared : VirtualTree.State Nat) (hc : VirtualPrepare.Prepared r reference v prepared) :
    ∀ w,prepared.parent w≠some v := by
  intro w hp
  have hd : VirtualTree.parent r prepared w=some v := (VirtualTree.raw_nonroot r prepared w v hv).mpr hp
  rw [hc.parents] at hd
  by_cases hw : w=v
  · simp only [OwnedChildOwners.writeParent,ite_eq_left hw] at hd
    cases hd
  · have hold : VirtualTree.parent r reference w=some v := by
      simpa only [OwnedChildOwners.writeParent,ite_eq_right hw] using hd
    exact hleaf w ((VirtualTree.raw_nonroot r reference w v hv).mp hold)

theorem edge_levels (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    (PaperTreeWordSource.edge true r tree p v).level=tree.level := by
  rw [PaperTreeWordSource.edge_shape]
  by_cases h : p=r
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem reparent_frontier (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    (reparent r tree p v).children.nextId≤tree.children.nextId+4 ∧
      (reparent r tree p v).roots.nextId≤tree.roots.nextId+2 := by
  have h1 := PaperTreePrepareSource.frontier r tree v
  have h2 := PaperTreePrepareSource.edge_frontier true r (PaperTreePrepareSource.prepare r tree v) p v
  rw [reparent_shape]
  exact ⟨by change (PaperTreeWordSource.edge true r (PaperTreePrepareSource.prepare r tree v) p v).children.nextId≤tree.children.nextId+4;omega,
    by change (PaperTreeWordSource.edge true r (PaperTreePrepareSource.prepare r tree v) p v).roots.nextId≤tree.roots.nextId+2;omega⟩

theorem assign_frontier (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    (assign r tree p v).children.nextId≤tree.children.nextId+4 ∧
      (assign r tree p v).roots.nextId≤tree.roots.nextId+2 := by
  rw [assign_shape]
  by_cases h : tree.parent v=some p
  · rw [ite_eq_left h]
    exact ⟨by change tree.children.nextId≤tree.children.nextId+4;omega,
      by change tree.roots.nextId≤tree.roots.nextId+2;omega⟩
  · rw [ite_eq_right h];exact reparent_frontier r tree p v

theorem cleanup_frontier (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :
    (cleanup r tree v).children.nextId≤tree.children.nextId+3 ∧
      (cleanup r tree v).roots.nextId≤tree.roots.nextId+1 := by
  have h1 := PaperTreePrepareSource.frontier r tree v
  have h2 := PaperTreePrepareSource.node_frontier false r (PaperTreePrepareSource.prepare r tree v) v
  rw [cleanup_shape]
  exact ⟨by omega,by rw [h2.2];exact h1.2⟩

end DynamicLexBFS.PaperTreeControllerSource
