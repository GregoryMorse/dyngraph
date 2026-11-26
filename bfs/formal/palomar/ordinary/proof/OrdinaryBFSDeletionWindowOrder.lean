module
public import OrdinaryBFSDeletionWindowRows

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The physical repair dispatch emits consecutive blocks in
indexed owner order. A retained child precedes every appended candidate
of its owner. Rows outside the window only lose entries. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionWindowOrder
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairRows
open OrdinaryBFSDeletionParentFrame OrdinaryBFSDeletionFirstHit OrdinaryBFSDeletionWindowRows
open OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows
variable {α : Type} [DecidableEq α]

def OwnerOrder (r : α) (s : Body α) (i fuel : Nat) (out : Result α)
    (oldRank : α → Nat) (inside : α → Prop) (u v : α) : Prop :=
  ∀ p q j k, VirtualTree.parent r out.body.tree u = some p →
    VirtualTree.parent r out.body.tree v = some q →
    i ≤ j → j < i+fuel → i ≤ k → k < i+fuel →
    s.numbering.read j = some p → s.numbering.read k = some q →
    j ≤ k ∧ (j = k → ¬ inside v → oldRank u < oldRank v)

theorem indexed_owner_order (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ p v, v ∈ scan.candidates p → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ p v, v ∈ scan.candidates p → v ≠ r ∧ p ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ p, s.numbering.read j = some p ∧ s.tree.present p = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (distinct : ∀ a b p, i ≤ a → a < b → b < i+fuel →
      s.numbering.read a = some p → s.numbering.read b ≠ some p)
    (rows : α → List α) (physical : ∀ p, ChildRow r s.tree p (rows p))
    (oldRank : α → Nat)
    (ordered : ∀ p, OwnerInWindow s i fuel p → (rows p).Pairwise (fun u v => oldRank u < oldRank v))
    (out : Result α) (returned : runWindow r level scan fuel i s = some out) :
    out.written.Pairwise (OwnerOrder r s i fuel out oldRank inside) ∧
    (∀ p, ¬ OwnerInWindow s i fuel p → ∃ row, ChildRow r out.body.tree p row ∧ row.Sublist (rows p)) := by
  induction fuel generalizing i s rows out with
  | zero =>
    simp only [runWindow,Option.some.injEq] at returned
    subst out
    exact ⟨.nil,fun p _ => ⟨rows p,physical p,List.Sublist.refl _⟩⟩
  | succ n ih =>
    obtain ⟨owner,readOwner,present⟩ := owners i (by omega) (by omega)
    obtain ⟨oldRow,appended,block,oldPhysical,ran,writes,_,numbers,blockPending,candidates,excluded⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    rw [child_row_unique r s.tree owner oldRow (rows owner) oldPhysical (physical owner)] at writes candidates
    obtain ⟨blockReady,domain⟩ := dispatch_ready r owner level scan s ready present (offered owner) block ran
    obtain ⟨current,others⟩ := dispatch_rows r owner level scan inside scope (targets owner) s ready pending
      present (offered owner) rows physical block ran
    let afterRows (p : α) := if p = owner then block.written else
      (rows p).filter (fun v => decide (VirtualTree.parent r block.body.tree v = some p))
    have afterPhysical (p : α) : ChildRow r block.body.tree p (afterRows p) := by
      by_cases same : p = owner
      · subst p
        simpa only [afterRows,ite_true] using current
      · simpa only [afterRows,ite_eq_right same] using others p same
    have afterSublist (p : α) (different : p ≠ owner) : (afterRows p).Sublist (rows p) := by
      simpa only [afterRows,ite_eq_right different] using
        (List.filter_sublist : ((rows p).filter
          (fun v => decide (VirtualTree.parent r block.body.tree v = some p))).Sublist (rows p))
    have frame := dispatch_parent_frame r owner level scan inside scope s ready pending
      present (offered owner) block ran
    have readBack (j : Nat) (hj : j < i+1+n) : block.body.numbering.read j = s.numbering.read j := by
      rw [numbers,emit_protects s.numbering block.written j (by omega)]
    have nextOwners (j : Nat) (lo : i+1 ≤ j) (hi : j < i+1+n) :
        ∃ p, block.body.numbering.read j = some p ∧ block.body.tree.present p = true := by
      rw [readBack j hi,domain]
      exact owners j (by omega) (by omega)
    have nextOffered (p v : α) (mem : v ∈ scan.candidates p) :
        v ≠ r ∧ p ≠ v ∧ block.body.tree.present v = true := by
      rw [domain]
      exact offered p v mem
    have nextRoom : i+1+n ≤ block.body.numbering.next := by
      rw [numbers,emit_cursor]
      omega
    have nextDistinct (a b : Nat) (p : α) (lo : i+1 ≤ a) (lt : a < b) (hi : b < i+1+n) :
        block.body.numbering.read a = some p → block.body.numbering.read b ≠ some p := by
      rw [readBack a (by omega),readBack b hi]
      exact distinct a b p (by omega) lt (by omega)
    have nextWindow (p : α) (mem : OwnerInWindow block.body (i+1) n p) :
        OwnerInWindow s i (n+1) p ∧ p ≠ owner := by
      obtain ⟨j,lo,hi,read⟩ := mem
      have atJ := (readBack j hi).symm.trans read
      refine ⟨⟨j,by omega,by omega,atJ⟩,?_⟩
      intro same
      subst p
      exact distinct i j owner (by omega) (by omega) (by omega) readOwner atJ
    have nextOrdered (p : α) (mem : OwnerInWindow block.body (i+1) n p) :
        (afterRows p).Pairwise (fun u v => oldRank u < oldRank v) :=
      (ordered p (nextWindow p mem).1).sublist (afterSublist p (nextWindow p mem).2)
    cases computed : runWindow r level scan n (i+1) block.body with
    | none => simp [runWindow,readOwner,ran,computed] at returned
    | some tail =>
      have eq : ⟨tail.body,block.written ++ tail.written⟩ = out := by
        simpa [runWindow,readOwner,ran,computed] using returned
      subst out
      obtain ⟨laterOrder,retains⟩ := ih (i+1) block.body blockReady blockPending nextOffered nextOwners
        nextRoom nextDistinct afterRows afterPhysical nextOrdered tail computed
      have tailHit (v : α) := run_window_first_hit r level scan inside scope targets n (i+1) block.body
        blockReady blockPending nextOffered nextOwners nextRoom tail computed v
      have headParent (v : α) (mem : v ∈ block.written) :
          VirtualTree.parent r tail.body.tree v = some owner := by
        have locked : block.body.excluded v = true ∨ ¬ inside v := by
          by_cases affected : inside v
          · exact .inl ((excluded v).2 (.inr ⟨mem,affected⟩))
          · exact .inr affected
        exact ((tailHit v).1 locked).trans ((frame v).trans (ite_eq_left mem))
      have tailNotOwner (v : α) (mem : v ∈ tail.written) :
          VirtualTree.parent r tail.body.tree v ≠ some owner := by
        intro made
        obtain ⟨j,p,lo,hi,read,_,parent,_⟩ := (tailHit v).2 mem
        have diff := (nextWindow p ⟨j,lo,hi,read⟩).2
        exact diff (Option.some.inj (parent.symm.trans made))
      have headIndex (v : α) (mem : v ∈ block.written) (p : α) (j : Nat)
          (parent : VirtualTree.parent r tail.body.tree v = some p)
          (lo : i ≤ j) (hi : j < i+(n+1)) (read : s.numbering.read j = some p) : j = i := by
        have eq := Option.some.inj (parent.symm.trans (headParent v mem))
        subst p
        apply Classical.byContradiction
        intro diff
        exact distinct i j owner (by omega) (by omega) hi readOwner read
      have tailIndex (v : α) (mem : v ∈ tail.written) (p : α) (j : Nat)
          (parent : VirtualTree.parent r tail.body.tree v = some p)
          (lo : i ≤ j) (read : s.numbering.read j = some p) : i+1 ≤ j := by
        have ne : j ≠ i := by
          intro eq
          subst j
          have same := Option.some.inj (read.symm.trans readOwner)
          subst p
          exact tailNotOwner v mem parent
        omega
      constructor
      · change (block.written ++ tail.written).Pairwise _
        apply List.pairwise_append.mpr
        refine ⟨?_,?_,?_⟩
        · have head (u v : α) (um : u ∈ block.written) (vm : v ∈ block.written)
              (before : ¬ inside v → oldRank u < oldRank v) :
              OwnerOrder r s i (n+1) ⟨tail.body,block.written ++ tail.written⟩ oldRank inside u v := by
            intro p q j k left right lj hj lk hk a b
            have first := headIndex u um p j left lj hj a
            have second := headIndex v vm q k right lk hk b
            exact ⟨by omega,fun _ => before⟩
          have firstRows := ordered owner ⟨i,by omega,by omega,readOwner⟩
          have earliestTarget (v : α) (mem : v ∈ appended) : inside v :=
            targets owner v ((candidates v).1 mem).1
          rw [writes]
          refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
          · apply List.Pairwise.imp_of_mem _ firstRows
            intro u v um vm earlier
            exact head u v (writes.symm ▸ List.mem_append_left _ um) (writes.symm ▸ List.mem_append_left _ vm)
              (fun _ => earlier)
          · apply List.pairwise_iff_getElem.mpr
            intro a b ha hb _
            exact head _ _ (writes.symm ▸ List.mem_append_right _ (List.getElem_mem ha))
              (writes.symm ▸ List.mem_append_right _ (List.getElem_mem hb))
              (fun outside => (outside (earliestTarget _ (List.getElem_mem hb))).elim)
          · intro u um v vm
            exact head u v (writes.symm ▸ List.mem_append_left _ um) (writes.symm ▸ List.mem_append_right _ vm)
              (fun outside => (outside (earliestTarget v vm)).elim)
        · apply List.Pairwise.imp_of_mem _ laterOrder
          intro u v um vm middle p q j k a b lj hj lk hk first second
          exact middle p q j k a b (tailIndex u um p j a lj first) (by omega)
            (tailIndex v vm q k b lk second) (by omega) ((readBack j (by omega)).trans first)
            ((readBack k (by omega)).trans second)
        · intro u um v vm p q j k a b lj hj lk _ first second
          have left := headIndex u um p j a lj hj first
          have right := tailIndex v vm q k b lk second
          exact ⟨by omega,fun eq _ => by omega⟩
      · intro p untouched
        have ne : p ≠ owner := fun eq => untouched ⟨i,by omega,by omega,eq.symm ▸ readOwner⟩
        obtain ⟨row,which,sublist⟩ := retains p (fun member => untouched (nextWindow p member).1)
        exact ⟨row,which,sublist.trans (afterSublist p ne)⟩

end DynamicLexBFS.OrdinaryBFSDeletionWindowOrder
