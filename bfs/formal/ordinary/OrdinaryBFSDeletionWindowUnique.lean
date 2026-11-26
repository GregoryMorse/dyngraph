module
public import OrdinaryBFSDeletionParentFrame
public import OrdinaryBFSDeletionRepairWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Distinct indexed owners cannot emit an affected or carried
vertex twice. The induction also protects any earlier written prefix whose
parents lie outside the pending owner window. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionWindowUnique
open OrdinaryBFSRowCounts OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionBlocks OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionParentFrame
variable {α : Type} [DecidableEq α]

theorem run_window_unique (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (distinctOwners : ∀ a b p, i ≤ a → a < b → b < i+fuel →
      s.numbering.read a = some p → s.numbering.read b ≠ some p)
    (done : List α) (unique : done.Nodup)
    (frozen : ∀ v ∈ done, (inside v → s.excluded v = true) ∧
      ∀ j p, i ≤ j → j < i+fuel → s.numbering.read j = some p → VirtualTree.parent r s.tree v ≠ some p)
    (out : Result α) (returned : runWindow r level scan fuel i s = some out) :
    (done ++ out.written).Nodup := by
  induction fuel generalizing i s done out with
  | zero =>
    simp only [runWindow,Option.some.injEq] at returned
    subst out
    simpa using unique
  | succ fuel ih =>
    obtain ⟨owner,record,present⟩ := owners i (by omega) (by omega)
    obtain ⟨row,extra,block,physical,execution,written,blockUnique,numbers,blockPending,offers,excludes⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    obtain ⟨blockReady,domain⟩ :=
      dispatch_ready r owner level scan s ready present (offered owner) block execution
    have parentFrame := dispatch_parent_frame r owner level scan inside scope s ready pending
      present (offered owner) block execution
    have rowMember := (row_spec r s.tree ready.model owner row physical).2
    have priorDisjoint (v : α) (already : v ∈ done) : v ∉ block.written := by
      intro counted
      rw [written,List.mem_append] at counted
      rcases counted with carried | candidate
      · exact (frozen v already).2 i owner (by omega) (by omega) record ((rowMember v).1 carried)
      · have candid := (offers v).1 candidate
        have excluded := (frozen v already).1 (targets owner v candid.1)
        rw [excluded] at candid
        cases candid.2.1
    have nextUnique : (done ++ block.written).Nodup :=
      List.nodup_append.mpr ⟨unique,blockUnique,fun v before w inBlock same =>
        priorDisjoint v before (same.symm ▸ inBlock)⟩
    have readBack (j : Nat) (hj : j < i+1+fuel) : block.body.numbering.read j = s.numbering.read j := by
      rw [numbers,emit_protects s.numbering block.written j (by omega)]
    have nextOwners (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        ∃ p, block.body.numbering.read j = some p ∧ block.body.tree.present p = true := by
      rw [readBack j upper,domain]
      exact owners j (by omega) (by omega)
    have nextDistinct (a b : Nat) (p : α) (lower : i+1 ≤ a) (lt : a < b) (upper : b < i+1+fuel) :
        block.body.numbering.read a = some p → block.body.numbering.read b ≠ some p := by
      rw [readBack a (by omega),readBack b upper]
      exact distinctOwners a b p (by omega) lt (by omega)
    have nextAdmitted (p v : α) (mem : v ∈ scan.candidates p) :
        v ≠ r ∧ p ≠ v ∧ block.body.tree.present v = true := by
      rw [domain]
      exact offered p v mem
    have nextRoom : i+1+fuel ≤ block.body.numbering.next := by
      rw [numbers,emit_cursor]
      omega
    have nextFrozen (v : α) (seen : v ∈ done ++ block.written) :
        (inside v → block.body.excluded v = true) ∧
          ∀ j p, i+1 ≤ j → j < i+1+fuel → block.body.numbering.read j = some p →
            VirtualTree.parent r block.body.tree v ≠ some p := by
      rcases List.mem_append.mp seen with earlier | fresh
      · refine ⟨fun h => (excludes v).2 (.inl ((frozen v earlier).1 h)),?_⟩
        intro j p lower upper previous
        rw [parentFrame v,ite_eq_right (priorDisjoint v earlier)]
        exact (frozen v earlier).2 j p (by omega) (by omega) ((readBack j upper).symm.trans previous)
      · refine ⟨fun h => (excludes v).2 (.inr ⟨fresh,h⟩),?_⟩
        intro j p lower upper future
        rw [parentFrame v,ite_eq_left fresh]
        intro same
        have sameOwner := Option.some.inj same
        subst p
        exact distinctOwners i j owner (by omega) (by omega) (by omega) record
          ((readBack j upper).symm.trans future)
    cases finish : runWindow r level scan fuel (i+1) block.body with
    | none => simp [runWindow,record,execution,finish] at returned
    | some rest =>
      have outputEq : ⟨rest.body,block.written ++ rest.written⟩ = out := by
        simpa [runWindow,record,execution,finish] using returned
      subst out
      have checked := ih (i+1) block.body blockReady blockPending nextAdmitted nextOwners nextRoom
        nextDistinct (done ++ block.written) nextUnique nextFrozen rest finish
      simpa [List.append_assoc] using checked

end DynamicLexBFS.OrdinaryBFSDeletionWindowUnique
