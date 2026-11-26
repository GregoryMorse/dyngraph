module
public import OrdinaryBFSDeletionDispatchLevels
public import OrdinaryBFSDeletionWindowCoverage

@[expose] public section

set_option autoImplicit false

/-! BFS:28. A repair window writes exact stored labels for the emitted
layer and leaves all other labels alone. Pending owner labels are stable
because the emitted layer is disjoint from those owners. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionWindowLevels
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionWindowCoverage OrdinaryBFSDeletionDispatchLevels
variable {α : Type} [DecidableEq α]

theorem run_window_levels (r : α) (depth : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (out : Result α) (returned : runWindow r (depth+1) scan fuel i s = some out)
    (ownerSafe : ∀ j p, i ≤ j → j < i+fuel → s.numbering.read j = some p →
      s.tree.level p = some depth ∧ p ∉ out.written)
    (labels : ∀ v ∈ out.written, s.tree.level v = some (depth+1) ∨ (inside v ∧ s.excluded v = false))
    (q : α) :
    out.body.tree.level q = if q ∈ out.written then some (depth+1) else s.tree.level q := by
  induction fuel generalizing i s out with
  | zero =>
    simp only [runWindow,Option.some.injEq] at returned
    subst out
    simp
  | succ fuel ih =>
    obtain ⟨owner,record,present⟩ := owners i (by omega) (by omega)
    obtain ⟨_,_,block,_,execution,_,_,numbers,blockPending,_,excludes⟩ :=
      dispatch_blocks r owner (depth+1) scan inside scope (targets owner) s ready.model ready.counts pending
    obtain ⟨blockReady,domain⟩ :=
      dispatch_ready r owner (depth+1) scan s ready present (offered owner) block execution
    have members := dispatch_members r owner (depth+1) scan inside scope (targets owner) s ready pending block execution
    have readBack (j : Nat) (hj : j < i+1+fuel) : block.body.numbering.read j = s.numbering.read j := by
      rw [numbers,emit_protects s.numbering block.written j (by omega)]
    have nextOwners (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        ∃ p, block.body.numbering.read j = some p ∧ block.body.tree.present p = true := by
      rw [readBack j upper,domain]
      exact owners j (by omega) (by omega)
    have nextOffered (p w : α) (mem : w ∈ scan.candidates p) :
        w ≠ r ∧ p ≠ w ∧ block.body.tree.present w = true := by
      rw [domain]
      exact offered p w mem
    have nextRoom : i+1+fuel ≤ block.body.numbering.next := by
      rw [numbers,emit_cursor]
      omega
    cases finish : runWindow r (depth+1) scan fuel (i+1) block.body with
    | none => simp [runWindow,record,execution,finish] at returned
    | some rest =>
      have outputEq : ⟨rest.body,block.written ++ rest.written⟩ = out := by
        simpa [runWindow,record,execution,finish] using returned
      subst out
      obtain ⟨ownerLabel,notWritingOwner⟩ := ownerSafe i owner (by omega) (by omega) record
      have noLoop : VirtualTree.parent r s.tree owner ≠ some owner := fun own =>
        notWritingOwner (List.mem_append_left _ ((members owner).2 (.inl own)))
      have carried (v : α) (parent : VirtualTree.parent r s.tree v = some owner) :
          s.tree.level v = some (depth+1) ∨ (inside v ∧ s.excluded v = false) :=
        labels v (List.mem_append_left _ ((members v).2 (.inl parent)))
      have blockLabels := dispatch_levels r owner depth scan inside scope s ready pending
        present ownerLabel noLoop carried (offered owner) block execution
      have nextSafe (j : Nat) (p : α) (lo : i+1 ≤ j) (hi : j < i+1+fuel)
          (found : block.body.numbering.read j = some p) :
          block.body.tree.level p = some depth ∧ p ∉ rest.written := by
        obtain ⟨ownerDepth,notWritten⟩ := ownerSafe j p (by omega) (by omega) ((readBack j hi).symm.trans found)
        exact ⟨(blockLabels p).trans ((ite_eq_right (fun mem => notWritten (List.mem_append_left _ mem))).trans ownerDepth),
          fun mem => notWritten (List.mem_append_right _ mem)⟩
      have tailLabels (v : α) (mem : v ∈ rest.written) :
          block.body.tree.level v = some (depth+1) ∨ (inside v ∧ block.body.excluded v = false) := by
        by_cases earlier : v ∈ block.written
        · exact .inl ((blockLabels v).trans (ite_eq_left earlier))
        · rcases labels v (List.mem_append_right _ mem) with was | ⟨vi,openSlot⟩
          · exact .inl ((blockLabels v).trans ((ite_eq_right earlier).trans was))
          · refine .inr ⟨vi,?_⟩
            cases now : block.body.excluded v with
            | false => rfl
            | true =>
              rcases (excludes v).1 now with old | wrote
              · rw [openSlot] at old
                cases old
              · exact (earlier wrote.1).elim
      have restLabels := ih (i+1) block.body blockReady blockPending nextOffered nextOwners
        nextRoom rest finish nextSafe tailLabels
      change rest.body.tree.level q =
        if q ∈ block.written ++ rest.written then some (depth+1) else s.tree.level q
      rw [restLabels,blockLabels q]
      by_cases first : q ∈ block.written <;> by_cases later : q ∈ rest.written <;> simp [first,later]

end DynamicLexBFS.OrdinaryBFSDeletionWindowLevels
