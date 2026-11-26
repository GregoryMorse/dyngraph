module
public import OrdinaryBFSRepairWindowCapacity
public import OrdinaryBFSRepairTreeStages

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The two actual row inputs, the two
emission lists, and the temporary copy of the first output may coexist
within one owner dispatch. Bound these alongside the saved window prefix. -/
namespace DynamicLexBFS.OrdinaryBFSRepairOwnerCapacity
open OrdinaryBFSDeletionScratch OrdinaryBFSRepairWindowCapacity
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionScan
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch
open OrdinaryBFSMeteredOwner OrdinaryBFSListCharge OrdinaryBFSDeletionArmCharge
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSParentLoop OrdinaryBFSRowCounts
open OrdinaryBFSRepairLinkStorage OrdinaryBFSVirtualTreeStorage OrdinaryBFSChildFamilyStorage
open OrdinaryBFSDeletionBlocks OrdinaryBFSDeletionRepairWindow OrdinaryBFSMeteredRepair
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSNumberingCapacity
open OrdinaryBFSRepairTreeStages
variable {α : Type} [DecidableEq α]

def bufferSize (childRow candidateRow kept offered : List α) : Nat :=
  childRow.length+candidateRow.length+kept.length+offered.length+kept.length

theorem owner_list_peak (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (table : Index α) (model : Represents table scan.candidates) (ready : TreeReady r s)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (out : (Result α × RowWork) × Nat)
    (ran : meter r owner level scan.monitor table s = some out) :
    ∃ childRow candidateRow,
      OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r s.tree owner) owner (s.sizes owner)
        (OwnedChildLists.sentinel owner) = some (childRow,childRow.length+1) ∧
      read table owner = some (candidateRow,candidateRow.length+2) ∧
      let kept := runArmCounted (childCounted r owner level scan.monitor) s childRow
      let offered := runArmCounted (offerCounted r owner level) kept.1.body candidateRow
      out.1.1.written = (mapOnto id kept.1.written offered.1.written).1 ∧
      bufferSize childRow candidateRow kept.1.written offered.1.written ≤ 5*vertices.length := by
  obtain ⟨childRow,candidateRow,firstRead,secondRead,rowCap,_⟩ :=
    owner_buffers r owner level scan s table model ready vertices allVertices out ran
  let kept := runArmCounted (childCounted r owner level scan.monitor) s childRow
  let offered := runArmCounted (offerCounted r owner level) kept.1.body candidateRow
  have countChild := run_arm_refines_cost (childCounted r owner level scan.monitor)
    (child r owner level scan.monitor) 26 (child_refines_cost r owner level scan.monitor) s childRow
  have countCandidate := run_arm_refines_cost (offerCounted r owner level)
    (offer r owner level) 69 (offer_refines_cost r owner level) kept.1.body candidateRow
  have firstCap : kept.1.written.length ≤ childRow.length := by
    have body := countChild.1
    change kept.1 = _ at body
    rw [body]
    exact arm_emissions_le _ _ _
  have secondCap : offered.1.written.length ≤ candidateRow.length := by
    have body := countCandidate.1
    change offered.1 = _ at body
    rw [body]
    exact arm_emissions_le _ _ _
  obtain ⟨physical,linked,size⟩ := ready.counts owner
  have actual := read_row r s.tree owner s.sizes physical linked size
  have matched := read_links_refines (childHeap r s.tree owner) owner (s.sizes owner)
    (OwnedChildLists.sentinel owner)
  change _ = (readRow r s.tree s.sizes owner).map _ at matched
  rw [firstRead,actual,size] at matched
  have sameRow : childRow = physical := congrArg Prod.fst (Option.some.inj matched)
  have separate : childRow.length ≤ vertices.length := by
    rw [sameRow]
    exact (row_spec r s.tree ready.model owner physical linked).1.length_le_of_subset
      (fun v _ => allVertices v)
  refine ⟨childRow,candidateRow,firstRead,secondRead,?_,?_⟩
  · simp only [meter,firstRead,secondRead] at ran
    rw [←Option.some.inj ran]
  · change bufferSize childRow candidateRow kept.1.written offered.1.written ≤ 5*vertices.length
    unfold bufferSize
    omega

def OwnerPeak (r owner : α) (level : Nat) (scan : Scan α) (table : Index α)
    (n saved : Nat) (s : Body α) (block : (Result α × RowWork) × Nat) : Prop :=
  ∃ (childKeys rootKeys : List (OwnedChildLists.Address α)) (childRow candidateRow : List α),
    DefaultOutside s.tree.children childKeys ∧ DefaultOutside s.tree.roots rootKeys ∧
    OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r s.tree owner) owner (s.sizes owner)
      (OwnedChildLists.sentinel owner) = some (childRow,childRow.length+1) ∧
    read table owner = some (candidateRow,candidateRow.length+2) ∧
    let kept := runArmCounted (childCounted r owner level scan.monitor) s childRow
    let offered := runArmCounted (offerCounted r owner level) kept.1.body candidateRow
    block.1.1.written = (mapOnto id kept.1.written offered.1.written).1 ∧
    childKeys.length+rootKeys.length+s.numbering.indexSize+s.numbering.readSize+
      saved+bufferSize childRow candidateRow kept.1.written offered.1.written ≤ 12*n ∧
    OwnerTreeStages r owner level scan s table n

/-- At each call to the owner dispatch, coexistence includes the linked
tree at entry, both numbering tables, the retained outputs of earlier
owners, and the real scratch row and output buffers of this owner. -/
inductive OwnerWindows (r : α) (level : Nat) (scan : Scan α) (table : Index α) (n : Nat) :
    Nat → Nat → Nat → Body α → Prop where
  | stop {saved cursor s} : OwnerWindows r level scan table n saved 0 cursor s
  | visit {saved fuel cursor s owner block tail}
      (selected : s.numbering.read cursor = some owner)
      (ran : meter r owner level scan.monitor table s = some block)
      (recurred : windowMetered r level scan.monitor table fuel (cursor+1) block.1.1.body = some tail)
      (peak : OwnerPeak r owner level scan table n saved s block)
      (later : OwnerWindows r level scan table n (saved+block.1.1.written.length) fuel (cursor+1) block.1.1.body) :
      OwnerWindows r level scan table n saved (fuel+1) cursor s

theorem actual_owner_peak (E : α → α → Bool) (r owner : α) (old : State α) (valid : Valid E r old)
    (level : Nat) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (saved write : Nat) (s : Body α) (done : List α)
    (ready : TreeReady r s) (sparse : TreeSupport r s.tree)
    (numbered : Prefix (fromState old write) s.numbering done) (retained : saved ≤ vertices.length)
    (present : s.tree.present owner = true)
    (eligible : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (block : (Result α × RowWork) × Nat) (ran : meter r owner level scan.monitor table s = some block)
    (endFits : NumberedFits vertices.length block.1.1.body) :
    OwnerPeak r owner level scan table vertices.length saved s block := by
  obtain ⟨childKeys,rootKeys,childSupport,rootSupport,treeCount⟩ := tree_address_bound r s.tree vertices all sparse
  obtain ⟨childRow,candidateRow,childRead,candidateRead,written,buffer⟩ :=
    owner_list_peak r owner level scan s table model ready vertices all block ran
  obtain ⟨forward,reverse,_⟩ := prefix_capacity E r old valid write s.numbering done vertices numbered all
  exact ⟨childKeys,rootKeys,childRow,candidateRow,childSupport,rootSupport,childRead,candidateRead,written,by omega,
    metered_owner_tree_stages r owner level scan s table model ready sparse present eligible vertices all block ran endFits⟩

theorem window_owners (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (level : Nat) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (inside : α → Prop) (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (write saved fuel i : Nat) (s : Body α) (done : List α)
    (ready : TreeReady r s) (pending : Pending scan s) (sparse : TreeSupport r s.tree)
    (numbered : Prefix (fromState old write) s.numbering done)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next) (out : (Result α × RowWork) × Nat)
    (executed : windowMetered r level scan.monitor table fuel i s = some out)
    (unique : (done ++ out.1.1.written).Nodup) (within : saved+out.1.1.written.length ≤ vertices.length) :
    OwnerWindows r level scan table vertices.length saved fuel i s ∧ TreeSupport r out.1.1.body.tree := by
  induction fuel generalizing i s done saved out with
  | zero =>
    cases executed
    exact ⟨.stop,sparse⟩
  | succ fuel ih =>
    obtain ⟨owner,record,present⟩ := owners i (by omega) (by omega)
    obtain ⟨_,_,plain,_,runs,_,_,numbers,checked,_⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    cases metered : meter r owner level scan.monitor table s with
    | none => simp [windowMetered,record,metered] at executed
    | some block =>
      have refines := (owner_meter_refines r owner level scan table s model).1
      rw [metered,dispatch_refines r owner level scan table s model,runs] at refines
      have same : block.1.1 = plain := congrArg Prod.fst (Option.some.inj refines)
      have nextNumber : block.1.1.body.numbering = emit s.numbering block.1.1.written := by
        rw [same]
        exact numbers
      obtain ⟨nextReady,domain⟩ :=
        dispatch_ready r owner level scan s ready present (offered owner) plain runs
      have nextSupport := dispatch_supported r owner level scan s ready present (offered owner) sparse plain runs
      have nextOwners (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
          ∃ p, block.1.1.body.numbering.read j = some p ∧ block.1.1.body.tree.present p = true := by
        obtain ⟨p,read,present⟩ := owners j (by omega) (by omega)
        rw [nextNumber,emit_protects s.numbering block.1.1.written j (by omega),same,domain]
        exact ⟨p,read,present⟩
      have nextOffers (p v : α) (mem : v ∈ scan.candidates p) :
          v ≠ r ∧ p ≠ v ∧ block.1.1.body.tree.present v = true := by
        rw [same,domain]
        exact offered p v mem
      have room : i+1+fuel ≤ block.1.1.body.numbering.next := by rw [nextNumber,emit_cursor]; omega
      cases tail : windowMetered r level scan.monitor table fuel (i+1) block.1.1.body with
      | none => simp [windowMetered,record,metered,tail] at executed
      | some result =>
        have shape : ((⟨result.1.1.body,block.1.1.written ++ result.1.1.written⟩,
              block.1.2.add result.1.2),
            block.2+result.2+(5*block.1.1.written.length+1)+8*block.1.2.reads+16) = out := by
          simpa [windowMetered,record,metered,tail,mapped_onto] using executed
        rw [←shape] at unique within ⊢
        change (done ++ (block.1.1.written ++ result.1.1.written)).Nodup at unique
        rw [←List.append_assoc] at unique
        change saved+(block.1.1.written ++ result.1.1.written).length ≤ vertices.length at within
        rw [List.length_append] at within
        have contributes := (List.nodup_append.mp unique).1
        have nextPrefix : Prefix (fromState old write) block.1.1.body.numbering (done ++ block.1.1.written) := by
          rw [nextNumber]
          exact emit_prefix _ _ _ _ numbered contributes
        have caps := prefix_capacity E r old valid write block.1.1.body.numbering (done ++ block.1.1.written)
          vertices nextPrefix all
        have endFits : NumberedFits vertices.length block.1.1.body := ⟨caps.1,caps.2.1⟩
        have here := actual_owner_peak E r owner old valid level scan table model vertices all saved write s done
          ready sparse numbered (by omega) present (offered owner) block metered endFits
        obtain ⟨rest,kept⟩ := ih (saved+block.1.1.written.length) (i+1) block.1.1.body
          (done ++ block.1.1.written) (by simpa only [same] using nextReady)
          (by simpa only [same] using checked) (by simpa only [same] using nextSupport)
          nextPrefix nextOffers nextOwners room result tail unique (by omega)
        exact ⟨.visit record metered tail here rest,kept⟩

end DynamicLexBFS.OrdinaryBFSRepairOwnerCapacity
