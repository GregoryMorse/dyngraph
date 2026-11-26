module
public import OrdinaryBFSLiveParent

@[expose] public section

set_option autoImplicit false

/-! BFS:22–25. The cursor guard reads the stored size of a linked row.
A relocation changes the counters at its old and new logical owners.
Counters for the real root row use the same index as the other rows. -/
namespace DynamicLexBFS.OrdinaryBFSRowCounts
open OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

def Correct (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) : Prop :=
  ∀ owner, ∃ row, ChildRow r tree owner row ∧ sizes owner = row.length

theorem row_spec (r : α) (tree : VirtualTree.State α) (valid : VirtualTree.Model r tree)
    (owner : α) (row : List α) (real : ChildRow r tree owner row) :
    row.Nodup ∧ ∀ v, v ∈ row ↔ VirtualTree.parent r tree v = some owner := by
  by_cases root : owner = r
  · subst owner
    obtain ⟨rows,rep,owned,same⟩ := (by simpa only [ChildRow,ite_true] using real :
      ∃ rs, OwnedChildLists.Model tree.roots rs ∧
        OwnedChildMove.Owners rs (VirtualTree.rootParents r tree.rootEdge) ∧ rs r = row)
    refine ⟨same ▸ OwnedChildMove.row_nodup tree.roots rows rep r,?_⟩
    intro v
    rw [←same,owned r v,VirtualTree.raw_root r tree valid v]
    cases tag : tree.rootEdge v <;> simp [VirtualTree.rootParents,tag]
  · obtain ⟨rows,rep,owned,same⟩ := (by simpa only [ChildRow,ite_eq_right root] using real :
      ∃ rs, OwnedChildLists.Model tree.children rs ∧ OwnedChildMove.Owners rs tree.parent ∧ rs owner = row)
    refine ⟨same ▸ OwnedChildMove.row_nodup tree.children rows rep owner,?_⟩
    intro v
    rw [←same,owned owner v,VirtualTree.raw_nonroot r tree v owner root]

theorem exists_row (r : α) (tree : VirtualTree.State α) (valid : VirtualTree.Model r tree) (owner : α) :
    ∃ row, ChildRow r tree owner row := by
  by_cases root : owner = r
  · subst owner
    obtain ⟨rows,rep,owned⟩ := valid.roots
    exact ⟨rows r,by simp only [ChildRow,ite_true]; exact ⟨rows,rep,owned,rfl⟩⟩
  · obtain ⟨rows,rep,owned⟩ := valid.children
    exact ⟨rows owner,by simp only [ChildRow,ite_eq_right root]; exact ⟨rows,rep,owned,rfl⟩⟩

omit [DecidableEq α] in
theorem equal_sizes (xs ys : List α) (left : xs.Nodup) (right : ys.Nodup)
    (same : ∀ v, v ∈ xs ↔ v ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (left.length_le_of_subset (fun v hv => (same v).mp hv))
    (right.length_le_of_subset (fun v hv => (same v).mpr hv))

theorem added_size (xs ys : List α) (v : α) (left : xs.Nodup) (right : ys.Nodup)
    (fresh : v ∉ xs) (added : v ∈ ys) (same : ∀ w, w ≠ v → (w ∈ xs ↔ w ∈ ys)) :
    ys.length = xs.length+1 := by
  have lengths := equal_sizes (v::xs) ys (List.nodup_cons.mpr ⟨fresh,left⟩) right (by
    intro w
    by_cases eq : w = v
    · subst w
      simp [added]
    · simpa [eq] using same w eq)
  simpa using lengths.symm

theorem correct_read (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (owner : α) (row : List α)
    (model : VirtualTree.Model r tree) (correct : Correct r tree sizes) (real : ChildRow r tree owner row) :
    sizes owner = row.length := by
  obtain ⟨previous,oldRow,count⟩ := correct owner
  obtain ⟨unique,mem⟩ := row_spec r tree model owner previous oldRow
  obtain ⟨uniqueNow,memNow⟩ := row_spec r tree model owner row real
  exact count.trans (equal_sizes previous row unique uniqueNow (fun v => (mem v).trans (memNow v).symm))

/-- Value semantics of a single keyed counter write. -/
def writeCount (sizes : α → Nat) (owner : α) (count : Nat) : α → Nat :=
  fun query => if owner = query then count else sizes query

def moveCounts (sizes : α → Nat) (previous next : Option α) : α → Nat :=
  if previous = next then sizes else
  let reduced := match previous with
    | none => sizes
    | some owner => writeCount sizes owner (sizes owner-1)
  match next with
  | none => reduced
  | some owner => writeCount reduced owner (sizes owner+1)

theorem move_at (sizes : α → Nat) (previous next : Option α) (owner : α) (changed : previous ≠ next) :
    moveCounts sizes previous next owner =
      if next = some owner then sizes owner+1
      else if previous = some owner then sizes owner-1 else sizes owner := by
  rw [moveCounts.eq_def,ite_eq_right changed]
  cases previous with
  | none =>
    cases next with
    | none => simp
    | some p => by_cases same : p = owner <;> simp [writeCount,same]
  | some p =>
    cases next with
    | none => by_cases same : p = owner <;> simp [writeCount,same]
    | some q =>
      by_cases new : q = owner
      · simp [writeCount,new]
      · by_cases old : p = owner <;> simp [writeCount,new,old]

def sizeChangeUnits (previous next : Option α) : Nat :=
  3 + if previous = next then 0 else
    (if previous.isSome then 3 else 0) + (if next.isSome then 3 else 0)

theorem size_charge (previous next : Option α) : sizeChangeUnits previous next ≤ 9 := by
  unfold sizeChangeUnits
  split
  · omega
  · split <;> split <;> omega

theorem counts_moved (r : α) (before after : VirtualTree.State α) (sizes : α → Nat) (v : α)
    (oldModel : VirtualTree.Model r before) (newModel : VirtualTree.Model r after)
    (correct : Correct r before sizes)
    (frame : ∀ w, w ≠ v → VirtualTree.parent r after w = VirtualTree.parent r before w) :
    Correct r after (moveCounts sizes (VirtualTree.parent r before v) (VirtualTree.parent r after v)) := by
  intro owner
  let prev := VirtualTree.parent r before v
  let next := VirtualTree.parent r after v
  obtain ⟨xs,oldRow,count⟩ := correct owner
  obtain ⟨ys,newRow⟩ := exists_row r after newModel owner
  obtain ⟨xUnique,inOld⟩ := row_spec r before oldModel owner xs oldRow
  obtain ⟨yUnique,inNew⟩ := row_spec r after newModel owner ys newRow
  have untouched (w : α) (ne : w ≠ v) : w ∈ xs ↔ w ∈ ys := by rw [inOld,inNew,frame w ne]
  refine ⟨ys,newRow,?_⟩
  change moveCounts sizes prev next owner = ys.length
  by_cases same : prev = next
  · have members (w : α) : w ∈ xs ↔ w ∈ ys := by
      by_cases atV : w = v
      · subst w
        rw [inOld,inNew]
        change (prev = some owner) ↔ (next = some owner)
        rw [same]
      · exact untouched w atV
    rw [moveCounts.eq_def,ite_eq_left same,count,equal_sizes xs ys xUnique yUnique members]
  · by_cases added : next = some owner
    · have didNot : prev ≠ some owner := fun found => same (found.trans added.symm)
      have length := added_size xs ys v xUnique yUnique (fun mem => didNot ((inOld v).mp mem))
        ((inNew v).mpr added) untouched
      rw [move_at sizes prev next owner same,ite_eq_left added,count,length]
    · by_cases removed : prev = some owner
      · have length := added_size ys xs v yUnique xUnique (fun mem => added ((inNew v).mp mem))
          ((inOld v).mpr removed) (fun w ne => (untouched w ne).symm)
        rw [move_at sizes prev next owner same,ite_eq_right added,ite_eq_left removed,count,length]
        omega
      · have members (w : α) : w ∈ xs ↔ w ∈ ys := by
          by_cases atV : w = v
          · subst w
            rw [inOld,inNew]
            exact iff_of_false removed added
          · exact untouched w atV
        rw [move_at sizes prev next owner same,ite_eq_right added,ite_eq_right removed,count,
          equal_sizes xs ys xUnique yUnique members]

end DynamicLexBFS.OrdinaryBFSRowCounts
