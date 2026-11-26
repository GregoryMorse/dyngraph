module
public import OrdinaryBFSOwnedLinkFrame
public import OwnedChildFamily

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Tie the support of each physical link
map to the current partial owner map. In append-before-remove the extra
occurrence accounts for just one additional address. -/
namespace DynamicLexBFS.OrdinaryBFSChildFamilyStorage
open OwnedChildLists OwnedChildOwners OwnedChildMove OrdinaryBFSOwnedLinkFrame
variable {α : Type} [DecidableEq α]

def Supported (heap : Heap α) (parents : α → Option α) : Prop :=
  ∀ p v, parents v ≠ some p → heap.next (member p v) = member p v ∧ heap.prev (member p v) = member p v

omit [DecidableEq α] in
theorem supported_iff_rows (heap : Heap α) (rows : α → List α) (parents : α → Option α)
    (owners : Owners rows parents) : Supported heap parents ↔ MemberSupport heap rows := by
  constructor
  · intro s p v absent
    exact s p v (fun eq => absent ((owners p v).mpr eq))
  · intro s p v absent
    exact s p v (fun hit => absent ((owners p v).mp hit))

omit [DecidableEq α] in
theorem empty_supported : Supported (OwnedChildLists.empty : Heap α) (fun _ => none) :=
  fun _ _ _ => ⟨rfl,rfl⟩

theorem initialize_supported (heap : Heap α) (parents : α → Option α) (p : α)
    (before : Supported heap parents) : Supported (OwnedChildFamily.initNode heap p).1 parents := by
  intro q v absent
  have away : member q v ≠ sentinel p := by simp [member,sentinel]
  simpa only [OwnedChildFamily.initNode,IndexedLinks.initList,IndexedLinks.run,IndexedLinks.setField,
    IndexedLinks.write,ite_eq_right away] using before q v absent

theorem append_supported (heap : Heap α) (parents : α → Option α) (p v : α)
    (valid : OwnedChildFamily.Model heap parents) (before : Supported heap parents) (fresh : parents v = none) :
    Supported (append heap p v).1 (writeParent parents v (some p)) := by
  obtain ⟨rows,model,owners⟩ := valid
  exact (supported_iff_rows _ _ _ (append_owners rows parents p v owners fresh)).mpr
    (append_support heap rows p v model ((supported_iff_rows _ _ _ owners).mp before))

theorem release_supported (heap : Heap α) (parents : α → Option α) (p v : α)
    (valid : OwnedChildFamily.Model heap parents) (before : Supported heap parents) (owned : parents v = some p) :
    Supported (OwnedChildRelease.remove heap p v).1 (writeParent parents v none) := by
  obtain ⟨rows,model,owners⟩ := valid
  obtain ⟨pre,post,decomposed⟩ := List.mem_iff_append.mp ((owners p v).mpr owned)
  exact (supported_iff_rows _ _ _ (remove_owners rows parents p v pre post owners decomposed (row_nodup heap rows model p))).mpr
    (release_support heap rows p v pre post model decomposed ((supported_iff_rows _ _ _ owners).mp before))

theorem append_remove_supported (heap : Heap α) (parents : α → Option α) (source target v : α)
    (valid : OwnedChildFamily.Model heap parents) (before : Supported heap parents)
    (owned : parents v = some source) (different : source ≠ target) :
    Supported (OwnedChildMove.appendRemove heap source target v).1 (writeParent parents v (some target)) := by
  obtain ⟨rows,model,owners⟩ := valid
  obtain ⟨pre,post,decomposed⟩ := List.mem_iff_append.mp ((owners source v).mpr owned)
  have fresh : v ∉ rows target := fun found => different (Option.some.inj (owned.symm.trans ((owners target v).mp found)))
  let added := writeRow rows target (rows target ++ [v])
  have oldRow : added source = pre ++ v :: post := by simp [added,writeRow,different,decomposed]
  have support := append_support heap rows target v model ((supported_iff_rows _ _ _ owners).mp before)
  have next := (OwnedChildLists.append_correct_cost heap rows target v model fresh).1
  have after := release_support (append heap target v).1 added source v pre post next oldRow support
  exact (supported_iff_rows _ _ _ (move_owners_reversed rows parents source target v pre post owners decomposed
    (row_nodup heap rows model source) different)).mpr after

theorem remove_append_supported (heap : Heap α) (parents : α → Option α) (source target v : α)
    (valid : OwnedChildFamily.Model heap parents) (before : Supported heap parents)
    (owned : parents v = some source) :
    Supported (OwnedChildMove.removeAppend heap source target v).1 (writeParent parents v (some target)) := by
  have validCut := (OwnedChildFamily.remove_correct_cost heap parents source v valid owned).1
  have supportedCut := release_supported heap parents source v valid before owned
  have after := append_supported _ _ target v validCut supportedCut (by simp [writeParent])
  have writes : writeParent (writeParent parents v none) v (some target) = writeParent parents v (some target) := by
    funext w
    by_cases same : w = v <;> simp [writeParent,same]
  rw [writes] at after
  exact after

def addresses (parents : α → Option α) (vertices : List α) : List (Address α) :=
  vertices.map sentinel ++ vertices.map (fun v => (parents v).elim (sentinel v) (fun p => member p v))

def DefaultOutside (heap : Heap α) (allowed : List (Address α)) : Prop :=
  ∀ a, a ∉ allowed → heap.next a = a ∧ heap.prev a = a

omit [DecidableEq α] in
theorem address_count (parents : α → Option α) (vertices : List α) :
    (addresses parents vertices).length = 2*vertices.length := by
  simp [addresses]
  omega

omit [DecidableEq α] in
theorem sentinel_address (parents : α → Option α) (vertices : List α) (v : α) (inside : v ∈ vertices) :
    sentinel v ∈ addresses parents vertices :=
  List.mem_append_left _ (List.mem_map.mpr ⟨v,inside,rfl⟩)

omit [DecidableEq α] in
theorem member_address (parents : α → Option α) (vertices : List α) (p v : α)
    (inside : v ∈ vertices) (owned : parents v = some p) : member p v ∈ addresses parents vertices := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨v,inside,by simp [owned]⟩

omit [DecidableEq α] in
theorem supported_addresses (heap : Heap α) (parents : α → Option α) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (h : Supported heap parents) : DefaultOutside heap (addresses parents vertices) := by
  intro a outside
  cases a with
  | inl p => exact False.elim (outside (sentinel_address parents vertices p (allVertices p)))
  | inr pair =>
    rcases pair with ⟨p,v⟩
    exact h p v (fun owned => outside (member_address parents vertices p v (allVertices v) owned))

theorem append_extra_address (heap : Heap α) (parents : α → Option α) (target v : α)
    (valid : OwnedChildFamily.Model heap parents) (before : Supported heap parents)
    (vertices : List α) (allVertices : ∀ w, w ∈ vertices) :
    DefaultOutside (append heap target v).1 (member target v :: addresses parents vertices) := by
  obtain ⟨rows,model,owners⟩ := valid
  have after := append_support heap rows target v model ((supported_iff_rows _ _ _ owners).mp before)
  intro a outside
  cases a with
  | inl p => exact False.elim (outside (List.mem_cons_of_mem _ (sentinel_address parents vertices p (allVertices p))))
  | inr pair =>
    rcases pair with ⟨p,w⟩
    apply after p w
    intro hit
    apply outside
    have old (previous : w ∈ rows p) : member p w ∈ member target v :: addresses parents vertices :=
      List.mem_cons_of_mem _ (member_address parents vertices p w (allVertices w) ((owners p w).mp previous))
    by_cases same : p = target
    · subst p
      simp only [writeRow,ite_true,List.mem_append,List.mem_singleton] at hit
      rcases hit with previous | equal
      · exact old previous
      · subst w
        simp [member]
    · exact old (by simpa only [writeRow,ite_eq_right same] using hit)

end DynamicLexBFS.OrdinaryBFSChildFamilyStorage
