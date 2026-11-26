module

public import LNF.Reducible.SourceUfLinkCapture

public section

/-! Literal saved-item parent/rank restoration, for arbitrary normal finite
    loops and arbitrary current probe values. Repeated aliases are permitted:
    capture-derived consistency makes repeated writes agree. No AFTER item,
    original-link result or unchanged-probe premise is accepted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def UfSavedLinksConsistent (links : List UfSavedLink) : Prop :=
  ∀ first, first ∈ links → ∀ second, second ∈ links → first.item = second.item →
    first.parent = second.parent ∧ first.rank = second.rank

theorem ufCapturedLinks_consistent {heap : Heap} {links : List UfSavedLink}
    (reads : UfCapturedLinksReads heap links) : UfSavedLinksConsistent links := by
  intro first firstMember second secondMember same
  have a := reads first firstMember
  have b := reads second secondMember
  rw [same] at a
  exact ⟨Option.some.inj (a.1.symm.trans b.1),Option.some.inj (a.2.symm.trans b.2)⟩

theorem ufAttributeAssign_read {before after : OwnedHeap} {item : Nat} {name : String} {value : Value}
    (run : ownedTreeAttributeAssign before item name value = some after) :
    ∀ current, readAttribute after.heap (.reference item) current =
      if current = name then some value else readAttribute before.heap (.reference item) current := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap item <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  intro current
  simpa [readAttribute,typed] using treeAttributeAssign_read typed (ownedTreeAttributeAssign_heapRun run) (current := current)

theorem ufAttributeAssign_other {before after : OwnedHeap} {item address : Nat} {name : String} {value : Value}
    (different : address ≠ item)
    (run : ownedTreeAttributeAssign before item name value = some after) : after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap item <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  exact treeAttributeAssign_other typed (ownedTreeAttributeAssign_heapRun run) different

theorem ufAttributeAssign_arrayFrame {before after : OwnedHeap} {item address : Nat} {name : String}
    {value : Value} {values : List Value} (typed : before.heap address = some (.array values))
    (run : ownedTreeAttributeAssign before item name value = some after) : after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap item <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ item := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

inductive SourceUfRestoreLinkRun (link : UfSavedLink) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {parented after : OwnedHeap}
      (itemRead : readSubscript before.heap (.reference link.row) (.integer 0) = some (.reference link.item))
      (parentRead : readSubscript before.heap (.reference link.row) (.integer 1) = some (.reference link.parent))
      (rankRead : readSubscript before.heap (.reference link.row) (.integer 2) = some (.integer link.rank))
      (parentWrite : ownedTreeAttributeAssign before link.item "parent" (.reference link.parent) = some parented)
      (rankWrite : ownedTreeAttributeAssign parented link.item "rank" (.integer link.rank) = some after) :
      SourceUfRestoreLinkRun link before after

theorem sourceUfRestoreLink_values {before after : OwnedHeap} {link : UfSavedLink}
    (run : SourceUfRestoreLinkRun link before after) :
    sourceOfflineDsuParent after.heap link.item = some link.parent ∧
      sourceOfflineDsuRank after.heap link.item = some link.rank := by
  cases run with
  | restore itemRead parentRead rankRead parentWrite rankWrite =>
    have parent := ufAttributeAssign_read parentWrite "parent"
    have retained := ufAttributeAssign_read rankWrite "parent"
    have rank := ufAttributeAssign_read rankWrite "rank"
    simp [sourceOfflineDsuParent,sourceOfflineDsuRank,parent,retained,rank]

theorem sourceUfRestoreLink_other {before after : OwnedHeap} {link : UfSavedLink} {address : Nat}
    (different : address ≠ link.item) (run : SourceUfRestoreLinkRun link before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore itemRead parentRead rankRead parentWrite rankWrite =>
    exact (ufAttributeAssign_other different rankWrite).trans (ufAttributeAssign_other different parentWrite)

theorem sourceUfRestoreLink_arrayFrame {before after : OwnedHeap} {link : UfSavedLink}
    {address : Nat} {values : List Value} (typed : before.heap address = some (.array values))
    (run : SourceUfRestoreLinkRun link before after) : after.heap address = before.heap address := by
  cases run with
  | restore itemRead parentRead rankRead parentWrite rankWrite =>
    have first := ufAttributeAssign_arrayFrame typed parentWrite
    exact (ufAttributeAssign_arrayFrame (first.trans typed) rankWrite).trans first

inductive SourceUfRestoreLinksLoop : List UfSavedLink → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfRestoreLinksLoop [] state state
  | next {link : UfSavedLink} {links : List UfSavedLink} {before middle after : OwnedHeap}
      (head : SourceUfRestoreLinkRun link before middle)
      (tail : SourceUfRestoreLinksLoop links middle after) :
      SourceUfRestoreLinksLoop (link::links) before after

theorem sourceUfRestoreLinksLoop_other {before after : OwnedHeap} {links : List UfSavedLink} {address : Nat}
    (different : ∀ link, link ∈ links → address ≠ link.item)
    (run : SourceUfRestoreLinksLoop links before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next head tail ih =>
    exact (ih (fun link member => different link (List.mem_cons_of_mem _ member))).trans
      (sourceUfRestoreLink_other (different _ (by simp)) head)

theorem sourceUfRestoreLinksLoop_arrayFrame {before after : OwnedHeap} {links : List UfSavedLink}
    {address : Nat} {values : List Value} (typed : before.heap address = some (.array values))
    (run : SourceUfRestoreLinksLoop links before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next head tail ih =>
    have first := sourceUfRestoreLink_arrayFrame typed head
    exact (ih (first.trans typed)).trans first

theorem sourceUfRestoreLinksLoop_values {before after : OwnedHeap} {links : List UfSavedLink}
    (consistent : UfSavedLinksConsistent links)
    (run : SourceUfRestoreLinksLoop links before after) : UfCapturedLinksReads after.heap links := by
  classical
  induction run with
  | done => intro link member; cases member
  | @next first rest before middle after head tail ih =>
    have restConsistent : UfSavedLinksConsistent rest := by
      intro a ma b mb same
      exact consistent a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb) same
    have restResult := ih restConsistent
    intro link member
    rcases List.mem_cons.mp member with same | member
    · subst link
      by_cases duplicate : ∃ other, other ∈ rest ∧ other.item = first.item
      · obtain ⟨other,member,same⟩ := duplicate
        have result := restResult other member
        have values := consistent other (List.mem_cons_of_mem _ member) first (by simp) same
        simpa [same,values.1,values.2] using result
      · have different : ∀ other, other ∈ rest → first.item ≠ other.item := by
          intro other member same
          exact duplicate ⟨other,member,same.symm⟩
        have frame := sourceUfRestoreLinksLoop_other different tail
        have result := sourceUfRestoreLink_values head
        simpa only [sourceOfflineDsuParent,sourceOfflineDsuRank,readAttribute,frame] using result
    · exact restResult link member

inductive SourceUfRestoreLinksRun (list : Nat) (links : List UfSavedLink) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {after : OwnedHeap}
      (iteration : before.heap list = some (.array (links.map (fun link => .reference link.row))))
      (loop : SourceUfRestoreLinksLoop links before after) : SourceUfRestoreLinksRun list links before after

theorem sourceUfRestoreLinks_values {origin : Heap} {before after : OwnedHeap} {list : Nat} {links : List UfSavedLink}
    (capture : UfCapturedLinksReads origin links)
    (run : SourceUfRestoreLinksRun list links before after) : UfCapturedLinksReads after.heap links := by
  cases run with
  | restore iteration loop => exact sourceUfRestoreLinksLoop_values (ufCapturedLinks_consistent capture) loop

theorem sourceUfCapture_thenRestore_links {before captured probe after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    (capture : SourceUfLinksCaptureRun forest list before links captured)
    (restore : SourceUfRestoreLinksRun list links probe after) :
    UfCapturedLinksReads after.heap links :=
  sourceUfRestoreLinks_values (sourceUfLinksCapture_reads capture) restore

-- Saved arrays survive actual old-forest find compression; find is not readonly.
theorem sourceUfDsuCompression_arrayFrame {before after : OwnedHeap} {root item address : Nat}
    {values : List Value} (typed : before.heap address = some (.array values))
    (run : SourceOfflineDsuCompressionRun root item before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next read guard assignmentRead write tail ih =>
    have first := ufAttributeAssign_arrayFrame typed write
    exact (ih (first.trans typed)).trans first

theorem sourceUfDsuFindInternal_arrayFrame {before after : OwnedHeap} {item root address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceOfflineDsuFindInternalRun item before root after) : after.heap address = before.heap address := by
  cases run with
  | find walk compression => exact sourceUfDsuCompression_arrayFrame typed compression

theorem sourceUfDsuFind_savedLinks {before after : OwnedHeap} {item root list : Nat} {links : List UfSavedLink}
    (listTyped : before.heap list = some (.array (links.map (fun link => .reference link.row))))
    (contents : UfSavedLinksContents before.heap links)
    (run : SourceOfflineDsuFindInternalRun item before root after) :
    after.heap list = before.heap list ∧ UfSavedLinksContents after.heap links := by
  refine ⟨sourceUfDsuFindInternal_arrayFrame listTyped run,?_⟩
  intro link member
  exact (sourceUfDsuFindInternal_arrayFrame (contents link member) run).trans (contents link member)

end LNF.Reducible.DfsD3
