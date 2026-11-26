module

public import LNF.Reducible.SourceUfLinkRestore

public section

/-! Couple arbitrary literal tuple reads/writes to capture-produced saved
    links. The actual loop supplies its current reads, not a pre-labelled
    original-values run. Saved tuple content is ordinary BEFORE data, derived
    at capture and protected by actual find/restore array frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRestoreLink_bindSaved {before after : OwnedHeap} {saved actual : UfSavedLink}
    (sameRow : actual.row = saved.row)
    (contents : before.heap saved.row = some (.array (ufSavedLinkValues saved)))
    (run : SourceUfRestoreLinkRun actual before after) : SourceUfRestoreLinkRun saved before after := by
  cases run with
  | restore itemRead parentRead rankRead parentWrite rankWrite =>
    have itemEqual : actual.item = saved.item := by
      have equal : some (Value.reference actual.item) = some (Value.reference saved.item) :=
        itemRead.symm.trans (by simp [readSubscript,sameRow,contents,ufSavedLinkValues])
      exact Value.reference.inj (Option.some.inj equal)
    have parentEqual : actual.parent = saved.parent := by
      have equal : some (Value.reference actual.parent) = some (Value.reference saved.parent) :=
        parentRead.symm.trans (by simp [readSubscript,sameRow,contents,ufSavedLinkValues])
      exact Value.reference.inj (Option.some.inj equal)
    have rankEqual : actual.rank = saved.rank := by
      have equal : some (Value.integer actual.rank) = some (Value.integer saved.rank) :=
        rankRead.symm.trans (by simp [readSubscript,sameRow,contents,ufSavedLinkValues])
      exact Value.integer.inj (Option.some.inj equal)
    exact .restore
      (by simpa only [sameRow,itemEqual] using itemRead)
      (by simpa only [sameRow,parentEqual] using parentRead)
      (by simpa only [sameRow,rankEqual] using rankRead)
      (by simpa only [itemEqual,parentEqual] using parentWrite)
      (by simpa only [itemEqual,rankEqual] using rankWrite)

inductive SourceUfRestoreValuesLoop : List Value → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfRestoreValuesLoop [] state state
  | next {value : Value} {values : List Value} {link : UfSavedLink} {before middle after : OwnedHeap}
      (reference : value = .reference link.row)
      (head : SourceUfRestoreLinkRun link before middle)
      (tail : SourceUfRestoreValuesLoop values middle after) :
      SourceUfRestoreValuesLoop (value::values) before after

theorem sourceUfRestoreLink_savedContents {before after : OwnedHeap} {written : UfSavedLink}
    {links : List UfSavedLink} (contents : UfSavedLinksContents before.heap links)
    (run : SourceUfRestoreLinkRun written before after) : UfSavedLinksContents after.heap links := by
  intro link member
  exact (sourceUfRestoreLink_arrayFrame (contents link member) run).trans (contents link member)

theorem sourceUfRestoreValuesLoop_bindSaved {before after : OwnedHeap} {links : List UfSavedLink}
    (contents : UfSavedLinksContents before.heap links)
    (run : SourceUfRestoreValuesLoop (links.map (fun link => .reference link.row)) before after) :
    SourceUfRestoreLinksLoop links before after := by
  generalize valuesEqual : links.map (fun link => Value.reference link.row) = values at run
  induction run generalizing links with
  | done =>
    cases links <;> simp at valuesEqual
    exact .done _
  | @next value values actual before middle after reference head tail ih =>
    cases links with
    | nil => simp at valuesEqual
    | cons saved rest =>
      have equal := List.cons.inj valuesEqual
      have rowEqual : actual.row = saved.row := Value.reference.inj (reference.symm.trans equal.1.symm)
      have first := sourceUfRestoreLink_bindSaved rowEqual (contents saved (by simp)) head
      have remaining : UfSavedLinksContents middle.heap rest := by
        intro link member
        exact sourceUfRestoreLink_savedContents contents head link (List.mem_cons_of_mem _ member)
      exact .next first (ih remaining equal.2)

inductive SourceUfRestoreValuesRun (list : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {values : List Value} {after : OwnedHeap}
      (iteration : before.heap list = some (.array values))
      (loop : SourceUfRestoreValuesLoop values before after) : SourceUfRestoreValuesRun list before after

theorem sourceUfRestoreValues_bindSaved {before after : OwnedHeap} {list : Nat} {links : List UfSavedLink}
    (listTyped : before.heap list = some (.array (links.map (fun link => .reference link.row))))
    (contents : UfSavedLinksContents before.heap links)
    (run : SourceUfRestoreValuesRun list before after) : SourceUfRestoreLinksRun list links before after := by
  cases run with
  | restore iteration loop =>
    have same := Object.array.inj (Option.some.inj (iteration.symm.trans listTyped))
    rw [same] at loop
    exact .restore listTyped (sourceUfRestoreValuesLoop_bindSaved contents loop)

theorem sourceUfRestoreValues_originalLinks {origin : Heap} {before after : OwnedHeap} {list : Nat} {links : List UfSavedLink}
    (capturedReads : UfCapturedLinksReads origin links)
    (listTyped : before.heap list = some (.array (links.map (fun link => .reference link.row))))
    (contents : UfSavedLinksContents before.heap links)
    (run : SourceUfRestoreValuesRun list before after) : UfCapturedLinksReads after.heap links :=
  sourceUfRestoreLinks_values capturedReads (sourceUfRestoreValues_bindSaved listTyped contents run)

-- A concrete intervening non-readonly find needs no unchanged heap premise.
theorem sourceUfCapture_find_restore_links {before captured compressed after : OwnedHeap}
    {forest list item root : Nat} {links : List UfSavedLink}
    (capture : SourceUfLinksCaptureRun forest list before links captured)
    (find : SourceOfflineDsuFindInternalRun item captured root compressed)
    (restore : SourceUfRestoreValuesRun list compressed after) : UfCapturedLinksReads after.heap links := by
  have data := sourceUfLinksCapture_contents capture
  have frame := sourceUfDsuFind_savedLinks data.1 data.2 find
  exact sourceUfRestoreValues_originalLinks (sourceUfLinksCapture_reads capture) (frame.1.trans data.1) frame.2 restore

end LNF.Reducible.DfsD3
