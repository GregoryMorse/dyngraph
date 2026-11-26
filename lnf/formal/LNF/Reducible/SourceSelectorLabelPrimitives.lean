module

public import LNF.Reducible.SourceOrderedTreeHierarchy

public section

/-! Actual integer decoding and minimum/filter label provenance. Numeric
    score/minimum correctness is not inferred; the literal reads remain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem deletionDecodeInts_encoded (label : N → Int) (nodes : List N) :
    deletionDecodeInts (encodeNodes label nodes) = some (nodes.map label) := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    simp only [encodeNodes] at ih
    simp [encodeNodes,deletionDecodeInts,ih]

theorem deletionMinimum_property {A : Type} {values : List A} {chosen : A}
    (order : A → A → Bool) (property : A → Prop) (before : ∀ value ∈ values, property value)
    (run : deletionMinimum order values = some chosen) : property chosen := by
  have fold : ∀ rest : List A, ∀ initial, property initial → (∀ value ∈ rest, property value) →
      property (rest.foldl (fun current candidate => if order candidate current then candidate else current) initial) := by
    intro rest
    induction rest with
    | nil => intro initial initialProperty remaining; exact initialProperty
    | cons candidate rest ih =>
      intro initial initialProperty remaining
      apply ih
      · change property (if order candidate initial then candidate else initial)
        split
        · exact remaining candidate (by simp)
        · exact initialProperty
      · intro value member
        exact remaining value (List.mem_cons_of_mem candidate member)
  cases values with
  | nil => simp [deletionMinimum] at run
  | cons initial rest =>
    have equal : rest.foldl (fun current candidate => if order candidate current then candidate else current) initial = chosen := by simpa [deletionMinimum] using run
    rw [← equal]
    exact fold rest initial (before initial (by simp)) (fun value member => before value (List.mem_cons_of_mem initial member))

theorem deletionParentScores_property {heap : Heap} {tree intervals vc : Nat} {target : Int} {trigger : Option Int}
    {parents : List Int} {scores : List (Int × Int)} (property : Int → Prop)
    (before : ∀ parent ∈ parents, property parent)
    (run : deletionParentScores heap tree intervals vc target trigger parents = some scores) : ∀ score ∈ scores, property score.2 := by
  induction parents generalizing scores with
  | nil => simp [deletionParentScores] at run; subst scores; simp
  | cons parent rest ih =>
    have tailProperty : ∀ current ∈ rest, property current := fun current member => before current (List.mem_cons_of_mem parent member)
    cases memberRead : nativeIntSetContains heap (.reference vc) parent with
    | none => simp [deletionParentScores,memberRead] at run
    | some member =>
      cases member with
      | true => exact ih tailProperty (by simpa [deletionParentScores,memberRead] using run)
      | false =>
        cases earliestRead : deletionLocalEarliest heap tree intervals target trigger parent with
        | none => simp [deletionParentScores,memberRead,earliestRead] at run
        | some earliest =>
          cases tailRead : deletionParentScores heap tree intervals vc target trigger rest with
          | none => simp [deletionParentScores,memberRead,earliestRead,tailRead] at run
          | some tail =>
            have equal : (earliest,parent) :: tail = scores := by simpa [deletionParentScores,memberRead,earliestRead,tailRead] using run
            subst scores
            intro score belongs
            rcases List.mem_cons.mp belongs with same | later
            · subst score; exact before parent (by simp)
            · exact ih tailProperty tailRead score later

theorem graphInputReads_existingObjects {before after : Heap} {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (reads : GraphInputReads before layout root successors) (frame : ExistingObjectFrame before after) : GraphInputReads after layout root successors := by
  obtain ⟨entries,order,typed⟩ := reads.dictionary
  have dictionaryFrame := frame layout.dictionary _ typed
  refine ⟨⟨entries,order,dictionaryFrame.trans typed⟩,?_,?_,reads.realChildren⟩
  · intro node nonRoot
    simpa only [readSubscript,dictionaryFrame] using reads.cellRead node nonRoot
  · intro node nonRoot
    exact (frame (layout.cell node) _ (reads.sets node nonRoot)).trans (reads.sets node nonRoot)

end LNF.Reducible.DfsD3
