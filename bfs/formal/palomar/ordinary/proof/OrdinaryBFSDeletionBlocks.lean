module
public import OrdinaryBFSDeletionDispatch

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The child and candidate arms have disjoint emissions.
The scanned subtree partition forces each affected carried child to be
excluded before its candidate entry is tested. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionBlocks
open OrdinaryBFSNumberingSweep OrdinaryBFSParentLoop OrdinaryBFSRowCounts OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
variable {α : Type} [DecidableEq α]

theorem selected_pending (scan : Scan α) (s out : Body α) (v : α) (h : Pending scan s)
    (fields : (out.excluded,out.unreachable) = (mark s.excluded v,clear s.unreachable v)) :
    Pending scan out := by
  have left : out.excluded = (selectVertex s v).excluded := congrArg Prod.fst fields
  have right : out.unreachable = (selectVertex s v).unreachable := congrArg Prod.snd fields
  intro q
  rw [left,right]
  exact select_pending scan s v h q

theorem child_can_write (r owner : α) (level : Nat) (scan : Scan α) (s : Body α) (v : α)
    (parent : VirtualTree.parent r s.tree v = some owner) :
    ∃ out, child r owner level scan.monitor s v = some out := by
  by_cases flagged : (s.unreachable v || scan.monitor v) = true
  · simp only [child,ite_eq_left flagged,ite_eq_left parent]
    exact ⟨_,rfl⟩
  · simp only [child,ite_eq_right flagged]
    exact ⟨_,rfl⟩

omit [DecidableEq α] in
theorem active_of_unwritten (scan : Scan α) (s : Body α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (pending : Pending scan s) (v : α) (member : inside v) (fresh : s.excluded v = false) :
    (s.unreachable v || scan.monitor v) = true := by
  rcases (scope v).1 member with monitor | original
  · simp [monitor]
  · simp [pending v,original,fresh]

theorem child_flags (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (s out : Body α) (v : α) (pending : Pending scan s)
    (parent : VirtualTree.parent r s.tree v = some owner)
    (taken : child r owner level scan.monitor s v = some out) :
    Pending scan out ∧
      ∀ q, out.excluded q = true ↔ s.excluded q = true ∨ (q = v ∧ inside q) := by
  by_cases active : (s.unreachable v || scan.monitor v) = true
  · simp only [child,ite_eq_left active,ite_eq_left parent,Option.some.injEq] at taken
    subst out
    refine ⟨select_pending scan s v pending,?_⟩
    have affected : inside v := (scope v).2 (by
      by_cases watched : scan.monitor v = true
      · exact .inl watched
      · have off : scan.monitor v = false := by cases hm : scan.monitor v <;> simp_all
        have flagged : s.unreachable v = true := by simpa [off] using active
        rw [pending v] at flagged
        cases original : scan.unreachable v with
        | false => simp [original] at flagged
        | true => exact .inr rfl)
    intro q
    change mark s.excluded v q = true ↔ _
    rw [mark_true]
    by_cases same : q = v
    · simp [same,affected]
    · simp [same]
  · simp only [child,ite_eq_right active,Option.some.injEq] at taken
    subst out
    refine ⟨pending,?_⟩
    intro q
    change s.excluded q = true ↔ _
    refine ⟨Or.inl,fun result => ?_⟩
    rcases result with previous | ⟨same,affected⟩
    · exact previous
    · subst q
      cases h : s.excluded v with
      | false => exact (active (active_of_unwritten scan s inside scope pending v affected h)).elim
      | true => rfl

structure Carried (r : α) (scan : Scan α) (inside : α → Prop)
    (s : Body α) (xs : List α) (out : Result α) : Prop where
  written : out.written = xs
  parents : VirtualTree.parent r out.body.tree = VirtualTree.parent r s.tree
  pending : Pending scan out.body
  excluded : ∀ v, out.body.excluded v = true ↔ s.excluded v = true ∨ (v ∈ xs ∧ inside v)

theorem child_arm (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (s : Body α) (row : List α) (pending : Pending scan s)
    (parents : ∀ v ∈ row, VirtualTree.parent r s.tree v = some owner) :
    Carried r scan inside s row (runArm (child r owner level scan.monitor) s row) := by
  induction row generalizing s with
  | nil =>
    exact ⟨rfl,rfl,pending,fun _ => by simp [runArm]⟩
  | cons v rest ih =>
    have ownerOfV := parents v (by simp)
    obtain ⟨first,emitted⟩ := child_can_write r owner level scan s v ownerOfV
    have parentFrame := (child_out r owner level scan.monitor s first v emitted).1
    obtain ⟨firstPending,firstFlags⟩ :=
      child_flags r owner level scan inside scope s first v pending ownerOfV emitted
    have others (q : α) (mem : q ∈ rest) : VirtualTree.parent r first.tree q = some owner := by
      rw [parentFrame]
      exact parents q (List.mem_cons_of_mem v mem)
    obtain ⟨written,kept,pendingOut,flagsOut⟩ := ih first firstPending others
    simp only [runArm,emitted]
    refine ⟨congrArg (v :: ·) written,kept.trans parentFrame,pendingOut,?_⟩
    intro q
    change (runArm (child r owner level scan.monitor) first rest).body.excluded q = true ↔ _
    rw [flagsOut,firstFlags,List.mem_cons]
    constructor
    · rintro ((before | ⟨here,within⟩) | ⟨later,within⟩)
      · exact .inl before
      · exact .inr ⟨.inl here,within⟩
      · exact .inr ⟨.inr later,within⟩
    · rintro (before | ⟨here | later,within⟩)
      · exact .inl (.inl before)
      · exact .inl (.inr ⟨here,within⟩)
      · exact .inr ⟨later,within⟩

structure Offered (scan : Scan α) (s : Body α) (row : List α) (out : Result α) : Prop where
  unique : out.written.Nodup
  members : ∀ v, v ∈ out.written ↔ v ∈ row ∧ s.excluded v = false
  pending : Pending scan out.body
  excluded : ∀ v, out.body.excluded v = true ↔ s.excluded v = true ∨ v ∈ out.written

theorem offer_arm (r owner : α) (level : Nat) (scan : Scan α) (s : Body α) (row : List α)
    (pending : Pending scan s) : Offered scan s row (runArm (offer r owner level) s row) := by
  induction row generalizing s with
  | nil =>
    exact ⟨by simp [runArm],fun _ => by simp [runArm],pending,fun _ => by simp [runArm]⟩
  | cons v rest ih =>
    cases taken : offer r owner level s v with
    | none =>
      have rejected := (offer_skipped r owner level s v).1 taken
      obtain ⟨unique,members,still,marked⟩ := ih s pending
      simp only [runArm,taken]
      refine ⟨unique,?_,still,marked⟩
      intro q
      rw [members,List.mem_cons]
      by_cases same : q = v
      · simp [same,rejected]
      · simp [same]
    | some first =>
      obtain ⟨available,_,flags⟩ := offer_out r owner level s first v taken
      have selection : first.excluded = mark s.excluded v := congrArg Prod.fst flags
      obtain ⟨unique,members,still,marked⟩ := ih first (selected_pending scan s first v pending flags)
      simp only [runArm,taken]
      refine ⟨List.nodup_cons.mpr ⟨?_,unique⟩,?_,still,?_⟩
      · intro repeated
        have fresh := ((members v).1 repeated).2
        simp [selection,mark] at fresh
      · intro q
        change q ∈ v :: (runArm (offer r owner level) first rest).written ↔ _
        rw [List.mem_cons,members,List.mem_cons,selection]
        by_cases same : q = v
        · simp [same,available]
        · simp [same,mark]
      · intro q
        change (runArm (offer r owner level) first rest).body.excluded q = true ↔ _
        rw [marked,selection,mark_true,List.mem_cons]
        simp [or_assoc]

theorem dispatch_blocks (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (targets : ∀ v ∈ scan.candidates owner, inside v)
    (s : Body α) (model : VirtualTree.Model r s.tree) (counts : Correct r s.tree s.sizes)
    (pending : Pending scan s) :
    ∃ row extra out, ChildRow r s.tree owner row ∧
      dispatch r owner level scan s = some out ∧ out.written = row ++ extra ∧
      out.written.Nodup ∧ out.body.numbering = emit s.numbering out.written ∧
      Pending scan out.body ∧
      (∀ v, v ∈ extra ↔ v ∈ scan.candidates owner ∧ s.excluded v = false ∧ v ∉ row) ∧
      (∀ v, out.body.excluded v = true ↔ s.excluded v = true ∨ (v ∈ out.written ∧ inside v)) := by
  obtain ⟨row,rowPhysical,storedCount⟩ := counts owner
  have rowRead := read_row r s.tree owner s.sizes row rowPhysical storedCount
  obtain ⟨unique,rows⟩ := row_spec r s.tree model owner row rowPhysical
  let kept := runArm (child r owner level scan.monitor) s row
  let added := runArm (offer r owner level) kept.body (scan.candidates owner)
  have carries := child_arm r owner level scan inside scope s row pending (fun v mem => (rows v).1 mem)
  have offers := offer_arm r owner level scan kept.body (scan.candidates owner) carries.pending
  have membership (v : α) : v ∈ added.written ↔
      v ∈ scan.candidates owner ∧ s.excluded v = false ∧ v ∉ row := by
    change v ∈ (runArm (offer r owner level) kept.body (scan.candidates owner)).written ↔ _
    rw [offers.members]
    constructor
    · rintro ⟨listed,available⟩
      have neither : ¬ (s.excluded v = true ∨ (v ∈ row ∧ inside v)) := by
        intro already
        have marked := (carries.excluded v).2 already
        rw [available] at marked
        cases marked
      have before : s.excluded v = false := by
        cases b : s.excluded v with
        | false => rfl
        | true => exact (neither (.inl b)).elim
      exact ⟨listed,before,fun inRow => neither (.inr ⟨inRow,targets v listed⟩)⟩
    · rintro ⟨listed,before,notCarried⟩
      refine ⟨listed,?_⟩
      cases now : kept.body.excluded v with
      | false => rfl
      | true =>
        rcases (carries.excluded v).1 now with was | ⟨inRow,_⟩
        · rw [before] at was
          cases was
        · exact (notCarried inRow).elim
  have childNumbers := arm_numbers (child r owner level scan.monitor)
    (fun q v out taken => (child_out r owner level scan.monitor q out v taken).2.1) s row
  have candidateNumbers := arm_numbers (offer r owner level)
    (fun q v out taken => (offer_out r owner level q out v taken).2.1) kept.body (scan.candidates owner)
  let result : Result α := ⟨added.body,kept.written ++ added.written⟩
  have writtenEq : result.written = row ++ added.written := by
    change kept.written ++ added.written = _
    rw [carries.written]
  refine ⟨row,added.written,result,rowPhysical,?_,writtenEq,?_,?_,offers.pending,membership,?_⟩
  · simp [dispatch,rowRead,result,kept,added]
  · rw [writtenEq]
    refine List.nodup_append.mpr ⟨unique,offers.unique,?_⟩
    intro v carried w offered eq
    subst w
    exact ((membership v).1 offered).2.2 carried
  · change added.body.numbering = emit s.numbering (kept.written ++ added.written)
    rw [emit_append,←childNumbers]
    exact candidateNumbers
  · intro v
    change added.body.excluded v = true ↔ _
    rw [offers.excluded,carries.excluded,writtenEq,List.mem_append]
    constructor
    · rintro ((prior | ⟨inRow,within⟩) | extended)
      · exact .inl prior
      · exact .inr ⟨.inl inRow,within⟩
      · exact .inr ⟨.inr extended,targets v ((membership v).1 extended).1⟩
    · rintro (prior | ⟨inRow | extended,within⟩)
      · exact .inl (.inl prior)
      · exact .inl (.inr ⟨inRow,within⟩)
      · exact .inr extended

end DynamicLexBFS.OrdinaryBFSDeletionBlocks
