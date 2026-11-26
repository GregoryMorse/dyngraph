module
public import PaperChildIndex
public import PaperGraphSupport
public import PaperGrowingSequence

@[expose] public section

/-! The graph ADT is a pair of indexed circular row families. Arc edits
touch exactly the two endpoint rows; original vertex labels are keys. -/
namespace DynamicLexBFS.PaperGraphIndex
open PaperVerifierMeter CircularIndexValues
variable {α : Type} [DecidableEq α]

def Rows (state : CircularIndex.State α α) (E : α → α → Bool) : Prop :=
  ∃ rows, CircularIndex.Model state rows ∧ ∀ p v, v ∈ values state rows p ↔ E p v=true

def editRow (ins : Bool) (state : CircularIndex.State α α) (p v : α) : Result (CircularIndex.State α α) :=
  if ins then PaperChildIndex.append state p v else PaperChildIndex.erase state p v

theorem editRow_bound (ins : Bool) (state : CircularIndex.State α α) (p v : α) : units (editRow ins state p v) ≤ 1024 := by
  cases ins with
  | true => exact (PaperChildIndex.append_refines state p v).2
  | false => exact (PaperChildIndex.erase_refines state p v).2

theorem unchanged (ins : Bool) (E : α → α → Bool) (p v : α) (he : E p v=ins) : Dynamic.update ins E p v=E := by
  funext q w
  by_cases hq : q=p
  · subst q
    by_cases hw : w=v
    · subst w; simp only [Dynamic.update,ite_true,Dynamic.changed]; exact he.symm
    · simp only [Dynamic.update,ite_true,Dynamic.changed,ite_eq_right hw]
  · simp only [Dynamic.update,ite_eq_right hq]

omit [DecidableEq α] in
theorem removed_members (pre post : List α) (v w : α) (hn : (pre++v::post).Nodup) :
    w ∈ pre++post ↔ w ∈ pre++v::post ∧ w≠v := by
  have hp : v ∉ pre := fun hv => (List.nodup_append.mp hn).2.2 v hv v (List.mem_cons_self) rfl
  have ht : v ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  by_cases hw : w=v
  · subst w; simp [hp,ht]
  · simp [List.mem_append,List.mem_cons,hw]

theorem editRow_correct (ins : Bool) (state : CircularIndex.State α α) (E : α → α → Bool) (p v : α)
    (hm : Rows state E) : Rows (editRow ins state p v).value (Dynamic.update ins E p v) := by
  obtain ⟨rows,hmodel,hlaw⟩ := hm
  cases ins with
  | true =>
    have hr := PaperChildIndex.append_refines state p v
    change Rows (PaperChildIndex.append state p v).value _
    rw [hr.1]
    cases hi : state.index p v with
    | some h =>
      have he : E p v=true := (hlaw p v).mp ((mem_values state rows hmodel p v).mpr ⟨h,hi⟩)
      rw [unchanged true E p v he]
      simpa only [Rows,CircularIndexAppend.append,hi] using Exists.intro rows (And.intro hmodel hlaw)
    | none =>
      have hc := CircularIndexAppend.correct_cost state rows hmodel p v hi
      refine ⟨CircularIndexAppend.rowsAfter rows p state.nextId,hc.1,?_⟩
      intro q w
      rw [append_values state rows hmodel p v hi q]
      by_cases hq : q=p
      · subst q
        by_cases hw : w=v <;> simp [hw,Dynamic.update,Dynamic.changed,hlaw]
      · simpa only [ite_eq_right hq,Dynamic.update,ite_eq_right hq] using hlaw q w
  | false =>
    have hr := PaperChildIndex.erase_refines state p v
    change Rows (PaperChildIndex.erase state p v).value _
    rw [hr.1]
    cases hi : state.index p v with
    | none =>
      have hv : v ∉ values state rows p := (lookup_none state rows hmodel p v).mp hi
      have he : E p v=false := by
        cases he : E p v with
        | false => rfl
        | true => exact False.elim (hv ((hlaw p v).mpr he))
      rw [unchanged false E p v he]
      simpa only [Rows,CircularIndexErase.erase,hi] using Exists.intro rows (And.intro hmodel hlaw)
    | some handle =>
      obtain ⟨h,pre,post,hindex,hrow,hnew,_,_,_⟩ := CircularIndexErase.correct_cost state rows hmodel p v (by rw [hi]; simp)
      refine ⟨CircularFamily.replace rows p (pre++post),hnew,?_⟩
      intro q w
      have hv := erase_values state rows hmodel p v h pre post hindex hrow q
      rw [hv.2]
      by_cases hq : q=p
      · subst q
        rw [ite_eq_left rfl]
        have hn := values_nodup state rows hmodel p
        rw [hv.1] at hn
        rw [removed_members _ _ v w hn,← hv.1,hlaw p w]
        by_cases hw : w=v <;> simp [hw,Dynamic.update,Dynamic.changed]
      · simpa only [ite_eq_right hq,Dynamic.update,ite_eq_right hq] using hlaw q w

structure State (α : Type) where
  outgoing : CircularIndex.State α α
  incoming : CircularIndex.State α α

def Model (E : α → α → Bool) (state : State α) : Prop :=
  Rows state.outgoing E ∧ Rows state.incoming (fun p v => E v p)

def edit (ins : Bool) (state : State α) (x y : α) : Result (State α) :=
  let out := editRow ins state.outgoing x y
  let inc := editRow ins state.incoming y x
  ⟨⟨out.value,inc.value⟩,out.words+inc.words+64,out.requests+inc.requests⟩

theorem edit_correct_bound (ins : Bool) (state : State α) (E : α → α → Bool) (x y : α) (hm : Model E state) :
    Model (Dynamic.update ins E x y) (edit ins state x y).value ∧ units (edit ins state x y) ≤ 4096 := by
  have ho := editRow_correct ins state.outgoing E x y hm.1
  have hi := editRow_correct ins state.incoming (fun p v => E v p) y x hm.2
  have ht : Dynamic.update ins (fun p v => E v p) y x = fun p v => Dynamic.update ins E x y v p := by
    funext p v
    by_cases hp : p=y <;> by_cases hv : v=x <;> simp [Dynamic.update,Dynamic.changed,hp,hv]
  rw [ht] at hi
  have hb1 := editRow_bound ins state.outgoing x y
  have hb2 := editRow_bound ins state.incoming y x
  refine ⟨⟨ho,hi⟩,?_⟩
  simp only [edit,units]; simp only [units] at hb1 hb2; omega

def contains (state : State α) (x y : α) : Result Bool :=
  let found := PaperChildIndex.readIndex state.outgoing.index x y
  ⟨found.value.isSome,found.words+64,found.requests⟩

omit [DecidableEq α] in
theorem contains_correct_bound (state : State α) (E : α → α → Bool) (hm : Model E state) (x y : α) :
    (contains state x y).value=E x y ∧ units (contains state x y) ≤ 256 := by
  obtain ⟨rows,hr,hlaw⟩ := hm.1
  have hc := (CircularIndexValues.contains_correct_cost state.outgoing rows hr x y).1
  have he : (state.outgoing.index x y).isSome=E x y := by
    cases hi : (state.outgoing.index x y).isSome <;> cases hv : E x y <;> simp_all [CircularIndexValues.contains]
  have hb := PaperChildIndex.readIndex_refines state.outgoing.index x y
  refine ⟨by simp only [contains,hb.1,he],?_⟩
  simp only [contains,units]; simp only [units] at hb; omega

def actions (state : State α) : List (PaperGrowingSequence.Action α) → Result (State α)
  | [] => ⟨state,64,0⟩
  | .register _::rest =>
    let tail := actions state rest
    ⟨tail.value,tail.words+64,tail.requests⟩
  | .arc change::rest =>
    let next := edit change.ins state change.x change.y
    let tail := actions next.value rest
    ⟨tail.value,next.words+tail.words+64,next.requests+tail.requests⟩

theorem actions_correct_bound (state : State α) (E : α → α → Bool)
    (todo : List (PaperGrowingSequence.Action α)) (hm : Model E state) :
    Model (PaperGrowingSequence.finalGraph E todo) (actions state todo).value ∧
    units (actions state todo) ≤ 8192*todo.length+64 := by
  induction todo generalizing E state with
  | nil => exact ⟨hm,by change 64 ≤ 64; decide⟩
  | cons action rest ih =>
    cases action with
    | register v =>
      have ht := ih state E hm
      refine ⟨ht.1,?_⟩
      simp only [actions,units,List.length_cons]; simp only [units] at ht; omega
    | arc change =>
      have he := edit_correct_bound change.ins state E change.x change.y hm
      have ht := ih (edit change.ins state change.x change.y).value (Dynamic.update change.ins E change.x change.y) he.1
      refine ⟨ht.1,?_⟩
      simp only [actions,units,List.length_cons]; simp only [units] at he ht; omega

end DynamicLexBFS.PaperGraphIndex
