module
public import CircularIndexErase

@[expose] public section

/-! Indexed transfers execute both orders used by the tree operations.
The input is a vertex value. Source handles are read from the index, and
the destination handle is constructed from the allocation frontier. -/
namespace DynamicLexBFS.CircularIndexTransfer
open CircularIndex
variable {ρ α : Type} [DecidableEq ρ] [DecidableEq α]

def appendErase (state : State ρ α) (source target : ρ) (v : α) : State ρ α × Nat :=
  let added := CircularIndexAppend.append state target v
  let cut := CircularIndexErase.erase added.1 source v
  (cut.1,added.2+cut.2+1)

def eraseAppend (state : State ρ α) (source target : ρ) (v : α) : State ρ α × Nat :=
  let cut := CircularIndexErase.erase state source v
  let added := CircularIndexAppend.append cut.1 target v
  (added.1,cut.2+added.2+1)

theorem append_erase_known (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (source target : ρ) (v : α) (h : Nat) (pre post : List Nat)
    (hst : source ≠ target) (hi : state.index source v = some h)
    (ht : state.index target v = none) (hr : rows source = pre ++ h :: post) :
    Model (appendErase state source target v).1
      (CircularFamily.replace (CircularIndexAppend.rowsAfter rows target state.nextId) source (pre ++ post)) ∧
      (appendErase state source target v).1.index source v = none ∧
      (appendErase state source target v).1.index target v = some state.nextId ∧
      ((appendErase state source target v).1.nodes.heap.next h = none ∧
        (appendErase state source target v).1.nodes.heap.prev h = none) ∧
      (appendErase state source target v).1.nextId = state.nextId+1 ∧
      (appendErase state source target v).2 ≤ 34 := by
  let added := CircularIndexAppend.append state target v
  let ar := CircularIndexAppend.rowsAfter rows target state.nextId
  have ha := CircularIndexAppend.correct_cost state rows hm target v ht
  have hia : added.1.index source v = some h := by
    dsimp only [added]
    rw [CircularIndexAppend.append_run state rows hm target v ht]
    change putIndex state.index target v (some state.nextId) source v = some h
    rw [put_index_other_owner _ target source v v _ hst]
    exact hi
  have hra : ar source = pre ++ h :: post := by
    simpa only [ar,CircularIndexAppend.rowsAfter,CircularFamily.replace,ite_eq_right hst] using hr
  have hc := CircularIndexErase.known_correct_cost added.1 ar ha.1 source v h pre post hia hra
  have htarget : (CircularIndexErase.erase added.1 source v).1.index target v = some state.nextId := by
    rw [CircularIndexErase.erase_run added.1 source v h hia]
    change putIndex added.1.index source v none target v = some state.nextId
    rw [put_index_other_owner _ source target v v none (Ne.symm hst)]
    exact ha.2.1
  have hfront : (CircularIndexErase.erase added.1 source v).1.nextId = state.nextId+1 := by
    rw [CircularIndexErase.erase_run added.1 source v h hia]
    change added.1.nextId = state.nextId+1
    dsimp only [added]
    rw [CircularIndexAppend.append_run state rows hm target v ht]
    rfl
  refine ⟨hc.1,hc.2.1,htarget,hc.2.2.1,hfront,?_⟩
  change added.2+(CircularIndexErase.erase added.1 source v).2+1 ≤ 34
  have hab : added.2 ≤ 18 := ha.2.2
  have hcb := hc.2.2.2
  omega

theorem erase_append_known (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (source target : ρ) (v : α) (h : Nat) (pre post : List Nat)
    (hst : source ≠ target) (hi : state.index source v = some h)
    (ht : state.index target v = none) (hr : rows source = pre ++ h :: post) :
    Model (eraseAppend state source target v).1
      (CircularIndexAppend.rowsAfter (CircularFamily.replace rows source (pre ++ post)) target state.nextId) ∧
      (eraseAppend state source target v).1.index source v = none ∧
      (eraseAppend state source target v).1.index target v = some state.nextId ∧
      ((eraseAppend state source target v).1.nodes.heap.next h = none ∧
        (eraseAppend state source target v).1.nodes.heap.prev h = none) ∧
      (eraseAppend state source target v).1.nextId = state.nextId+1 ∧
      (eraseAppend state source target v).2 ≤ 34 := by
  let cut := CircularIndexErase.erase state source v
  let cr := CircularFamily.replace rows source (pre ++ post)
  have hc := CircularIndexErase.known_correct_cost state rows hm source v h pre post hi hr
  have htc : cut.1.index target v = none := by
    dsimp only [cut]
    rw [CircularIndexErase.erase_run state source v h hi]
    change putIndex state.index source v none target v = none
    rw [put_index_other_owner _ source target v v none (Ne.symm hst)]
    exact ht
  have hcf : cut.1.nextId = state.nextId := by
    dsimp only [cut]
    rw [CircularIndexErase.erase_run state source v h hi]
    rfl
  have ha := CircularIndexAppend.correct_cost cut.1 cr hc.1 target v htc
  have ham : Model (CircularIndexAppend.append cut.1 target v).1
      (CircularIndexAppend.rowsAfter cr target state.nextId) := by
    simpa only [hcf] using ha.1
  have hsource : (CircularIndexAppend.append cut.1 target v).1.index source v = none := by
    rw [CircularIndexAppend.append_run cut.1 cr hc.1 target v htc]
    change putIndex cut.1.index target v (some cut.1.nextId) source v = none
    rw [put_index_other_owner _ target source v v _ hst]
    exact hc.2.1
  have htarget : (CircularIndexAppend.append cut.1 target v).1.index target v = some state.nextId := by
    simpa only [hcf] using ha.2.1
  have hnull : (CircularIndexAppend.append cut.1 target v).1.nodes.heap.next h = none ∧
      (CircularIndexAppend.append cut.1 target v).1.nodes.heap.prev h = none := by
    apply ham.inactive h
    intro q hq
    rcases (CircularIndexAppend.mem_rows cr target q state.nextId h).mp hq with hold | hnew
    · exact CircularFamily.removed_absent state.nodes rows source h pre post hm.family hr q hold
    · exact (Nat.ne_of_lt (lookup_bound state rows hm source v h hi)) hnew.2
  have hfront : (CircularIndexAppend.append cut.1 target v).1.nextId = state.nextId+1 := by
    rw [CircularIndexAppend.append_run cut.1 cr hc.1 target v htc]
    change cut.1.nextId+1 = state.nextId+1
    rw [hcf]
  refine ⟨ham,hsource,htarget,hnull,hfront,?_⟩
  change cut.2+(CircularIndexAppend.append cut.1 target v).2+1 ≤ 34
  have hcb : cut.2 ≤ 15 := hc.2.2.2
  have hab := ha.2.2
  omega

theorem append_erase_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (source target : ρ) (v : α) (hst : source ≠ target)
    (hi : state.index source v ≠ none) (ht : state.index target v = none) :
    ∃ h pre post, state.index source v = some h ∧ rows source = pre ++ h :: post ∧
      Model (appendErase state source target v).1
        (CircularFamily.replace (CircularIndexAppend.rowsAfter rows target state.nextId) source (pre ++ post)) ∧
      (appendErase state source target v).1.index source v = none ∧
      (appendErase state source target v).1.index target v = some state.nextId ∧
      ((appendErase state source target v).1.nodes.heap.next h = none ∧
        (appendErase state source target v).1.nodes.heap.prev h = none) ∧
      (appendErase state source target v).1.nextId = state.nextId+1 ∧
      (appendErase state source target v).2 ≤ 34 := by
  cases hx : state.index source v with
  | none => exact False.elim (hi hx)
  | some h =>
    obtain ⟨pre,post,hr⟩ := List.mem_iff_append.mp ((hm.coherent source v h).mp hx).1
    exact ⟨h,pre,post,rfl,hr,append_erase_known state rows hm source target v h pre post hst hx ht hr⟩

theorem erase_append_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (source target : ρ) (v : α) (hst : source ≠ target)
    (hi : state.index source v ≠ none) (ht : state.index target v = none) :
    ∃ h pre post, state.index source v = some h ∧ rows source = pre ++ h :: post ∧
      Model (eraseAppend state source target v).1
        (CircularIndexAppend.rowsAfter (CircularFamily.replace rows source (pre ++ post)) target state.nextId) ∧
      (eraseAppend state source target v).1.index source v = none ∧
      (eraseAppend state source target v).1.index target v = some state.nextId ∧
      ((eraseAppend state source target v).1.nodes.heap.next h = none ∧
        (eraseAppend state source target v).1.nodes.heap.prev h = none) ∧
      (eraseAppend state source target v).1.nextId = state.nextId+1 ∧
      (eraseAppend state source target v).2 ≤ 34 := by
  cases hx : state.index source v with
  | none => exact False.elim (hi hx)
  | some h =>
    obtain ⟨pre,post,hr⟩ := List.mem_iff_append.mp ((hm.coherent source v h).mp hx).1
    exact ⟨h,pre,post,rfl,hr,erase_append_known state rows hm source target v h pre post hst hx ht hr⟩

end DynamicLexBFS.CircularIndexTransfer
