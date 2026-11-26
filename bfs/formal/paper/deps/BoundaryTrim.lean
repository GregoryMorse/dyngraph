module
public import BoundaryArray

@[expose] public section

/-! End truncation of the actual indexed boundary array. The loop reads
only the current last slot. The cut decomposition is a proof parameter,
not an input list traversed by the program. -/
namespace DynamicLexBFS.BoundaryTrim
open BoundaryArray

def loop (T : Nat) : Nat → State → State × Nat
  | 0, state => (state,1)
  | fuel+1, state =>
    if state.count = 0 then (state,1) else
    match peek state with
    | none => (state,3)
    | some value =>
      if value < T then (state,4) else
      let cut := pop state
      let rest := loop T fuel cut.1
      (rest.1,rest.2+cut.2+4)

theorem loop_correct_cost (T : Nat) (fuel : Nat) (state : State) (kept dropped : List Nat)
    (hm : Model state (kept ++ dropped)) (hf : dropped.length < fuel)
    (hk : ∀ v ∈ kept, v < T) (hd : ∀ v ∈ dropped, T ≤ v) :
    Model (loop T fuel state).1 kept ∧ (loop T fuel state).2 ≤ 8*dropped.length+4 := by
  induction fuel generalizing state dropped with
  | zero => omega
  | succ fuel ih =>
    by_cases he : dropped = []
    · subst dropped
      have hm' : Model state kept := by simpa only [List.append_nil] using hm
      by_cases hc : state.count = 0
      · simp only [loop,ite_eq_left hc,List.length_nil,Nat.mul_zero,Nat.zero_add]
        exact ⟨hm',by omega⟩
      · obtain ⟨v,hv,hmem⟩ := peek_member state kept hm' (by omega)
        simp only [loop,ite_eq_right hc,hv,ite_eq_left (hk v hmem),List.length_nil,Nat.mul_zero,Nat.zero_add]
        exact ⟨hm',Nat.le_refl _⟩
    · let before := dropped.dropLast
      let v := dropped.getLast he
      have hshape : before ++ [v] = dropped := List.dropLast_concat_getLast he
      have hlen : dropped.length = before.length+1 := by
        rw [← hshape,List.length_append,List.length_singleton]
      have hm' : Model state ((kept ++ before) ++ [v]) := by
        simpa only [List.append_assoc,hshape] using hm
      have hpeek := peek_last state (kept ++ before) v hm'
      have hcount := hm'.2
      have hc : state.count ≠ 0 := by
        simp only [List.length_append,List.length_singleton] at hcount
        omega
      have hv : ¬ v < T := by
        have hh := hd v (List.getLast_mem he)
        omega
      have hp := pop_correct_cost state (kept ++ before) v hm'
      have hbefore : ∀ w ∈ before, T ≤ w := by
        intro w hw
        apply hd w
        rw [← hshape]
        exact List.mem_append_left _ hw
      have ht := ih (pop state).1 before hp.1 (by omega) hbefore
      simp only [loop,ite_eq_right hc,hpeek,ite_eq_right hv]
      refine ⟨ht.1,?_⟩
      have hcost := ht.2
      have hpop := hp.2
      omega

def restore (state : State) : State × Nat :=
  if state.count = 0 then
    let grown := push state 1
    (grown.1,grown.2+1)
  else (state,1)

theorem restore_correct_cost (state : State) (kept : List Nat) (hm : Model state kept) :
    Model (restore state).1 (if kept = [] then [1] else kept) ∧ (restore state).2 ≤ 5 := by
  by_cases hk : kept = []
  · subst kept
    have hc : state.count = 0 := hm.2
    have hp := push_correct_cost state [] 1 hm
    simp only [restore,ite_eq_left hc,ite_true]
    exact ⟨hp.1,by rw [hp.2]; omega⟩
  · have hc : state.count ≠ 0 := fun hh => hk ((count_zero state kept hm).mp hh)
    simp only [restore,ite_eq_right hc,ite_eq_right hk]
    exact ⟨hm,by omega⟩

def trim (state : State) (T : Nat) : State × Nat :=
  let cut := loop T (state.count+1) state
  let ready := restore cut.1
  (ready.1,cut.2+ready.2+2)

theorem trim_correct_cost (state : State) (T : Nat) (kept dropped : List Nat)
    (hm : Model state (kept ++ dropped)) (hk : ∀ v ∈ kept, v < T) (hd : ∀ v ∈ dropped, T ≤ v) :
    Model (trim state T).1 (if kept = [] then [1] else kept) ∧
      (trim state T).2 ≤ 8*dropped.length+11 := by
  have hcount := hm.2
  have hf : dropped.length < state.count+1 := by
    simp only [List.length_append] at hcount
    omega
  have hc := loop_correct_cost T (state.count+1) state kept dropped hm hf hk hd
  have hr := restore_correct_cost (loop T (state.count+1) state).1 kept hc.1
  refine ⟨hr.1,?_⟩
  have hcut := hc.2
  have hrest := hr.2
  simp only [trim]
  omega

end DynamicLexBFS.BoundaryTrim
