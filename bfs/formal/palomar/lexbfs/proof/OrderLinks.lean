module
public import LinkedCut

@[expose] public section

/-! A separate linked list stores the complete selected order. Appending
new suffix vertices overwrites their inactive link fields. Reading starts
at the retained pivot's handle, never at the head of the retained prefix. -/
namespace DynamicLexBFS.OrderLinks
open IndexedLinks
variable {α : Type} [DecidableEq α]

abbrev Store (α : Type) := Heap (Option α)

def Model (state : Store α) (order : List α) : Prop := Rep state none (order.map some)

def append : Store α → List α → Store α × Nat
  | state, [] => (state,0)
  | state, v :: vs =>
    let added := run (insertBefore none (some v)) state
    let rest := append added.2.1 vs
    (rest.1,added.2.2+rest.2)

theorem append_charge (state : Store α) (xs : List α) : (append state xs).2 = 5*xs.length := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih => simp only [append,ih,insert_run,List.length_cons]; omega

theorem append_model (state : Store α) (pre tail : List α)
    (hr : Model state pre) (hn : (pre ++ tail).Nodup) :
    Model (append state tail).1 (pre ++ tail) := by
  induction tail generalizing state pre with
  | nil => simpa [append] using hr
  | cons v vs ih =>
    have hnot : v ∉ pre := fun hm => (List.nodup_append.mp hn).2.2 v hm v (by simp) rfl
    have hf : some v ∉ none :: (pre.map some ++ []) := by simp [hnot]
    have hi := insert_correct_cost state none (some v) (pre.map some) [] (by simpa [Model] using hr) hf
    have hm : Model (run (insertBefore none (some v)) state).2.1 (pre ++ [v]) := by
      simpa [Model,List.map_append] using hi.1
    have hh := ih _ (pre ++ [v]) hm (by simpa only [List.append_assoc,List.singleton_append] using hn)
    simpa only [append,List.append_assoc,List.singleton_append] using hh

def create (order : List α) : Store α × Nat :=
  let made := append (empty none) order
  (made.1,made.2+2)

theorem create_correct_cost (order : List α) (hn : order.Nodup) :
    Model (create order).1 order ∧ (create order).2 = 5*order.length+2 := by
  refine ⟨?_,?_⟩
  · simpa [create] using append_model (empty none) [] order (empty_rep none) (by simpa using hn)
  · simp only [create,append_charge]

def suffix (state : Store α) (pivot : α) (fuel : Nat) : List α × Nat :=
  let found := LinkedRead.read state.next none fuel (some pivot)
  (found.1.filterMap id,found.2+found.1.length)

theorem suffix_correct_cost (state : Store α) (pivot : α) (pre post : List α) (fuel : Nat)
    (hr : Model state (pre ++ pivot :: post)) (hf : post.length < fuel) :
    (suffix state pivot fuel).1 = post ∧ (suffix state pivot fuel).2 = 3*post.length+1 := by
  have hm : Rep state none (pre.map some ++ some pivot :: post.map some) := by
    simpa only [Model,List.map_append,List.map_cons] using hr
  have hs := LinkedRead.read_after state none (some pivot) (pre.map some) (post.map some) fuel hm
    (by simpa only [List.length_map] using hf)
  simp only [suffix,hs.1,hs.2,List.length_map]
  constructor
  · simp
  · omega

def replace (state : Store α) (pivot : α) (newSuffix : List α) : Store α × Nat :=
  let detached := run (LinkedCut.cut none (some pivot)) state
  let added := append detached.2.1 newSuffix
  (added.1,detached.2.2+added.2)

theorem replace_correct_cost (state : Store α) (pivot : α) (pre oldSuffix newSuffix : List α)
    (hr : Model state (pre ++ pivot :: oldSuffix)) (hn : (pre ++ pivot :: newSuffix).Nodup) :
    Model (replace state pivot newSuffix).1 (pre ++ pivot :: newSuffix) ∧
      (replace state pivot newSuffix).2 = 5*newSuffix.length+2 := by
  have hm : Rep state none (pre.map some ++ some pivot :: oldSuffix.map some) := by
    simpa only [Model,List.map_append,List.map_cons] using hr
  have hc := LinkedCut.cut_correct_cost state none (some pivot) (pre.map some) (oldSuffix.map some) hm
  have hp : Model (run (LinkedCut.cut none (some pivot)) state).2.1 (pre ++ [pivot]) := by
    simpa only [Model,List.map_append,List.map_cons,List.map_nil] using hc.1
  have ha := append_model _ (pre ++ [pivot]) newSuffix hp
    (by simpa only [List.append_assoc,List.singleton_append] using hn)
  refine ⟨?_,?_⟩
  · simpa only [replace,List.append_assoc,List.singleton_append] using ha
  · simp only [replace,append_charge,hc.2]
    omega

end DynamicLexBFS.OrderLinks
