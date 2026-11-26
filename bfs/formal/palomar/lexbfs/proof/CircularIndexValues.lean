module
public import CircularIndexTransfer

@[expose] public section

/-! The value projection is proof data. It connects stored handle lists
to the vertex lists observed by the tree interface. The executable
queries below read only the index, cached length, head and node fields. -/
namespace DynamicLexBFS.CircularIndexValues
open CircularIndex
variable {ρ α : Type} [DecidableEq ρ] [DecidableEq α]

def values (state : State ρ α) (rows : ρ → List Nat) (p : ρ) : List α :=
  (rows p).filterMap state.payload

def contains (state : State ρ α) (p : ρ) (v : α) : Bool × Nat :=
  ((state.index p v).isSome,1)

def length (state : State ρ α) (p : ρ) : Nat × Nat := (state.counts p,1)

def first (state : State ρ α) (p : ρ) : Option α × Nat :=
  match state.nodes.heads p with
  | none => (none,1)
  | some h => (state.payload h,2)

def last (state : State ρ α) (p : ρ) : Option α × Nat :=
  match state.nodes.heads p with
  | none => (none,1)
  | some h => match state.nodes.heap.prev h with
    | none => (none,2)
    | some k => (state.payload k,3)

omit [DecidableEq ρ] [DecidableEq α] in
theorem mem_values (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) (v : α) :
    v ∈ values state rows p ↔ ∃ h, state.index p v = some h := by
  simp only [values,List.mem_filterMap]
  constructor
  · rintro ⟨h,hh,hv⟩
    exact ⟨h,(hm.coherent p v h).mpr ⟨hh,hv⟩⟩
  · rintro ⟨h,hi⟩
    exact ⟨h,(hm.coherent p v h).mp hi⟩

omit [DecidableEq ρ] [DecidableEq α] in
theorem lookup_none (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) (v : α) :
    state.index p v = none ↔ v ∉ values state rows p := by
  rw [mem_values state rows hm p v]
  cases state.index p v <;> simp

omit [DecidableEq ρ] [DecidableEq α] in
theorem filter_length (f : Nat → Option α) (xs : List Nat)
    (hf : ∀ h ∈ xs, ∃ v, f h = some v) : (xs.filterMap f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons h tail ih =>
    obtain ⟨v,hv⟩ := hf h (by simp)
    have ht := ih (fun k hk => hf k (List.mem_cons_of_mem h hk))
    simpa [hv] using congrArg Nat.succ ht

omit [DecidableEq ρ] [DecidableEq α] in
theorem length_values (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) :
    (values state rows p).length = (rows p).length :=
  filter_length state.payload (rows p) (hm.live_data p)

omit [DecidableEq ρ] [DecidableEq α] in
theorem filter_nodup (f : Nat → Option α) (xs : List Nat) (hn : xs.Nodup)
    (hf : ∀ h ∈ xs, ∃ v, f h = some v)
    (hu : ∀ h ∈ xs, ∀ k ∈ xs, ∀ v, f h = some v → f k = some v → h = k) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons h tail ih =>
    obtain ⟨v,hv⟩ := hf h (by simp)
    have nd := List.nodup_cons.mp hn
    have ht := ih nd.2 (fun k hk => hf k (List.mem_cons_of_mem h hk))
      (fun k hk a ha w => hu k (List.mem_cons_of_mem h hk) a (List.mem_cons_of_mem h ha) w)
    have hnot : v ∉ tail.filterMap f := by
      intro hm
      obtain ⟨k,hk,hkv⟩ := List.mem_filterMap.mp hm
      have he := hu h (by simp) k (List.mem_cons_of_mem h hk) v hv hkv
      exact nd.1 (he ▸ hk)
    simpa [hv] using List.nodup_cons.mpr ⟨hnot,ht⟩

omit [DecidableEq ρ] [DecidableEq α] in
theorem values_nodup (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) :
    (values state rows p).Nodup := by
  apply filter_nodup state.payload (rows p) (CircularStore.model_nodup _ _ (hm.family.lists p))
    (hm.live_data p)
  intro h hh k hk v hv kv
  exact payload_unique state rows hm p h k v hh hk hv kv

omit [DecidableEq ρ] [DecidableEq α] in
theorem contains_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) :
    ((contains state p v).1 = true ↔ v ∈ values state rows p) ∧ (contains state p v).2 = 1 := by
  refine ⟨?_,rfl⟩
  rw [mem_values state rows hm p v]
  cases hi : state.index p v <;> simp [contains,hi]

omit [DecidableEq ρ] [DecidableEq α] in
theorem length_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) :
    (length state p).1 = (values state rows p).length ∧ (length state p).2 = 1 := by
  exact ⟨(hm.sizes p).trans (length_values state rows hm p).symm,rfl⟩

omit [DecidableEq ρ] [DecidableEq α] in
theorem first_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) :
    (first state p).1 = (values state rows p).head? ∧ (first state p).2 ≤ 2 := by
  have hh : state.nodes.heads p = (rows p).head? := CircularStore.model_head _ _ (hm.family.lists p)
  cases hr : rows p with
  | nil => simp [first,hh,values,hr]
  | cons h tail =>
    obtain ⟨v,hv⟩ := hm.live_data p h (by rw [hr]; simp)
    simp [first,hh,values,hr,hv]

omit [DecidableEq ρ] [DecidableEq α] in
theorem filter_last (f : Nat → Option α) (h : Nat) (tail : List Nat)
    (hf : ∀ k ∈ h :: tail, ∃ v, f k = some v) :
    ((h :: tail).filterMap f).getLast? = f (IndexedLinks.last h tail) := by
  induction tail generalizing h with
  | nil =>
    obtain ⟨v,hv⟩ := hf h (by simp)
    simp [IndexedLinks.last,hv]
  | cons k rest ih =>
    obtain ⟨v,hv⟩ := hf h (by simp)
    obtain ⟨w,hw⟩ := hf k (by simp)
    have ht := ih k (fun a ha => hf a (List.mem_cons_of_mem h ha))
    simpa [IndexedLinks.last,hv,hw] using ht

omit [DecidableEq ρ] [DecidableEq α] in
theorem last_correct_cost (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) :
    (last state p).1 = (values state rows p).getLast? ∧ (last state p).2 ≤ 3 := by
  have hh : state.nodes.heads p = (rows p).head? := CircularStore.model_head _ _ (hm.family.lists p)
  cases hr : rows p with
  | nil => simp [last,hh,values,hr]
  | cons h tail =>
    have hc : CircularStore.Model (CircularFamily.view state.nodes p) (h :: tail) := by
      rw [← hr]
      exact hm.family.lists p
    have hp : state.nodes.heap.prev h = some (IndexedLinks.last h tail) :=
      (CircularStore.head_links _ h tail hc).1
    have hv := filter_last state.payload h tail (fun k hk => hm.live_data p k (hr ▸ hk))
    simpa only [last,hh,hr,List.head?_cons,hp,values] using And.intro hv.symm (by omega : 3 ≤ 3)

omit [DecidableEq ρ] [DecidableEq α] in
theorem filter_congr (xs : List Nat) (f g : Nat → Option α)
    (he : ∀ h ∈ xs, f h = g h) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons h tail ih =>
    have hh := he h (by simp)
    have ht := ih (fun k hk => he k (List.mem_cons_of_mem h hk))
    simp only [List.filterMap_cons,hh,ht]

theorem append_values (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (hv : state.index p v = none) (q : ρ) :
    values (CircularIndexAppend.append state p v).1 (CircularIndexAppend.rowsAfter rows p state.nextId) q =
      if q = p then values state rows p ++ [v] else values state rows q := by
  rw [CircularIndexAppend.append_run state rows hm p v hv]
  let nodes := (CircularFamily.append state.nodes p state.nextId).1
  have hold := filter_congr (rows q) (CircularIndexAppend.allocated state p v nodes).payload state.payload
    (fun h hh => CircularIndexAppend.old_payload state rows hm p q v nodes h hh)
  by_cases hq : q = p
  · subst q
    simp only [values,CircularIndexAppend.rowsAfter,CircularFamily.replace,ite_true]
    change (rows p ++ [state.nextId]).filterMap (CircularIndexAppend.allocated state p v nodes).payload = _
    rw [List.filterMap_append,hold]
    simp [CircularIndexAppend.allocated,put]
  · simp only [values,CircularIndexAppend.rowsAfter,CircularFamily.replace,ite_eq_right hq]
    exact hold

theorem erase_values (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (h : Nat) (pre post : List Nat)
    (hi : state.index p v = some h) (hr : rows p = pre ++ h :: post) (q : ρ) :
    values state rows p = pre.filterMap state.payload ++ v :: post.filterMap state.payload ∧
    values (CircularIndexErase.erase state p v).1 (CircularFamily.replace rows p (pre ++ post)) q =
      if q = p then pre.filterMap state.payload ++ post.filterMap state.payload else values state rows q := by
  have hd := ((hm.coherent p v h).mp hi).2
  constructor
  · simp [values,hr,hd]
  · rw [CircularIndexErase.erase_run state p v h hi]
    by_cases hq : q = p <;> simp [values,CircularFamily.replace,CircularIndexErase.removed,hq]

end DynamicLexBFS.CircularIndexValues
