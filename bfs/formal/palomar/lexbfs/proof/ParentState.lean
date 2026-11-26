module
public import Relabel

@[expose] public section

/-! Functional parent-map state: preserve correct prefix parents, correct
the changed head, and assign each unsettled vertex on its first resumed
hit. This proves the map values; mutable child links, level-map writes and
detachment/registration remain separate representation obligations. -/
namespace DynamicLexBFS.ParentState
open Completion Relabel
variable {α : Type} [DecidableEq α]

def first (E : α → α → Bool) (r : α) (order : List α) (v : α) : Option α :=
  if v = r then none else order.find? (fun p => E p v)

def retain (pre : List α) (parent : Option α) :=
  parent.bind (fun p => if p ∈ pre then some p else none)

theorem retain_find (A : α → Bool) (pre suffix : List α) :
    retain pre ((pre ++ suffix).find? A) = pre.find? A := by
  rw [List.find?_append]
  cases hp : pre.find? A with
  | some p =>
    have hm := List.mem_of_find?_eq_some hp
    simp [retain, hm]
  | none =>
    cases hs : suffix.find? A with
    | none => rfl
    | some p =>
      have hnot : p ∉ pre := by
        intro hm
        have hfalse := (List.find?_eq_none.mp hp) p hm
        exact hfalse (List.find?_some hs)
      simp [retain, hnot]

def seed (Enew : α → α → Bool) (r y : α) (pre : List α) (parents : α → Option α) :=
  fun v => if v = r then none else if v = y then first Enew r pre v else retain pre (parents v)

theorem unchanged_head (ins : Bool) (E : α → α → Bool) (x y v : α) (hv : v ≠ y) :
    (fun p => Dynamic.update ins E x y p v) = (fun p => E p v) := by
  funext p
  by_cases hp : p = x <;> simp [Dynamic.update, Dynamic.changed, hp, hv]

/-- The only head whose prefix parent needs recomputation is y. Vertices
with no old parent, including the old residue, are included explicitly. -/
theorem seed_correct (ins : Bool) (E : α → α → Bool) (r x y : α)
    (pre oldSuffix : List α) (parents : α → Option α)
    (hold : parents = first E r (pre ++ oldSuffix)) :
    seed (Dynamic.update ins E x y) r y pre parents = first (Dynamic.update ins E x y) r pre := by
  funext v
  by_cases hv : v = r
  · simp [seed, first, hv]
  · by_cases hy : v = y
    · simp only [seed, ite_eq_right hv, ite_eq_left hy]
    · simp only [seed, ite_eq_right hy, hold, first, ite_eq_right hv]
      rw [retain_find, unchanged_head ins E x y v hy]

def hit (E : α → α → Bool) (r p : α) (parents : α → Option α) :=
  fun v => if v = r then none else match parents v with
    | some q => some q
    | none => if E p v then some p else none

def scan (E : α → α → Bool) (r : α) : List α → (α → Option α) → (α → Option α)
  | [], parents => parents
  | p :: ps, parents => scan E r ps (hit E r p parents)

theorem hit_correct (E : α → α → Bool) (r p : α) (pre : List α) :
    hit E r p (first E r pre) = first E r (pre ++ [p]) := by
  funext v
  by_cases hv : v = r
  · simp [hit, first, hv]
  · simp only [hit, first, ite_eq_right hv, List.find?_append]
    cases pre.find? (fun q => E q v) <;> cases he : E p v <;> simp [he]

theorem scan_correct (E : α → α → Bool) (r : α) (pre suffix : List α) :
    scan E r suffix (first E r pre) = first E r (pre ++ suffix) := by
  induction suffix generalizing pre with
  | nil => simp [scan]
  | cons p ps ih =>
    rw [scan, hit_correct, ih]
    simp only [List.append_assoc, List.singleton_append]

/-- Final parent values are the exact first predecessors in the new order;
no correct new parent map is assumed. -/
theorem parent_map_correct (ins : Bool) (E : α → α → Bool) (r x y : α)
    (pre oldSuffix newSuffix : List α) (parents : α → Option α)
    (hold : parents = first E r (pre ++ oldSuffix)) :
    scan (Dynamic.update ins E x y) r newSuffix
      (seed (Dynamic.update ins E x y) r y pre parents) =
      first (Dynamic.update ins E x y) r (pre ++ newSuffix) := by
  rw [seed_correct ins E r x y pre oldSuffix parents hold, scan_correct]

/-- For any complete actual replay, these first predecessors occur before
their non-root child. Thus the map computed above is a BFS-parent map,
not a selection of later or unreachable in-neighbors. -/
theorem first_parent_before (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) (j : Nat) (hj : 0 < j) (hjn : j < order.length) :
    ∃ p, p ∈ order.take j ∧ first E r order (position order r j) = some p ∧
      E p (position order r j) = true := by
  have hne : position order r j ≠ r := by
    have hr0 : position order r 0 = r := by
      simpa [position, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] using
        congrArg (fun z => z.getD r) ho.1
    intro he
    have hj0 := (List.Nodup.getD_inj hjn (by omega) ho.2.1).mp (he.trans hr0.symm)
    omega
  have hv := (valid_append E r [] (order.take j) (order.drop j) 1 _).mp
    (by simpa only [List.take_append_drop] using ho.2.2.2)
  have hv' := hv.2
  rw [List.drop_eq_getElem_cons hjn] at hv'
  have hreached : Execution.Reached E r (order.take j) (position order r j) := by
    simpa only [List.nil_append, position_eq order r j hjn] using hv'.2.1
  obtain ⟨q, hq, hqe⟩ := hreached.resolve_left hne
  cases hf : (order.take j).find? (fun p => E p (position order r j)) with
  | none => exact False.elim (((List.find?_eq_none.mp hf) q hq) hqe)
  | some p =>
    refine ⟨p, List.mem_of_find?_eq_some hf, ?_, List.find?_some (p := fun q => E q (position order r j)) hf⟩
    rw [first, ite_eq_right hne]
    have hh : (order.take j ++ order.drop j).find? (fun q => E q (position order r j)) = some p := by
      rw [List.find?_append, hf]
      rfl
    simpa only [List.take_append_drop] using hh

theorem first_agrees_with_earliest (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) (parent : Nat → Nat)
    (hp : Reachability.Earliest (graph E r order) order.length parent)
    (v : Nat) (hv : 0 < v) (hvn : v < order.length) :
    first E r order (position order r v) = some (position order r (parent v)) := by
  have h := hp v hv hvn
  have hpn : parent v < order.length := by omega
  have hne : position order r v ≠ r := by
    have hr0 : position order r 0 = r := by
      simpa [position, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] using
        congrArg (fun z => z.getD r) ho.1
    intro he
    have hv0 := (List.Nodup.getD_inj hvn (by omega) ho.2.1).mp (he.trans hr0.symm)
    omega
  rw [first, ite_eq_right hne, List.find?_eq_some_iff_append]
  refine ⟨?_, order.take (parent v), order.drop (parent v + 1), ?_, ?_⟩
  · have he := h.2.1
    rw [graph_edge E r order (parent v) v hpn hvn] at he
    exact he
  · rw [position_eq order r (parent v) hpn, ← List.drop_eq_getElem_cons hpn, List.take_append_drop]
  · intro q hq
    obtain ⟨j, hj, hjq⟩ := List.mem_take_iff_getElem.mp hq
    have hjn : j < order.length := by omega
    have he := h.2.2 j (by omega)
    rw [graph_edge E r order j v hjn hvn, position_eq order r j hjn, hjq] at he
    simp [he]

/-- The final functional parent map is identified with the earliest-parent
function in the existing BFS/shortest-distance theorem for the NEW order. -/
theorem computed_parents_bfs (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix newSuffix : List α) (parents : α → Option α)
    (hr : r ∈ V) (hn : V.Nodup) (hold : parents = first E r (pre ++ oldSuffix))
    (ho : RootedOrder (Dynamic.update ins E x y) r V (pre ++ newSuffix)) :
    let Enew := Dynamic.update ins E x y
    let order := pre ++ newSuffix
    let final := scan Enew r newSuffix (seed Enew r y pre parents)
    ∃ p level, Reachability.Earliest (graph Enew r order) order.length p ∧
      Reachability.LevelRecurrence order.length p level ∧
      (∀ v, 0 < v → v < order.length → final (position order r v) = some (position order r (p v))) ∧
      (∀ v, v < order.length → Reachability.Walk (graph Enew r order) v (level v) ∧
        ∀ k, Reachability.Walk (graph Enew r order) v k → level v ≤ k) := by
  obtain ⟨p, level, hp, hd, _, hs⟩ := rooted_order_bfs _ r V _ hr hn ho
  refine ⟨p, level, hp, hd, ?_, hs⟩
  intro v hv hvn
  rw [parent_map_correct ins E r x y pre oldSuffix newSuffix parents hold]
  exact first_agrees_with_earliest _ r V _ ho p hp v hv hvn

end DynamicLexBFS.ParentState
