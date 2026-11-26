module
public import NeighborOrder

@[expose] public section


/-! Construct an indexed live partition by visiting supplied cell members.
The constructor starts with the empty indexed state; it does not assume
that a representation of its output has already been supplied. -/
namespace DynamicLexBFS.IndexedSeed
open IndexedRefinement
variable {α : Type} [DecidableEq α]

def empty : State α := ⟨IndexedCells.empty, IndexedLinks.empty 0⟩

omit [DecidableEq α] in
theorem empty_valid : Valid (empty (α := α)) (fun _ => []) [] := by
  exact ⟨IndexedCells.empty_rep, IndexedLinks.empty_rep 0, by intro c; simp⟩

def appendMany (cells : Nat → List α) (target : Nat) (xs : List α) : Nat → List α :=
  fun c => if c = target then cells c ++ xs else cells c

def insertMany (target : Nat) : List α → IndexedCells.State α → IndexedCells.State α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    let first := IndexedCells.insert state v target
    let rest := insertMany target vs first.1
    (rest.1,first.2 + rest.2)

omit [DecidableEq α] in
theorem append_many_nil (cells : Nat → List α) (target : Nat) : appendMany cells target [] = cells := by
  funext c
  by_cases hc : c = target <;> simp_all [appendMany]

omit [DecidableEq α] in
theorem append_many_cons (cells : Nat → List α) (target : Nat) (v : α) (vs : List α) :
    appendMany (IndexedOwners.appendMembers cells target v) target vs = appendMany cells target (v :: vs) := by
  funext c
  by_cases hc : c = target <;>
    simp [appendMany, IndexedOwners.appendMembers, hc, List.append_assoc]

theorem insert_many_correct_cost (state : IndexedCells.State α) (cells : Nat → List α)
    (target : Nat) (xs : List α) (hr : IndexedCells.Rep state cells)
    (hn : xs.Nodup) (ha : ∀ v ∈ xs, state.owner v = none) :
    IndexedCells.Rep (insertMany target xs state).1 (appendMany cells target xs) ∧
      (insertMany target xs state).2 = 7 * xs.length := by
  induction xs generalizing state cells with
  | nil => simpa [insertMany, append_many_nil] using hr
  | cons v vs ih =>
    have ho := ha v (by simp)
    have hi := IndexedCells.insert_correct_cost state cells v target hr ho
    have htail : ∀ w ∈ vs, (IndexedCells.insert state v target).1.owner w = none := by
      intro w hw
      have hne : w ≠ v := fun he => (List.nodup_cons.mp hn).1 (he ▸ hw)
      simpa [IndexedCells.insert, ho, IndexedOwners.put, hne] using ha w (by simp [hw])
    have hh := ih _ _ hi.1 (List.nodup_cons.mp hn).2 htail
    refine ⟨?_, ?_⟩
    · simpa only [insertMany, append_many_cons] using hh.1
    · simp only [insertMany, hi.2, hh.2, List.length_cons]
      omega

theorem insert_many_owner_frame (state : IndexedCells.State α) (target : Nat) (xs : List α)
    (w : α) (hw : w ∉ xs) : (insertMany target xs state).1.owner w = state.owner w := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih =>
    have hne : w ≠ v := fun he => hw (by simp [he])
    have ht : w ∉ vs := fun hm => hw (List.mem_cons_of_mem _ hm)
    have hrest := ih (IndexedCells.insert state v target).1 ht
    change (insertMany target vs (IndexedCells.insert state v target).1).1.owner w = _
    rw [hrest]
    cases ho : state.owner v <;> simp [IndexedCells.insert, ho, IndexedOwners.put, hne]

def appendCell (state : State α) (target : Nat) (C : List α) : State α × Nat :=
  let members := insertMany target C state.members
  let outer := IndexedLinks.run (IndexedLinks.insertBefore 0 target) state.outer
  (⟨members.1,outer.2.1⟩,members.2 + outer.2.2)

theorem append_cell_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (target : Nat) (C : List α) (hr : Valid state cells order)
    (hf : target ∉ 0 :: order) (hn : C.Nodup) (ha : ∀ v ∈ C, state.members.owner v = none)
    (hne : C ≠ []) :
    Valid (appendCell state target C).1 (appendMany cells target C) (order ++ [target]) ∧
      (order ++ [target]).map (appendMany cells target C) = order.map cells ++ [C] ∧
      (appendCell state target C).2 = 7 * C.length + 5 := by
  have hfo : target ∉ order := fun hm => hf (List.mem_cons_of_mem _ hm)
  have hempty : cells target = [] := by
    by_cases he : cells target = []
    · exact he
    · exact False.elim (hfo ((hr.live target).mp he))
  have hm := insert_many_correct_cost state.members cells target C hr.members hn ha
  have ho := IndexedLinks.insert_correct_cost state.outer 0 target order []
    (by simpa using hr.outer) (by simpa using hf)
  have hlive : ∀ c, appendMany cells target C c ≠ [] ↔ c ∈ order ++ [target] := by
    intro c
    by_cases hc : c = target
    · subst c
      simp [appendMany, hempty, hne]
    · simpa [appendMany, hc] using hr.live c
  have hmap : order.map (appendMany cells target C) = order.map cells := by
    apply List.map_congr_left
    intro c hc
    have hct : c ≠ target := fun he => hfo (he ▸ hc)
    simp [appendMany, hct]
  refine ⟨⟨hm.1, by simpa [appendCell] using ho.1, hlive⟩, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, hmap]
    simp [appendMany, hempty]
  · simp [appendCell, hm.2, IndexedLinks.insert_run]

def appendGroups : List (List α) → Nat → State α → State α × Nat × Nat
  | [], next, state => (state,next,0)
  | C :: Q, next, state =>
    let first := appendCell state next C
    let rest := appendGroups Q (next+1) first.1
    (rest.1,rest.2.1,first.2 + rest.2.2 + 3)

def seedCells : List (List α) → Nat → (Nat → List α) → Nat → List α
  | [], _, cells => cells
  | C :: Q, next, cells => seedCells Q (next+1) (appendMany cells next C)

theorem append_groups_next (Q : List (List α)) (next : Nat) (state : State α) :
    (appendGroups Q next state).2.1 = next + Q.length := by
  induction Q generalizing next state with
  | nil => simp [appendGroups]
  | cons C Q ih => simp [appendGroups, ih, Nat.add_comm, Nat.add_left_comm]

theorem append_groups_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (Q : List (List α)) (next : Nat) (hr : Valid state cells order)
    (hn : Q.flatten.Nodup) (ha : ∀ v ∈ Q.flatten, state.members.owner v = none)
    (hne : ∀ C ∈ Q, C ≠ []) (hp : 0 < next) (hb : ∀ c ∈ order, c < next) :
    (∃ resultOrder,
      Valid (appendGroups Q next state).1 (seedCells Q next cells) resultOrder ∧
      resultOrder.map (seedCells Q next cells) = order.map cells ++ Q ∧
      ∀ c ∈ resultOrder, c < (appendGroups Q next state).2.1) ∧
      (appendGroups Q next state).2.2 = 7 * Q.flatten.length + 8 * Q.length := by
  induction Q generalizing state cells order next with
  | nil =>
    refine ⟨⟨order,hr,by simp [seedCells],hb⟩,?_⟩
    simp [appendGroups]
  | cons C Q ih =>
    have hsplit := List.nodup_append.mp hn
    have hf : next ∉ 0 :: order := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · omega
      · have h := hb next hm; omega
    have hi := append_cell_correct_cost state cells order next C hr hf hsplit.1
      (fun v hv => ha v (List.mem_append_left _ hv)) (hne C (by simp))
    have htail : ∀ v ∈ Q.flatten, (appendCell state next C).1.members.owner v = none := by
      intro v hv
      have hnot : v ∉ C := fun h => hsplit.2.2 v h v hv rfl
      change (insertMany next C state.members).1.owner v = none
      rw [insert_many_owner_frame state.members next C v hnot]
      exact ha v (List.mem_append_right _ hv)
    have hbound : ∀ c ∈ order ++ [next], c < next+1 := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · have h := hb c hc; omega
      · have he : c = next := by simpa using hc
        omega
    have hh := ih (appendCell state next C).1 (appendMany cells next C) (order ++ [next])
      (next+1) hi.1 hsplit.2.1 htail (fun D hD => hne D (by simp [hD])) (by omega) hbound
    obtain ⟨out,hvalid,himage,hout⟩ := hh.1
    refine ⟨⟨out,hvalid,?_,hout⟩,?_⟩
    · change out.map (seedCells Q (next+1) (appendMany cells next C)) = _
      rw [himage, hi.2.1]
      simp [List.append_assoc]
    · simp only [appendGroups, hi.2.2, hh.2, List.flatten_cons, List.length_append, List.length_cons]
      omega

def seed (Q : List (List α)) : State α × Nat × Nat := appendGroups Q 1 empty

omit [DecidableEq α] in
theorem group_count_le_mass (Q : List (List α)) (hn : ∀ C ∈ Q, C ≠ []) :
    Q.length ≤ Q.flatten.length := by
  induction Q with
  | nil => exact Nat.le_refl 0
  | cons C Q ih =>
    have hc := List.length_pos_iff.mpr (hn C (by simp))
    have ht := ih (fun D hD => hn D (by simp [hD]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem seed_correct_cost (Q : List (List α)) (hn : Q.flatten.Nodup)
    (hne : ∀ C ∈ Q, C ≠ []) :
    (∃ order, Valid (seed Q).1 (seedCells Q 1 (fun _ => [])) order ∧
      order.map (seedCells Q 1 (fun _ => [])) = Q ∧
      ∀ c ∈ order, c < (seed Q).2.1) ∧
      0 < (seed Q).2.1 ∧ (seed Q).2.2 ≤ 15 * Q.flatten.length := by
  have h := append_groups_correct_cost empty (fun _ => []) [] Q 1 empty_valid hn
    (by intro v _; rfl) hne (by omega) (by simp)
  have hm := group_count_le_mass Q hne
  refine ⟨?_,?_,?_⟩
  · simpa only [seed, List.map_nil, List.nil_append] using h.1
  · rw [seed, append_groups_next]
    omega
  · change (appendGroups Q 1 empty).2.2 ≤ _
    rw [h.2]
    omega

end DynamicLexBFS.IndexedSeed
