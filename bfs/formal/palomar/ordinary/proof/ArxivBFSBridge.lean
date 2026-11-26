module
public import ActualDistances

@[expose] public section

set_option autoImplicit false

namespace DynamicLexBFS.ArxivBFSBridge
open Completion Relabel ActualDistances
variable {α : Type} [DecidableEq α]

def ThreePoint (E : α → α → Bool) (r : α) (order : List α) : Prop :=
  ∀ i j k, i < j → j < k → k < order.length →
    E (position order r i) (position order r k) = true →
    E (position order r i) (position order r j) = false →
    ∃ q, q < i ∧ E (position order r q) (position order r j) = true

def BFSOrder (E : α → α → Bool) (r : α) (order : List α) : Prop :=
  order.head? = some r ∧ order.Nodup ∧
    (∀ v, Reachable E r v ↔ v ∈ order) ∧ ThreePoint E r order

structure ValidView (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) : Prop where
  bfs : BFSOrder E r order
  root_parent : parent r = none
  shortest : ShortestOn E r order level
  root_level : level r = 0
  sorted : ∀ i j, i ≤ j → j < order.length →
    level (position order r i) ≤ level (position order r j)
  outside : ∀ v, v ∉ order → parent v = none
  parents : ∀ v ∈ order, v ≠ r → ∃ p,
    p ∈ order ∧ E p v = true ∧ parent v = some p ∧ level v = level p + 1

inductive ParentWalk (parent : α → Option α) (r : α) : α → Nat → Prop where
  | root : ParentWalk parent r r 0
  | step {u v : α} {k : Nat} : ParentWalk parent r u k →
      parent v = some u → ParentWalk parent r v (k+1)

theorem lex_three_point (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    ThreePoint E r order := by
  have hf := (rooted_order_characterization E r V order hr hn ho).2.2
  intro i j k hij hjk hk hik hij'
  have hi : i < order.length := by omega
  have hj : j < order.length := by omega
  have ha : graph E r order i k = true := by rw [graph_edge E r order i k hi hk]; exact hik
  have hb : graph E r order i j = false := by rw [graph_edge E r order i j hi hj]; exact hij'
  obtain ⟨q,hq,hqj,_⟩ := hf k j i hij hjk hk ha hb
  refine ⟨q,hq,?_⟩
  rw [graph_edge E r order q j (by omega) hj] at hqj
  exact hqj

theorem lex_to_bfs (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    BFSOrder E r order :=
  ⟨ho.1,ho.2.1,ho.2.2.1,lex_three_point E r V order hr hn ho⟩

theorem first_edges (E : α → α → Bool) (r v p : α) (order : List α)
    (hf : ParentState.first E r order v = some p) :
    p ∈ order ∧ E p v = true := by
  have hv : v ≠ r := by intro he; simp [ParentState.first,he] at hf
  have hh : order.find? (fun q => E q v) = some p := by
    simpa only [ParentState.first,ite_eq_right hv] using hf
  exact ⟨List.mem_of_find?_eq_some hh,List.find?_some (p := fun q => E q v) hh⟩

theorem first_outside (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) (v : α) (hv : v ∉ order) :
    ParentState.first E r order v = none := by
  cases hf : ParentState.first E r order v with
  | none => rfl
  | some p =>
    obtain ⟨hp,he⟩ := first_edges E r v p order hf
    have reached : Reachable E r v := .step ((ho.2.2.1 p).mpr hp) he
    exact False.elim (hv ((ho.2.2.1 v).mp reached))

theorem lex_view (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    ∃ level, ValidView E r order (ParentState.first E r order) level := by
  obtain ⟨level,hzero,hs,hm,hp⟩ := rooted_distances E r V order hr hn ho
  refine ⟨level,?_⟩
  refine ⟨lex_to_bfs E r V order hr hn ho,?_,hs,hzero,hm,
    first_outside E r V order ho,?_⟩
  · simp [ParentState.first]
  · intro v hv hvr
    obtain ⟨p,hfirst,hlevel⟩ := hp v hv hvr
    obtain ⟨hmem,hedge⟩ := first_edges E r v p order hfirst
    exact ⟨p,hmem,hedge,hfirst,hlevel⟩

omit [DecidableEq α] in
theorem edge_relaxation (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (u v : α) (hu : u ∈ order) (he : E u v = true) :
    v ∈ order ∧ level v ≤ level u + 1 := by
  have huReach : Reachable E r u := (h.bfs.2.2.1 u).mpr hu
  have hv : v ∈ order := (h.bfs.2.2.1 v).mp (.step huReach he)
  exact ⟨hv,(h.shortest v hv).2 _ (.step (h.shortest u hu).1 he)⟩

omit [DecidableEq α] in
theorem parent_decreases (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (v p : α) (hv : v ∈ order) (hvr : v ≠ r) (hf : parent v = some p) :
    level p < level v := by
  obtain ⟨q,_,_,hq,hl⟩ := h.parents v hv hvr
  have he : q = p := Option.some.inj (hq.symm.trans hf)
  subst q
  omega

omit [DecidableEq α] in
theorem zero_only_root (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (v : α) (hv : v ∈ order) (hz : level v = 0) : v = r := by
  have hw := (h.shortest v hv).1
  rw [hz] at hw
  cases hw
  rfl

omit [DecidableEq α] in
theorem parent_chain (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (v : α) (hv : v ∈ order) : ParentWalk parent r v (level v) := by
  have chain : ∀ k v, level v = k → v ∈ order → ParentWalk parent r v k := by
    intro k
    induction k with
    | zero =>
      intro v hk hmem
      have he := zero_only_root E r order parent level h v hmem hk
      subst v
      exact .root
    | succ k ih =>
      intro v hk hmem
      have hvr : v ≠ r := by
        intro he
        subst v
        have hz := h.root_level
        omega
      obtain ⟨p,hp,_,hf,hl⟩ := h.parents v hmem hvr
      have hpk : level p = k := by omega
      exact .step (ih p hpk hp) hf
  exact chain (level v) v rfl hv

omit [DecidableEq α] in
theorem level_blocks (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < order.length)
    (he : level (position order r i) = level (position order r k)) :
    level (position order r j) = level (position order r i) := by
  have hfirst := h.sorted i j hij (by omega)
  have hlast := h.sorted j k hjk hk
  omega

omit [DecidableEq α] in
theorem no_skipping_edge (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (u v : α) (hu : u ∈ order) (hl : level u + 2 ≤ level v) : E u v = false := by
  cases he : E u v with
  | false => rfl
  | true =>
    have hb := (edge_relaxation E r order parent level h u v hu he).2
    omega

omit [DecidableEq α] in
theorem parent_minimal (E : α → α → Bool) (r : α) (order : List α)
    (parent : α → Option α) (level : α → Nat) (h : ValidView E r order parent level)
    (v p z : α) (hv : v ∈ order) (hvr : v ≠ r) (hf : parent v = some p)
    (hz : z ∈ order) (he : E z v = true) : level p ≤ level z := by
  obtain ⟨q,_,_,hq,hl⟩ := h.parents v hv hvr
  have heq : q = p := Option.some.inj (hq.symm.trans hf)
  subst q
  have hb := (edge_relaxation E r order parent level h z v hz he).2
  omega

theorem static_view (E : α → α → Bool) (r : α) (V : List α)
    (hc : Closed E V) (hr : r ∈ V) (hn : V.Nodup) :
    ∃ level, ValidView E r (search E r V) (ParentState.first E r (search E r V)) level :=
  lex_view E r V (search E r V) hr hn (search_correct E r V hc hr hn)

omit [DecidableEq α] in
theorem nonunique_parent_choices :
    ∃ E : Fin 4 → Fin 4 → Bool, ∃ V W : List (Fin 4),
      RootedOrder E 0 V (search E 0 V) ∧ RootedOrder E 0 W (search E 0 W) ∧
      ParentState.first E 0 (search E 0 V) 3 ≠ ParentState.first E 0 (search E 0 W) 3 := by
  let E : Fin 4 → Fin 4 → Bool := fun u v =>
    decide ((u=0 ∧ (v=1 ∨ v=2)) ∨ ((u=1 ∨ u=2) ∧ v=3))
  let V : List (Fin 4) := [0,1,2,3]
  let W : List (Fin 4) := [0,2,1,3]
  have hmem : ∀ v : Fin 4, v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by
    intro v
    have hv := v.isLt
    have hval : v.val=0 ∨ v.val=1 ∨ v.val=2 ∨ v.val=3 := by omega
    rcases hval with h0 | h1 | h2 | h3
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h3)))
  have hcV : Closed E V := by
    intro _ _ v _
    rcases hmem v with he | he | he | he <;> subst v <;> decide
  have hcW : Closed E W := by
    intro _ _ v _
    rcases hmem v with he | he | he | he <;> subst v <;> decide
  refine ⟨E,V,W,search_correct E 0 V hcV (by decide) (by decide),
    search_correct E 0 W hcW (by decide) (by decide),?_⟩
  decide

end DynamicLexBFS.ArxivBFSBridge
