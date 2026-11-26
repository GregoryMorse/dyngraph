module
public import History

@[expose] public section


/-! Node-count charging for the executable functional event tree. This is
the manuscript's 2(n+m)+3 certificate-size bound, not its update-time bound.
The full adjacency matrix over the finite vertex list counts directed arcs
(loops may be included; they only make the upper bound more conservative).
-/
namespace DynamicLexBFS.Size
open History
variable {α : Type} [DecidableEq α]

def nodes : Tree α → Nat
  | .cell _ | .done _ _ => 1
  | .branch _ _ _ l r => 1 + nodes l + nodes r

def weight (f : α → Nat) (xs : List α) : Nat := (xs.map f).sum

def degree (E : α → α → Bool) (V : List α) (v : α) : Nat := (V.filter (E v)).length
def arcs (E : α → α → Bool) (V : List α) : Nat := weight (degree E V) V

def initial (r : α) (V : List α) : Tree α :=
  if V.erase r = [] then .cell [r]
  else .branch .root 0 [] (.cell [r]) (.cell (V.erase r))

theorem initial_vertices (r : α) (V : List α) (hr : r ∈ V) :
    (vertices (initial r V)).Perm V := by
  have hp := (List.perm_cons_erase hr).symm
  unfold initial
  split
  · rename_i h; simpa [vertices, h] using hp
  · exact hp

theorem initial_sound (r : α) (V : List α) (hr : r ∈ V) (hn : V.Nodup) : Sound (initial r V) := by
  refine ⟨?_, (initial_vertices r V hr).symm.nodup hn⟩
  unfold initial; split <;> simp [Clean]

theorem initial_bounded (r : α) (V : List α) : Bounded 0 (initial r V) := by
  unfold initial; split <;> simp [Bounded]

theorem initial_nodes (r : α) (V : List α) : nodes (initial r V) ≤ 3 := by
  unfold initial; split <;> simp [nodes]

omit [DecidableEq α] in
theorem refine_nodes (p : α) (t : Nat) (A : α → Bool) (h : Tree α) :
    nodes (refine p t A h) ≤ nodes h + 2 * ((vertices h).filter A).length := by
  induction h with
  | cell C =>
    by_cases hh : C.filter A = []
    · simp [refine, MemberLists.record, hh, embed, nodes, vertices]
    · have hl : 0 < (C.filter A).length := by
        have hne : (C.filter A).length ≠ 0 := fun hz => hh (List.eq_nil_of_length_eq_zero hz)
        omega
      simp only [refine, MemberLists.record, ite_eq_right hh, embed, nodes, vertices]
      omega
  | done v s => simp [refine, nodes]
  | branch k s cache l r ihl ihr =>
    simp only [refine, nodes, vertices, List.filter_append, List.length_append]
    omega

theorem pop_nodes (v : α) (t : Nat) (h : Tree α) :
    nodes (pop v t h) ≤ nodes h + 2 * (vertices h).count v := by
  induction h with
  | cell C =>
    simp only [pop]
    split
    · rename_i hv
      have hc := List.count_pos_iff.mpr hv
      split <;> simp only [nodes, vertices] <;> omega
    · simp [nodes]
  | done _ _ => simp [pop, nodes]
  | branch _ _ _ _ _ ihl ihr =>
    simp only [pop, nodes, vertices, List.count_append]
    omega

theorem step_nodes (E : α → α → Bool) (v : α) (t : Nat) (h : Tree α)
    (hn : (vertices h).Nodup) :
    nodes (step E v t h) ≤ nodes h + 2 + 2 * degree E (vertices h) v := by
  have hr := refine_nodes v t (E v) (pop v t h)
  have hp := pop_nodes v t h
  have hf := ((pop_vertices v t h).filter (E v)).length_eq
  have hc := (List.nodup_iff_count.mp hn) v
  dsimp only [step, degree] at *
  omega

theorem weight_subset (f : α → Nat) (xs ys : List α) (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : weight f xs ≤ weight f ys := by
  induction xs generalizing ys with
  | nil => simp [weight]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hnd := List.nodup_cons.mp hn
    have hsub : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have hax : a ≠ x := by intro h; subst a; exact hnd.1 ha
      exact (List.mem_erase_of_ne hax).mpr (hs a (by simp [ha]))
    have hi := ih (ys.erase x) hnd.2 hsub
    have he := ((List.perm_cons_erase hx).map f).sum_nat
    simp only [List.map_cons, List.sum_cons] at he
    dsimp only [weight] at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem length_subset (xs ys : List α) (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  have h := weight_subset (fun _ => 1) xs ys hn hs
  have aux : ∀ zs : List α, weight (fun _ => 1) zs = zs.length := by
    intro zs; induction zs with
    | nil => rfl
    | cons _ _ ih =>
      dsimp only [weight] at ih
      simp only [weight, List.map_cons, List.sum_cons, List.length_cons]
      omega
  simpa only [aux] using h

theorem run_nodes (E : α → α → Bool) (t : Nat) (vs V : List α) (h : Tree α)
    (hn : (vertices h).Nodup) (hp : (vertices h).Perm V) :
    nodes (run E t vs h) ≤ nodes h + 2 * vs.length + 2 * weight (degree E V) vs := by
  induction vs generalizing t h with
  | nil => simp [run, weight]
  | cons v vs ih =>
    have hstep := step_vertices E v t h
    have hi := ih (t+1) (step E v t h) (hstep.symm.nodup hn) (hstep.trans hp)
    have hs := step_nodes E v t h hn
    have hd := (hp.filter (E v)).length_eq
    change degree E (vertices h) v = degree E V v at hd
    simp only [run, weight, List.map_cons, List.sum_cons, List.length_cons]
    dsimp only [weight] at hi
    omega

/-- The complete recorded tree satisfies the claimed linear size bound for
every finite graph and every nonrepeating prescribed pivot sequence. -/
theorem certificate_size_bound (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hv : V.Nodup) (ho : order.Nodup)
    (hs : ∀ v ∈ order, v ∈ V) :
    nodes (run E 1 order (initial r V)) ≤ 2 * (V.length + arcs E V) + 3 := by
  have hb := run_nodes E 1 order V (initial r V)
    (initial_sound r V hr hv).2 (initial_vertices r V hr)
  have hi := initial_nodes r V
  have hn := length_subset order V ho hs
  have hm := weight_subset (degree E V) order V ho hs
  dsimp only [arcs]
  omega

end DynamicLexBFS.Size
