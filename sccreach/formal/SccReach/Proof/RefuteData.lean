module

public import SccReach.Basic.SCC
public import SccReach.Basic.Closure

/-! Graph facts for the concrete instances of the errata E02 and E03 (R24), decided by kernel evaluation. -/

namespace SccReach.RefuteEx

public section

open Digraph

theorem reaches_congr {n : Nat} {G H : Digraph n} (h : ∀ u v, G.Edge u v ↔ H.Edge u v) {u v : Fin n} :
    G.Reaches u v ↔ H.Reaches u v :=
  ⟨fun p => p.mono fun a b e => (h a b).1 e, fun p => p.mono fun a b e => (h a b).2 e⟩

/-- Warshall's closure with an explicit `Bool` result type (instance search for nested `decide` needs it). -/
@[expose] def wsh {n : Nat} (M : Fin n → Fin n → Bool) (i j : Fin n) : Bool := warshall M i j

/-- The digraph of a Boolean matrix given as a plain function. -/
@[expose] def ofM {n : Nat} (M : Fin n → Fin n → Bool) : Digraph n := ofMat M

theorem edge_ofM {n : Nat} (M : Fin n → Fin n → Bool) (x y : Fin n) : (ofM M).Edge x y ↔ M x y = true := Iff.rfl

theorem wsh_iff {n : Nat} (M : Fin n → Fin n → Bool) (i j : Fin n) : wsh M i j = true ↔ (ofM M).Reaches i j :=
  warshall_iff M i j

/-- E02 example: `0 -> 1`, `1 <-> 2`; the deletion of `(1, 2)` splits `{1, 2}`, and `0` stops reaching `2`. -/
@[expose] def e02Adj : Fin 3 → Fin 3 → Bool := fun i j => [(0, 1), (1, 2), (2, 1)].contains (i.val, j.val)
@[expose] def e02Adj' : Fin 3 → Fin 3 → Bool := fun i j => [(0, 1), (2, 1)].contains (i.val, j.val)

theorem e02_del_edge (u v : Fin 3) : ((ofM e02Adj).deleteEdge 1 2).Edge u v ↔ (ofM e02Adj').Edge u v := by
  rw [edge_deleteEdge, edge_ofM, edge_ofM]
  revert u v
  decide

theorem e02_no_in (u : Fin 3) : ¬ (ofM e02Adj).Reaches u 0 := fun h => by
  have h' := (wsh_iff e02Adj u 0).2 h
  have key : ∀ u : Fin 3, wsh e02Adj u 0 = false := by decide
  rw [key u] at h'
  exact Bool.false_ne_true h'

theorem e02_r02 : (ofM e02Adj).Reaches 0 2 := (wsh_iff e02Adj 0 2).1 (by decide)
theorem e02_r12 : (ofM e02Adj).Reaches 1 2 := (wsh_iff e02Adj 1 2).1 (by decide)
theorem e02_r21 : (ofM e02Adj).Reaches 2 1 := (wsh_iff e02Adj 2 1).1 (by decide)

theorem e02_not_r02 : ¬ ((ofM e02Adj).deleteEdge 1 2).Reaches 0 2 := fun h => by
  have h' := (wsh_iff e02Adj' 0 2).2 ((reaches_congr e02_del_edge).1 h)
  revert h'
  decide

/-- E03 example: `0 <-> 1 -> 2 <-> 3 -> 0` is one SCC; deleting `(3, 0)` leaves `{0, 1}` and the sink `{2, 3}`. -/
@[expose] def e03Adj : Fin 4 → Fin 4 → Bool := fun i j => [(0, 1), (1, 0), (1, 2), (2, 3), (3, 2), (3, 0)].contains (i.val, j.val)
@[expose] def e03Adj' : Fin 4 → Fin 4 → Bool := fun i j => [(0, 1), (1, 0), (1, 2), (2, 3), (3, 2)].contains (i.val, j.val)

theorem e03_del_edge (u v : Fin 4) : ((ofM e03Adj).deleteEdge 3 0).Edge u v ↔ (ofM e03Adj').Edge u v := by
  rw [edge_deleteEdge, edge_ofM, edge_ofM]
  revert u v
  decide

theorem e03_all (u v : Fin 4) : (ofM e03Adj).Reaches u v :=
  (wsh_iff e03Adj u v).1 (by
    have key : ∀ u v : Fin 4, wsh e03Adj u v = true := by decide
    exact key u v)

theorem e03_cyc (v : Fin 4) (hv : v = 2 ∨ v = 3) : ((ofM e03Adj).deleteEdge 3 0).Reaches v v := by
  refine (reaches_congr e03_del_edge).2 ((wsh_iff e03Adj' v v).1 ?_)
  rcases hv with rfl | rfl <;> decide

theorem e03_closed (v : Fin 4) (hv : v = 2 ∨ v = 3) (w z : Fin 4)
    (hw : ((ofM e03Adj).deleteEdge 3 0).SameSCC w v) (e : ((ofM e03Adj).deleteEdge 3 0).Edge w z) :
    ((ofM e03Adj).deleteEdge 3 0).SameSCC z v := by
  have key : ∀ v : Fin 4, (v = 2 ∨ v = 3) → ∀ w z : Fin 4,
      (w = v ∨ (wsh e03Adj' w v = true ∧ wsh e03Adj' v w = true)) → e03Adj' w z = true →
      (z = v ∨ (wsh e03Adj' z v = true ∧ wsh e03Adj' v z = true)) := by
    decide
  have hs : ∀ a b : Fin 4, ((ofM e03Adj).deleteEdge 3 0).SameSCC a b ↔
      (a = b ∨ (wsh e03Adj' a b = true ∧ wsh e03Adj' b a = true)) := by
    intro a b
    constructor
    · rintro (h | ⟨p, q⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(wsh_iff e03Adj' a b).2 ((reaches_congr e03_del_edge).1 p),
          (wsh_iff e03Adj' b a).2 ((reaches_congr e03_del_edge).1 q)⟩
    · rintro (h | ⟨p, q⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(reaches_congr e03_del_edge).2 ((wsh_iff e03Adj' a b).1 p),
          (reaches_congr e03_del_edge).2 ((wsh_iff e03Adj' b a).1 q)⟩
  rw [hs] at hw ⊢
  exact key v hv w z hw ((e03_del_edge w z).1 e)

end

end SccReach.RefuteEx
