module

public import LNF.JungleStructured
public import LNF.Reducible.DfsDeletionRoseFacts

public section

/-! From a rose tree over `Option V` (virtual root `none`) whose Euler tour has no repeats and contains
    every vertex, and a parent function consistent with the tree, build a `StructuredTree` (hence a
    `Jungle`) whose stamps are tour positions.  Used for the oracle walk's result `J_W` (Theorem A). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

open LNF

universe u
variable {V : Type u} [DecidableEq V]

/-- every label occurs as a subtree -/
@[expose] def RT.Spans (t : RT (Option V)) : Prop := ∀ x : Option V, ∃ s, RT.Sub s t ∧ s.lab = x

theorem RT.mem_euler_of_sub {s t : RT (Option V)} (h : RT.Sub s t) (b : Bool) : (s.lab, b) ∈ t.euler := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix h
  obtain ⟨body, hb⟩ := RT.euler_lab s
  rw [hAB, hb]
  cases b <;> simp

theorem idxOf_inj_mem {α : Type _} [DecidableEq α] (l : List α) (a b : α) (ha : a ∈ l) (hb : b ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  simp only [h] at h1
  rw [← h1, h2]

/-- the structured tree of a duplicate-free spanning rose tree -/
@[expose] def RT.toStructured (t : RT (Option V)) (base : Nat) (par : V → Option V) (hroot : t.lab = none)
    (hnd : t.euler.Nodup) (hsp : RT.Spans t) (hpar : ∀ v, t.ParentRel (par v) (some v)) :
    StructuredTree V where
  parent := par
  pre := fun x => base + t.pos (x, false)
  post := fun x => base + t.pos (x, true)
  interval_valid := by
    intro x
    obtain ⟨s, hs, hl⟩ := hsp x
    have := RT.pos_in_out hs hnd
    rw [hl] at this
    show base + _ < base + _
    omega
  pre_injective := by
    intro a b h
    obtain ⟨s, hs, hl⟩ := hsp a
    obtain ⟨s', hs', hl'⟩ := hsp b
    have ma := RT.mem_euler_of_sub hs false
    have mb := RT.mem_euler_of_sub hs' false
    rw [hl] at ma; rw [hl'] at mb
    have : t.pos (a, false) = t.pos (b, false) := by omega
    have := idxOf_inj_mem t.euler _ _ ma mb this
    exact (Prod.mk.inj this).1
  post_injective := by
    intro a b h
    obtain ⟨s, hs, hl⟩ := hsp a
    obtain ⟨s', hs', hl'⟩ := hsp b
    have ma := RT.mem_euler_of_sub hs true
    have mb := RT.mem_euler_of_sub hs' true
    rw [hl] at ma; rw [hl'] at mb
    have : t.pos (a, true) = t.pos (b, true) := by omega
    have := idxOf_inj_mem t.euler _ _ ma mb this
    exact (Prod.mk.inj this).1
  events_distinct := by
    intro a b h
    obtain ⟨s, hs, hl⟩ := hsp a
    obtain ⟨s', hs', hl'⟩ := hsp b
    have ma := RT.mem_euler_of_sub hs false
    have mb := RT.mem_euler_of_sub hs' true
    rw [hl] at ma; rw [hl'] at mb
    have : t.pos (a, false) = t.pos (b, true) := by omega
    have := idxOf_inj_mem t.euler _ _ ma mb this
    exact absurd (Prod.mk.inj this).2 (by simp)
  parent_strict := by
    intro v
    have := (RT.pos_parent (hpar v) hnd).1
    show base + _ < base + _
    omega
  parent_inside := by
    intro v
    have := RT.pos_parent (hpar v) hnd
    constructor
    · show base + _ ≤ base + _; omega
    · show base + _ ≤ base + _; omega
  root_inside := by
    intro v
    obtain ⟨s, hs, hl⟩ := hsp (some v)
    have m2 := RT.mem_euler_of_sub hs true
    rw [hl] at m2
    obtain ⟨body, hb⟩ := RT.euler_lab t
    rw [hroot] at hb
    have h0 : t.pos (none, false) = 0 := by unfold RT.pos; rw [hb]; simp [List.idxOf_cons_self]
    have e : (none, false) :: (body ++ [(none, true)]) = ((none, false) :: body) ++ [(none, true)] := by simp
    have hmem : (some v, true) ∈ (none, false) :: body := by
      rw [hb, e] at m2
      rcases List.mem_append.mp m2 with e1 | e1
      · exact e1
      · simp at e1
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hmem
    have hlt := idxOf_lt_of_split t.euler hnd (some v, true) (none, true) P (Q ++ [(none, true)])
      (by rw [hb, e, hPQ]; simp) (by simp)
    constructor
    · show base + _ ≤ base + _; omega
    · show base + _ ≤ base + _
      unfold RT.pos; omega
  sibling_disjoint := by
    intro v w hvw hp
    have hv := hpar v
    have hw := hpar w
    rw [hp] at hv
    rcases RT.pos_siblings hv hw (fun e => hvw (Option.some.inj e)) hnd with h | h
    · left; show base + _ < base + _; omega
    · right; show base + _ < base + _; omega

end LNF.Reducible.DfsDel
