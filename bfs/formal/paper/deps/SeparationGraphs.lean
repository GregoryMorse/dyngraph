module
public import ProjectionCost
public import Metric

@[expose] public section

namespace DynamicLexBFS.SeparationGraphs
open History Completion Metric

def V : List Nat := [0,1,2,3]
def first (u v : Nat) : Bool :=
  decide ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)))
def second (u v : Nat) : Bool := decide (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3))
def firstAfter := Dynamic.update false first 0 2
def secondAfter := Dynamic.update false second 0 2

def built (E : Nat → Nat → Bool) : List Nat :=
  [0] ++ finish E 0 V.length [0] 2 (run E 1 [0] (Size.initial 0 V))
def certificate (E : Nat → Nat → Bool) := run E 1 (built E) (Size.initial 0 V)

theorem first_closed : Closed first V := by
  intro u _ v he
  simp only [first, decide_eq_true_eq] at he
  simp only [V, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem second_closed : Closed second V := by
  intro u _ v he
  simp only [second, decide_eq_true_eq] at he
  simp only [V, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem delete_subset (E : Nat → Nat → Bool) (u v : Nat)
    (he : Dynamic.update false E 0 2 u v = true) : E u v = true := by
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 2
    · subst v
      simp [Dynamic.update, Dynamic.changed] at he
    · simpa [Dynamic.update, Dynamic.changed, hv] using he
  · simpa [Dynamic.update, hu] using he

theorem firstAfter_closed : Closed firstAfter V := by
  intro u hu v he
  exact first_closed u hu v (delete_subset first u v he)

theorem secondAfter_closed : Closed secondAfter V := by
  intro u hu v he
  exact second_closed u hu v (delete_subset second u v he)

theorem built_rooted (E : Nat → Nat → Bool) (hc : Closed E V) :
    RootedOrder E 0 V (built E) := by
  have hv : Execution.Valid E 0 [] 1 [0] (Size.initial 0 V) :=
    ⟨initial_front 0 V, Or.inl rfl, True.intro⟩
  exact (complete_prefix E 0 V [0] (run E 1 [0] (Size.initial 0 V))
    hc (by decide) (by decide) (by decide) hv (Equiv.refl _)).1

theorem old_orders : built first = [0,1,2,3] ∧ built second = [0,1,2,3] := by
  constructor <;> rfl

theorem new_orders : built firstAfter = [0,1,3,2] ∧ built secondAfter = [0,1,3] := by
  constructor <;> rfl

theorem same_projection :
    ProjectionProgram.project 0 (certificate first) =
      ProjectionProgram.project 0 (certificate second) := by
  rfl

theorem different_certificate : ¬ Equiv (certificate first) (certificate second) := by
  intro he
  have hn := SliceMarkBound.nodes_equiv _ _ he
  change 11 = 9 at hn
  omega

def hasHit (pivot stamp : Nat) : Tree Nat → Bool
  | .cell _ => false
  | .done _ _ => false
  | .branch k t _ l r =>
      (match k with | .hit v => v == pivot && t == stamp | _ => false) ||
        hasHit pivot stamp l || hasHit pivot stamp r

def hasFullHit (pivot stamp : Nat) (members : List Nat) : Tree Nat → Bool
  | .cell _ => false
  | .done _ _ => false
  | .branch k t _ l r =>
      (match k with
        | .hit v => v == pivot && t == stamp &&
            vertices l == members && vertices r == []
        | _ => false) ||
        hasFullHit pivot stamp members l || hasFullHit pivot stamp members r

theorem distinguishing_hit :
    hasHit 1 2 (certificate first) = true ∧ hasHit 1 2 (certificate second) = false ∧
      hasFullHit 1 2 [2,3] (certificate first) = true ∧
      hasFullHit 1 2 [2,3] (certificate second) = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem deletion_applicable : first 0 2 = true ∧ second 0 2 = true := by
  constructor <;> rfl

theorem post_reachability :
    Reachable firstAfter 0 2 ∧ ¬ Reachable secondAfter 0 2 := by
  constructor
  · apply (built_rooted firstAfter firstAfter_closed).2.2.1 2 |>.mpr
    rw [new_orders.1]
    decide
  · intro hr
    have hm := (built_rooted secondAfter secondAfter_closed).2.2.1 2 |>.mp hr
    rw [new_orders.2] at hm
    contradiction

def beforeDistance (v : Nat) := if v = 0 then 0 else 1
def afterDistance (v : Nat) := if v = 0 then 0 else if v = 2 then 2 else 1

theorem first_before_distances : Distances first 0 V beforeDistance := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v hv
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Walk.root
    · exact .step Walk.root (by decide)
    · exact .step Walk.root (by decide)
    · exact .step Walk.root (by decide)
  · intro u hu v hv he
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      simp [first, beforeDistance] at he ⊢

theorem first_after_distances : Distances firstAfter 0 V afterDistance := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v hv
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Walk.root
    · exact .step Walk.root (by decide)
    · exact .step (.step (v := 1) Walk.root (by decide)) (by decide)
    · exact .step Walk.root (by decide)
  · intro u hu v hv he
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      simp [firstAfter, Dynamic.update, Dynamic.changed, first, afterDistance] at he ⊢

theorem level_change :
    Walk first 0 2 1 ∧ Walk firstAfter 0 2 2 ∧
      (∀ k, Walk first 0 2 k → 1 ≤ k) ∧
      (∀ k, Walk firstAfter 0 2 k → 2 ≤ k) := by
  refine ⟨.step Walk.root (by decide),
    .step (.step (v := 1) Walk.root (by decide)) (by decide), ?_, ?_⟩
  · intro k hk
    exact distance_lower first 0 V beforeDistance first_closed (by decide)
      first_before_distances hk
  · intro k hk
    exact distance_lower firstAfter 0 V afterDistance firstAfter_closed (by decide)
      first_after_distances hk

theorem other_updated_execution :
    Execution.Valid firstAfter 0 [] 1 [0,3,1,2] (Size.initial 0 V) := by
  refine ⟨initial_front 0 V, Or.inl rfl, ?_⟩
  refine ⟨⟨[1,3],[[2]],rfl,by decide⟩, Or.inr ⟨0,by decide,by decide⟩, ?_⟩
  refine ⟨⟨[1],[[2]],rfl,by decide⟩, Or.inr ⟨0,by decide,by decide⟩, ?_⟩
  exact ⟨⟨[2],[],rfl,by decide⟩, Or.inr ⟨1,by decide,by decide⟩, True.intro⟩

theorem other_updated_rooted : RootedOrder firstAfter 0 V [0,3,1,2] := by
  refine ⟨rfl,by decide,?_,other_updated_execution⟩
  intro v
  rw [(built_rooted firstAfter firstAfter_closed).2.2.1 v, new_orders.1]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem updated_perm (order : List Nat) (ho : RootedOrder firstAfter 0 V order) :
    order.Perm V := by
  apply (List.perm_ext_iff_of_nodup ho.2.1 (by decide : V.Nodup)).mpr
  intro v
  rw [← ho.2.2.1 v, (built_rooted firstAfter firstAfter_closed).2.2.1 v, new_orders.1]
  simp only [V, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem nonroot_member (order : List Nat) (ho : RootedOrder firstAfter 0 V order)
    (v : Nat) (hv : v ∈ order) (hne : v ≠ 0) : v = 1 ∨ v = 2 ∨ v = 3 := by
  have hm := (updated_perm order ho).mem_iff.mp hv
  simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem updated_exact (order : List Nat) (ho : RootedOrder firstAfter 0 V order) :
    order = [0,1,3,2] ∨ order = [0,3,1,2] := by
  have hp := updated_perm order ho
  have hl : order.length = 4 := by simpa [V] using hp.length_eq
  cases order with
  | nil => simp at hl
  | cons root tail =>
      have hr : root = 0 := by simpa using ho.1
      subst root
      cases tail with
      | nil => simp at hl
      | cons a tail =>
          cases tail with
          | nil => simp at hl
          | cons b tail =>
              cases tail with
              | nil => simp at hl
              | cons c tail =>
                  have hn : tail.length = 0 := by simp only [List.length_cons] at hl; omega
                  have ht : tail = [] := List.eq_nil_of_length_eq_zero hn
                  subst tail
                  have hz := (List.nodup_cons.mp ho.2.1).1
                  have ha0 : a ≠ 0 := by intro he; apply hz; rw [← he]; simp
                  have hb0 : b ≠ 0 := by intro he; apply hz; rw [← he]; simp
                  have hc0 : c ≠ 0 := by intro he; apply hz; rw [← he]; simp
                  have ha := nonroot_member _ ho a (by simp) ha0
                  have hb := nonroot_member _ ho b (by simp) hb0
                  have hc := nonroot_member _ ho c (by simp) hc0
                  have hm := order_distance_monotone firstAfter 0 V [0,a,b,c] afterDistance
                    firstAfter_closed (by decide) (by decide) ho first_after_distances
                  rcases ha with rfl | rfl | rfl <;>
                    rcases hb with rfl | rfl | rfl <;>
                    rcases hc with rfl | rfl | rfl
                  all_goals try { have hnd := ho.2.1; simp at hnd }
                  all_goals try exact Or.inl rfl
                  all_goals try exact Or.inr rfl
                  all_goals
                    have h1 := hm 1 3 (by decide) (by decide)
                    have h2 := hm 2 3 (by decide) (by decide)
                    simp [Relabel.position, afterDistance] at h1 h2

theorem updated_orders_iff (order : List Nat) :
    RootedOrder firstAfter 0 V order ↔ order = [0,1,3,2] ∨ order = [0,3,1,2] := by
  constructor
  · exact updated_exact order
  · rintro (he | he)
    · subst order
      simpa only [new_orders.1] using built_rooted firstAfter firstAfter_closed
    · subst order
      exact other_updated_rooted

theorem actual_slice_projections :
    ProjectionCost.Represents first 0 [0,1,2,3] (ProjectionProgram.project 0 (certificate first)) ∧
      ProjectionCost.Represents second 0 [0,1,2,3] (ProjectionProgram.project 0 (certificate second)) := by
  constructor
  · have hc := (ProjectionCost.recorded_projection first 0 V (built first) (certificate first)
      (by decide) (by decide) first_closed (built_rooted first first_closed) (Equiv.refl _)).1
    simpa only [old_orders.1] using hc
  · have hc := (ProjectionCost.recorded_projection second 0 V (built second) (certificate second)
      (by decide) (by decide) second_closed (built_rooted second second_closed) (Equiv.refl _)).1
    simpa only [old_orders.2] using hc

theorem separation_witness :
    (built first, ProjectionProgram.project 0 (certificate first)) =
      (built second, ProjectionProgram.project 0 (certificate second)) ∧
    ¬ Equiv (certificate first) (certificate second) ∧
    (first 0 2 = true ∧ second 0 2 = true) ∧
    (Reachable firstAfter 0 2 ∧ ¬ Reachable secondAfter 0 2) ∧
    (Walk first 0 2 1 ∧ Walk firstAfter 0 2 2 ∧
      (∀ k, Walk first 0 2 k → 1 ≤ k) ∧
      (∀ k, Walk firstAfter 0 2 k → 2 ≤ k)) := by
  refine ⟨?_,different_certificate,deletion_applicable,post_reachability,level_change⟩
  simp only [old_orders.1,old_orders.2,same_projection]

theorem all_post_orders_differ (left right : List Nat)
    (hl : RootedOrder firstAfter 0 V left) (hr : RootedOrder secondAfter 0 V right) :
    left ≠ right := by
  intro he
  have hm := (hl.2.2.1 2).mp post_reachability.1
  rw [he] at hm
  exact post_reachability.2 ((hr.2.2.1 2).mpr hm)

def summary (E : Nat → Nat → Bool) := (built E, ProjectionProgram.project 0 (certificate E))

theorem summary_only_impossible
    (f : (List Nat × GenericForest.Forest Nat) → List Nat) :
    ¬ (RootedOrder firstAfter 0 V (f (summary first)) ∧
      RootedOrder secondAfter 0 V (f (summary second))) := by
  rintro ⟨hl,hr⟩
  exact all_post_orders_differ _ _ hl hr (congrArg f separation_witness.1)

end DynamicLexBFS.SeparationGraphs
