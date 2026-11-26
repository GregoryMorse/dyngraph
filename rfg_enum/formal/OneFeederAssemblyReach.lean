module
public import SourcePoolAssemblyQuotient

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u c
variable {V : Type u} {C : Type c}

theorem one_feeder_triangular_root_reach_iff (edges : C → C → Prop) (feeds : Unit → C → Prop) (head : C) :
    Reach (triangularRelation edges (fun _ _ : Unit => False) (fun _ c => feeds () c)) (.inr ()) (.inl head) ↔
      PoolReached edges feeds head := by
  constructor
  · intro path
    have classify : ∀ target, Reach (triangularRelation edges (fun _ _ : Unit => False) (fun _ c => feeds () c))
        (.inr ()) target → target = .inr () ∨ ∃ c, target = .inl c ∧ PoolReached edges feeds c := by
      intro target walk
      induction walk with
      | refl => exact Or.inl rfl
      | @tail previous target _ edge ih =>
        rcases ih with root | ⟨before, label, reached⟩
        · subst previous
          cases target with
          | inl target => exact Or.inr ⟨target, rfl, pool_reached_feed edge⟩
          | inr tag => exact False.elim edge
        · subst previous
          cases target with
          | inl target => exact Or.inr ⟨target, rfl, pool_reached_step reached edge⟩
          | inr tag => exact False.elim edge
    rcases classify (.inl head) path with impossible | ⟨last, label, reached⟩
    · cases impossible
    · have same : head = last := Sum.inl.inj label
      exact same.symm ▸ reached
  · intro reached
    obtain ⟨pool, start, feed, path⟩ := reached
    cases pool
    have initial : triangularRelation edges (fun _ _ : Unit => False) (fun _ c => feeds () c) (.inr ()) (.inl start) := feed
    exact reach_trans (reach_edge initial) (triangular_left_reach_lift path)

theorem source_pool_assembly_root_reach_implies_pool {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (c : PartitionRoot partition) (path : Reach (sourcePoolAssemblyRelation partition regions graph) h c.val) :
    PoolHeaderReached graph c := by
  have projected := reach_projects_blocks (label := sourcePoolAssemblyLabel partition) path
  rw [source_pool_assembly_quotient, source_pool_assembly_label_root,
    (source_pool_assembly_label_inl_iff partition c.val c).mpr c.property.2] at projected
  exact (one_feeder_triangular_root_reach_iff _ _ c).mp projected

end ReducibleFlow.Formal

