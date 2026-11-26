module
public import VirtualSelectiveFields

@[expose] public section

/-! The maintained certificate/order core and concrete virtual-root tree
share one state. Logical auxiliary fields are its constant-access view;
there is no separately materialized parent/level reference store. -/
namespace DynamicLexBFS.VirtualCore
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : RankCore.State α
  tree : VirtualTree.State α

def project (r : α) (state : State α) : AuxCore.State α := ⟨state.base,VirtualTree.fields r state.tree⟩

structure Model (E : α → α → Bool) (r : α) (V order : List α) (state : State α) : Prop where
  core : AuxCore.Model E r V order (project r state)
  tree : VirtualTree.Model r state.tree

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

theorem supported (E : α → α → Bool) (r : α) (V order : List α) (state : State α)
    (hm : Model E r V order state) : StoredExecutable.Supported state.base.core.machine.base :=
  AuxCore.supported E r V order (project r state) hm.core

end DynamicLexBFS.VirtualCore
