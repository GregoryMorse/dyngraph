module
public import CircularTreeInit
public import VirtualCore

@[expose] public section

/-! One runtime state contains the existing maintained certificate/order
core and the circular tree. The auxiliary fields are a constant-access
view. Reference trees occur only in the representation propositions. -/
namespace DynamicLexBFS.CircularCore
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  base : RankCore.State α
  tree : CircularTree.State α

def project (r : α) (state : State α) : AuxCore.State α := ⟨state.base,CircularTree.fields r state.tree⟩

structure Related (r : α) (state : State α) (reference : VirtualCore.State α) : Prop where
  base : state.base = reference.base
  tree : CircularTree.Related r state.tree reference.tree

structure Model (E : α → α → Bool) (r : α) (V order : List α) (state : State α) : Prop where
  core : AuxCore.Model E r V order (project r state)
  tree : ∃ reference, VirtualTree.Model r reference ∧ CircularTree.Related r state.tree reference

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

theorem project_eq (r : α) (state : State α) (reference : VirtualCore.State α) (hr : Related r state reference) :
    project r state = VirtualCore.project r reference := by
  simp only [project,VirtualCore.project,hr.base,CircularTree.fields_eq r state.tree reference.tree hr.tree]

theorem related_model (E : α → α → Bool) (r : α) (V order : List α)
    (state : State α) (reference : VirtualCore.State α)
    (hr : Related r state reference) (hm : VirtualCore.Model E r V order reference) : Model E r V order state := by
  refine ⟨?_,⟨reference.tree,hm.tree,hr.tree⟩⟩
  rw [project_eq r state reference hr]
  exact hm.core

theorem supported (E : α → α → Bool) (r : α) (V order : List α) (state : State α)
    (hm : Model E r V order state) : StoredExecutable.Supported state.base.core.machine.base :=
  AuxCore.supported E r V order (project r state) hm.core

end DynamicLexBFS.CircularCore
