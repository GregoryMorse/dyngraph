module
public import CandidateTree
public import RawMapCheck

@[expose] public section

/-! One traversal constructs both expected pointer maps from the actual
node identities and children of the supplied event tree. -/
namespace DynamicLexBFS.CandidatePopulate
open CandidateTree History RawMapCheck
variable {α : Type} [DecidableEq α]

structure Maps (α : Type) where
  leaf : Index α Nat
  rest : Index α (Option Nat)

def empty : Maps α := ⟨fun _ => none,fun _ => none⟩

def run (M : Maps α) : View α → Maps α × Nat
  | .cell i C =>
      let written := install M.leaf (C.map (fun v => (v,i)))
      (⟨written.1,M.rest⟩,written.2+C.length+1)
  | .done i v _ => (⟨put M.leaf v i,put M.rest v none⟩,7)
  | .branch _ k _ _ l r =>
      let left := run M l
      let right := run left.1 r
      match k with
      | .pop v => (⟨right.1.leaf,put right.1.rest v (some (root r))⟩,
          left.2+right.2+5)
      | _ => (right.1,left.2+right.2+2)

theorem run_correct (M : Maps α) (h : View α) :
    (run M h).1.leaf=(install M.leaf (locations h)).1 ∧
    (run M h).1.rest=(install M.rest (restAssignments h)).1 := by
  induction h generalizing M with
  | cell i C => exact ⟨rfl,rfl⟩
  | done i v t => exact ⟨rfl,rfl⟩
  | branch i k t cache l r ihl ihr =>
    have hl := ihl M
    have hr := ihr (run M l).1
    cases k <;>
      simp only [run,locations,restAssignments,install_append,install,List.append_nil] <;>
      rw [hr.1,hr.2,hl.1,hl.2] <;> exact ⟨rfl,rfl⟩

theorem run_charge (M : Maps α) (h : View α) :
    (run M h).2 ≤ 7*TreeCompare.weight (forget h) := by
  induction h generalizing M with
  | cell i C =>
    have hi := install_charge M.leaf (C.map (fun v => (v,i)))
    simp only [List.length_map] at hi
    change (install M.leaf (C.map (fun v => (v,i)))).2+C.length+1 ≤ 7*(C.length+1)
    rw [hi]
    omega
  | done i v t => exact Nat.le_refl 7
  | branch i k t cache l r ihl ihr =>
    have hl := ihl M
    have hr := ihr (run M l).1
    cases k <;> simp only [run,forget,TreeCompare.weight] <;> omega

theorem built_correct (h : View α) :
    (run empty h).1.leaf=(build (locations h)).1 ∧
    (run empty h).1.rest=(build (restAssignments h)).1 := run_correct empty h

theorem leaf_domain (h : View α) (v : α) :
    (run empty h).1.leaf v=none ↔ v ∉ vertices (forget h) := by
  rw [(built_correct h).1,build_domain,CandidateTree.location_vertices]

end DynamicLexBFS.CandidatePopulate
