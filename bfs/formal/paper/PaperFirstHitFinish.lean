module
public import PaperFirstHitReset

@[expose] public section

/-! The SAME two-pass suffix procedure preserves the original tree result,
returns fresh scratch, and pays complete word/plain-request volume O(s+e).
Dictionary internal expectation and simultaneous model space remain D2/D4. -/
namespace DynamicLexBFS.PaperFirstHitFinish
open PaperVerifierMeter PaperFirstHitPass
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (xs : List α) (tree : CircularTree.State α) : Result (State α) :=
  let first := PaperFirstHitPass.run r position T graph xs ⟨⟨tree,fun _ => false⟩,fun _ => false⟩
  let reset := PaperFirstHitReset.run graph xs first.value
  ⟨reset.value,first.words+reset.words+128,first.requests+reset.requests⟩

theorem fresh_flags (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (xs : List α) (tree : CircularTree.State α) :
    (run r position T graph xs tree).value.marked=(fun _ => false) ∧
    (run r position T graph xs tree).value.fields.hit=(fun _ => false) := by
  constructor
  · funext v
    change (PaperFirstHitReset.run graph xs _).value.marked v=false
    rw [PaperFirstHitReset.run_marked]
    by_cases hv : v∈xs
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv];exact PaperFirstHitPass.run_marked_frame r position T graph xs _ v hv
  · funext v
    change (PaperFirstHitReset.run graph xs _).value.fields.hit v=false
    rw [PaperFirstHitReset.run_hit]
    by_cases hv : Touched graph xs v
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv];exact PaperFirstHitPass.run_hit_frame r position T graph xs _ v hv

theorem same_tree (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (xs : List α) (tree : CircularTree.State α) :
    (run r position T graph xs tree).value.fields.tree=
      (PaperFirstHit.run r position T (neighbors graph) xs
        ⟨⟨tree,fun _ => false⟩,PrefixVisited.prefixFlag position T⟩).value.fields.tree := by
  change (PaperFirstHitReset.run graph xs _).value.fields.tree=_
  rw [PaperFirstHitReset.run_tree]
  exact congrArg (fun out : CircularFirstHitResume.State α => out.fields.tree)
    (PaperFirstHitPass.run_equiv r position T graph xs ⟨⟨tree,fun _ => false⟩,fun _ => false⟩)

theorem complete_client_bound (r : α) (position : PositionStore.Store α) (T : Nat)
    (graph : CircularIndex.State α α) (rows : α → List Nat) (hm : CircularIndex.Model graph rows)
    (xs : List α) (tree : CircularTree.State α) :
    units (run r position T graph xs tree)≤2097152*(volume graph xs+1) := by
  have hf := PaperFirstHitPass.run_bound r position T graph rows hm xs ⟨⟨tree,fun _ => false⟩,fun _ => false⟩
  have hr := PaperFirstHitReset.run_bound graph rows hm xs
    (PaperFirstHitPass.run r position T graph xs ⟨⟨tree,fun _ => false⟩,fun _ => false⟩).value
  simp only [run,units];simp only [units] at hf hr;omega

end DynamicLexBFS.PaperFirstHitFinish
