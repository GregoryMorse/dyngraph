module
public import PartitionRead

@[expose] public section

/-! Read the old suffix from its maintained order links and the residue
from the live partition, then construct the update input by charged append.
The exact certificate-fringe ordering is derived from the stored models. -/
namespace DynamicLexBFS.StoredEnumeration
open History CertificateHeap
variable {α : Type} [DecidableEq α]

structure Output (α : Type) where
  oldSuffix : List α
  input : List α
  charge : Nat

def build (global : GlobalOrder.State α) (state : LeafMachine.State α) (pivot : α) (fuel : Nat) : Output α :=
  let old := GlobalOrder.suffix global pivot
  let residue := PartitionRead.residue state.base.partition fuel
  let joined := BoundaryLists.append old.1 residue.1
  ⟨old.1,joined.1,old.2+residue.2+joined.2+3⟩

theorem build_correct_cost (global : GlobalOrder.State α) (state : LeafMachine.State α)
    (pre post : List α) (pivot : α) (h : Tree α) (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (fuel : Nat) (hg : GlobalOrder.Model global (pre ++ pivot :: post))
    (hm : LeafMachine.Model state (pre ++ pivot :: post) h)
    (hb : CertificateMachine.Model state.base cells order shape) (he : Equiv (interpret cells shape) h)
    (hf : (fringe (interpret cells shape)).flatten.length < fuel) :
    (build global state pivot fuel).oldSuffix = post ∧
      (build global state pivot fuel).input = post ++ (fringe (interpret cells shape)).flatten ∧
      (build global state pivot fuel).charge ≤ 9*(build global state pivot fuel).input.length+9 := by
  have hQ := PartitionIdentity.leaf_fringe state (pre ++ pivot :: post) h cells order shape hm hb he
  have ho := GlobalOrder.suffix_correct_cost global pre post pivot hg
  have hr := PartitionRead.residue_linear state.base.partition cells order fuel hb.partition (by simpa only [hQ] using hf)
  rw [hQ] at hr
  have ha := BoundaryLists.append_correct_cost (GlobalOrder.suffix global pivot).1
    (PartitionRead.residue state.base.partition fuel).1
  rw [ho.1,hr.1] at ha
  simp only [build,ho.1,hr.1,ha.1,ha.2,ho.2,List.length_append]
  exact ⟨True.intro,True.intro,by have hh := hr.2; omega⟩

theorem recorded_fuel (E : α → α → Bool) (r : α) (V selected : List α) (stored : Tree α)
    (hr : r ∈ V) (he : Equiv stored (run E 1 selected (Size.initial r V))) :
    (fringe stored).flatten.length < V.length+1 := by
  have hm := (HistoryLinear.fringe_sublist stored).length_le
  have hp := he.vertices.length_eq
  have hrun := (run_vertices E 1 selected (Size.initial r V)).length_eq
  have hi := (Size.initial_vertices r V hr).length_eq
  omega

end DynamicLexBFS.StoredEnumeration
