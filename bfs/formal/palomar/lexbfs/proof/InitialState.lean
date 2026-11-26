module
public import InitialView

@[expose] public section

/-! Build the root-isolated joint state from the registered vertex list.
The residue is computed by a charged erase, and actual named seeding
constructs the member and outer lists from the computed initial rows. -/
namespace DynamicLexBFS.InitialState
open History CertificateHeap
variable {α : Type} [DecidableEq α]

def create (r : α) (V : List α) : CutPartition.Output α :=
  let residue := BoundaryLists.erase r V
  let view := InitialView.build r residue.1
  let seeded := BoundarySeed.seed view IndexedSeed.empty
  ⟨seeded.state,seeded.done,residue.2+seeded.charge+3⟩

theorem create_correct_cost (r : α) (V : List α) (hr : r ∈ V) (hn : V.Nodup) :
    (∃ cells order shape, CertificateMachine.Model (create r V).state cells order shape ∧
      CertificateLeafMap.Rep (create r V).done shape ∧
      interpret cells shape = Size.initial r V ∧
      order.map cells = fringe (Size.initial r V)) ∧
    (create r V).charge ≤ 15*V.length+25 := by
  have herase := BoundaryLists.erase_correct_cost r V
  have hp : (r :: (BoundaryLists.erase r V).1).Perm V := by
    rw [herase.1]
    exact (List.perm_cons_erase hr).symm
  have hnodup := hp.symm.nodup hn
  have hm := InitialView.build_model r (BoundaryLists.erase r V).1 hnodup
  have hs := BoundarySeed.seed_correct_cost (InitialView.build r (BoundaryLists.erase r V).1) IndexedSeed.empty
    _ _ hm IndexedSeed.empty_valid (InitialView.build_rows r _) (InitialView.build_positive r _)
  have hh : interpret (CutSeeding.contents (InitialView.build r (BoundaryLists.erase r V).1).rows)
      (InitialView.shape (BoundaryLists.erase r V).1) = Size.initial r V := by
    rw [InitialView.build_history,herase.1]
    rfl
  refine ⟨⟨_,_,_,hs.1,hs.2.1,hh,by simpa only [hh] using hs.2.2.1⟩,?_⟩
  have hrows := InitialView.build_rows r (BoundaryLists.erase r V).1
  have hmass := congrArg (fun rows : List (Nat × List α) => (rows.map Prod.snd).flatten.length) hrows
  rw [CutContext.live_cells_fringe,InitialView.build_members] at hmass
  have hlen := hp.length_eq
  have hseed := hs.2.2.2
  have hview := InitialView.build_charge r (BoundaryLists.erase r V).1
  simp only [create]
  omega

def start (r : α) (V : List α) : LeafMachine.State α :=
  StoredUpdate.start (create r V) (fun _ => none) 0

theorem start_model (r : α) (V : List α) (hr : r ∈ V) (hn : V.Nodup) :
    LeafMachine.Model (start r V) [] (Size.initial r V) := by
  obtain ⟨cells,order,shape,hm,hd,he,hQ⟩ := (create_correct_cost r V hr hn).1
  apply StoredUpdate.start_model (create r V) (fun _ => none) 0 cells order shape [] (Size.initial r V) hm hd he
  · simpa only [he] using hQ
  · intro v
    simp [PrefixVisited.prefixFlag]

end DynamicLexBFS.InitialState
