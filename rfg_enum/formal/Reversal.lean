module
public import SingleExit

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem deleted_reach_reverse {E : V → V → Prop} {h a b : V}
    (path : Reach (deleteVertex E h) a b) :
    Reach (deleteVertex (fun x y => E y x) h) b a :=
  reach_mono (fun _ _ edge => ⟨edge.2.1, edge.1, edge.2.2⟩) (reach_reverse path)

theorem deleted_scc_reverse_iff {E : V → V → Prop} {h t a : V} :
    DeletedSCC (fun x y => E y x) h t a ↔ DeletedSCC E h t a := by
  constructor
  · intro member
    exact ⟨member.1, deleted_reach_reverse member.2.2, deleted_reach_reverse member.2.1⟩
  · intro member
    exact ⟨member.1, deleted_reach_reverse member.2.2, deleted_reach_reverse member.2.1⟩

theorem everywhere_reversal {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    ∀ root, T1T2Collapse (fun a b => E b a) root := by
  apply (sem_characterization vertices complete (strong_reverse.mp strong)).mpr
  intro h t different u v p q hu hv hp hq uv pq
  have vIn := deleted_scc_reverse_iff.mp hv
  have qIn := deleted_scc_reverse_iff.mp hq
  have uOut : ¬ DeletedSCC E h t u := fun member => hu (deleted_scc_reverse_iff.mpr member)
  have pOut : ¬ DeletedSCC E h t p := fun member => hp (deleted_scc_reverse_iff.mpr member)
  obtain ⟨a, _, unique⟩ := top_block_unique_exit vertices complete strong everywhere different
  exact (unique v ⟨vIn, u, uOut, uv⟩).trans (unique q ⟨qIn, p, pOut, pq⟩).symm

end ReducibleFlow.Formal

