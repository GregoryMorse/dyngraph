module
public import PaperTimeClausesDegrees
public import PaperRowWordProgram

@[expose] public section

/-! S04.space / LEX:complexity:certificate_space. Charge actual graph
dictionary entries to live arcs and registered rows. Zero-valued counts
may remain, but at most one per registered row is retained. -/
namespace DynamicLexBFS.PaperWholeSpaceGraphInventory
open PaperHashBuckets PaperWordKeys

def RowKey (bits : Nat) (V : List Nat) (q : Nat) : Prop :=
  (∃ p v,p<2^bits ∧ v<2^bits ∧ q=pack bits 0 p v) ∨
  ∃ p ∈ V,p<2^bits ∧ (q=pack bits 1 p 0 ∨ q=pack bits 2 p 0)

def OnlyRows (bits : Nat) (V : List Nat) (records : List Entry) : Prop :=
  ∀ q ∈ records.map Prod.fst, RowKey bits V q

def arcKeys (bits : Nat) (E : Nat → Nat → Bool) (V : List Nat) : List Nat :=
  V.flatMap fun p => (V.filter (E p)).map (pack bits 0 p)

theorem empty (bits : Nat) (V : List Nat) : OnlyRows bits V [] := by simp [OnlyRows]

theorem arc_keys_length (bits : Nat) (E : Nat → Nat → Bool) (V : List Nat) :
    (arcKeys bits E V).length=Size.arcs E V := by
  have count : ∀ xs : List Nat,
      (xs.flatMap fun p => (V.filter (E p)).map (pack bits 0 p)).length =
        Size.weight (Size.degree E V) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,ih,Size.weight,List.map_cons,List.sum_cons]
      rfl
  exact count V

theorem row_bank_bound {width : Nat} (bits : Nat) (V : List Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (E : Nat → Nat → Bool)
    (word : PaperRowWordModel.Rep bits records state) (rows : PaperGraphIndex.Rows state E)
    (support : PaperGraphSupport.Support E V) (only : OnlyRows bits V records)
    (wf : PaperHashHistory.WellFormed width records) :
    records.length ≤ Size.arcs E V+2*V.length := by
  obtain ⟨handles,model,rep⟩ := rows
  have included : records.map Prod.fst ⊆
      arcKeys bits E V ++ (V.map fun p => pack bits 1 p 0) ++ (V.map fun p => pack bits 2 p 0) := by
    intro q present
    rcases only q present with ⟨p,v,hp,hv,rfl⟩ | ⟨p,registered,_,head | count⟩
    · have live : state.index p v ≠ none :=
        fun absent => (PaperRowLookup.none_iff records _).mp ((word.index p v hp hv).trans absent) present
      have member : v ∈ CircularIndexValues.values state handles p := by
        apply Classical.byContradiction
        intro absent
        exact live ((CircularIndexValues.lookup_none state handles model p v).mpr absent)
      have edge := (rep p v).mp member
      have ends := support p v edge
      have hf := List.mem_filter.mpr ⟨ends.2,edge⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨p,ends.1,List.mem_map.mpr ⟨v,hf,rfl⟩⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,registered,head.symm⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨p,registered,count.symm⟩)
  have bound := List.Nodup.length_le_of_subset wf.1 included
  simp only [List.length_map,List.length_append,arc_keys_length] at bound
  omega

theorem graph_bank_bounds {width : Nat} (bits : Nat) (V : List Nat) (outgoing incoming : List Entry)
    (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (wordOut : PaperRowWordModel.Rep bits outgoing graph.outgoing)
    (wordIn : PaperRowWordModel.Rep bits incoming graph.incoming)
    (graphModel : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V)
    (outKeys : OnlyRows bits V outgoing) (inKeys : OnlyRows bits V incoming)
    (outWF : PaperHashHistory.WellFormed width outgoing) (inWF : PaperHashHistory.WellFormed width incoming) :
    outgoing.length≤Size.arcs E V+2*V.length ∧ incoming.length≤Size.arcs E V+2*V.length := by
  have reverse : PaperGraphSupport.Support (fun u v => E v u) V := by
    intro u v edge
    exact ⟨(support v u edge).2,(support v u edge).1⟩
  refine ⟨row_bank_bound bits V outgoing graph.outgoing E wordOut graphModel.1 support outKeys outWF,?_⟩
  have bound := row_bank_bound bits V incoming graph.incoming (fun u v => E v u) wordIn graphModel.2 reverse inKeys inWF
  rwa [PaperTimeClausesDegrees.arcs_swap E V] at bound

end DynamicLexBFS.PaperWholeSpaceGraphInventory
