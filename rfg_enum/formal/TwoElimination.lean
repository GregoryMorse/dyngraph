module
public import K4Minor

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem no_k4_minor_mono {H F : V → V → Prop}
    (included : ∀ a b, H a b → F a b) (free : NoK4Minor F) : NoK4Minor H :=
  fun ⟨model⟩ => free ⟨model.mono included⟩

/-- Elimination is proved against the full four-branch minor predicate.
At each source, the K4 model would survive deleting that source; finite
descent therefore rules the model out. -/
theorem two_elimination_no_k4_minor {R : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (scheme : TwoEliminationScheme R) :
    NoK4Minor (UndirectedSupport R) := by
  classical
  have descent : ∀ n, ∀ (S : V → Prop) (nodes : List V), nodes.length ≤ n →
      (∀ v, S v → v ∈ nodes) → ∀ model : K4MinorModel (UndirectedSupport R),
      (∀ i v, model.branch i v → S v) → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S nodes bound covered model branches
      obtain ⟨w, member⟩ := model.nonempty .zero
      obtain ⟨a, inS, source⟩ := finite_acyclic_source vertices complete scheme.acyclic
        ⟨w, branches .zero w member⟩
      let region := model.restrictTo S branches
      have forward : ∀ b, inside (UndirectedSupport R) S a b → R a b := by
        intro b edge
        rcases edge.2.2.2 with next | previous
        · exact next
        · exact False.elim (source b edge.2.1 previous)
      obtain ⟨p, q, later⟩ := scheme.twoLater a
      have two : ∃ p q, ∀ b, inside (UndirectedSupport R) S a b → b = p ∨ b = q :=
        ⟨p, q, fun b edge => later b (forward b edge)⟩
      have symmetric : ∀ b c, inside (UndirectedSupport R) S b c →
          inside (UndirectedSupport R) S c b :=
        fun _ _ edge => ⟨edge.2.1, edge.1, support_symmetric edge.2.2⟩
      have clique : ∀ b c, inside (UndirectedSupport R) S a b →
          inside (UndirectedSupport R) S a c → b ≠ c → inside (UndirectedSupport R) S b c :=
        fun b c first second different =>
          ⟨first.2.1, second.2.1, scheme.laterClique a b c (forward b first) (forward c second) different⟩
      let removed := region.removeSimplicial a symmetric two clique
      let nextModel := removed.mono (fun _ _ edge => edge.2.2.2.2)
      let nextSet : V → Prop := fun v => S v ∧ v ≠ a
      let smaller := nodes.filter (fun v => decide (v ≠ a))
      have shorter : smaller.length < nodes.length := by
        have le : smaller.length ≤ nodes.length := List.length_filter_le _ _
        have unequal : smaller.length ≠ nodes.length := by
          intro same
          have all := List.length_filter_eq_length_iff.mp same
          have impossible := all a (covered a inS)
          simp at impossible
        omega
      have nextCovered : ∀ v, nextSet v → v ∈ smaller := by
        intro v member
        exact List.mem_filter.mpr ⟨covered v member.1, by simpa using member.2⟩
      have nextBranches : ∀ i v, nextModel.branch i v → nextSet v := by
        intro i v member
        exact ⟨branches i v member.1, member.2⟩
      exact ih smaller.length (by omega) nextSet smaller (Nat.le_refl _) nextCovered nextModel nextBranches
  rintro ⟨model⟩
  exact descent vertices.length (fun _ => True) vertices (Nat.le_refl _)
    (fun v _ => complete v) model (fun _ _ _ => trivial)

theorem flat_grammar_no_k4_minor {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    NoK4Minor (UndirectedSupport (grammarRelation data resolved)) :=
  no_k4_minor_mono (fun _ _ edge => flat_grammar_support_completion data resolved edge)
    (two_elimination_no_k4_minor vertices complete (flat_dependency_scheme data vertices complete resolved))

theorem flat_valid_graph_no_k4_minor {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ r, T1T2Collapse E r) : NoK4Minor (UndirectedSupport E) := by
  let data := extractFlatGrammar vertices complete strong flat loopless everywhere
  have equality := compile_extract_flat_grammar vertices complete strong flat loopless everywhere
  have free := flat_grammar_no_k4_minor data vertices complete
    (resolveTreeFocus data.tree vertices complete data.focus)
  change NoK4Minor (UndirectedSupport (compileFlatGrammar data vertices complete)) at free
  rw [equality] at free
  exact free

def flatPortVertices (vertices : List V) : List (FlatPort V) :=
  vertices.flatMap (fun v => [(v, false), (v, true)])

theorem flat_port_vertices_complete (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    ∀ p, p ∈ flatPortVertices vertices := by
  intro ⟨v, port⟩
  cases port <;> exact List.mem_flatMap.mpr ⟨v, complete v, by simp⟩

theorem flat_port_graph_no_k4_minor {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    NoK4Minor (UndirectedSupport (FlatPortGraph data resolved)) :=
  no_k4_minor_mono (fun _ _ edge => flat_port_graph_completion data resolved edge)
    (two_elimination_no_k4_minor (flatPortVertices vertices) (flat_port_vertices_complete vertices complete)
      (flat_port_dependency_scheme data vertices complete resolved))

end ReducibleFlow.Formal

