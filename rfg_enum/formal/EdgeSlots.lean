module
public import EverywhereK4
public import InjectionCounting
public import FocusRootBit
public import SelectedCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev DirectedEdge (E : V → V → Prop) := {pair : V × V // E pair.1 pair.2}

/-- Two distinguishable slots at each non-root vertex, with an actual
injective assignment of all original directed edges. -/
structure EdgeSlots (E : V → V → Prop) (h : V) where
  label : DirectedEdge E → Bool × V
  avoidsRoot : ∀ e, (label e).2 ≠ h
  injective : ∀ e d, label e = label d → e = d

noncomputable def grammarEdgeSlots {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    EdgeSlots (grammarRelation data resolved) h := by
  classical
  let direct : V → V → Prop := fun x y => TreeChild data.tree x y ∧ data.direct y
  let label : DirectedEdge (grammarRelation data resolved) → Bool × V := fun e =>
    if direct e.val.1 e.val.2 then (false, e.val.2) else (true, e.val.1)
  refine ⟨label, ?_, ?_⟩
  · intro e
    by_cases first : direct e.val.1 e.val.2
    · exact (show (label e).2 = e.val.2 from by simp [label, first]) ▸ first.1.1
    · have escape := e.property.resolve_left first
      simpa only [label, if_neg first] using escape.1
  · intro e d same
    by_cases first : direct e.val.1 e.val.2 <;> by_cases second : direct d.val.1 d.val.2
    · have targets : e.val.2 = d.val.2 := by simpa [label, first, second] using congrArg Prod.snd same
      apply Subtype.ext
      exact Prod.ext (first.1.2.symm.trans ((congrArg data.tree.parent targets).trans second.1.2)) targets
    · have impossible := congrArg Prod.fst same
      simp [label, first, second] at impossible
    · have impossible := congrArg Prod.fst same
      simp [label, first, second] at impossible
    · have sources : e.val.1 = d.val.1 := by simpa [label, first, second] using congrArg Prod.snd same
      have left := e.property.resolve_left first
      have right := d.property.resolve_left second
      exact Subtype.ext (Prod.ext sources
        (left.2.2.trans ((congrArg resolved.target sources).trans right.2.2.symm)))

theorem flat_edge_slots {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ r, T1T2Collapse E r) : Nonempty (EdgeSlots E h) := by
  let data := extractFlatGrammar vertices complete strong flat loopless everywhere
  have result := grammarEdgeSlots data (resolveTreeFocus data.tree vertices complete data.focus)
  change EdgeSlots (compileFlatGrammar data vertices complete) h at result
  rw [compile_extract_flat_grammar vertices complete strong flat loopless everywhere] at result
  exact ⟨result⟩

noncomputable def edgeListing (vertices : FiniteListing V) (E : V → V → Prop) :
    FiniteListing (DirectedEdge E) := subtypeListing (productListing vertices vertices) (fun pair => E pair.1 pair.2)

noncomputable def directedEdgeNumber (vertices : FiniteListing V) (E : V → V → Prop) : Nat :=
  (edgeListing vertices E).elements.length

theorem edge_slots_bound {E : V → V → Prop} {h : V}
    (vertices : FiniteListing V) (slots : EdgeSlots E h) :
    directedEdgeNumber vertices E ≤ 2 * (vertices.elements.length - 1) := by
  let rest := subtypeListing vertices (fun v => v ≠ h)
  let target := productListing boolListing rest
  let encode : DirectedEdge E → Bool × {v // v ≠ h} :=
    fun e => ⟨(slots.label e).1, (slots.label e).2, slots.avoidsRoot e⟩
  have injective : ∀ e d, encode e = encode d → e = d := by
    intro e d same
    apply slots.injective
    exact congrArg (fun p : Bool × {v // v ≠ h} => (p.1, p.2.val)) same
  have bound := cardinality_injection ⟨edgeListing vertices E⟩ ⟨target⟩ encode injective
  rw [cardinality_from_listing _ (edgeListing vertices E), cardinality_from_listing _ target] at bound
  have targetSize : target.elements.length = 2 * (vertices.elements.length - 1) := by
    have restSize : rest.elements.length = vertices.elements.length - 1 :=
      allowed_one_length vertices h
    change (listProduct boolListing.elements rest.elements).length = _
    rw [listProduct_length]
    rw [restSize]
    rfl
  exact targetSize ▸ bound

end ReducibleFlow.Formal

