module
public import SeseSubstitutionInverseInterfaces
public import ReturnLeafCounting

@[expose] public section

/-! The manuscript block is the original strong graph with a designated
header and exit whose SINGLE fresh-return augmentation is everywhere valid.
The finite listing witnesses the actual C_k family, not its production
evaluator or the still-unproved equation C=x Phi(C). -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SeseBlockStructure (V : Type u) :=
  {triple : (V → V → Prop) × (V × V) //
    (∀ x, ¬ triple.1 x x) ∧ Strong triple.1 ∧
      ∀ root, T1T2Collapse (attachReturn triple.1 triple.2.2 triple.2.1) root}

theorem sese_block_structures_finite (vertices : FiniteListing V) :
    Nonempty (FiniteListing (SeseBlockStructure V)) :=
  ⟨subtypeListing (productListing (relationListing vertices.elements vertices.complete) (productListing vertices vertices)) _⟩

noncomputable def seseBlockStructureListing (vertices : FiniteListing V) : FiniteListing (SeseBlockStructure V) :=
  Classical.choice (sese_block_structures_finite vertices)

noncomputable def SeseBlockNumber (n : Nat) : Nat :=
  finiteCardinality ⟨seseBlockStructureListing (finListing n)⟩

noncomputable def everywhereRootSeseBlockStructure {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (loopless : ∀ x, ¬ E x x) (everywhere : ∀ root, T1T2Collapse E root)
    (q : Component (deleteVertex E h)) (different : q ≠ componentOf (deleteVertex E h) h) :
    SeseBlockStructure {x // componentOf (deleteVertex E h) x = q} := by
  let ports := rootSeseInterface h vertices complete strong everywhere
  have block := everywhere_root_sese_block h vertices complete strong everywhere q different
  exact ⟨(inducedRelation E (fun x => componentOf (deleteVertex E h) x = q),
    (⟨ports.entry q, ports.entryFiber q⟩, ⟨ports.exit q, ports.exitFiber q⟩)),
    (fun x edge => loopless x.val edge), block.1, block.2⟩

theorem everywhere_root_sese_block_structure_getters {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (loopless : ∀ x, ¬ E x x) (everywhere : ∀ root, T1T2Collapse E root)
    (q : Component (deleteVertex E h)) (different : q ≠ componentOf (deleteVertex E h) h) :
    (everywhereRootSeseBlockStructure h vertices complete strong loopless everywhere q different).val.1 =
      inducedRelation E (fun x => componentOf (deleteVertex E h) x = q) ∧
    (everywhereRootSeseBlockStructure h vertices complete strong loopless everywhere q different).val.2.1.val =
      (rootSeseInterface h vertices complete strong everywhere).entry q ∧
    (everywhereRootSeseBlockStructure h vertices complete strong loopless everywhere q different).val.2.2.val =
      (rootSeseInterface h vertices complete strong everywhere).exit q := ⟨rfl, rfl, rfl⟩

end ReducibleFlow.Formal

