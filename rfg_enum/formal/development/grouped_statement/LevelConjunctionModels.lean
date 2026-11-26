module
public import MarkedLevelPhysicalReturn

/-! Mark validity on the entire finite tree of actual SCC level quotients.
The underlying hierarchy, return graph and child rank are derived from the
original graph, not supplied as a valid grammar or an evaluation oracle. -/
@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

/-- Exact all-level equivalence, its one-level decomposition, the actual
old-SCC identity of each child and strict return-state rank descent. -/
structure LevelConjunctionSpecification : Prop where
  oneLevel : ∀ state : MarkedStrongState.{u}, state.AllMarksValid ↔
    (∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) ∧
      (∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          ((markedLevelChildBlock state q different).returnState state).AllMarksValid)
  wholeTree : ∀ state : MarkedStrongState.{u}, state.AllMarksValid ↔ MarkedLevelTreeConditions state
  originalChild : ∀ state : MarkedStrongState.{u}, ∀ q,
    q ≠ markedLevelLabel state state.header →
      HierarchyDescent state.relation (fun _ => True) state.header
        (fun a => markedLevelLabel state a = q) (markedLevelEntry state q)
  strictReturn : ∀ state : MarkedStrongState.{u}, ∀ context : MarkedReturnContext state,
    ∀ q, ∀ different : q ≠ markedLevelLabel state state.header, MarkedLevelFatChild state q →
      ((markedLevelChildBlock state q different).returnState state).vertices.elements.length - 1 <
        state.vertices.elements.length - 1
  freshSingleton : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    ∀ v : (block.returnState state).carrier,
      markedLevelLabel (block.returnState state) v = markedLevelLabel (block.returnState state) none ↔ v = none
  soleExit : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    ∀ q : MarkedLevelVertex (block.returnState state),
      markedLevelRelation (block.returnState state) (markedLevelLabel (block.returnState state) none) q ↔
        q = markedLevelLabel (block.returnState state) (block.returnState state).header
  returnSurvivors : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    Strong (inducedRelation (markedLevelRelation (block.returnState state))
      (fun q => q ≠ markedLevelLabel (block.returnState state) none))
  returnBases : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    T1T2Collapse (block.returnState state).relation (block.returnState state).header ∧
      T1T2Collapse (block.returnState state).relation none
  returnOldSCC : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    ∀ a q, DeletedSCC (block.returnState state).relation (block.returnState state).header (some a) q ↔
      ∃ d, q = some d ∧ DeletedSCC (inducedRelation state.relation block.region) block.entry a d

end ReducibleFlow.Statement
