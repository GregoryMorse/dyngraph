module

public import LNF.Irreducible.MarkingCollapse

public section

/-! Non-canonicity of the common-entry reduction (`irred:thm:noncanon`,
`irred:inline:noncanonical_witness`, `irred:inline:canonical_family`).

The two DFS orders of the four-vertex witness are valid DFS jungles of the same graph; in each,
the only eligible parent--child pair of irreducible headers has disjoint entry sets, so the
common-entry rule merges nothing, and the canonical loop families (transitive member sets of
headers) differ. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- Entry vertices recorded at `h`. -/
def entryDom (st : CState) (h : Nat) : List Nat := ((st.ent h).map Prod.snd).eraseDups

/-- Eligibility of the parent--child pair `(p, c)` for Ramalingam's common-entry merge: `c` is
an immediate member of `p`, both are irreducible headers, and their entry sets intersect (the
non-domination side condition is consulted only for pairs passing this test). -/
def mergeEligible (st : CState) (p c : Nat) : Bool :=
  decide (st.hdr c = some p) && decide (st.typ p = .irreducible) && decide (st.typ c = .irreducible) &&
    (entryDom st p).any (fun e => (entryDom st c).contains e)

/-- No pair of vertices is eligible for a merge. -/
def NoMerge (G : Flow) (st : CState) : Prop :=
  ∀ p ∈ G.verts, ∀ c ∈ G.verts, mergeEligible st p c = false

/-- The canonical loop family: transitive member sets of the (ir)reducible headers. -/
def canonicalFamily (G : Flow) (st : CState) : List (List Nat) := family G st

def orderA : List Nat := [4, 3, 2, 1]
def orderB : List Nat := [4, 2, 3, 1]

set_option maxRecDepth 100000 in
theorem witnessA_valid : witnessA.ValidDfs := by
  unfold Flow.ValidDfs witnessA witnessEdge
  decide

set_option maxRecDepth 100000 in
theorem witnessB_valid : witnessB.ValidDfs := by
  unfold Flow.ValidDfs witnessB witnessEdge
  decide

set_option maxRecDepth 100000 in
theorem witnessB_entries : (collapse witnessB orderB).ent 2 = [(3, 4)] ∧
    (collapse witnessB orderB).ent 3 = [(1, 2)] ∧
    (collapse witnessB orderB).typ 1 = .reducible := by decide

set_option maxRecDepth 100000 in
theorem witnessA_nomerge : NoMerge witnessA (collapse witnessA orderA) := by
  unfold NoMerge
  decide

set_option maxRecDepth 100000 in
theorem witnessB_nomerge : NoMerge witnessB (collapse witnessB orderB) := by
  unfold NoMerge
  decide

set_option maxRecDepth 100000 in
theorem witnessA_family :
    canonicalFamily witnessA (collapse witnessA orderA) = [[1, 2, 3, 4], [2, 3, 4], [3, 4]] := by
  decide

set_option maxRecDepth 100000 in
theorem witnessB_family :
    canonicalFamily witnessB (collapse witnessB orderB) = [[1, 2, 3, 4], [2, 4], [2, 3, 4]] := by
  decide

/-- Non-canonicity of the common-entry reduction: two valid DFS orders of one four-vertex graph,
no merge in either, and different canonical loop families. -/
theorem reduced_noncanonical :
    witnessA.verts = witnessB.verts ∧ witnessA.edge = witnessB.edge ∧
    witnessA.ValidDfs ∧ witnessB.ValidDfs ∧
    NoMerge witnessA (collapse witnessA orderA) ∧
    NoMerge witnessB (collapse witnessB orderB) ∧
    ∃ L, L ∈ canonicalFamily witnessA (collapse witnessA orderA) ∧
      L ∉ canonicalFamily witnessB (collapse witnessB orderB) := by
  refine ⟨rfl, rfl, witnessA_valid, witnessB_valid, witnessA_nomerge, witnessB_nomerge,
    [3, 4], ?_, ?_⟩
  · rw [witnessA_family]; decide
  · rw [witnessB_family]; decide

end LNF.Irreducible
