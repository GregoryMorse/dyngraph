module
public import FlatGrammar
public import FocusRootBit

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SiblingVertex {h : V} (tree : RootedParentTree V h) (p : V) :=
  {v // TreeChild tree p v}

/-- Restrict an actual grammar focus map to one sibling assembly. -/
def siblingFocus {h : V} (data : FlatGrammarData V h) (p : V)
    (a : SiblingVertex data.tree p) : Option (SiblingVertex data.tree p) :=
  match value : data.focus a.val with
  | none => none
  | some b => some ⟨b, by
      have child := (data.siblings a.val b a.property.1 value).1
      simpa only [a.property.2] using child⟩

theorem sibling_focus_project {h : V} (data : FlatGrammarData V h) (p : V)
    (a : SiblingVertex data.tree p) :
    Option.map Subtype.val (siblingFocus data p a) = data.focus a.val := by
  unfold siblingFocus
  split <;> simp_all only [Option.map]

theorem sibling_focus_some_iff {h : V} (data : FlatGrammarData V h) (p : V)
    (a b : SiblingVertex data.tree p) :
    siblingFocus data p a = some b ↔ data.focus a.val = some b.val := by
  constructor
  · intro edge
    have projected := congrArg (Option.map Subtype.val) edge
    rw [sibling_focus_project] at projected
    exact projected
  · intro edge
    cases value : siblingFocus data p a with
    | none =>
      have impossible := sibling_focus_project data p a
      rw [value, edge] at impossible
      cases impossible
    | some c =>
      have equalValue := sibling_focus_project data p a
      rw [value, edge] at equalValue
      have same : c = b := Subtype.ext (Option.some.inj equalValue)
      exact congrArg some same

def siblingForest {h : V} (data : FlatGrammarData V h) (p : V) :
    RootedFocusForest (SiblingVertex data.tree p) :=
  ⟨siblingFocus data p, by
    intro a b edge back
    exact data.acyclicFocus a.val b.val
      ⟨a.property.1, (sibling_focus_some_iff data p a b).mp edge⟩
      (reach_map Subtype.val (fun x y e =>
        ⟨x.property.1, (sibling_focus_some_iff data p x y).mp e⟩) back)⟩

theorem sibling_branch_iff {h : V} (data : FlatGrammarData V h) (p : V)
    (c : SiblingVertex data.tree p) :
    ForestBranch (siblingForest data p) c ↔
      ∃ d e, TreeChild data.tree p d ∧ TreeChild data.tree p e ∧ d ≠ e ∧
        data.focus d = some c.val ∧ data.focus e = some c.val := by
  constructor
  · intro ⟨d, e, distinct, first, second⟩
    refine ⟨d.val, e.val, d.property, e.property, ?_,
      (sibling_focus_some_iff data p d c).mp first,
      (sibling_focus_some_iff data p e c).mp second⟩
    exact fun same => distinct (Subtype.ext same)
  · intro ⟨d, e, dChild, eChild, distinct, first, second⟩
    exact ⟨⟨d, dChild⟩, ⟨e, eChild⟩,
      (fun same => distinct (congrArg Subtype.val same)),
      (sibling_focus_some_iff data p _ c).mpr first,
      (sibling_focus_some_iff data p _ c).mpr second⟩

def siblingDirect {h : V} (data : FlatGrammarData V h) (p : V) :
    ForestDirectSet (siblingForest data p) :=
  ⟨fun c => data.direct c.val, by
    intro c
    rcases data.directOrTwo p c.val c.property with direct | branching
    · exact Or.inl direct
    · exact Or.inr ((sibling_branch_iff data p c).mpr branching)⟩

noncomputable def siblingListing {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) (p : V) : FiniteListing (SiblingVertex data.tree p) :=
  subtypeListing listing _

noncomputable def grammarSiblingAssembly {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) (p : V) : FocusAssembly (SiblingVertex data.tree p) :=
  focusAssemblyFromPair (siblingListing listing data p) ⟨siblingForest data p, siblingDirect data p⟩

/-- The counted local objects are the restrictions of the independent grammar,
not an unrelated family chosen solely to satisfy the forest formula. -/
theorem grammar_sibling_data_exact {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) (p : V) :
    (grammarSiblingAssembly listing data p).val.fst.val = siblingFocus data p ∧
      (grammarSiblingAssembly listing data p).val.snd.val =
        (fun c : SiblingVertex data.tree p => data.direct c.val) := ⟨rfl, rfl⟩

end ReducibleFlow.Formal

