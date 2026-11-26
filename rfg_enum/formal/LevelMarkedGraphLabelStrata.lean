module
public import LevelMarkedFillerBudgets

@[expose] public section

/-! Exact label strata of every original graph with its actual mark and
child colors, under the canonical marked-orbit decomposition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {ret : Option V}

open Classical

variable (listing : FiniteListing V) (marks children : V → Prop)
  (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret)

local notation "decoration" => levelMarkedGraphDecoration listing graph
local notation "partition" => (Sigma.fst (levelMarkedGraphDecoration listing graph))
local notation "data" => (Subtype.val (Sigma.snd (levelMarkedGraphDecoration listing graph)))
local notation "cones" => levelPartialRootListing listing (Sigma.fst (levelMarkedGraphDecoration listing graph))
local notation "frees" => levelPartialFreeListing listing (Sigma.fst (levelMarkedGraphDecoration listing graph))
local notation "fiber" => levelPartialFiberListing listing (Sigma.fst (levelMarkedGraphDecoration listing graph))

theorem level_marked_graph_label_strata (disjoint : ∀ v, marks v → ¬ children v) :
    selectionSize listing.elements marks =
      ((cones).elements.map (fun c => selectionSize (fiber c).elements (fun a => marks a.val))).sum ∧
    selectionSize listing.elements children =
      ((cones).elements.map (fun c => selectionSize (fiber c).elements (fun a => children a.val))).sum ∧
    bitValue ret.isSome =
      ((cones).elements.map (fun c => bitValue (levelPartialContentReturn partition ret c).isSome)).sum +
        bitValue (levelPartialAssemblyReturn partition ret).isSome ∧
    (frees).elements.length = listing.elements.length - 1 -
      ((cones).elements.map (fun c => (fiber c).elements.length - 1)).sum - (cones).elements.length ∧
    ∀ c : LevelPartialRoot partition,
      (fiber c).elements.length =
        selectionSize (fiber c).elements (fun a => marks a.val) +
        selectionSize (fiber c).elements (fun a => children a.val) +
        bitValue (levelPartialContentReturn partition ret c).isSome +
        selectionSize (fiber c).elements (fun a => LevelOrdinaryFiller h marks children ret a.val) ∧
      (subtypeListing (fiber c) (fun a => a ≠ (data).root c)).elements.length = (fiber c).elements.length - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact level_marked_color_budget listing partition data _ ret (decoration).snd.property marks (fun _ => Or.inl)
  · exact level_marked_color_budget listing partition data _ ret (decoration).snd.property children (fun _ => Or.inr)
  · exact level_marked_return_label_budget listing partition data _ ret (decoration).snd.property
  · exact level_partial_free_label_budget listing partition
  · intro c
    exact ⟨level_marked_slot_label_size listing partition data _ ret (decoration).snd.property marks children
      (fun _ => Or.inl) (fun _ => Or.inr) disjoint c,
      level_partial_recursive_label_size listing partition data c⟩

theorem level_marked_graph_ordinary_filler_budget :
    selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) =
    ((cones).elements.map (fun c => selectionSize (fiber c).elements
      (fun a => LevelOrdinaryFiller h marks children ret a.val))).sum +
    ((frees).elements.length - bitValue (levelPartialAssemblyReturn partition ret).isSome) :=
  level_marked_ordinary_filler_budget listing partition data _ ret (decoration).snd.property marks children
    (fun _ => Or.inl) (fun _ => Or.inr)

end ReducibleFlow.Formal

