module
public import LayerPlainProductionRawFocusQuery
public import LayerProductionSourceEvaluator

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Original indexed source inputs without an acyclicity proof. Focus
words may contain self-loops or longer cycles; actual widths are retained. -/
structure LayerProductionRawSourceInput (cones frees : Nat) where
  focusWord : List (Option (Fin cones))
  allowedWord : List Bool
  returnLabel : Option (Fin frees)
  focusWidth : focusWord.length = cones
  allowedWidth : allowedWord.length = cones

def layerProductionRawSourceFocus {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees) :
    Fin cones → Option (Fin cones) :=
  layerProductionReadWord cones input.focusWord input.focusWidth

def layerProductionRawSourceAllowed {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees) : Fin cones → Bool :=
  layerProductionReadWord cones input.allowedWord input.allowedWidth

def layerProductionRawSourceOfFunctions (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) : LayerProductionRawSourceInput cones frees :=
  ⟨List.ofFn focus, List.ofFn allowed, ret, List.length_ofFn, List.length_ofFn⟩

def layerProductionRawSourceOfCheckedInput {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    LayerProductionRawSourceInput cones frees :=
  ⟨input.focusWord, input.allowedWord, input.returnLabel, input.focusWidth, input.allowedWidth⟩

def layerProductionRawSourcePlainQuery {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionFixedFocusQuery (finListing cones) (layerProductionRawSourceFocus input)
    (layerProductionRawSourceAllowed input) (frees - bitValue input.returnLabel.isSome) input.returnLabel.isSome key

theorem layer_production_raw_source_functions_focus (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) :
    layerProductionRawSourceFocus (layerProductionRawSourceOfFunctions cones frees focus allowed ret) = focus :=
  layer_production_read_word_ofFn cones focus

theorem layer_production_raw_source_functions_allowed (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) :
    layerProductionRawSourceAllowed (layerProductionRawSourceOfFunctions cones frees focus allowed ret) = allowed :=
  layer_production_read_word_ofFn cones allowed

theorem layer_production_raw_source_focus_word_restored {cones frees : Nat}
    (input : LayerProductionRawSourceInput cones frees) :
    List.ofFn (layerProductionRawSourceFocus input) = input.focusWord :=
  layer_production_ofFn_read_word cones input.focusWord input.focusWidth

theorem layer_production_raw_source_allowed_word_restored {cones frees : Nat}
    (input : LayerProductionRawSourceInput cones frees) :
    List.ofFn (layerProductionRawSourceAllowed input) = input.allowedWord :=
  layer_production_ofFn_read_word cones input.allowedWord input.allowedWidth

/-- The actual native source plain query is exact for all raw indexed
maps and allowed masks; cyclic maps are proved zero inside the memo engine. -/
theorem layer_production_raw_source_plain_query {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) :
    layerProductionRawSourcePlainQuery input key =
      rawFocusAssemblyPlainTable (finListing cones) (finListing frees) (layerProductionRawSourceFocus input)
        (fun vertex => layerProductionRawSourceAllowed input vertex = true) input.returnLabel key := by
  have exactTable := layer_plain_production_raw_fixed_focus_query (finListing cones) (finListing frees)
    (layerProductionRawSourceFocus input) (layerProductionRawSourceAllowed input) input.returnLabel key
  rw [fin_listing_length] at exactTable
  exact exactTable

theorem layer_production_raw_source_plain_functions (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) (key : Nat × Nat × Bool) :
    layerProductionRawSourcePlainQuery (layerProductionRawSourceOfFunctions cones frees focus allowed ret) key =
      rawFocusAssemblyPlainTable (finListing cones) (finListing frees) focus (fun vertex => allowed vertex = true) ret key := by
  rw [layer_production_raw_source_plain_query, layer_production_raw_source_functions_focus,
    layer_production_raw_source_functions_allowed]
  rfl

theorem layer_production_raw_source_checked_plain_query {cones frees : Nat}
    (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) :
    layerProductionRawSourcePlainQuery (layerProductionRawSourceOfCheckedInput input) key =
      layerProductionSourcePlainQuery input key := rfl

end ReducibleFlow.Formal

