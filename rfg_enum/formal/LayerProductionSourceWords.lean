module
public import LayerProductionFixedFocusQuery
public import CardinalitySequences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

/-- Exact native array reading on the standard source carrier. There
is no default value for an absent entry; the supplied width is proved. -/
def layerProductionReadWord {A : Type u} (size : Nat) (word : List A) (width : word.length = size)
    (index : Fin size) : A := word[index.val]'(by rw [width]; exact index.isLt)

theorem layer_production_read_word_ofFn {A : Type u} (size : Nat) (values : Fin size → A) :
    layerProductionReadWord size (List.ofFn values) List.length_ofFn = values := by
  funext index
  simp only [layerProductionReadWord, List.getElem_ofFn]

theorem layer_production_ofFn_read_word {A : Type u} (size : Nat) (word : List A) (width : word.length = size) :
    List.ofFn (layerProductionReadWord size word width) = word := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans width.symm
  · intro index before after
    simp only [List.getElem_ofFn, layerProductionReadWord]

/-- Literal finite source inputs for (c,f,E,rho): indexed acyclic focus
word, indexed exit-allowed mask and the optional actual return label. -/
structure LayerProductionSourceInput (cones frees : Nat) where
  focusWord : List (Option (Fin cones))
  allowedWord : List Bool
  returnLabel : Option (Fin frees)
  focusWidth : focusWord.length = cones
  allowedWidth : allowedWord.length = cones
  acyclic : Acyclic (fun first second => layerProductionReadWord cones focusWord focusWidth first = some second)

def layerProductionSourceForest {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    RootedFocusForest (Fin cones) :=
  ⟨layerProductionReadWord cones input.focusWord input.focusWidth, input.acyclic⟩

def layerProductionSourceAllowed {cones frees : Nat} (input : LayerProductionSourceInput cones frees) : Fin cones → Bool :=
  layerProductionReadWord cones input.allowedWord input.allowedWidth

def layerProductionSourcePhysical {cones frees : Nat} (input : LayerProductionSourceInput cones frees) : Nat :=
  frees - bitValue input.returnLabel.isSome

/-- All original acyclic indexed functions and masks serialize into the
source words. The decoding proofs retain the whole maps at every width. -/
def layerProductionSourceOfFunctions (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) (acyclic : Acyclic (fun first second => focus first = some second)) :
    LayerProductionSourceInput cones frees where
  focusWord := List.ofFn focus
  allowedWord := List.ofFn allowed
  returnLabel := ret
  focusWidth := List.length_ofFn
  allowedWidth := List.length_ofFn
  acyclic := by
    rw [layer_production_read_word_ofFn]
    exact acyclic

theorem layer_production_source_functions_focus (cones frees : Nat) (forest : RootedFocusForest (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) :
    layerProductionSourceForest (layerProductionSourceOfFunctions cones frees forest.val allowed ret forest.property) = forest := by
  apply Subtype.ext
  exact layer_production_read_word_ofFn cones forest.val

theorem layer_production_source_functions_allowed (cones frees : Nat) (forest : RootedFocusForest (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) :
    layerProductionSourceAllowed (layerProductionSourceOfFunctions cones frees forest.val allowed ret forest.property) = allowed :=
  layer_production_read_word_ofFn cones allowed

theorem layer_production_source_focus_word_restored {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    List.ofFn (layerProductionSourceForest input).val = input.focusWord :=
  layer_production_ofFn_read_word cones input.focusWord input.focusWidth

theorem layer_production_source_allowed_word_restored {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    List.ofFn (layerProductionSourceAllowed input) = input.allowedWord :=
  layer_production_ofFn_read_word cones input.allowedWord input.allowedWidth

theorem layer_production_source_return_population {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    bitValue input.returnLabel.isSome ≤ frees := by
  cases input.returnLabel with
  | none => exact Nat.zero_le frees
  | some vertex =>
    change 1 ≤ frees
    have bounded := vertex.isLt
    omega

end ReducibleFlow.Formal

