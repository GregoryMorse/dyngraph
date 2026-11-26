module
public import LayerProductionSourceWords
public import LayerPlainProductionRecordListing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionBooleanWords : Nat → List (List Bool)
  | 0 => [[]]
  | size + 1 => boolListing.elements.flatMap (fun head =>
      (layerProductionBooleanWords size).map (List.cons head))

theorem layer_production_boolean_words_mem (size : Nat) (word : List Bool) :
    word ∈ layerProductionBooleanWords size ↔ word.length = size := by
  induction size generalizing word with
  | zero => simp [layerProductionBooleanWords]
  | succ size ih =>
    cases word with
    | nil => simp [layerProductionBooleanWords]
    | cons head tail =>
      constructor
      · intro member
        obtain ⟨first, _, row⟩ := List.mem_flatMap.mp member
        obtain ⟨rest, present, same⟩ := List.mem_map.mp row
        have tails := (List.cons.inj same).2
        have length := (ih rest).mp present
        have tailLength : tail.length = size :=
          (congrArg List.length tails).symm.trans length
        simp only [List.length_cons, tailLength]
      · intro length
        have shorter : tail.length = size := by simp only [List.length_cons] at length; omega
        exact List.mem_flatMap.mpr ⟨head, boolListing.complete head,
          List.mem_map.mpr ⟨tail, (ih tail).mpr shorter, rfl⟩⟩

theorem layer_production_boolean_words_nodup (size : Nat) : (layerProductionBooleanWords size).Nodup := by
  induction size with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ size ih =>
    apply flatMap_nodup_on boolListing.nodup
    · intro head
      exact List.Pairwise.map _ (fun _ _ different same => different (List.cons.inj same).2) ih
    · intro first _ second _ different left leftMember right rightMember same
      obtain ⟨leftTail, _, leftSame⟩ := List.mem_map.mp leftMember
      obtain ⟨rightTail, _, rightSame⟩ := List.mem_map.mp rightMember
      exact different (List.cons.inj (leftSame.trans (same.trans rightSame.symm))).1

abbrev LayerProductionSourceMask (size : Nat) := {word : List Bool // word.length = size}

def layerProductionSourceMaskListing (size : Nat) : FiniteListing (LayerProductionSourceMask size) where
  elements := (layerProductionBooleanWords size).attach.map
    (fun word => ⟨word.val, (layer_production_boolean_words_mem size word.val).mp word.property⟩)
  nodup := by
    have projected : (((layerProductionBooleanWords size).attach.map
        (fun word => (⟨word.val, (layer_production_boolean_words_mem size word.val).mp word.property⟩ :
          LayerProductionSourceMask size))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((layerProductionBooleanWords size).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact layer_production_boolean_words_nodup size
    exact List.Pairwise.of_map Subtype.val (fun a b different same => different (congrArg Subtype.val same)) projected
  complete word := List.mem_map.mpr
    ⟨⟨word.val, (layer_production_boolean_words_mem size word.val).mpr word.property⟩, List.mem_attach _ _, rfl⟩

def layerProductionSourceMaskLabels (size : Nat) : LabelIso (LayerProductionSourceMask size) (Fin size → Bool) where
  forward word := layerProductionReadWord size word.val word.property
  backward mask := ⟨List.ofFn mask, List.length_ofFn⟩
  left_inverse word := Subtype.ext (layer_production_ofFn_read_word size word.val word.property)
  right_inverse mask := layer_production_read_word_ofFn size mask

abbrev LayerProductionSourceRawRecord (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) :=
  (LayerProductionSourceMask size × Bool) × Fin (cache.unplacedPhysical + 1)

/-- Independent source rectangle: every length-c Boolean mask word,
both return bits, and fresh indices 0 through u, each exactly once. -/
def layerProductionSourceRawRecordListing (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) :
    FiniteListing (LayerProductionSourceRawRecord size cache) :=
  productListing (productListing (layerProductionSourceMaskListing size) boolListing)
    (finListing (cache.unplacedPhysical + 1))

def layerProductionSourceRawRecordLabels (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) :
    LabelIso (LayerProductionSourceRawRecord size cache) (LayerPlainProductionRawRecord cache) where
  forward record := (((layerProductionSourceMaskLabels size).forward record.fst.fst, record.fst.snd), record.snd)
  backward record := (((layerProductionSourceMaskLabels size).backward record.fst.fst, record.fst.snd), record.snd)
  left_inverse record := by
    rcases record with ⟨⟨word, picked⟩, fresh⟩
    exact congrArg (fun mask => ((mask, picked), fresh)) ((layerProductionSourceMaskLabels size).left_inverse word)
  right_inverse record := by
    rcases record with ⟨⟨mask, picked⟩, fresh⟩
    exact congrArg (fun mask => ((mask, picked), fresh)) ((layerProductionSourceMaskLabels size).right_inverse mask)

/-- The concrete source-word rectangle and the actual evaluator's
raw-record loop agree under every joint integer continuation. -/
theorem layer_production_source_raw_record_sum (size : Nat) (cache : LayerPlainProductionCacheData (Fin size))
    (weight : LayerPlainProductionRawRecord cache → Int) :
    ((layerProductionSourceRawRecordListing size cache).elements.map
      (fun record => weight ((layerProductionSourceRawRecordLabels size cache).forward record))).sum =
      ((layerPlainProductionRawRecordListing (finListing size) cache).elements.map weight).sum := by
  let labels := layerProductionSourceRawRecordLabels size cache
  exact weighted_sum_relabel_integer (layerProductionSourceRawRecordListing size cache)
    (layerPlainProductionRawRecordListing (finListing size) cache) labels
    (fun record => weight (labels.forward record)) weight (fun _ => rfl)

end ReducibleFlow.Formal

