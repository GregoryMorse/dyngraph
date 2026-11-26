module
public import BipartiteColumns

@[expose] public section

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {F : Type w} {M : Type q}

def ColumnHit (edges : MatrixRows R (Sum F M)) (m : M) : Prop := ∃ r, edges.val r (.inr m)

def FreeOrSelected (selected : M → Prop) : Sum F M → Prop
  | .inl _ => True
  | .inr m => selected m

def selectedTargetLabelIso (selected : M → Prop) :
    LabelIso {t : Sum F M // FreeOrSelected selected t} (Sum F {m // selected m}) where
  forward := fun t => by
    rcases t with ⟨t, allowed⟩
    cases t with
    | inl f => exact .inl f
    | inr m => exact .inr ⟨m, allowed⟩
  backward := fun t => by
    cases t with
    | inl f => exact ⟨.inl f, True.intro⟩
    | inr m => exact ⟨.inr m.val, m.property⟩
  left_inverse := by intro ⟨t, allowed⟩; cases t <;> rfl
  right_inverse := by intro t; cases t <;> rfl

theorem selected_target_size (free : FiniteListing F) (mandatory : FiniteListing M)
    (selected : M → Prop) :
    (subtypeListing (sumListing free mandatory) (FreeOrSelected selected)).elements.length =
      free.elements.length + selectionSize mandatory.elements selected := by
  let labels := selectedTargetLabelIso (F := F) selected
  have count := bijection_listing_length
    (subtypeListing (sumListing free mandatory) (FreeOrSelected selected))
    (sumListing free (subtypeListing mandatory selected))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have size : (sumListing free (subtypeListing mandatory selected)).elements.length =
      free.elements.length + selectionSize mandatory.elements selected := by
    change (free.elements.map Sum.inl ++ (subtypeListing mandatory selected).elements.map Sum.inr).length = _
    rw [List.length_append, List.length_map, List.length_map, selection_size_listing]
  exact count.trans size

theorem allowed_target_of_edge (mandatory : FiniteListing M) (selected : M → Prop)
    (edges : {edges : MatrixRows R (Sum F M) // HitAllowed mandatory.elements (ColumnHit edges) selected})
    {r : R} {t : Sum F M} (edge : edges.val.val r t) : FreeOrSelected selected t := by
  cases t with
  | inl _ => exact True.intro
  | inr m => exact edges.property m (mandatory.complete m) ⟨r, edge⟩

def restrictAllowedTargets (mandatory : FiniteListing M) (selected : M → Prop)
    (edges : {edges : MatrixRows R (Sum F M) // HitAllowed mandatory.elements (ColumnHit edges) selected}) :
    MatrixRows R {t : Sum F M // FreeOrSelected selected t} :=
  ⟨fun r t => edges.val.val r t.val, fun r => by
    obtain ⟨t, edge⟩ := edges.val.property r
    exact ⟨⟨t, allowed_target_of_edge mandatory selected edges edge⟩, edge⟩⟩

def extendAllowedTargets (mandatory : FiniteListing M) (selected : M → Prop)
    (edges : MatrixRows R {t : Sum F M // FreeOrSelected selected t}) :
    {edges : MatrixRows R (Sum F M) // HitAllowed mandatory.elements (ColumnHit edges) selected} :=
  ⟨⟨fun r t => ∃ member : FreeOrSelected selected t, edges.val r ⟨t, member⟩, fun r => by
    obtain ⟨t, edge⟩ := edges.property r
    exact ⟨t.val, t.property, edge⟩⟩, by
    intro m _ used
    obtain ⟨r, member, edge⟩ := used
    exact member⟩

theorem extend_restrict_allowed_targets (mandatory : FiniteListing M) (selected : M → Prop)
    (edges : {edges : MatrixRows R (Sum F M) // HitAllowed mandatory.elements (ColumnHit edges) selected}) :
    extendAllowedTargets mandatory selected (restrictAllowedTargets mandatory selected edges) = edges := by
  apply Subtype.ext
  apply Subtype.ext
  funext r t
  apply propext
  exact ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨allowed_target_of_edge mandatory selected edges edge, edge⟩⟩

theorem restrict_extend_allowed_targets (mandatory : FiniteListing M) (selected : M → Prop)
    (edges : MatrixRows R {t : Sum F M // FreeOrSelected selected t}) :
    restrictAllowedTargets mandatory selected (extendAllowedTargets mandatory selected edges) = edges := by
  apply Subtype.ext
  funext r t
  apply propext
  exact ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨t.property, edge⟩⟩

theorem allowed_mandatory_targets_count (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (selected : M → Prop) :
    finiteCardinality ⟨allowedHitListing (matrixRowsListing rows (sumListing free mandatory))
      mandatory ColumnHit selected⟩ =
      (2 ^ (free.elements.length + selectionSize mandatory.elements selected) - 1) ^ rows.elements.length := by
  let targets := subtypeListing (sumListing free mandatory) (FreeOrSelected selected)
  rw [cardinality_bijection _ ⟨matrixRowsListing rows targets⟩
    (restrictAllowedTargets mandatory selected) (extendAllowedTargets mandatory selected)
    (extend_restrict_allowed_targets mandatory selected) (restrict_extend_allowed_targets mandatory selected),
    matrix_rows_count, selected_target_size]

def fullRowsToFullColumns (rows : FiniteListing R) (mandatory : FiniteListing M)
    (edges : {edges : RequiredColumns R (Sum F M) MandatoryTarget // AllHit rows.elements (RowHit edges)}) :
    {edges : MatrixRows R (Sum F M) // AllHit mandatory.elements (ColumnHit edges)} :=
  ⟨⟨edges.val.val, fun r => edges.property r (rows.complete r)⟩,
    fun m _ => edges.val.property (.inr m) True.intro⟩

def fullColumnsToFullRows (rows : FiniteListing R) (mandatory : FiniteListing M)
    (edges : {edges : MatrixRows R (Sum F M) // AllHit mandatory.elements (ColumnHit edges)}) :
    {edges : RequiredColumns R (Sum F M) MandatoryTarget // AllHit rows.elements (RowHit edges)} :=
  ⟨⟨edges.val.val, fun t => by
    cases t with
    | inl _ => exact False.elim
    | inr m => exact fun _ => edges.property m (mandatory.complete m)⟩,
    fun r _ => edges.val.property r⟩

theorem bipartite_full_coverage_exchange (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) :
    finiteCardinality ⟨fullHitListing
      (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit⟩ =
      finiteCardinality ⟨fullHitListing (matrixRowsListing rows (sumListing free mandatory)) mandatory ColumnHit⟩ :=
  cardinality_bijection _ _ (fullRowsToFullColumns rows mandatory) (fullColumnsToFullRows rows mandatory)
    (fun _ => rfl) (fun _ => rfl)

end ReducibleFlow.Formal

