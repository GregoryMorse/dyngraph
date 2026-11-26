module
public import IntegerSubsetGrouping

@[expose] public section

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}

noncomputable def matrixListing (rows : FiniteListing R) (targets : FiniteListing T) :
    FiniteListing (R → T → Prop) :=
  functionListing rows (predicateListing targets.elements targets.complete) (fun _ => False)

def RequiredColumns (R : Type u) (T : Type w) (required : T → Prop) :=
  {edges : R → T → Prop // ∀ t, required t → ∃ r, edges r t}

noncomputable def requiredColumnsListing (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : FiniteListing (RequiredColumns R T required) :=
  subtypeListing (matrixListing rows targets) _

def MatrixRows (R : Type u) (T : Type w) := {edges : R → T → Prop // ∀ r, ∃ t, edges r t}

noncomputable def matrixRowsListing (rows : FiniteListing R) (targets : FiniteListing T) :
    FiniteListing (MatrixRows R T) := subtypeListing (matrixListing rows targets) _

def matrixToColumnTags {required : T → Prop} (edges : RequiredColumns R T required) :
    CoverTagBits (fun pair : R × T => pair.2) required :=
  ⟨fun pair => edges.val pair.1 pair.2, fun t needed => by
    obtain ⟨r, selected⟩ := edges.property t needed
    exact ⟨(r, t), rfl, selected⟩⟩

def columnTagsToMatrix {required : T → Prop}
    (bits : CoverTagBits (fun pair : R × T => pair.2) required) : RequiredColumns R T required :=
  ⟨fun r t => bits.val (r, t), fun t needed => by
    obtain ⟨pair, target, selected⟩ := bits.property t needed
    exact ⟨pair.1, target ▸ selected⟩⟩

def columnFiberLabelIso (t : T) : LabelIso (TagFiber (fun pair : R × T => pair.2) t) R where
  forward := fun pair => pair.val.1
  backward := fun r => ⟨(r, t), rfl⟩
  left_inverse := by intro ⟨⟨r, target⟩, same⟩; cases same; rfl
  right_inverse := fun _ => rfl

theorem column_fiber_size (rows : FiniteListing R) (targets : FiniteListing T) (t : T) :
    (tagFiberListing (productListing rows targets) (fun pair : R × T => pair.2) t).elements.length =
      rows.elements.length := by
  let labels := columnFiberLabelIso (R := R) t
  exact bijection_listing_length _ rows labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem required_columns_count (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) [DecidablePred required] :
    finiteCardinality ⟨requiredColumnsListing rows targets required⟩ =
      (targets.elements.map (fun t => if required t then 2 ^ rows.elements.length - 1
        else 2 ^ rows.elements.length)).prod := by
  let pairs := productListing rows targets
  rw [cardinality_bijection _ ⟨coverTagBitsListing pairs (fun pair : R × T => pair.2) required⟩
    matrixToColumnTags columnTagsToMatrix (fun _ => rfl) (fun _ => rfl),
    cover_tag_bits_count_general pairs targets (fun pair : R × T => pair.2) required]
  exact congrArg List.prod (List.map_congr_left (fun t _ => by rw [column_fiber_size]))

theorem matrix_rows_count (rows : FiniteListing R) (targets : FiniteListing T) :
    finiteCardinality ⟨matrixRowsListing rows targets⟩ =
      (2 ^ targets.elements.length - 1) ^ rows.elements.length := by
  classical
  rw [cardinality_bijection _ ⟨requiredColumnsListing targets rows (fun _ => True)⟩
    (fun edges => ⟨fun t r => edges.val r t, fun r _ => edges.property r⟩)
    (fun edges => ⟨fun r t => edges.val t r, fun r => edges.property r True.intro⟩)
    (fun _ => rfl) (fun _ => rfl), required_columns_count]
  simp only [if_true]
  exact list_product_constant_nat _ _

def MandatoryTarget : Sum F M → Prop
  | .inl _ => False
  | .inr _ => True

theorem mandatory_columns_count (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) :
    finiteCardinality ⟨requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget⟩ =
      2 ^ (rows.elements.length * free.elements.length) *
        (2 ^ rows.elements.length - 1) ^ mandatory.elements.length := by
  classical
  rw [required_columns_count rows (sumListing free mandatory) MandatoryTarget]
  change (((free.elements.map Sum.inl ++ mandatory.elements.map Sum.inr).map
    (fun t => if MandatoryTarget t then 2 ^ rows.elements.length - 1 else 2 ^ rows.elements.length)).prod) = _
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  simp only [Function.comp_def]
  have left : (fun f : F => if MandatoryTarget (Sum.inl f : Sum F M) then
      2 ^ rows.elements.length - 1 else 2 ^ rows.elements.length) = fun _ => 2 ^ rows.elements.length := by
    funext f
    rw [if_neg (show ¬ MandatoryTarget (Sum.inl f : Sum F M) from fun h => h)]
  have right : (fun m : M => if MandatoryTarget (Sum.inr m : Sum F M) then
      2 ^ rows.elements.length - 1 else 2 ^ rows.elements.length) = fun _ => 2 ^ rows.elements.length - 1 := by
    funext m
    rw [if_pos (show MandatoryTarget (Sum.inr m : Sum F M) from True.intro)]
  rw [left, right, list_product_constant_nat, list_product_constant_nat, ← Nat.pow_mul]

def RowHit {required : T → Prop} (edges : RequiredColumns R T required) (r : R) : Prop :=
  ∃ t, edges.val r t

def restrictAllowedRows (rows : FiniteListing R) {required : T → Prop} (selected : R → Prop)
    (edges : {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected}) :
    RequiredColumns {r // selected r} T required :=
  ⟨fun r t => edges.val.val r.val t, fun t needed => by
    obtain ⟨r, edge⟩ := edges.val.property t needed
    have allowed := edges.property r (rows.complete r) ⟨t, edge⟩
    exact ⟨⟨r, allowed⟩, edge⟩⟩

def extendAllowedRows (rows : FiniteListing R) {required : T → Prop} (selected : R → Prop)
    (edges : RequiredColumns {r // selected r} T required) :
    {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected} :=
  ⟨⟨fun r t => ∃ member : selected r, edges.val ⟨r, member⟩ t, fun t needed => by
    obtain ⟨r, edge⟩ := edges.property t needed
    exact ⟨r.val, r.property, edge⟩⟩,
    by
      intro r _ used
      obtain ⟨t, member, edge⟩ := used
      exact member⟩

theorem extend_restrict_allowed_rows (rows : FiniteListing R) {required : T → Prop}
    (selected : R → Prop)
    (edges : {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected}) :
    extendAllowedRows rows selected (restrictAllowedRows rows selected edges) = edges := by
  apply Subtype.ext
  apply Subtype.ext
  funext r t
  apply propext
  exact ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨edges.property r (rows.complete r) ⟨t, edge⟩, edge⟩⟩

theorem restrict_extend_allowed_rows (rows : FiniteListing R) {required : T → Prop}
    (selected : R → Prop) (edges : RequiredColumns {r // selected r} T required) :
    restrictAllowedRows rows selected (extendAllowedRows rows selected edges) = edges := by
  apply Subtype.ext
  funext r t
  apply propext
  exact ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨r.property, edge⟩⟩

theorem allowed_rows_mandatory_count (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (selected : R → Prop) :
    finiteCardinality ⟨allowedHitListing
      (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit selected⟩ =
      2 ^ (selectionSize rows.elements selected * free.elements.length) *
        (2 ^ selectionSize rows.elements selected - 1) ^ mandatory.elements.length := by
  let selectedRows := subtypeListing rows selected
  rw [cardinality_bijection _ ⟨requiredColumnsListing selectedRows (sumListing free mandatory) MandatoryTarget⟩
    (restrictAllowedRows rows selected) (extendAllowedRows rows selected)
    (extend_restrict_allowed_rows rows selected) (restrict_extend_allowed_rows rows selected),
    mandatory_columns_count, selection_size_listing]

end ReducibleFlow.Formal

