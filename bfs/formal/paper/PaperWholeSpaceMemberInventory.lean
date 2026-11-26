module
public import PaperWholeSpaceCoreInventory

@[expose] public section

/-! S04.space / LEX:complexity:certificate_space. The indexed member list
uses two pointer columns and one vertex-owner column. An empty sentinel's
default self-links occupy no records. Detached vertex fields are allowed
and charged to the registered universe. -/
namespace DynamicLexBFS.PaperWholeSpaceMemberInventory
open History CertificateHeap PaperHashBuckets PaperWordKeys PaperIndexedWordTransport
open PaperMemberWordModel

def Allowed (vertices : List Nat) (address : Nat) : Prop :=
  (∃ slot, address = cellCode slot) ∨ ∃ v ∈ vertices, address = vertexCode v

def Canonical (bits : Nat) (vertices : List Nat) (records : List Entry) : Prop :=
  ∀ back address value, address < 2^bits →
    lookup records (pack bits (PaperIndexedWordModel.tag back) 1 address) = some value →
    Allowed vertices address ∧ Allowed vertices value ∧ value ≠ address

def Counted (bits q : Nat) : Prop :=
  (∃ back address, address < 2^bits ∧ q = pack bits (PaperIndexedWordModel.tag back) 1 address) ∨
    ∃ v, v < 2^bits ∧ q = pack bits 6 0 v

def linkKeys (bits : Nat) (addresses : List Nat) : List Nat :=
  addresses.map (pack bits 4 1) ++ addresses.map (pack bits 5 1)

theorem empty (bits : Nat) (vertices : List Nat) : Canonical bits vertices [] := by
  intro direction address value bound present
  change none=some value at present
  cases present

theorem weaken_vertices (bits : Nat) (vertices enlarged : List Nat) (records : List Entry)
    (contains : vertices ⊆ enlarged) (h : Canonical bits vertices records) :
    Canonical bits enlarged records := by
  have allow : ∀ a, Allowed vertices a → Allowed enlarged a := by
    rintro a (cell | ⟨v,hv,rfl⟩)
    · exact Or.inl cell
    · exact Or.inr ⟨v,contains hv,rfl⟩
  intro dir address value bound present
  have fields := h dir address value bound present
  exact ⟨allow address fields.1,allow value fields.2.1,fields.2.2⟩

theorem erase_empty_header (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (cells : Nat → List Nat) (slot : Nat) (back : Bool)
    (word : Rep bits records state) (source : IndexedCells.Rep state cells)
    (canonical : Canonical bits vertices records) (domain : Cell bits slot) (vacant : cells slot = []) :
    lookup records (pack bits (PaperIndexedWordModel.tag back) 1 (cellCode slot)) = none := by
  let key := pack bits (PaperIndexedWordModel.tag back) 1 (cellCode slot)
  have row := source.2 slot
  rw [vacant] at row
  have fixed : PaperIndexedWordModel.field (transport encode decode state.links) back (cellCode slot) =
      cellCode slot := by
    cases back with
    | false =>
      have link : state.links.next (IndexedCells.sentinel slot) = IndexedCells.sentinel slot := row.2.1
      simpa only [PaperIndexedWordModel.field, Bool.false_eq_true, ite_false, cellCode, transport, decode_encode] using
        congrArg encode link
    | true =>
      have link : state.links.prev (IndexedCells.sentinel slot) = IndexedCells.sentinel slot := row.2.2
      simpa only [PaperIndexedWordModel.field, ite_true, cellCode, transport, decode_encode] using congrArg encode link
  have read := word.links back (cellCode slot) domain
  change (lookup records key).getD (cellCode slot) = _ at read
  rw [fixed] at read
  cases found : lookup records key with
  | none => rfl
  | some value =>
    rw [found] at read
    exact ((canonical back (cellCode slot) value domain found).2.2 read).elim

theorem subset_keys (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (word : Rep bits records state.partition.members) (model : CertificateMachine.Model state cells order shape)
    (canonical : Canonical bits vertices records)
    (registered : ∀ v ∈ History.vertices (interpret cells shape), v ∈ vertices)
    (q : Nat) (counted : Counted bits q) (present : q ∈ records.map Prod.fst) :
    q ∈ linkKeys bits (vertices.map vertexCode ++ order.map cellCode) ++ vertices.map (pack bits 6 0) := by
  have found : lookup records q ≠ none := fun h => (PaperRowLookup.none_iff records q).mp h present
  rcases counted with ⟨back,address,bounded,rfl⟩ | ⟨v,bounded,rfl⟩
  · have allowed : Allowed vertices address := by
      cases check : lookup records (pack bits (PaperIndexedWordModel.tag back) 1 address) with
      | none => exact (found check).elim
      | some value => exact (canonical back address value bounded check).1
    have live : address ∈ vertices.map vertexCode ++ order.map cellCode := by
      rcases allowed with ⟨slot,rfl⟩ | ⟨v,mem,rfl⟩
      · apply List.mem_append_right
        refine List.mem_map.mpr ⟨slot,?_,rfl⟩
        apply (model.partition.live slot).mp
        intro vacant
        exact found (erase_empty_header bits vertices records state.partition.members cells slot back word
          model.partition.members canonical bounded vacant)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨v,mem,rfl⟩)
    apply List.mem_append_left
    cases back
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨address,live,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨address,live,rfl⟩)
  · have read := word.owner v bounded
    cases owns : state.partition.members.owner v with
    | none => exact (found (read.trans owns)).elim
    | some slot =>
      have member := (model.partition.members.1 v slot).mp owns
      have active := model.active slot ((model.partition.live slot).mp (by
        intro vacant
        simp only [vacant,List.not_mem_nil] at member))
      have hv := registered v (BoundaryParent.slot_vertices cells shape slot v active member)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)

theorem records_bound {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (word : Rep bits records state.partition.members) (model : CertificateMachine.Model state cells order shape)
    (canonical : Canonical bits vertices records) (wf : PaperHashHistory.WellFormed width records)
    (registered : ∀ v ∈ History.vertices (interpret cells shape), v ∈ vertices) :
    let select := fun q => @decide (Counted bits q) (Classical.propDecidable _)
    ((records.map Prod.fst).filter select).length ≤ 3 * vertices.length + 2 * order.length := by
  dsimp only
  let select := fun q => @decide (Counted bits q) (Classical.propDecidable _)
  have cover : (records.map Prod.fst).filter select ⊆
      linkKeys bits (vertices.map vertexCode ++ order.map cellCode) ++ vertices.map (pack bits 6 0) := by
    intro q h
    have mem := List.mem_filter.mp h
    exact subset_keys bits vertices records state cells order shape word model canonical registered q
      (@of_decide_eq_true (Counted bits q) (Classical.propDecidable _) mem.2) mem.1
  have count := List.Nodup.length_le_of_subset (wf.1.filter select) cover
  simpa only [linkKeys,List.length_append,List.length_map,show
    vertices.length + order.length + (vertices.length + order.length) + vertices.length =
      3 * vertices.length + 2 * order.length by omega] using count

end DynamicLexBFS.PaperWholeSpaceMemberInventory
