module
public import PaperWholeSpaceOuterCallerFrame

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Count the actual node and
cell-map keys using the certificate's exact heap and cell-map models.
The filtered list is a mathematical projection of the stored records. -/
namespace DynamicLexBFS.PaperWholeSpaceTaggedInventory
open History CertificateHeap PaperHashBuckets PaperWordKeys

def nodeKeys (bits : Nat) (nodes : List Nat) : List Nat :=
  nodes.flatMap (fun node => (List.range 7).map (pack bits 7 node))

def CertificateField (bits q : Nat) : Prop :=
  ∃ node field, node<2^bits ∧ field<8 ∧ q=pack bits 7 node field

theorem node_keys_length (bits : Nat) (nodes : List Nat) :
    (nodeKeys bits nodes).length = 7 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    simp only [nodeKeys, List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons]
    unfold nodeKeys at ih
    omega

theorem tagged_subset (bits : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape)
    (word : PaperMachineWord.Rep bits records state) (q : Nat)
    (tagged : CertificateField bits q) (present : q ∈ records.map Prod.fst) :
    q ∈ nodeKeys bits (handles shape) ++ (slots shape).map (fun cell => pack bits 7 cell 7) := by
  obtain ⟨node, field, hn, hf, rfl⟩ := tagged
  have occupied : lookup records (pack bits 7 node field) ≠ none :=
    fun h => (PaperRowLookup.none_iff records _).mp h present
  by_cases hcolumn : field = 7
  · subst field
    have hread := word.map node hn
    cases hm : state.cellNode node with
    | none => exact (occupied (hread.trans hm)).elim
    | some target =>
      have row := (model.cellMap node target).mp hm
      have key : node ∈ (CertificateCellMap.rows shape).map Prod.fst :=
        List.mem_map.mpr ⟨(node,target), row, rfl⟩
      rw [CertificateCellMap.rows_slots] at key
      exact List.mem_append_right _ (List.mem_map.mpr ⟨node, key, rfl⟩)
  · have hread := word.certificate node field hn (by omega)
    have alive : (state.certificate.heap node).isSome = true := by
      cases h : state.certificate.heap node with
      | none =>
        rw [h] at hread
        exact (occupied hread).elim
      | some _ => rfl
    have hnode := (model.footprint node).mp alive
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨node, hnode,
      List.mem_map.mpr ⟨field, List.mem_range.mpr (by omega), rfl⟩⟩)

theorem actual_tagged_keys {width : Nat} (bits : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape)
    (word : PaperMachineWord.Rep bits records state) (wf : PaperHashHistory.WellFormed width records) :
    let tagged := (records.map Prod.fst).filter
      (fun q => @decide (CertificateField bits q) (Classical.propDecidable _))
    tagged.length ≤ 8 * (handles shape).length := by
  dsimp only
  let select := fun q => @decide (CertificateField bits q) (Classical.propDecidable _)
  have subset : (records.map Prod.fst).filter select ⊆
      nodeKeys bits (handles shape) ++ (slots shape).map (fun cell => pack bits 7 cell 7) := by
    intro q hq
    have entry := List.mem_filter.mp hq
    exact tagged_subset bits records state cells order shape model word q
      (@of_decide_eq_true (CertificateField bits q) (Classical.propDecidable _) entry.2) entry.1
  have distinct : ((records.map Prod.fst).filter select).Nodup := wf.1.filter select
  have count := List.Nodup.length_le_of_subset distinct subset
  simp only [List.length_append, List.length_map, node_keys_length] at count
  have bound := PaperCertificateSpaceCounts.slots_nodes shape
  change ((records.map Prod.fst).filter select).length ≤ _
  omega

end DynamicLexBFS.PaperWholeSpaceTaggedInventory
