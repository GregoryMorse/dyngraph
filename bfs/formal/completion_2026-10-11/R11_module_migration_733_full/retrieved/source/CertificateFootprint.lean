module
public import CertificateHit

@[expose] public section


/-! Exact allocated-node footprint of the persistent certificate store.
Initialization and local recordings preserve this property. There are no
unrepresented stored nodes in this invariant; later subtree reclamation
must restore it after a cut. allocated is a specification enumeration. -/
namespace DynamicLexBFS.CertificateFootprint
open History CertificateHeap CertificateContext CertificateRecord
variable {α : Type}

def Exact (state : State α) (shape : Shape α) : Prop :=
  ∀ i, (state.heap i).isSome = true ↔ i ∈ handles shape

theorem write_present (heap : Heap α) (key i : Nat) (value : Node α) :
    (write heap key (some value) i).isSome = true ↔ i = key ∨ (heap i).isSome = true := by
  by_cases he : i = key <;> simp [write,he]

theorem fork_present (state : State α) (target : Nat) (kind : Kind α) (time : Nat)
    (left right : Child α) (old : Node α) (hold : state.heap target = some old) (i : Nat) :
    ((fork state target kind time left right).1.heap i).isSome = true ↔
      i = target ∨ i = state.next ∨ i = state.next+1 ∨ (state.heap i).isSome = true := by
  simp only [fork,hold,write_present]
  grind

theorem fork_exact (state : State α) (ctx : Context α) (target source : Nat)
    (kind : Kind α) (time : Nat) (left right : Child α)
    (hv : Valid state (plug ctx (.cell target source)))
    (he : Exact state (plug ctx (.cell target source))) :
    Exact (fork state target kind time left right).1
      (plug ctx (forkShape target state.next kind time left right)) := by
  have hold := rep_at state.heap 0 0 ctx (.cell target source) hv.stored
  intro i
  rw [fork_present state target kind time left right _ hold,he i,
    mem_handles_plug,mem_handles_plug]
  simp only [forkShape,handles,child_handles,List.mem_cons,List.mem_append]
  grind

theorem finish_present (state : State α) (target : Nat) (v : α) (time : Nat)
    (old : Node α) (hold : state.heap target = some old) (i : Nat) :
    ((finishLeaf state target v time).1.heap i).isSome = (state.heap i).isSome := by
  by_cases he : i = target <;> simp [finishLeaf,replaceData,hold,write,he]

theorem finish_exact (state : State α) (ctx : Context α) (target source : Nat)
    (v : α) (time : Nat) (hv : Valid state (plug ctx (.cell target source)))
    (he : Exact state (plug ctx (.cell target source))) :
    Exact (finishLeaf state target v time).1 (plug ctx (.done target v time)) := by
  have hold := rep_at state.heap 0 0 ctx (.cell target source) hv.stored
  intro i
  rw [finish_present state target v time _ hold,he i,mem_handles_plug,mem_handles_plug]
  rfl

theorem record_pop_exact (state : State α) (ctx : Context α) (target source : Nat)
    (v : α) (time : Nat) (empty : Bool) (hv : Valid state (plug ctx (.cell target source)))
    (he : Exact state (plug ctx (.cell target source))) :
    Exact (CertificatePop.record state target source v time empty).1
      (plug ctx (CertificatePop.popShape target source state.next v time empty)) := by
  cases empty with
  | true => exact finish_exact state ctx target source v time hv he
  | false => exact fork_exact state ctx target source (.pop v) time (.done v time) (.cell source) hv he

theorem initial_exact (source : Nat) : Exact (CertificateRecord.initial (α := α) source) (.cell 1 source) := by
  intro i
  by_cases he : i = 1 <;>
    simp [CertificateRecord.initial,CertificateHeap.initial,write,handles,he]

def allocated (state : State α) : List Nat :=
  (List.range state.next).filter (fun i => (state.heap i).isSome)

theorem allocated_perm (state : State α) (shape : Shape α) (hv : Valid state shape)
    (he : Exact state shape) : (allocated state).Perm (handles shape) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hv.unique).mpr
  intro i
  simp only [List.mem_filter,List.mem_range,he i]
  exact ⟨fun h => h.2,fun hi => ⟨hv.bounded i hi,hi⟩⟩

/-- Stored certificate records are counted by the actual represented tree,
not by the total historical allocation counter. -/
theorem stored_node_count (state : State α) (shape : Shape α) (cells : Nat → List α)
    (hv : Valid state shape) (he : Exact state shape) :
    (allocated state).length = Size.nodes (interpret cells shape) := by
  rw [interpret_nodes]
  exact (allocated_perm state shape hv he).length_eq

theorem stored_parent_before (state : State α) (shape : Shape α) (hv : Valid state shape)
    (he : Exact state shape) (i : Nat) (node : Node α) (hi : state.heap i = some node) :
    node.parent < i := by
  apply parent_before state.heap 0 0 shape hv.stored hv.ordered hv.positive i node _ hi
  exact (he i).mp (by simp [hi])

theorem equiv_nodes {left right : Tree α} (he : Equiv left right) :
    Size.nodes left = Size.nodes right := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [Size.nodes,ihl,ihr]

theorem recorded_storage_bound [DecidableEq α] (state : State α) (shape : Shape α)
    (cells : Nat → List α) (E : α → α → Bool) (r : α) (V order : List α)
    (hv : Valid state shape) (he : Exact state shape)
    (hh : Equiv (interpret cells shape) (run E 1 order (Size.initial r V)))
    (hr : r ∈ V) (hn : V.Nodup) (ho : order.Nodup) (hs : ∀ v ∈ order, v ∈ V) :
    (allocated state).length ≤ 2 * (V.length + Size.arcs E V) + 3 := by
  rw [stored_node_count state shape cells hv he,equiv_nodes hh]
  exact Size.certificate_size_bound E r V order hr hn ho hs

end DynamicLexBFS.CertificateFootprint
