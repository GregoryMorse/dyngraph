module
public import PaperRecordingWordSource

@[expose] public section

/-! Read-only indexed adjacency lists in the standard record RAM input model.
Heads and node fields are word-addressed stores, not function-valued dictionary
payloads. Each head/read/cons is charged; the walk cost follows its real chain.
Construction/global address and space instantiation remain explicit obligations. -/
namespace DynamicLexBFS.PaperRecordingWordGraph
open PaperGroupingArena PaperRequestProgram PaperVerifierMeter

structure Graph where
  heads : Nat → Option Nat
  heap : Heap
  bound : Nat

structure Rep (bits : Nat) (graph : Graph) (succ : Nat → List Nat) : Prop where
  bound : graph.bound<2^bits
  rows : ∀ v,v<2^bits → Chain graph.heap graph.bound (graph.heads v) (succ v).reverse
  vertices : ∀ v u,v<2^bits → u∈succ v → PaperMemberWordModel.Vertex bits u

def read (width : Nat) (graph : Graph) (v : Nat) : Program width (List Nat) :=
  let row := walk graph.heap graph.bound (graph.heads v) []
  .halt row.value (row.words+128)

theorem read_meaning (width bits : Nat) (graph : Graph) (succ : Nat → List Nat) (v : Nat)
    (c : PaperLinearCursor.Cursor) (records : List PaperHashBuckets.Entry) (hm : Rep bits graph succ) (hv : v<2^bits) :
    meaning (read width graph v) c records=⟨succ v,records,c,64*((succ v).length+1)+128,0⟩ := by
  have h := walk_correct graph.heap graph.bound graph.bound (graph.heads v) (succ v).reverse [] (hm.rows v hv) (Nat.le_refl _)
  simp only [read,meaning,h.1,h.2.1,List.reverse_reverse,List.append_nil,List.length_reverse]

theorem head_bound (bits : Nat) (graph : Graph) (succ : Nat → List Nat) (v : Nat)
    (hm : Rep bits graph succ) (hv : v<2^bits) : ∀ i,graph.heads v=some i → i<2^bits := by
  intro i hi
  exact Nat.lt_trans (chain_head (hm.rows v hv) i hi) hm.bound

end DynamicLexBFS.PaperRecordingWordGraph
