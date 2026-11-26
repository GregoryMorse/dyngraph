module
public import ProtectedModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
variable {V : Type u} [Finite V]

instance finiteFanBlocks (a b : V) : Finite (AnchoredBlock V a b) := by
  unfold AnchoredBlock
  infer_instance

/-- Sum over the final letter of an ordered fan: the empty tail uses the
fallback, otherwise each last letter occurs (tail size - 1)! times. -/
def fanEndpoint (root : V) (fallback : Nat) (observe : V → Nat) : Nat :=
  if Nat.card {v : V // v≠root}=0 then fallback else
    (Nat.card {v : V // v≠root}-1).factorial *
      populationSum (fun v : {v : V // v≠root} => observe v.val)
/-- Actual terminal graphs with prescribed predecessor of the first mark. -/
def predecessorMass (capacity : V → Nat) (a b p : V) : Nat :=
  populationSum (fun graph : TwoRootTerminalGraph V a b =>
    if graph.val p a then massWeight capacity graph.val else 0)
def flatFanMass (capacity : V → Nat) (a b : V) (different : b≠a)
    (observe : V → Nat) : Nat :=
  capacity a^(Nat.card V-1) *
    populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
    fanEndpoint (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val)
/-- Closed exterior factor after replacing a smaller terminal block by one port. -/
def fanBlockMass (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b)
    (observe : V → Nat) : Nat :=
  let outside := {v : V // ¬block.val v}
  let first : outside := ⟨a,block.property.1⟩
  capacity a^Nat.card outside *
    populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
    populationSum (fun entry : {v : V // block.val v} =>
      populationSum (fun p : {v : V // block.val v} =>
        predecessorMass (fun v : {v : V // block.val v} => capacity v.val)
          entry ⟨b,block.property.2⟩ p *
        fanEndpoint first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
          (fun v => (capacity entry.val+capacity p.val)*observe v.val)))
/-- The weighted terminal evaluator has no terminal-count oracle: its only
recursive calls are the explicitly displayed smaller anchored subsets. -/
structure FanSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    predecessorMass capacity a b p = flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        fanBlockMass capacity block (fun v => if v=p then 1 else 0))
  decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => predecessorMass capacity a b p)=terminalMass capacity a b

end ReducibleFlow.Statement
