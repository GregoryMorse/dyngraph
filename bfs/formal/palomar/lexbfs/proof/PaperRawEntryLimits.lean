module
public import PaperRawDispatchMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Numeric OLD-entry margins for the frozen raw API target imply the
registered dispatch margins after the actual endpoint registration. No
additional margin is imposed on the full caller or on a future invariant. -/
namespace DynamicLexBFS.PaperRawEntryLimits
open History Completion PaperGraphSupport PaperRawEntryModel PaperRawEntryFacts

theorem positive (action : PaperGrowingStored.Action Nat) (V order : List Nat)
    (source : PaperGrowingStored.State Nat) : 1≤budget action V order source := by
  cases action <;> simp only [budget] <;> omega

theorem include_length (V : List Nat) (v : Nat) : (includeVertex V v).length≤V.length+1 := by
  unfold includeVertex
  split
  · exact Nat.le_succ _
  · simp only [List.length_append,List.length_singleton]
    exact Nat.le_refl _

theorem universe_length (V vertices : List Nat) :
    (PaperRegistrationBatchSource.universe V vertices).length≤V.length+vertices.length := by
  induction vertices generalizing V with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    have one := include_length V v
    have tail := ih (includeVertex V v)
    change (PaperRegistrationBatchSource.universe (includeVertex V v) rest).length≤V.length+(rest.length+1)
    omega

theorem prepared_work (ins : Bool) (x y : Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat) :
    PaperRawDispatchMean.work ins x y (PaperRegistrationBatchSource.universe V (if ins then [x,y] else [])) order
      ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs (if ins then [x,y] else [])⟩=
      budget (.arc ins x y) V order source := by
  have same := outside source.bfs (if ins then [x,y] else [])
  simp only [PaperRawDispatchMean.work,PaperStoredSearchMean.envelope,budget,same.1,prepared_universe]

theorem after_registration {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat)
    (V order : List Nat) (source : PaperGrowingStored.State Nat) (records nr : PaperBankProgram.Records)
    (tr : PaperTreeWordState.Records) (pr : List PaperHashBuckets.Entry)
    (domains : Domains width bits (.arc ins x y) V order source records tr pr)
    (growth : ∀ bank,(nr bank).length≤(records bank).length+128*(if ins then [x,y] else []).length) :
    PaperRawDispatchMean.Limits width bits ins x y (PaperRegistrationBatchSource.universe V (if ins then [x,y] else [])) order
      ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs (if ins then [x,y] else [])⟩ nr tr pr := by
  let vertices := if ins then [x,y] else []
  let W := PaperRegistrationBatchSource.universe V vertices
  let next : PaperGrowingStored.State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
  let B := budget (.arc ins x y) V order source
  have positive := positive (.arc ins x y) V order source
  have count : vertices.length≤2 := by
    cases ins with
    | false => exact Nat.zero_le _
    | true => exact Nat.le_refl _
  have same := outside source.bfs vertices
  have counters := PaperRegistrationBatchSource.growth source.bfs vertices
  have sized := universe_length V vertices
  have budgetEq : PaperRawDispatchMean.work ins x y W order next=B := prepared_work ins x y V order source
  change PaperRawDispatchMean.Limits width bits ins x y W order next nr tr pr
  refine ⟨domains.width_room,domains.bits_room,?_,?_,?_,domains.outgoing_room,domains.incoming_room,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h:=domains.universe_room;change W.length≤V.length+vertices.length at sized;omega
  · exact domains.action_labels x List.mem_cons_self
  · exact domains.action_labels y (List.mem_cons_of_mem x (List.mem_singleton_self y))
  · change (next.bfs.base.base.tree.level x).getD 0+1<2^bits
    rw [same.2.2.1];exact domains.level_room
  · rw [budgetEq]
    change (next.bfs.base.base.base.core.globalOrder.position x).getD 0+1+B<2^bits
    rw [same.1];exact domains.time_room
  · rw [budgetEq]
    have h:=domains.node_room
    have g:=counters.1
    change next.bfs.base.base.base.core.machine.base.certificate.next≤source.bfs.base.base.base.core.machine.base.certificate.next+2*vertices.length at g
    omega
  · rw [budgetEq]
    apply PaperMachineWordLoop.cell_mono bits _ _ ?_ domains.slot_room
    have g:=counters.2.1
    change next.bfs.base.base.base.core.machine.base.nextSlot≤source.bfs.base.base.base.core.machine.base.nextSlot+vertices.length at g
    omega
  · rw [budgetEq]
    change next.bfs.base.base.tree.children.nextId+8*B+16<2^bits
    rw [same.2.2.1];have h:=domains.child_room;omega
  · rw [budgetEq]
    change next.bfs.base.base.tree.roots.nextId+4*B+8<2^bits
    rw [same.2.2.1];have h:=domains.root_room;omega
  · rw [budgetEq]
    intro bank
    have h:=domains.dictionary_room bank
    have g:=growth bank
    change (nr bank).length≤(records bank).length+128*vertices.length at g
    omega
  · rw [budgetEq]
    exact PaperTreeCallGrowth.room_mono tr (by omega) domains.tree_room
  · rw [budgetEq]
    have h:=domains.position_room;omega

end DynamicLexBFS.PaperRawEntryLimits
