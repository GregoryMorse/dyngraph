module
public import PaperActiveJoinHead

@[expose] public section

set_option maxRecDepth 2048

/-! OLD-state instantiation for the primary active-update composition.
The source suffix is the one computed by stored correction/search, not a
second supplied order. Old events and input size are paid by new degrees. -/
namespace DynamicLexBFS.PaperActiveJoinSource
open History Completion CertificateHeap IndexedCost

def input (state : CircularCore.State Nat) (pivot : Nat) :=
  (StoredEnumeration.build state.base.core.globalOrder state.base.core.machine pivot (state.base.core.registered+1)).input

def search (state : CircularCore.State Nat) (supported : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) :=
  let ctx := PaperActiveSuffixEntry.context state supported ins r x y graph
  StoredExecutable.update state.base.core.machine.base state.base.core.machine.done ctx.cutoff supported
    (input state x) ins x y r state.base.core.globalOrder.position
    (PaperFirstHitPass.neighbors ctx.graph.outgoing) (PaperFirstHitPass.neighbors ctx.graph.incoming) state.base.core.registered

def budget (ins : Bool) (graph : PaperGraphIndex.State Nat) (x y : Nat) (V pre : List Nat) :=
  PaperStoredSearchMean.envelope (PaperGraphIndex.edit ins graph x y).value V (pre++[x])

theorem suffix (state : CircularCore.State Nat) (supported : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) :
    let ctx := PaperActiveSuffixEntry.context state supported ins r x y graph
    let source := StoredExecutable.update state.base.core.machine.base state.base.core.machine.done
      ctx.cutoff supported (input state x) ins x y r state.base.core.globalOrder.position
      (PaperFirstHitPass.neighbors ctx.graph.outgoing) (PaperFirstHitPass.neighbors ctx.graph.incoming) state.base.core.registered
    ctx.suffix=source.suffix := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let outgoing := PaperFirstHitPass.neighbors edited.outgoing
  let incoming := PaperFirstHitPass.neighbors edited.incoming
  have ranked := (PaperActiveCore.rank_refines state.base supported ins x y r outgoing incoming).1
  change (PaperActiveCore.rank state.base supported ins x y r outgoing incoming).value.1=
    (StoredExecutable.update state.base.core.machine.base state.base.core.machine.done
      ((state.base.core.globalOrder.position x).getD 0) supported (input state x) ins x y r
      state.base.core.globalOrder.position outgoing incoming state.base.core.registered).suffix
  rw [ranked]
  rfl

theorem parameters (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x])
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hb : CertificateMachine.Model state.base.core.machine.base cells order shape)
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++x::post) (Size.initial r V))) :
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let U := remaining V (pre++[x])
    let B := PaperStoredSearchMean.envelope edited V (pre++[x])
    input state x=post++(fringe (interpret cells shape)).flatten ∧
    (input state x).length=U.length ∧ (input state x)⊆V ∧
    EventCharge.laterEvents (pre.length+1) (interpret cells shape)≤
      U.length+mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U ∧
    (PaperFirstHitPass.neighbors edited.incoming y).length+1≤B ∧ 1≤B := by
  let kept := pre++[x]
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let U := remaining V kept
  let B := PaperStoredSearchMean.envelope edited V kept
  have old : OrderCore.Model E r V (pre++x::post) state.base.core := hm.core.core.core
  have fuel := StoredEnumeration.recorded_fuel E r V (pre++x::post) (interpret cells shape) hr he
  have gathered := StoredEnumeration.build_correct_cost state.base.core.globalOrder state.base.core.machine pre post x
    (History.run E 1 (pre++x::post) (Size.initial r V)) cells order shape (state.base.core.registered+1)
    old.globalOrder old.machine hb he (by rw [old.registered];exact fuel)
  have eqInput : input state x=post++(fringe (interpret cells shape)).flatten := gathered.2.1
  have oldOrder : RootedOrder E r V (kept++post) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using old.rooted
  have replay : Equiv (interpret cells shape) (History.run E 1 (kept++post) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using he
  have size := OrderCore.input_size E r V kept post state.base.core.machine.base cells order shape hb hr hn
    (by simp [kept]) oldOrder.2.2.2 replay
  have selected := Completion.ready_prefix E r V (pre++x::post) hr hn (by simp) old.rooted.2.2.2
  have vertices : (vertices (interpret cells shape)).Perm V :=
    he.vertices.trans ((History.run_vertices E 1 (pre++x::post) (Size.initial r V)).trans (Size.initial_vertices r V hr))
  have subset : input state x⊆V := by
    rw [eqInput]
    intro v member
    rcases List.mem_append.mp member with member | member
    · exact selected.subset (List.mem_append_right pre (List.mem_cons_of_mem x member))
    · exact vertices.mem_iff.mp ((HistoryLinear.fringe_sublist (interpret cells shape)).subset member)
  have oldEvents := StoredUpdateBound.old_event_bound E r V kept post (interpret cells shape) hr hn
    (by simp [kept]) oldOrder replay
  have editedModel := (PaperGraphIndex.edit_correct_bound ins graph E x y hg).1
  have rows := PaperGraphRead.row_inputs edited (Dynamic.update ins E x y) editedModel
  have weights := PaperDegrees.remaining_weight_le_successor_mass ins E x y V pre
    (PaperFirstHitPass.neighbors edited.outgoing) hn rows.1
  have targetMember := (mem_remaining V kept y).mpr ⟨hy,hkeep⟩
  have incoming := member_mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) U y targetMember
  refine ⟨eqInput,by rw [eqInput];exact size,subset,?_,?_,?_⟩
  · have length : kept.length=pre.length+1 := by simp only [kept,List.length_append,List.length_singleton]
    rw [length] at oldEvents
    exact Nat.le_trans oldEvents (Nat.add_le_add_left weights U.length)
  · change (PaperFirstHitPass.neighbors edited.incoming y).length+1≤B
    change (PaperFirstHitPass.neighbors edited.incoming y).length+1≤U.length+
      mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U+
      mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) U+1
    omega
  · dsimp only [B,PaperStoredSearchMean.envelope];omega

theorem head_frontier (ins : Bool) (r x y : Nat) (position : PositionStore.Store Nat)
    (tree : CircularTree.State Nat) (incoming : CircularIndex.State Nat Nat) :
    let changed := (PaperHeadStored.run ins r position tree x y incoming).value
    changed.children.nextId≤tree.children.nextId+4 ∧ changed.roots.nextId≤tree.roots.nextId+2 := by
  cases ins with
  | true =>
    by_cases active : CircularHeadTests.insertTest r position ((position x).getD 0) tree y=true
    · simpa only [PaperHeadStored.run,ite_true,PaperTreeHeads.insert,ite_eq_left active,PaperTreeControllerSource.reparent] using
        PaperTreeControllerSource.reparent_frontier r tree x y
    · simp only [PaperHeadStored.run,ite_true,PaperTreeHeads.insert,ite_eq_right active]
      constructor <;> omega
  | false =>
    by_cases active : CircularHeadTests.deleteTest r tree x y
    · let cut := PaperTreeWordSource.edge false r tree x y
      have first := PaperTreePrepareSource.edge_frontier false r tree x y
      change cut.children.nextId≤tree.children.nextId+2 ∧ cut.roots.nextId≤tree.roots.nextId+1 at first
      cases found : (PaperTreeHeads.scan position ((position x).getD 0) y (PaperGraphRead.row incoming y).value none).value with
      | none =>
        simp only [PaperHeadStored.run,Bool.false_eq_true,ite_false,ite_eq_left active,PaperTreeHeads.delete,found]
        change cut.children.nextId≤tree.children.nextId+4 ∧ cut.roots.nextId≤tree.roots.nextId+2
        constructor <;> omega
      | some p =>
        have second := PaperTreePrepareSource.edge_frontier true r cut p y
        simp only [PaperHeadStored.run,Bool.false_eq_true,ite_false,ite_eq_left active,PaperTreeHeads.delete,found,PaperTreeEdits.setLevel]
        change (PaperTreeWordSource.edge true r cut p y).children.nextId≤tree.children.nextId+4 ∧
          (PaperTreeWordSource.edge true r cut p y).roots.nextId≤tree.roots.nextId+2
        constructor <;> omega
    · simp only [PaperHeadStored.run,Bool.false_eq_true,ite_false,ite_eq_right active]
      constructor <;> omega

theorem edited_labels (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (x y : Nat) (hm : PaperGraphIndex.Model E graph)
    (labels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v)
    (hy : PaperMemberWordModel.Vertex bits y) :
    ∀ p v,v∈PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing p →
      PaperMemberWordModel.Vertex bits v := by
  have old := PaperGraphRead.row_inputs graph E hm
  have changed := PaperGraphRead.row_inputs _ _ (PaperGraphIndex.edit_correct_bound ins graph E x y hm).1
  intro p v member
  have arc := (changed.1 p v).mp member
  by_cases tail : p=x
  · subst p
    by_cases target : v=y
    · simpa only [target] using hy
    · exact labels x v ((old.1 x v).mpr (by simpa [Dynamic.update,Dynamic.changed,target] using arc))
  · rw [Dynamic.unchanged_tail ins E x y p tail] at arc
    exact labels p v ((old.1 p v).mpr arc)

end DynamicLexBFS.PaperActiveJoinSource
