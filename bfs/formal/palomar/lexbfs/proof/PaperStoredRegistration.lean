module
public import PaperRegistrationTail
public import PaperFrontend

@[expose] public section

/-! S02.correct/S02.termination, for LEX:extra:registration,
LEX:thm:correct and LEX:extra:mixed_sequences. Actual cached registration
on the stored certificate/partition and graph state. Cache is an OLD-state
representation condition: its initialization and active-update repair are
explicit remaining obligations, not assumed completed pipeline results.
The bounded selected charge below is not a full expected-time theorem. -/
namespace DynamicLexBFS.PaperStoredRegistration
open History Completion CertificateHeap PaperRegistrationHistory PaperRegistrationTail
variable {α : Type} [DecidableEq α]

inductive Tip : Shape α → Nat → Prop where
  | cell {shape : Shape α} {target slot : Nat}
      (tail : CellEnd shape target slot) (positive : 0 < slot) : Tip shape target
  | done (target : Nat) (v : α) (time : Nat) : Tip (.done target v time) target

def Cache (state : LeafMachine.State α) (tip : Nat) : Prop :=
  ∃ shape, CertificateRecord.Valid state.base.certificate shape ∧
    CertificateFootprint.Exact state.base.certificate shape ∧ Tip shape tip

structure Result (α : Type) where
  state : LeafMachine.State α
  tip : Nat
  charge : Nat

def atCell (state : LeafMachine.State α) (tip slot : Nat) (v : α) : Result α :=
  let grown := PaperRegistrationPartition.append state.base.partition slot v
  ⟨⟨{ state.base with partition := grown.1 },state.visited,state.done⟩,tip,grown.2+3⟩

def atRoot (state : LeafMachine.State α) (tip : Nat) (w : α) (time : Nat) (v : α) : Result α :=
  let slot := state.base.nextSlot
  let grown := PaperRegistrationPartition.append state.base.partition slot v
  let made := CertificateRecord.fork state.base.certificate tip .root 0 (.done w time) (.cell slot)
  ⟨⟨⟨grown.1,made.1,
    CertificateCellMap.put state.base.cellNode slot (some (state.base.certificate.next+1)),slot+1⟩,
    state.visited,CertificateLeafMap.put state.done w state.base.certificate.next⟩,
    state.base.certificate.next+1,grown.2+made.2+8⟩

def register (state : LeafMachine.State α) (tip : Nat) (v : α) : Result α :=
  match state.base.certificate.heap tip with
  | some ⟨_,_,.cell slot⟩ => atCell state tip slot v
  | some ⟨_,_,.done w time⟩ => atRoot state tip w time v
  | _ => ⟨state,tip,1⟩

omit [DecidableEq α] in
theorem owner_absent (state : LeafMachine.State α) (seen : List α) (h : Tree α) (v : α)
    (hm : LeafMachine.Model state seen h) (hfresh : v ∉ vertices h) :
    state.base.partition.members.owner v = none := by
  obtain ⟨cells,order,shape,hbase,he,_⟩ := hm.2
  apply (IndexedOwners.absent_iff _ _ hbase.partition.members.1 v).mpr
  intro c hc
  have hn : cells c ≠ [] := by intro hz; rw [hz] at hc; cases hc
  have hs := hbase.active c ((hbase.partition.live c).mp hn)
  exact hfresh (he.vertices.mem_iff.mp (PaperRegisterMembers.slot_vertex cells shape c v hs hc))

omit [DecidableEq α] in
theorem leaf_model (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hb : CertificateMachine.Model state.base cells order shape)
    (hq : order.map cells = fringe (interpret cells shape))
    (hs : IndexedReach.Seen state.visited seen)
    (hd : CertificateLeafMap.Rep state.done shape) (he : Equiv (interpret cells shape) h) :
    LeafMachine.Model state seen h := by
  have ha : LeafMachine.Model state seen (interpret cells shape) := by
    refine ⟨⟨cells,order,hb.partition,?_,hs,hb.positive,?_⟩,⟨cells,order,shape,hb,.refl _,hd⟩⟩
    · rw [hq]
      exact IndexedRefinement.cellwise_refl _
    · intro c hc
      exact hb.slotBound c (hb.active c hc)
  exact LeafModel.transport state seen _ h ha he

theorem cell_correct (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (tip slot : Nat) (v : α)
    (hm : LeafMachine.Model state seen h)
    (hb : CertificateMachine.Model state.base cells order shape)
    (he : Equiv (interpret cells shape) h) (hd : CertificateLeafMap.Rep state.done shape)
    (ht : CellEnd shape tip slot) (hp : 0 < slot) (hfresh : v ∉ vertices h) :
    LeafMachine.Model (atCell state tip slot v).state seen (PaperRegistrationHistory.register v h) ∧
      Cache (atCell state tip slot v).state tip ∧ (atCell state tip slot v).charge ≤ 64 := by
  have ha := owner_absent state seen h v hm hfresh
  have hpart := PaperRegistrationPartition.append_correct state.base.partition cells order slot v hb.partition ha hp
  let newCells := IndexedOwners.appendMembers cells slot v
  let newOrder := PaperRegistrationPartition.orderAfter order slot (cells slot)
  have hinterpret := append_interpret cells shape tip slot v ht hb.slotsUnique
  have hf : v ∉ vertices (interpret cells shape) := fun hv => hfresh (he.vertices.mem_iff.mp hv)
  have hvertices : vertices (interpret newCells shape) = vertices (interpret cells shape) ++ [v] := by
    rw [hinterpret]
    exact (append_end v _ (cells slot) (end_cell cells shape tip slot ht)).2
  have hnodup : (vertices (interpret newCells shape)).Nodup := by
    rw [hvertices]
    apply List.nodup_append.mpr
    refine ⟨hb.verticesUnique,by simp,?_⟩
    intro a ha b hbb hab
    have hbv : b = v := List.mem_singleton.mp hbb
    exact hf ((hab.trans hbv) ▸ ha)
  have hbase : CertificateMachine.Model (atCell state tip slot v).state.base newCells newOrder shape := by
    refine ⟨hpart.1,hb.certificate,hb.footprint,hb.cellMap,hb.slotsUnique,hnodup,hb.positive,hb.slotBound,?_⟩
    intro c hc
    by_cases hs : cells slot = []
    · have hcc : c ∈ order ++ [slot] := by
        simpa only [newOrder,PaperRegistrationPartition.orderAfter,ite_eq_left hs] using hc
      rcases List.mem_append.mp hcc with hold | hnew
      · exact hb.active c hold
      · have heq : c = slot := List.mem_singleton.mp hnew
        exact heq ▸ slot_member ht
    · have hh : newOrder = order := by simp only [newOrder,PaperRegistrationPartition.orderAfter,ite_eq_right hs]
      rw [hh] at hc
      exact hb.active c hc
  have hQ := PartitionIdentity.leaf_fringe state seen h cells order shape hm hb he
  have hnewQ : newOrder.map newCells = fringe (interpret newCells shape) := by
    by_cases hs : cells slot = []
    · simp only [newOrder,PaperRegistrationPartition.orderAfter,hs,ite_true]
      exact empty_fringe state.base.partition cells order shape tip slot v hb.partition ht hb.slotsUnique hs hQ
    · simp only [newOrder,PaperRegistrationPartition.orderAfter,ite_eq_right hs]
      exact PaperRegistrationPartition.nonempty_fringe state.base.partition.members cells order shape slot v hb.partition.members hs hQ
  have hregeq : PaperRegistrationHistory.register v (interpret cells shape) =
      appendRight v (interpret cells shape) := by
    have hend := end_cell cells shape tip slot ht
    cases hh : interpret cells shape with
    | cell C => rfl
    | done w t => rw [hh] at hend; cases hend
    | branch k t cached left right => rfl
  have hhistory : Equiv (interpret newCells shape) (PaperRegistrationHistory.register v h) := by
    rw [hinterpret,← hregeq]
    exact register_equiv v he
  obtain ⟨_,_,_,_,hseen,_,_⟩ := hm.1
  refine ⟨leaf_model (atCell state tip slot v).state seen _ newCells newOrder shape hbase hnewQ hseen hd hhistory,
    ⟨shape,hb.certificate,hb.footprint,.cell ht hp⟩,?_⟩
  change (PaperRegistrationPartition.append state.base.partition slot v).2+3 ≤ 64
  omega

omit [DecidableEq α] in
theorem root_fork (state : CertificateRecord.State α) (tip slot : Nat) (w : α) (time : Nat)
    (hv : CertificateRecord.Valid state (.done tip w time))
    (he : CertificateFootprint.Exact state (.done tip w time)) :
    CertificateRecord.Valid (CertificateRecord.fork state tip .root 0 (.done w time) (.cell slot)).1
      (CertificateRecord.forkShape tip state.next .root 0 (.done w time) (.cell slot)) ∧
    CertificateFootprint.Exact (CertificateRecord.fork state tip .root 0 (.done w time) (.cell slot)).1
      (CertificateRecord.forkShape tip state.next .root 0 (.done w time) (.cell slot)) ∧
    (CertificateRecord.fork state tip .root 0 (.done w time) (.cell slot)).2 = 7 := by
  have hold : state.heap tip = some ⟨0,0,.done w time⟩ := hv.stored
  have ht : tip < state.next := hv.bounded tip (List.mem_singleton_self _)
  have htn : tip ≠ state.next := by omega
  have htn' : tip ≠ state.next+1 := by omega
  have hnt : state.next ≠ tip := Ne.symm htn
  have hn' : state.next+1 ≠ tip := Ne.symm htn'
  have hsucc : state.next ≠ state.next+1 := by omega
  let made := CertificateRecord.fork state tip .root 0 (.done w time) (.cell slot)
  let shape := CertificateRecord.forkShape tip state.next .root 0 (.done w time) (.cell slot)
  change CertificateRecord.Valid made.1 shape ∧ CertificateFootprint.Exact made.1 shape ∧ made.2 = 7
  have hn : made.1.next = state.next+2 := by simp only [made,CertificateRecord.fork,hold]
  refine ⟨⟨?_,?_,hv.positive,?_,?_,?_⟩,?_,?_⟩
  · simp [made,shape,CertificateRecord.fork,hold,CertificateRecord.forkShape,
      CertificateRecord.childShape,CertificateRecord.childData,Rep,root,write,
      hnt,hn']
  · change [tip,state.next,state.next+1].Nodup
    simp [htn,htn']
  · exact ⟨ht,by change tip < state.next+1; omega,True.intro,True.intro⟩
  · intro i hi
    rw [hn]
    simp only [shape,CertificateRecord.forkShape,CertificateRecord.childShape,handles,
      List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  · intro i hi
    have hh : state.next+2 ≤ i := by simpa only [hn] using hi
    rw [CertificateRecord.fork_frame state tip .root 0 (.done w time) (.cell slot) i (by omega) (by omega) (by omega)]
    exact hv.allocated i (by omega)
  · intro i
    rw [CertificateFootprint.fork_present state tip .root 0 (.done w time) (.cell slot) _ hold,he i]
    simp only [shape,CertificateRecord.forkShape,CertificateRecord.childShape,handles,
      List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    grind
  · simp only [made,CertificateRecord.fork,hold]

theorem root_correct (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (cells : Nat → List α) (order : List Nat) (tip : Nat) (w : α) (time : Nat) (v : α)
    (hm : LeafMachine.Model state seen h)
    (hb : CertificateMachine.Model state.base cells order (.done tip w time))
    (he : Equiv (.done w time) h) (hd : CertificateLeafMap.Rep state.done (.done tip w time))
    (hfresh : v ∉ vertices h) :
    LeafMachine.Model (atRoot state tip w time v).state seen (PaperRegistrationHistory.register v h) ∧
      Cache (atRoot state tip w time v).state (atRoot state tip w time v).tip ∧
      (atRoot state tip w time v).charge ≤ 64 := by
  have horder : order = [] := by
    cases ho : order with
    | nil => rfl
    | cons c rest => have hh := hb.active c (by simp [ho]); cases hh
  have hcells : ∀ c, cells c = [] := by
    intro c
    by_cases hz : cells c = []
    · exact hz
    · have hh := (hb.partition.live c).mp hz
      rw [horder] at hh
      cases hh
  have ha := owner_absent state seen h v hm hfresh
  have hpart := PaperRegistrationPartition.append_correct state.base.partition cells order state.base.nextSlot v hb.partition ha hb.positive
  have hmade := root_fork state.base.certificate tip state.base.nextSlot w time hb.certificate hb.footprint
  let slot := state.base.nextSlot
  let next := state.base.certificate.next
  let newCells := IndexedOwners.appendMembers cells slot v
  let shape := CertificateRecord.forkShape tip next .root 0 (.done w time) (.cell slot)
  have hnewCells : newCells slot = [v] := by simp only [newCells,IndexedOwners.appendMembers,ite_true,hcells,List.nil_append]
  have hpartModel : IndexedRefinement.Valid (atRoot state tip w time v).state.base.partition newCells [slot] := by
    simpa only [atRoot,PaperRegistrationPartition.orderAfter,hcells,horder,ite_true,List.nil_append] using hpart.1
  have hcellNone : ∀ c, state.base.cellNode c = none := by
    intro c
    cases hh : state.base.cellNode c with
    | none => rfl
    | some i => have hz := (hb.cellMap c i).mp hh; cases hz
  have hdoneNone : ∀ u, u ≠ w → state.done u = none := by
    intro u hu
    cases hh : state.done u with
    | none => rfl
    | some i =>
      have hz := (hd u i).mp hh
      have heq : (u,i) = (w,tip) := List.mem_singleton.mp hz
      exact False.elim (hu (congrArg Prod.fst heq))
  have hvw : v ≠ w := by
    intro hh
    apply hfresh
    exact he.vertices.mem_iff.mp (by simp [vertices,hh])
  have hbase : CertificateMachine.Model (atRoot state tip w time v).state.base newCells [slot] shape := by
    refine ⟨hpartModel,hmade.1,hmade.2.1,?_,?_,?_,?_,?_,?_⟩
    · intro c i
      simp [atRoot,CertificateCellMap.put,hcellNone,shape,CertificateRecord.forkShape,
        CertificateRecord.childShape,CertificateCellMap.rows,slot,next,eq_comm]
    · simp [shape,CertificateRecord.forkShape,CertificateRecord.childShape,slots]
    · simp [shape,CertificateRecord.forkShape,CertificateRecord.childShape,interpret,vertices,hnewCells,Ne.symm hvw]
    · change 0 < slot+1
      omega
    · intro c hc
      have heq : c = slot := by simpa only [shape,CertificateRecord.forkShape,
        CertificateRecord.childShape,slots,List.nil_append,List.mem_singleton] using hc
      change c < slot+1
      omega
    · intro c hc
      simpa only [shape,CertificateRecord.forkShape,CertificateRecord.childShape,slots,List.nil_append] using hc
  have hdone : CertificateLeafMap.Rep (atRoot state tip w time v).state.done shape := by
    intro u i
    by_cases hu : u = w
    · subst u
      simp [atRoot,CertificateLeafMap.put,shape,CertificateRecord.forkShape,
        CertificateRecord.childShape,CertificateLeafMap.rows,next,eq_comm]
    · simp [atRoot,CertificateLeafMap.put,hu,Ne.symm hu,hdoneNone u hu,shape,CertificateRecord.forkShape,
        CertificateRecord.childShape,CertificateLeafMap.rows,eq_comm]
  have hhistory : Equiv (interpret newCells shape) (PaperRegistrationHistory.register v h) := by
    have hh := register_equiv v he
    simpa only [shape,CertificateRecord.forkShape,CertificateRecord.childShape,interpret,
      hnewCells,PaperRegistrationHistory.register] using hh
  have hQ : [slot].map newCells = fringe (interpret newCells shape) := by
    simp [shape,CertificateRecord.forkShape,CertificateRecord.childShape,interpret,hnewCells,fringe]
  obtain ⟨_,_,_,_,hseen,_,_⟩ := hm.1
  refine ⟨leaf_model (atRoot state tip w time v).state seen _ newCells [slot] shape hbase hQ hseen hdone hhistory,
    ⟨shape,hmade.1,hmade.2.1,?point⟩,?_⟩
  case point => exact .cell (.right tip .root 0 _ _ (.cell (next+1) slot)) hb.positive
  change (PaperRegistrationPartition.append state.base.partition slot v).2+
    (CertificateRecord.fork state.base.certificate tip .root 0 (.done w time) (.cell slot)).2+8 ≤ 64
  have hpcost : (PaperRegistrationPartition.append state.base.partition slot v).2 ≤ 15 := hpart.2
  have hnCost : (CertificateRecord.fork state.base.certificate tip .root 0 (.done w time) (.cell slot)).2 = 7 := hmade.2.2
  rw [hnCost]
  omega

theorem register_correct (state : LeafMachine.State α) (seen : List α) (h : Tree α) (tip : Nat) (v : α)
    (hm : LeafMachine.Model state seen h) (hcache : Cache state tip) (hfresh : v ∉ vertices h) :
    LeafMachine.Model (register state tip v).state seen (PaperRegistrationHistory.register v h) ∧
      Cache (register state tip v).state (register state tip v).tip ∧ (register state tip v).charge ≤ 64 := by
  obtain ⟨cells,order,shape,hbase,he,hd⟩ := hm.2
  obtain ⟨cached,hvalid,hexact,htip⟩ := hcache
  have hid := CertificateIdentity.valid_exact_unique state.base.certificate cached shape hvalid hbase.certificate hexact
  subst cached
  cases htip with
  | cell ht hp =>
    obtain ⟨parent,born,hread⟩ := read_cell state.base.certificate.heap shape 0 0 tip _ hbase.certificate.stored ht
    simpa only [register,hread,atCell] using cell_correct state seen h cells order shape tip _ v hm hbase he hd ht hp hfresh
  | done _ w time =>
    have hread : state.base.certificate.heap tip = some ⟨0,0,.done w time⟩ := hbase.certificate.stored
    simpa only [register,hread] using root_correct state seen h cells order tip w time v hm hbase he hd hfresh

structure State (α : Type) where
  base : PaperLexCore.State α
  tip : Nat

def Model (E : α → α → Bool) (r : α) (V order : List α) (state : State α) : Prop :=
  PaperLexCore.Model E r V order state.base ∧ Cache state.base.base.base.core.machine state.tip

def grow (state : State α) (v : α) : State α × Nat :=
  let changed := register state.base.base.base.core.machine state.tip v
  let oldCore := state.base.base.base.core
  let core := { oldCore with machine := changed.state,registered := oldCore.registered+1 }
  (⟨{ state.base with base := { state.base.base with base := { state.base.base.base with core := core } } },changed.tip⟩,
    changed.charge+5)

theorem grow_correct (E : α → α → Bool) (r : α) (V order : List α) (state : State α) (v : α)
    (hm : Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (hfresh : v ∉ V) :
    Model E r (V ++ [v]) order (grow state v).1 ∧ (grow state v).2 ≤ 69 := by
  let oldMachine := state.base.base.base.core.machine
  let oldHistory := run E 1 order (Size.initial r V)
  have hold := hm.1.core.core.core.core
  have hnot : v ∉ vertices oldHistory := by
    intro hv
    have hinit := (run_vertices E 1 order (Size.initial r V)).mem_iff.mp hv
    exact hfresh ((Size.initial_vertices r V hr).mem_iff.mp hinit)
  have hg := canonical_registration E r v V order hr hn hc hfresh hold.rooted
  have hchanged := register_correct oldMachine order oldHistory state.tip v hold.machine hm.2 hnot
  have hmachine : LeafMachine.Model (register oldMachine state.tip v).state order
      (run E 1 order (Size.initial r (V ++ [v]))) := by
    rw [← hg.2.1]
    exact hchanged.1
  have horder : OrderCore.Model E r (V ++ [v]) order (grow state v).1.base.base.base.core := by
    refine ⟨hg.1,hmachine,hold.globalOrder,?_⟩
    change state.base.base.base.core.registered+1 = (V ++ [v]).length
    have hreg : state.base.base.base.core.registered = V.length := hold.registered
    rw [hreg,List.length_append,List.length_singleton]
  have hrank : RankCore.Model E r (V ++ [v]) order (grow state v).1.base.base.base :=
    ⟨horder,hm.1.core.core.core.rank⟩
  have haux : AuxCore.Model E r (V ++ [v]) order (CircularCore.project r (grow state v).1.base.base) :=
    ⟨hrank,hm.1.core.core.values⟩
  have hfull : PaperLexCore.Model E r (V ++ [v]) order (grow state v).1.base :=
    ⟨⟨haux,hm.1.core.tree⟩,hm.1.bounds⟩
  refine ⟨⟨hfull,hchanged.2.1⟩,?_⟩
  change (register oldMachine state.tip v).charge+5 ≤ 69
  omega

end DynamicLexBFS.PaperStoredRegistration
