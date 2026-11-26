module
public import PaperFirstHitFinish
public import PaperFirstHitRowWord

@[expose] public section


namespace DynamicLexBFS.PaperFirstHitSuffixSource
open Completion ActualDistances IndexedCost

structure Logical where
  tree : CircularTree.State Nat
  marked : Nat → Bool
  hit : Nat → Bool

def neighbors (graph : CircularIndex.State Nat Nat) (p : Nat) := (PaperGraphRead.row graph p).value
def degree (graph : CircularIndex.State Nat Nat) (p : Nat) := (neighbors graph p).length
def volume (graph : CircularIndex.State Nat Nat) (xs : List Nat) := mass (degree graph) xs+xs.length
def budget (graph : CircularIndex.State Nat Nat) (xs : List Nat) := 48*volume graph xs

def fields (r : Nat) (state : Logical) := CircularFirstHit.project r ⟨state.tree,state.hit⟩
def project (position : PositionStore.Store Nat) (T : Nat) (state : Logical) : CircularFirstHitResume.State Nat :=
  ⟨⟨state.tree,state.hit⟩,PaperPrefixView.view position T state.marked⟩

def step (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat) (p : Nat) (state : Logical) : Logical :=
  let marked := IndexedReach.mark state.marked p
  let out := PaperFirstHitRowSource.row r position T marked state.hit p (neighbors graph p) state.tree
  ⟨out.tree,marked,out.hit⟩

def nextReference (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (p : Nat) (state : Logical) (reference : VirtualTree.State Nat) :=
  (PaperFirstHitRowSource.referenceRow r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) reference).tree

def run (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat) : List Nat → Logical → Logical
  | [],state => state
  | p::ps,state => run r position T graph ps (step r position T graph p state)

structure Ready (E : Nat → Nat → Bool) (r : Nat) (V pre suffix : List Nat) (d : Nat → Nat)
    (position : PositionStore.Store Nat) (T : Nat) (state : Logical) (reference : VirtualTree.State Nat) : Prop where
  rooted : RootedOrder E r V (pre++suffix)
  shortest : ShortestOn E r (pre++suffix) d
  root : r∈pre
  seen : IndexedReach.Seen (PaperPrefixView.view position T state.marked) pre
  marked : FirstHitStore.Marked (fields r state)
  view : FirstHitStore.view position T (fields r state)=ParentState.first E r pre
  levels : SettledLevels.Ready r (FirstHitStore.view position T (fields r state)) (fields r state).fields d
  related : CircularTree.Related r state.tree reference
  valid : VirtualTree.Model r reference

theorem mark_view (position : PositionStore.Store Nat) (T : Nat) (marked : Nat → Bool) (p : Nat) :
    PaperPrefixView.view position T (IndexedReach.mark marked p)=IndexedReach.mark (PaperPrefixView.view position T marked) p :=
  (PaperPrefixView.mark_spec position T marked p).1

theorem row_edges (graph : CircularIndex.State Nat Nat) (E : Nat → Nat → Bool) (hg : PaperGraphIndex.Rows graph E) :
    ∀ p v,v∈neighbors graph p ↔ E p v=true := by
  obtain ⟨rows,hm,he⟩ := hg
  intro p v
  have hr := (PaperGraphRead.row_correct_bound graph rows hm p).1
  rw [neighbors,hr]
  exact he p v

theorem popped (E : Nat → Nat → Bool) (r p : Nat) (V pre ps : List Nat) (d : Nat → Nat)
    (position : PositionStore.Store Nat) (T : Nat) (state : Logical) (reference : VirtualTree.State Nat)
    (h : Ready E r V pre (p::ps) d position T state reference) :
    p≠r ∧ state.tree.level p=some (d p) ∧ reference.present p=true ∧
      IndexedReach.Seen (PaperPrefixView.view position T (IndexedReach.mark state.marked p)) (pre++[p]) := by
  have hpr : p≠r := by
    intro he;subst p
    exact (List.nodup_append.mp h.rooted.2.1).2.2 r h.root r List.mem_cons_self rfl
  have hl := FirstHitGraph.popped_level E r p V pre ps d position T (fields r state) h.rooted h.shortest h.view h.levels
  have level : state.tree.level p=some (d p) := hl
  have refLevel : reference.level p=some (d p) := (congrFun h.related.level p).symm.trans level
  have seen := IndexedReach.mark_seen (PaperPrefixView.view position T state.marked) pre p h.seen
  rw [←mark_view] at seen
  exact ⟨hpr,level,(h.valid.level_present p).mp ⟨d p,refLevel⟩,seen⟩

theorem advance (E : Nat → Nat → Bool) (r p : Nat) (V pre ps : List Nat) (d : Nat → Nat)
    (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (state : Logical) (reference : VirtualTree.State Nat)
    (hr : r∈V) (hn : V.Nodup) (hg : PaperGraphIndex.Rows graph E)
    (hcut : PrefixVisited.prefixFlag position T r=true)
    (h : Ready E r V pre (p::ps) d position T state reference) :
    Ready E r V (pre++[p]) ps d position T (step r position T graph p state)
      (nextReference r position T graph p state reference) := by
  let marked := IndexedReach.mark state.marked p
  let out := PaperFirstHitRowSource.row r position T marked state.hit p (neighbors graph p) state.tree
  let ref := PaperFirstHitRowSource.referenceRow r position T marked state.hit p (neighbors graph p) reference
  have hp := popped E r p V pre ps d position T state reference h
  have hroot : r∈pre++[p] := List.mem_append_left _ h.root
  have hpSeen : PaperPrefixView.view position T marked p=true := (hp.2.2.2 p).mpr (by simp)
  have rc := PaperFirstHitRowSource.row_correct r position T marked state.hit p (neighbors graph p) state.tree reference
    h.related h.valid hpSeen hp.1 hcut hp.2.2.1
  have hc := FirstHitRow.correct_cost E r p V pre ps (neighbors graph p) d position T (PaperPrefixView.view position T marked)
    (fields r state) hr hn h.rooted h.shortest hroot hp.2.2.2 h.marked h.view h.levels (row_edges graph E hg p)
  have oldProject : CircularFirstHit.project r ⟨state.tree,state.hit⟩=VirtualFirstHit.project r ⟨reference,state.hit⟩ :=
    CircularFirstHit.project_eq r ⟨state.tree,state.hit⟩ ⟨reference,state.hit⟩ ⟨h.related,rfl⟩
  have newProject : fields r (step r position T graph p state)=
      (FirstHitRow.run position T (PaperPrefixView.view position T marked) p (neighbors graph p) (fields r state)).1 := by
    change CircularFirstHit.project r out=_
    rw [CircularFirstHit.project_eq r out ref rc.related,rc.fields,←oldProject]
    rfl
  refine ⟨?_,?_,hroot,?_,?_,?_,?_,rc.related.tree,rc.valid⟩
  · simpa only [List.append_assoc,List.singleton_append] using h.rooted
  · simpa only [List.append_assoc,List.singleton_append] using h.shortest
  · exact hp.2.2.2
  · rw [newProject];exact hc.1
  · rw [newProject];exact hc.2.1
  · rw [newProject];exact hc.2.2.1

theorem run_equiv (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (state : Logical) :
    project position T (run r position T graph xs state)=
      (PaperFirstHit.run r position T (neighbors graph) xs (project position T state)).value := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hm := mark_view position T state.marked p
    change project position T (run r position T graph ps (step r position T graph p state))=
      (PaperFirstHit.run r position T (neighbors graph) ps
        ⟨(PaperFirstHit.row r position T (IndexedReach.mark (PaperPrefixView.view position T state.marked) p)
          p (neighbors graph p) ⟨state.tree,state.hit⟩).value,
          IndexedReach.mark (PaperPrefixView.view position T state.marked) p⟩).value
    rw [←hm]
    exact ih (step r position T graph p state)

theorem row_frontier (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p : Nat) (xs : List Nat) (tree : CircularTree.State Nat) :
    (PaperFirstHitRowSource.row r position T marked hit p xs tree).tree.children.nextId≤tree.children.nextId+4*xs.length ∧
      (PaperFirstHitRowSource.row r position T marked hit p xs tree).tree.roots.nextId≤tree.roots.nextId+2*xs.length := by
  induction xs generalizing tree hit with
  | nil => exact ⟨by change tree.children.nextId≤tree.children.nextId+0;omega,
      by change tree.roots.nextId≤tree.roots.nextId+0;omega⟩
  | cons v vs ih =>
    have first := PaperFirstHitRowSource.frontier r position T marked hit p v tree
    have tail := ih (tree:=(PaperFirstHitRowSource.source r position T marked hit p v tree).tree)
      (hit:=(PaperFirstHitRowSource.source r position T marked hit p v tree).hit)
    rw [PaperFirstHitRowSource.row_cons]
    exact ⟨by have h:=first.1;have k:=tail.1;simp only [List.length_cons];omega,
      by have h:=first.2;have k:=tail.2;simp only [List.length_cons];omega⟩

end DynamicLexBFS.PaperFirstHitSuffixSource

private theorem suffixReadAllowance (n : Nat) :
    2097152*(n+1)+128≤4194304*(n+1) := by omega

private theorem suffixRowAllowance (n : Nat) :
    1073741824*(n+1)+128≤2147483648*(n+1) := by omega


namespace DynamicLexBFS.PaperFirstHitSuffixState
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeCallGrowth

structure State where
  replay : PaperFirstHitWordState.State
  graph : PaperLinearDictionary.State
  graphNative : PaperRowWordModel.Native

structure Post {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (graphRecords : List Entry) (gc : Cursor) (out : State) (logicalGraph : CircularIndex.State Nat Nat)
    (tree : CircularTree.State Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat) : Prop where
  replay : PaperFirstHitWordState.Post bits seed records c pc positions out.replay tree marked hit bounds
  graph : PaperLinearDictionary.Model seed out.graph graphRecords
  graph_control : out.graph.cursor=gc
  graph_native : out.graphNative=PaperRowWordModel.native logicalGraph

def withReplay (old : State) (replay : PaperFirstHitWordState.State) : State := ⟨replay,old.graph,old.graphNative⟩

def mark {width : Nat} (bits : Nat) (visit flag : Bool) (p : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let out := PaperFirstHitFlagsWord.mark bits visit flag p seed old.replay
  ⟨withReplay old out.value,PaperVerifierMeter.units out+128,0⟩

theorem mark_correct_mean {width : Nat} (bits : Nat) (visit flag : Bool) (p : Nat)
    (graph : CircularIndex.State Nat Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : p<2^bits) (hroom : Room width records 1) :
    ∃ nextRecords nc,
      Growth records nextRecords 1 ∧
      PaperTreeWordState.Closed bits tree (PaperFirstHitFlagsWord.nextMarked visit flag marked p)
        (PaperFirstHitFlagsWord.nextHit visit flag hit p) bounds ∧
      (∀ seed,Post bits seed nextRecords nc pc positions graphRecords gc (mark bits visit flag p seed (old seed)).value
        graph tree (PaperFirstHitFlagsWord.nextMarked visit flag marked p) (PaperFirstHitFlagsWord.nextHit visit flag hit p) bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (mark bits visit flag p seed (old seed)))≤
        8388608*PaperAffineHash.samples width := by
  have hs := PaperFirstHitFlagsWord.mark_correct_mean bits visit flag p tree marked hit bounds records c pc positions
    (fun seed => (old seed).replay) (fun seed => (hold seed).replay) hc hw hb hp hroom
  obtain ⟨nr,nc,growth,closed,post,mean⟩ := hs
  refine ⟨nr,nc,growth,closed,?_,?_⟩
  · intro seed;exact ⟨post seed,(hold seed).graph,(hold seed).graph_control,(hold seed).graph_native⟩
  · have he : (fun seed => PaperVerifierMeter.units (mark bits visit flag p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (PaperFirstHitFlagsWord.mark bits visit flag p seed (old seed).replay)+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add mean (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide : 4194304+128≤8388608)

def read {width : Nat} (bits p : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result (List Nat×State) :=
  let out := run seed (PaperRowReadWord.program width bits p old.graphNative) old.graph
  ⟨(out.value.1,⟨old.replay,out.value.2,old.graphNative⟩),PaperVerifierMeter.units out+128,0⟩

theorem read_correct_mean {width : Nat} (bits p : Nat)
    (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hm : PaperRowWordModel.Rep bits graphRecords graph) (hc : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+2≤width) (hp : p<2^bits)
    (hroom : graphRecords.length+2<2^(width-2)) :
    ∃ ngc,
      (∀ seed,Post bits seed records c pc positions graphRecords ngc (read bits p seed (old seed)).value.2
        graph tree marked hit bounds ∧ (read bits p seed (old seed)).value.1=(PaperGraphRead.row graph p).value) ∧
      (∀ v,v∈(PaperGraphRead.row graph p).value → v<2^bits) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (read bits p seed (old seed)))≤
        4194304*((PaperGraphRead.row graph p).value.length+1)*PaperAffineHash.samples width := by
  let client := PaperRowReadWord.program width bits p (PaperRowWordModel.native graph)
  let spec := meaning client gc graphRecords
  have hs := PaperRowReadWord.correct bits p graphRecords graph rows gc hm hc hg hw hp
  have hd := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).graph) gc graphRecords
    (fun seed => (hold seed).graph) (fun seed => (hold seed).graph_control)
    (by change graphRecords.length+spec.calls<2^(width-2);rw [hs.calls];exact hroom)
  have execution : ∀ seed,read bits p seed (old seed)=
      ⟨((run seed client (old seed).graph).value.1,⟨(old seed).replay,(run seed client (old seed).graph).value.2,(old seed).graphNative⟩),
        PaperVerifierMeter.units (run seed client (old seed).graph)+128,0⟩ := by
    intro seed;unfold read;rw [(hold seed).graph_native]
  refine ⟨spec.cursor,?_,?_,?_⟩
  · intro seed
    have dict := (hd.1 seed).1
    rw [hs.records] at dict
    rw [execution seed]
    exact ⟨⟨(hold seed).replay,dict,(hd.1 seed).2.2,(hold seed).graph_native⟩,(hd.1 seed).2.1.trans hs.answer⟩
  · simpa only [hs.answer] using hs.values
  · have he : (fun seed => PaperVerifierMeter.units (read bits p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed client (old seed).graph)+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    have hb : spec.words+262144*(spec.calls+1)≤2097152*((PaperGraphRead.row graph p).value.length+1) := by
      have h1 : spec.words≤1048576*((PaperGraphRead.row graph p).value.length+1) := hs.words
      have h2 : spec.calls=2 := hs.calls
      rw [h2];omega
    have mean := Nat.le_trans hd.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add mean (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width)
      (suffixReadAllowance (PaperGraphRead.row graph p).value.length)

def row {width : Nat} (bits r T p : Nat) (xs : List Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let out := PaperFirstHitRowWord.row bits r T p xs seed old.replay
  ⟨withReplay old out.value,PaperVerifierMeter.units out+128,0⟩

theorem row_correct_mean {width : Nat} (bits r T p : Nat) (xs : List Nat)
    (graph : CircularIndex.State Nat Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position) (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hseen : PaperPrefixView.view position T marked p=true) (hpr : p≠r)
    (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (ht : T<2^width)
    (hx : ∀ v,v∈xs → v<2^bits)
    (hnextChild : tree.children.nextId+4*xs.length<2^bits) (hnextRoot : tree.roots.nextId+2*xs.length<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records (40*xs.length+1))
    (proom : positions.length+1<2^(width-2)) :
    let changed := PaperFirstHitRowSource.row r position T marked hit p xs tree
    ∃ nr nc npc,
      Growth records nr (40*xs.length) ∧ PaperTreeWordState.Closed bits changed.tree marked changed.hit bounds ∧
      PaperFirstHitRowSource.RowCorrect r position T marked hit p xs tree reference ∧
      changed.tree.level p=tree.level p ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords gc (row bits r T p xs seed (old seed)).value
        graph changed.tree marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (row bits r T p xs seed (old seed)))≤
        2147483648*(xs.length+1)*PaperAffineHash.samples width := by
  have hs := PaperFirstHitRowWord.correct_mean bits r T p xs tree reference position marked hit bounds records c pc positions
    (fun seed => (old seed).replay) (fun seed => (hold seed).replay) hm hc hr htree hseen hpr hcut hactive
    hw hb hroot hp ht hx hnextChild hnextRoot hlevel hroom proom
  obtain ⟨nr,nc,npc,growth,closed,semantic,level,post,mean⟩ := hs
  refine ⟨nr,nc,npc,growth,closed,semantic,level,?_,?_⟩
  · intro seed;exact ⟨post seed,(hold seed).graph,(hold seed).graph_control,(hold seed).graph_native⟩
  · have he : (fun seed => PaperVerifierMeter.units (row bits r T p xs seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (PaperFirstHitRowWord.row bits r T p xs seed (old seed).replay)+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add mean (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixRowAllowance xs.length)

end DynamicLexBFS.PaperFirstHitSuffixState


namespace DynamicLexBFS.PaperFirstHitSuffixFlags
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

attribute [local instance] Classical.propDecidable

def eraseKeys (hit : Nat → Bool) (xs : List Nat) := xs.foldl (fun old v => VirtualTree.writeFlag old v false) hit
def Touched (graph : CircularIndex.State Nat Nat) (xs : List Nat) (v : Nat) : Prop :=
  ∃ p,p∈xs ∧ v∈neighbors graph p

theorem volume_cons (graph : CircularIndex.State Nat Nat) (p : Nat) (ps : List Nat) :
    volume graph (p::ps)=degree graph p+1+volume graph ps := by
  simp only [volume,IndexedCost.mass,List.length_cons];omega

theorem budget_cons (graph : CircularIndex.State Nat Nat) (p : Nat) (ps : List Nat) :
    budget graph (p::ps)=48*(degree graph p+1)+budget graph ps := by
  simp only [budget,volume_cons];omega

theorem eraseKeys_value (hit : Nat → Bool) (xs : List Nat) (v : Nat) :
    eraseKeys hit xs v=if v∈xs then false else hit v := by
  induction xs generalizing hit with
  | nil => simp only [eraseKeys,List.foldl_nil,List.not_mem_nil,ite_false]
  | cons p ps ih =>
    change eraseKeys (VirtualTree.writeFlag hit p false) ps v=_
    rw [ih]
    by_cases ht : v∈ps <;> by_cases hp : v=p <;>
      simp [List.mem_cons,VirtualTree.writeFlag,ht,hp]

theorem step_hit_frame (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p v w : Nat) (tree : CircularTree.State Nat) (hw : w≠v) :
    (PaperFirstHitRowSource.source r position T marked hit p v tree).hit w=hit w := by
  rw [PaperFirstHitRowSource.shape]
  by_cases hs : (PaperPrefixView.view position T marked v || hit v)=true
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs]
    by_cases hf : CircularFirstHit.settled r position T tree v=true
    · rw [ite_eq_left hf];simp only [IndexedReach.mark,ite_eq_right hw]
    · rw [ite_eq_right hf];simp only [IndexedReach.mark,ite_eq_right hw]

theorem row_hit_frame (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (marked hit : Nat → Bool)
    (p : Nat) (xs : List Nat) (tree : CircularTree.State Nat) (v : Nat) (hv : v∉xs) :
    (PaperFirstHitRowSource.row r position T marked hit p xs tree).hit v=hit v := by
  induction xs generalizing tree hit with
  | nil => rfl
  | cons w ws ih =>
    have hn : v≠w ∧ v∉ws := by simpa only [List.mem_cons,not_or] using hv
    rw [PaperFirstHitRowSource.row_cons]
    exact (ih _ _ hn.2).trans (step_hit_frame r position T marked hit p w v tree hn.1)

theorem run_marked_frame (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (state : Logical) (v : Nat) (hv : v∉xs) :
    (PaperFirstHitSuffixSource.run r position T graph xs state).marked v=state.marked v := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hn : v≠p ∧ v∉ps := by simpa only [List.mem_cons,not_or] using hv
    change (PaperFirstHitSuffixSource.run r position T graph ps (step r position T graph p state)).marked v=_
    rw [ih _ hn.2]
    exact ite_eq_right hn.1

theorem run_hit_frame (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (state : Logical) (v : Nat) (hv : ¬Touched graph xs v) :
    (PaperFirstHitSuffixSource.run r position T graph xs state).hit v=state.hit v := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hp : v∉neighbors graph p := fun he => hv ⟨p,List.mem_cons_self,he⟩
    have ht : ¬Touched graph ps v := fun ⟨q,hq,he⟩ => hv ⟨q,List.mem_cons_of_mem _ hq,he⟩
    change (PaperFirstHitSuffixSource.run r position T graph ps (step r position T graph p state)).hit v=_
    rw [ih _ ht]
    exact row_hit_frame r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree v hp

def clearStep (graph : CircularIndex.State Nat Nat) (p : Nat) (state : Logical) : Logical :=
  ⟨state.tree,VirtualTree.writeFlag state.marked p false,eraseKeys state.hit (neighbors graph p)⟩

def clearSource (graph : CircularIndex.State Nat Nat) : List Nat → Logical → Logical
  | [],state => state
  | p::ps,state => clearSource graph ps (clearStep graph p state)

theorem clear_tree (graph : CircularIndex.State Nat Nat) (xs : List Nat) (state : Logical) :
    (clearSource graph xs state).tree=state.tree := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih => exact ih (clearStep graph p state)

theorem clear_marked (graph : CircularIndex.State Nat Nat) (xs : List Nat) (state : Logical) (v : Nat) :
    (clearSource graph xs state).marked v=if v∈xs then false else state.marked v := by
  induction xs generalizing state with
  | nil => simp only [clearSource,List.not_mem_nil,ite_false]
  | cons p ps ih =>
    change (clearSource graph ps (clearStep graph p state)).marked v=_
    rw [ih]
    by_cases ht : v∈ps <;> by_cases hp : v=p <;> simp [clearStep,VirtualTree.writeFlag,List.mem_cons,ht,hp]

theorem clear_hit (graph : CircularIndex.State Nat Nat) (xs : List Nat) (state : Logical) (v : Nat) :
    (clearSource graph xs state).hit v=if Touched graph xs v then false else state.hit v := by
  induction xs generalizing state with
  | nil => simp [clearSource,Touched]
  | cons p ps ih =>
    change (clearSource graph ps (clearStep graph p state)).hit v=_
    rw [ih]
    have iff : Touched graph (p::ps) v ↔ v∈neighbors graph p ∨ Touched graph ps v := by
      constructor
      · rintro ⟨q,hq,he⟩
        rcases List.mem_cons.mp hq with hq | hq
        · subst q;exact Or.inl he
        · exact Or.inr ⟨q,hq,he⟩
      · rintro (he | ⟨q,hq,he⟩)
        · exact ⟨p,List.mem_cons_self,he⟩
        · exact ⟨q,List.mem_cons_of_mem _ hq,he⟩
    by_cases ht : Touched graph ps v <;> by_cases hp : v∈neighbors graph p <;>
      simp [clearStep,eraseKeys_value,iff,ht,hp]

theorem fresh_flags (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (tree : CircularTree.State Nat) :
    let out := clearSource graph xs (PaperFirstHitSuffixSource.run r position T graph xs ⟨tree,fun _ => false,fun _ => false⟩)
    out.marked=(fun _ => false) ∧ out.hit=(fun _ => false) := by
  constructor
  · funext v;rw [clear_marked]
    by_cases hv : v∈xs
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv];exact run_marked_frame r position T graph xs _ v hv
  · funext v;rw [clear_hit]
    by_cases hv : Touched graph xs v
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv];exact run_hit_frame r position T graph xs _ v hv

def clearFlags {width : Nat} (bits : Nat) : List Nat → PaperAffineHash.Seed width → State → PaperVerifierMeter.Result State
  | [],_,old => ⟨old,64,0⟩
  | v::vs,seed,old =>
    let next := PaperFirstHitSuffixState.mark bits false false v seed old
    let rest := clearFlags bits vs seed next.value
    ⟨rest.value,PaperVerifierMeter.units next+PaperVerifierMeter.units rest+64,0⟩

theorem clearFlags_correct_mean {width : Nat} (bits : Nat) (xs : List Nat)
    (graph : CircularIndex.State Nat Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hx : ∀ v,v∈xs → v<2^bits) (hroom : Room width records (xs.length+1)) :
    ∃ nr nc,
      Growth records nr xs.length ∧ PaperTreeWordState.Closed bits tree marked (eraseKeys hit xs) bounds ∧
      (∀ seed,Post bits seed nr nc pc positions graphRecords gc (clearFlags bits xs seed (old seed)).value
        graph tree marked (eraseKeys hit xs) bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (clearFlags bits xs seed (old seed)))≤
        16777216*(xs.length+1)*PaperAffineHash.samples width := by
  induction xs generalizing hit records c old with
  | nil =>
    refine ⟨records,c,⟨by change records.children.length≤records.children.length+0;omega,
      by change records.roots.length≤records.roots.length+0;omega,
      by change records.scalar.length≤records.scalar.length+0;omega⟩,hc,hold,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤16777216*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.mul_le_mul_right _ (by decide : 64≤16777216)
  | cons v vs ih =>
    have hm := PaperFirstHitSuffixState.mark_correct_mean bits false false v graph tree marked hit bounds records c pc positions graphRecords gc old
      hold hc hw hb (hx v List.mem_cons_self) (room_mono records (by simp only [List.length_cons];omega) hroom)
    obtain ⟨r1,c1,g1,closed1,post1,mean1⟩ := hm
    let a := fun seed => PaperFirstHitSuffixState.mark bits false false v seed (old seed)
    let old1 := fun seed => (a seed).value
    let nextHit := VirtualTree.writeFlag hit v false
    have room1 : Room width r1 (vs.length+1) := room_after records r1 g1
      (room_mono records (by simp only [List.length_cons];omega) hroom)
    have tail := ih (hit:=nextHit) (records:=r1) (c:=c1) (old:=old1) (hold:=post1) (hc:=closed1)
      (hx:=fun p hp => hx p (List.mem_cons_of_mem _ hp)) (hroom:=room1)
    obtain ⟨nr,nc,gt,closedT,postT,meanT⟩ := tail
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,⟨by have h:=growth.children;simp only [List.length_cons];omega,
      by have h:=growth.roots;simp only [List.length_cons];omega,
      by have h:=growth.scalar;simp only [List.length_cons];omega⟩,closedT,postT,?_⟩
    have he : (fun seed => PaperVerifierMeter.units (clearFlags bits (v::vs) seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (clearFlags bits vs seed (old1 seed))+64) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by simp only [List.length_cons];omega)

end DynamicLexBFS.PaperFirstHitSuffixFlags


/-! D2 / S04.expectation, necessary for LEX:thm:complexity and
LEX:complexity:probability. Compose existing executed dictionary clients for
the complete stored suffix and its second-pass scratch reset. No new table
encoding is introduced. Lists, record sets and counters in proofs are ghosts. -/
namespace DynamicLexBFS.PaperSuffixMeanProgram
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperVerifierMeter

def step {width : Nat} (bits r T p : Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let marked := mark bits true true p seed old
  let adjacent := read bits p seed marked.value
  let changed := row bits r T p adjacent.value.1 seed adjacent.value.2
  ⟨changed.value,units marked+units adjacent+units changed+128,0⟩

def run {width : Nat} (bits r T : Nat) : List Nat → PaperAffineHash.Seed width → State → Result State
  | [],_,old => ⟨old,64,0⟩
  | p::ps,seed,old =>
    let first := step bits r T p seed old
    let rest := run bits r T ps seed first.value
    ⟨rest.value,units first+units rest+128,0⟩

def clearStep {width : Nat} (bits p : Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let marked := mark bits true false p seed old
  let adjacent := read bits p seed marked.value
  let changed := PaperFirstHitSuffixFlags.clearFlags bits adjacent.value.1 seed adjacent.value.2
  ⟨changed.value,units marked+units adjacent+units changed+128,0⟩

def clear {width : Nat} (bits : Nat) : List Nat → PaperAffineHash.Seed width → State → Result State
  | [],_,old => ⟨old,64,0⟩
  | p::ps,seed,old =>
    let first := clearStep bits p seed old
    let rest := clear bits ps seed first.value
    ⟨rest.value,units first+units rest+128,0⟩

def finish {width : Nat} (bits r T : Nat) (xs : List Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let first := run bits r T xs seed old
  let reset := clear bits xs seed first.value
  ⟨reset.value,units first+units reset+128,0⟩

def toPass (state : Logical) : PaperFirstHitPass.State Nat := ⟨⟨state.tree,state.hit⟩,state.marked⟩

theorem source_pass (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (state : Logical) :
    toPass (PaperFirstHitSuffixSource.run r position T graph xs state)=
      (PaperFirstHitPass.run r position T graph xs (toPass state)).value := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    let marked := IndexedReach.mark state.marked p
    let first := PaperFirstHitPass.row r position T p (neighbors graph p) ⟨⟨state.tree,state.hit⟩,marked⟩
    have hr := PaperFirstHitPass.row_correct r position T p (neighbors graph p) ⟨⟨state.tree,state.hit⟩,marked⟩
    have hmark : first.value.marked=marked := hr.2.1
    have he : toPass (PaperFirstHitSuffixSource.step r position T graph p state)=first.value := by
      change ⟨(PaperFirstHit.row r position T (PaperPrefixView.view position T marked) p
        (neighbors graph p) ⟨state.tree,state.hit⟩).value,marked⟩=first.value
      rw [←hr.1]
      change (⟨first.value.fields,marked⟩ : PaperFirstHitPass.State Nat)=first.value
      rw [←hmark]
    change toPass (PaperFirstHitSuffixSource.run r position T graph ps
      (PaperFirstHitSuffixSource.step r position T graph p state))=_
    rw [ih,he]
    rfl

theorem source_clear (graph : CircularIndex.State Nat Nat) (xs : List Nat) (state : Logical) :
    toPass (PaperFirstHitSuffixFlags.clearSource graph xs state)=
      (PaperFirstHitReset.run graph xs (toPass state)).value := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hc : (PaperFirstHitReset.clearKeys (neighbors graph p) state.hit).value=
        PaperFirstHitSuffixFlags.eraseKeys state.hit (neighbors graph p) := by
      funext v
      rw [PaperFirstHitReset.clearKeys_value,PaperFirstHitSuffixFlags.eraseKeys_value]
    change toPass (PaperFirstHitSuffixFlags.clearSource graph ps
      (PaperFirstHitSuffixFlags.clearStep graph p state))=_
    rw [ih]
    dsimp only [neighbors] at hc
    simp only [PaperFirstHitReset.run,toPass,PaperFirstHitSuffixFlags.clearStep,neighbors]
    rw [hc]

theorem source_finish (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (tree : CircularTree.State Nat) :
    toPass (PaperFirstHitSuffixFlags.clearSource graph xs
      (PaperFirstHitSuffixSource.run r position T graph xs ⟨tree,fun _ => false,fun _ => false⟩))=
      (PaperFirstHitFinish.run r position T graph xs tree).value := by
  rw [source_clear,source_pass]
  rfl

end DynamicLexBFS.PaperSuffixMeanProgram

private theorem suffixStepAllowance (n : Nat) :
    8388608+4194304*(n+1)+2147483648*(n+1)+128≤4294967296*(n+1) := by omega


namespace DynamicLexBFS.PaperSuffixStepMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem correct_mean {width : Nat} (bits r T p : Nat) (graph : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position) (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hpr : p≠r) (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (ht : T<2^width)
    (hnextChild : tree.children.nextId+4*degree graph p<2^bits)
    (hnextRoot : tree.roots.nextId+2*degree graph p<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits)
    (hroom : Room width records (48*(degree graph p+1)))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixSource.step r position T graph p ⟨tree,marked,hit⟩
    ∃ nr nc npc ngc,
      Growth records nr (48*(degree graph p+1)) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.step bits r T p seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.step bits r T p seed (old seed)))≤
        4294967296*(degree graph p+1)*PaperAffineHash.samples width := by
  have hm1 := mark_correct_mean bits true true p graph tree marked hit bounds records c pc positions graphRecords gc old
    hold hc hw hb hp (room_mono records (by omega) hroom)
  obtain ⟨r1,c1,g1,closed1,post1,mean1⟩ := hm1
  let a := fun seed => mark bits true true p seed (old seed)
  let old1 := fun seed => (a seed).value
  have hr1 := read_correct_mean bits p graph rows tree (IndexedReach.mark marked p) hit bounds
    r1 c1 pc positions graphRecords gc old1 post1 hgraph hclosed hg (by omega) hp groom
  obtain ⟨gc1,read1,values,mean2⟩ := hr1
  let b := fun seed => read bits p seed (old1 seed)
  let old2 := fun seed => (b seed).value.2
  have post2 := fun seed => (read1 seed).1
  have room2 : Room width r1 (40*degree graph p+1) := room_after records r1 g1
    (room_mono records (by omega) hroom)
  have hseen : PaperPrefixView.view position T (IndexedReach.mark marked p) p=true := by
    simp [PaperPrefixView.view,IndexedReach.mark]
  have hr2 := row_correct_mean bits r T p (neighbors graph p) graph tree reference position
    (IndexedReach.mark marked p) hit bounds r1 c1 pc positions graphRecords gc1 old2 post2 hm closed1 hr htree
    hseen hpr hcut hactive hw hb hroot hp ht values hnextChild hnextRoot hlevel room2 proom
  obtain ⟨nr,nc,npc,g2,closed2,_,_,post3,mean3⟩ := hr2
  have growth := PaperTreeControllerSource.growth_add records r1 nr g1 g2
  have execution : ∀ seed,PaperSuffixMeanProgram.step bits r T p seed (old seed)=
      ⟨(row bits r T p (neighbors graph p) seed (old2 seed)).value,
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (row bits r T p (neighbors graph p) seed (old2 seed))+128,0⟩ := by
    intro seed
    simp only [PaperSuffixMeanProgram.step,a,b,old1,old2,(read1 seed).2]
    rfl
  refine ⟨nr,nc,npc,gc1,⟨by have h:=growth.children;dsimp only [degree];omega,
    by have h:=growth.roots;dsimp only [degree];omega,
    by have h:=growth.scalar;dsimp only [degree];omega⟩,closed2,?_,?_⟩
  · intro seed;rw [execution seed];exact post3 seed
  · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.step bits r T p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (row bits r T p (neighbors graph p) seed (old2 seed))+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) mean3) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixStepAllowance (degree graph p))

end DynamicLexBFS.PaperSuffixStepMean

private theorem suffixRunAllowance (d v : Nat) :
    4294967296*(d+1)+8589934592*(v+1)+128≤8589934592*(d+1+v+1) := by omega


namespace DynamicLexBFS.PaperSuffixRunMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem correct_mean {width : Nat} (bits r T : Nat) (E : Nat → Nat → Bool)
    (V pre xs : List Nat) (d : Nat → Nat) (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (state : Logical) (reference : VirtualTree.State Nat) (position : PositionStore.Store Nat) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph state.tree state.marked state.hit bounds)
    (hready : Ready E r V pre xs d position T state reference)
    (hm : PaperPositionWordModel.Rep bits positions position) (hc : PaperTreeWordState.Closed bits state.tree state.marked state.hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hedges : PaperGraphIndex.Rows graph E) (hr : r∈V) (hn : V.Nodup)
    (hcut : PrefixVisited.prefixFlag position T r=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (ht : T<2^width)
    (hx : ∀ p,p∈xs → p<2^bits) (hlevels : ∀ p,p∈xs → d p+1<2^bits)
    (hnextChild : state.tree.children.nextId+4*IndexedCost.mass (degree graph) xs<2^bits)
    (hnextRoot : state.tree.roots.nextId+2*IndexedCost.mass (degree graph) xs<2^bits)
    (hroom : Room width records (budget graph xs+1))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixSource.run r position T graph xs state
    ∃ nr nc npc ngc,
      Growth records nr (budget graph xs) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∃ ref,Ready E r V (pre++xs) [] d position T changed ref) ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.run bits r T xs seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.run bits r T xs seed (old seed)))≤
        8589934592*(volume graph xs+1)*PaperAffineHash.samples width := by
  induction xs generalizing pre state reference records c pc gc old with
  | nil =>
    refine ⟨records,c,pc,gc,⟨by change records.children.length≤records.children.length+0;omega,
      by change records.roots.length≤records.roots.length+0;omega,
      by change records.scalar.length≤records.scalar.length+0;omega⟩,hc,?_,hold,?_⟩
    · exact ⟨reference,by simpa only [List.append_nil] using hready⟩
    · change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤8589934592*PaperAffineHash.samples width
      rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
      exact Nat.mul_le_mul_right _ (by decide : 64≤8589934592)
  | cons p ps ih =>
    have popped := PaperFirstHitSuffixSource.popped E r p V pre ps d position T state reference hready
    have hlevel : (state.tree.level p).getD 0+1<2^bits := by rw [popped.2.1];exact hlevels p List.mem_cons_self
    have first := PaperSuffixStepMean.correct_mean bits r T p graph rows state.tree reference position state.marked state.hit bounds
      records c pc positions graphRecords gc old hold hm hc hgraph hclosed hg hready.related hready.valid
      popped.1 hcut popped.2.2.1 hw hb hroot (hx p List.mem_cons_self) ht
      (by have h:=hnextChild;simp only [IndexedCost.mass] at h;omega)
      (by have h:=hnextRoot;simp only [IndexedCost.mass] at h;omega) hlevel
      (room_mono records (by rw [PaperFirstHitSuffixFlags.budget_cons];omega) hroom) proom groom
    obtain ⟨r1,c1,pc1,gc1,g1,closed1,post1,mean1⟩ := first
    let next := PaperFirstHitSuffixSource.step r position T graph p state
    let ref1 := nextReference r position T graph p state reference
    let a := fun seed => PaperSuffixMeanProgram.step bits r T p seed (old seed)
    let old1 := fun seed => (a seed).value
    have ready1 := advance E r p V pre ps d position T graph state reference hr hn hedges hcut hready
    have room1 : Room width r1 (budget graph ps+1) := room_after records r1 g1
      (by simpa only [PaperFirstHitSuffixFlags.budget_cons,Nat.add_assoc] using hroom)
    have frontier := row_frontier r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree
    have child1 : next.tree.children.nextId+4*IndexedCost.mass (degree graph) ps<2^bits := by
      have h:=frontier.1;have k:=hnextChild;simp only [IndexedCost.mass] at k
      change (PaperFirstHitRowSource.row r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree).tree.children.nextId+_<2^bits
      dsimp only [degree] at k;omega
    have root1 : next.tree.roots.nextId+2*IndexedCost.mass (degree graph) ps<2^bits := by
      have h:=frontier.2;have k:=hnextRoot;simp only [IndexedCost.mass] at k
      change (PaperFirstHitRowSource.row r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree).tree.roots.nextId+_<2^bits
      dsimp only [degree] at k;omega
    have tail := ih (pre:=pre++[p]) (state:=next) (reference:=ref1) (records:=r1) (c:=c1) (pc:=pc1) (gc:=gc1) (old:=old1)
      (hold:=post1) (hready:=ready1) (hc:=closed1)
      (hx:=fun q hq => hx q (List.mem_cons_of_mem _ hq))
      (hlevels:=fun q hq => hlevels q (List.mem_cons_of_mem _ hq))
      (hnextChild:=child1) (hnextRoot:=root1) (hroom:=room1)
    obtain ⟨nr,nc,npc,ngc,gt,closedT,readyT,postT,meanT⟩ := tail
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,npc,ngc,⟨by have h:=growth.children;rw [PaperFirstHitSuffixFlags.budget_cons];omega,
      by have h:=growth.roots;rw [PaperFirstHitSuffixFlags.budget_cons];omega,
      by have h:=growth.scalar;rw [PaperFirstHitSuffixFlags.budget_cons];omega⟩,closedT,?_,postT,?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using readyT
    · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.run bits r T (p::ps) seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (PaperSuffixMeanProgram.run bits r T ps seed (old1 seed))+128) := by
        funext seed;exact Nat.add_zero _
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      rw [PaperFirstHitSuffixFlags.volume_cons]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixRunAllowance (degree graph p) (volume graph ps))

end DynamicLexBFS.PaperSuffixRunMean

private theorem suffixClearStepAllowance (n : Nat) :
    8388608+4194304*(n+1)+16777216*(n+1)+128≤33554432*(n+1) := by omega

private theorem suffixClearRunAllowance (d v : Nat) :
    33554432*(d+1)+67108864*(v+1)+128≤67108864*(d+1+v+1) := by omega


namespace DynamicLexBFS.PaperSuffixResetMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem step_correct_mean {width : Nat} (bits p : Nat) (graph : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (state : Logical) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph state.tree state.marked state.hit bounds)
    (hc : PaperTreeWordState.Closed bits state.tree state.marked state.hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : p<2^bits)
    (hroom : Room width records (4*(degree graph p+1))) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixFlags.clearStep graph p state
    ∃ nr nc ngc,
      Growth records nr (4*(degree graph p+1)) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∀ seed,Post bits seed nr nc pc positions graphRecords ngc
        (PaperSuffixMeanProgram.clearStep bits p seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clearStep bits p seed (old seed)))≤
        33554432*(degree graph p+1)*PaperAffineHash.samples width := by
  have hm := mark_correct_mean bits true false p graph state.tree state.marked state.hit bounds records c pc positions graphRecords gc old
    hold hc hw hb hp (room_mono records (by omega) hroom)
  obtain ⟨r1,c1,g1,closed1,post1,mean1⟩ := hm
  let a := fun seed => mark bits true false p seed (old seed)
  let old1 := fun seed => (a seed).value
  have hr := read_correct_mean bits p graph rows state.tree (VirtualTree.writeFlag state.marked p false) state.hit bounds
    r1 c1 pc positions graphRecords gc old1 post1 hgraph hclosed hg (by omega) hp groom
  obtain ⟨gc1,read1,values,mean2⟩ := hr
  let b := fun seed => read bits p seed (old1 seed)
  let old2 := fun seed => (b seed).value.2
  have hc2 := PaperFirstHitSuffixFlags.clearFlags_correct_mean bits (neighbors graph p) graph state.tree
    (VirtualTree.writeFlag state.marked p false) state.hit bounds r1 c1 pc positions graphRecords gc1 old2
    (fun seed => (read1 seed).1) closed1 hw hb values
    (room_after records r1 g1 (room_mono records (by dsimp only [degree];omega) hroom))
  obtain ⟨nr,nc,g2,closed2,post2,mean3⟩ := hc2
  have growth := PaperTreeControllerSource.growth_add records r1 nr g1 g2
  have execution : ∀ seed,PaperSuffixMeanProgram.clearStep bits p seed (old seed)=
      ⟨(PaperFirstHitSuffixFlags.clearFlags bits (neighbors graph p) seed (old2 seed)).value,
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (PaperFirstHitSuffixFlags.clearFlags bits (neighbors graph p) seed (old2 seed))+128,0⟩ := by
    intro seed;simp only [PaperSuffixMeanProgram.clearStep,a,b,old1,old2,(read1 seed).2]
  refine ⟨nr,nc,gc1,⟨by have h:=growth.children;dsimp only [degree];omega,
    by have h:=growth.roots;dsimp only [degree];omega,by have h:=growth.scalar;dsimp only [degree];omega⟩,closed2,?_,?_⟩
  · intro seed;rw [execution seed];exact post2 seed
  · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clearStep bits p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (PaperFirstHitSuffixFlags.clearFlags bits (neighbors graph p) seed (old2 seed))+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) mean3) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixClearStepAllowance (degree graph p))

theorem correct_mean {width : Nat} (bits : Nat) (xs : List Nat) (graph : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (state : Logical) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph state.tree state.marked state.hit bounds)
    (hc : PaperTreeWordState.Closed bits state.tree state.marked state.hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (hx : ∀ p,p∈xs → p<2^bits) (hroom : Room width records (4*volume graph xs+1))
    (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixFlags.clearSource graph xs state
    ∃ nr nc ngc,
      Growth records nr (4*volume graph xs) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∀ seed,Post bits seed nr nc pc positions graphRecords ngc
        (PaperSuffixMeanProgram.clear bits xs seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits xs seed (old seed)))≤
        67108864*(volume graph xs+1)*PaperAffineHash.samples width := by
  induction xs generalizing state records c gc old with
  | nil =>
    refine ⟨records,c,gc,⟨by change records.children.length≤records.children.length+0;omega,
      by change records.roots.length≤records.roots.length+0;omega,
      by change records.scalar.length≤records.scalar.length+0;omega⟩,hc,hold,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤67108864*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.mul_le_mul_right _ (by decide : 64≤67108864)
  | cons p ps ih =>
    have first := step_correct_mean bits p graph rows state bounds records c pc positions graphRecords gc old hold hc hgraph hclosed hg
      hw hb (hx p List.mem_cons_self) (room_mono records (by rw [PaperFirstHitSuffixFlags.volume_cons];omega) hroom) groom
    obtain ⟨r1,c1,gc1,g1,closed1,post1,mean1⟩ := first
    let next := PaperFirstHitSuffixFlags.clearStep graph p state
    let a := fun seed => PaperSuffixMeanProgram.clearStep bits p seed (old seed)
    let old1 := fun seed => (a seed).value
    have room1 : Room width r1 (4*volume graph ps+1) := room_after records r1 g1
      (room_mono records (by rw [PaperFirstHitSuffixFlags.volume_cons];omega) hroom)
    have tail := ih (state:=next) (records:=r1) (c:=c1) (gc:=gc1) (old:=old1) (hold:=post1) (hc:=closed1)
      (hx:=fun q hq => hx q (List.mem_cons_of_mem _ hq)) (hroom:=room1)
    obtain ⟨nr,nc,ngc,gt,closedT,postT,meanT⟩ := tail
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,ngc,⟨by have h:=growth.children;rw [PaperFirstHitSuffixFlags.volume_cons];omega,
      by have h:=growth.roots;rw [PaperFirstHitSuffixFlags.volume_cons];omega,
      by have h:=growth.scalar;rw [PaperFirstHitSuffixFlags.volume_cons];omega⟩,closedT,postT,?_⟩
    have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits (p::ps) seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits ps seed (old1 seed))+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    rw [PaperFirstHitSuffixFlags.volume_cons]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixClearRunAllowance (degree graph p) (volume graph ps))

end DynamicLexBFS.PaperSuffixResetMean

private theorem suffixFinishAllowance (v : Nat) :
    8589934592*(v+1)+67108864*(v+1)+128≤17179869184*(v+1) := by omega


/-! Expected cost of the SAME two-pass suffix used by PaperActiveStored.
Old representation/numeric domains are explicit. Intermediate states, row
replies, rooted/level invariants and request multiplicities are derived.
Global instantiation and the other whole-update clients remain separate. -/
namespace DynamicLexBFS.PaperSuffixFinishMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem correct_mean {width : Nat} (bits r T : Nat) (E : Nat → Nat → Bool)
    (V pre xs : List Nat) (d : Nat → Nat) (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (position : PositionStore.Store Nat) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree (fun _ => false) (fun _ => false) bounds)
    (hready : Ready E r V pre xs d position T ⟨tree,fun _ => false,fun _ => false⟩ reference)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hc : PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hedges : PaperGraphIndex.Rows graph E) (hr : r∈V) (hn : V.Nodup)
    (hcut : PrefixVisited.prefixFlag position T r=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (ht : T<2^width)
    (hx : ∀ p,p∈xs → p<2^bits) (hlevels : ∀ p,p∈xs → d p+1<2^bits)
    (hnextChild : tree.children.nextId+4*IndexedCost.mass (degree graph) xs<2^bits)
    (hnextRoot : tree.roots.nextId+2*IndexedCost.mass (degree graph) xs<2^bits)
    (hroom : Room width records (64*volume graph xs+4))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := (PaperFirstHitFinish.run r position T graph xs tree).value
    ∃ nr nc npc ngc,
      Growth records nr (64*volume graph xs) ∧ PaperTreeWordState.Closed bits changed.fields.tree changed.marked changed.fields.hit bounds ∧
      changed.marked=(fun _ => false) ∧ changed.fields.hit=(fun _ => false) ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.finish bits r T xs seed (old seed)).value graph changed.fields.tree changed.marked changed.fields.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.finish bits r T xs seed (old seed)))≤
        17179869184*(volume graph xs+1)*PaperAffineHash.samples width := by
  have first := PaperSuffixRunMean.correct_mean bits r T E V pre xs d graph rows
    ⟨tree,fun _ => false,fun _ => false⟩ reference position bounds records c pc positions graphRecords gc old hold hready hm hc
    hgraph hclosed hg hedges hr hn hcut hw hb hroot ht hx hlevels hnextChild hnextRoot
    (room_mono records (by simp only [budget];omega) hroom) proom groom
  obtain ⟨r1,c1,pc1,gc1,g1,closed1,_,post1,mean1⟩ := first
  let a := fun seed => PaperSuffixMeanProgram.run bits r T xs seed (old seed)
  let old1 := fun seed => (a seed).value
  let afterPass := PaperFirstHitSuffixSource.run r position T graph xs ⟨tree,fun _ => false,fun _ => false⟩
  have room1 : Room width r1 (4*volume graph xs+1) := room_after records r1 g1
    (room_mono records (by simp only [budget];omega) hroom)
  have second := PaperSuffixResetMean.correct_mean bits xs graph rows afterPass bounds r1 c1 pc1 positions graphRecords gc1 old1
    post1 closed1 hgraph hclosed hg hw hb hx room1 groom
  obtain ⟨nr,nc,ngc,g2,closed2,post2,mean2⟩ := second
  have growth := PaperTreeControllerSource.growth_add records r1 nr g1 g2
  have same := PaperSuffixMeanProgram.source_finish r position T graph xs tree
  have ht := congrArg (fun s : PaperFirstHitPass.State Nat => s.fields.tree) same
  have hm := congrArg (fun s : PaperFirstHitPass.State Nat => s.marked) same
  have hh := congrArg (fun s : PaperFirstHitPass.State Nat => s.fields.hit) same
  have fresh := PaperFirstHitFinish.fresh_flags r position T graph xs tree
  refine ⟨nr,nc,pc1,ngc,⟨by have h:=growth.children;simp only [budget] at h;omega,
    by have h:=growth.roots;simp only [budget] at h;omega,
    by have h:=growth.scalar;simp only [budget] at h;omega⟩,?_,fresh.1,fresh.2,?_,?_⟩
  · rw [←ht,←hm,←hh];exact closed2
  · intro seed
    rw [←ht,←hm,←hh]
    exact post2 seed
  · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.finish bits r T xs seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits xs seed (old1 seed))+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 mean2) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixFinishAllowance (volume graph xs))

end DynamicLexBFS.PaperSuffixFinishMean
