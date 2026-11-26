module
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
