module
public import PaperFirstHitSuffixSource
public import PaperFirstHitSuffixState

@[expose] public section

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
