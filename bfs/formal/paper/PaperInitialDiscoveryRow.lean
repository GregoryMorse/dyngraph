module
public import PaperInitialDiscoveryHit

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initializer: execute every outgoing discovery visit, including hits
on already present vertices and self loops. Intermediate dictionaries,
tree validity, pivot presence and word margins follow from the old state.
No ready schedule, next tree, visit budget or total expectation is supplied. -/
namespace DynamicLexBFS.PaperInitialDiscoveryRow
open PaperTreeWordState PaperTreeCallGrowth PaperVerifierMeter

attribute [local irreducible] PaperInitialDiscoveryHit.hit

def run {width : Nat} (bits r p : Nat) : List Nat → PaperAffineHash.Seed width → Tables → Side → Result State
  | [],_,old,side => ⟨⟨old,side⟩,64,0⟩
  | w::rest,seed,old,side =>
    let first := PaperInitialDiscoveryHit.hit bits r p w seed old side
    let tail := run bits r p rest seed first.value.tables first.value.side
    ⟨tail.value,units first+units tail+64,0⟩

theorem frontier (r p : Nat) (neighbors : List Nat) (tree : CircularTree.State Nat) :
    (PaperInitialTree.row r p neighbors tree).value.children.nextId≤tree.children.nextId+4*neighbors.length ∧
      (PaperInitialTree.row r p neighbors tree).value.roots.nextId≤tree.roots.nextId+2*neighbors.length := by
  induction neighbors generalizing tree with
  | nil => exact ⟨by change tree.children.nextId≤tree.children.nextId+4*0;omega,
      by change tree.roots.nextId≤tree.roots.nextId+2*0;omega⟩
  | cons w rest ih =>
    have first:=PaperInitialDiscoveryHit.frontier r p w tree
    have tail:=ih (PaperInitialTree.hit r p w tree).value
    change (PaperInitialTree.row r p rest (PaperInitialTree.hit r p w tree).value).value.children.nextId≤_ ∧
      (PaperInitialTree.row r p rest (PaperInitialTree.hit r p w tree).value).value.roots.nextId≤_
    simp only [List.length_cons]
    exact ⟨by omega,by omega⟩

theorem correct_mean {width : Nat} (bits r p : Nat) (neighbors : List Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (related : CircularTree.Related r tree reference) (valid : VirtualTree.Model r reference)
    (real : VirtualDiscovery.Real r reference) (pivot : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits)
    (labels : ∀ w,w∈neighbors → w<2^bits)
    (hnextChild : tree.children.nextId+4*neighbors.length+4<2^bits)
    (hnextRoot : tree.roots.nextId+2*neighbors.length+2<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records (32*neighbors.length)) :
    let changed := (PaperInitialTree.row r p neighbors tree).value
    let nextReference := (VirtualDiscoveryRow.run r p neighbors reference).1
    ∃ nextRecords nextCursors,
      Growth records nextRecords (32*neighbors.length) ∧ Closed bits changed visited done bounds ∧
      CircularTree.Related r changed nextReference ∧ VirtualTree.Model r nextReference ∧
      VirtualDiscovery.Real r nextReference ∧
      (∀ seed,Post bits seed nextRecords nextCursors (run bits r p neighbors seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => units (run bits r p neighbors seed (old seed) (native tree)))≤
        268435456*(neighbors.length+1)*PaperAffineHash.samples width := by
  induction neighbors generalizing tree reference records c old with
  | nil =>
    refine ⟨records,c,⟨by simp,by simp,by simp⟩,hc,related,valid,real,
      fun seed => ⟨hd seed,hcur seed,hm,rfl⟩,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤_
    rw [PaperAffineHash.mean_constant,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by decide : 64≤268435456*(0+1))
  | cons w rest ih =>
    let next := (PaperInitialTree.hit r p w tree).value
    let nextReference := (VirtualDiscovery.hit r p w reference).1
    let first := fun seed => PaperInitialDiscoveryHit.hit bits r p w seed (old seed) (native tree)
    have firstRoom : Room width records 32 := room_mono records (by simp only [List.length_cons];omega) hroom
    obtain ⟨nr,nc,growth,closed,rel,model,reality,post,mean⟩ :=
      PaperInitialDiscoveryHit.correct_mean (width:=width) bits r p w tree reference visited done bounds records c old
        hd hcur hm hc related valid real pivot hw hb hroot hp (labels w List.mem_cons_self)
        (by simp only [List.length_cons] at hnextChild;omega)
        (by simp only [List.length_cons] at hnextRoot;omega) hlevel firstRoom
    have semantic:=VirtualDiscovery.correct_cost r p w reference valid real pivot
    have pivotLevel : next.level p=tree.level p :=
      (congrFun rel.level p).trans (semantic.1.pivot_level.trans (congrFun related.level p).symm)
    have nextPivot : nextReference.present p=true := by
      obtain ⟨level,levelEq⟩ := (valid.level_present p).mpr pivot
      exact (model.level_present p).mp ⟨level,semantic.1.pivot_level.trans levelEq⟩
    have counters:=PaperInitialDiscoveryHit.frontier r p w tree
    have nextChild : next.children.nextId+4*rest.length+4<2^bits := by
      have bound:=counters.1
      simp only [List.length_cons] at hnextChild
      change next.children.nextId≤tree.children.nextId+4 at bound
      omega
    have nextRoot : next.roots.nextId+2*rest.length+2<2^bits := by
      have bound:=counters.2
      simp only [List.length_cons] at hnextRoot
      change next.roots.nextId≤tree.roots.nextId+2 at bound
      omega
    have nextRoom : Room width nr (32*rest.length) := room_after records nr growth
      (by simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm] using hroom)
    let updated := fun seed => (first seed).value.tables
    obtain ⟨lastRecords,lastCursors,lastGrowth,lastClosed,lastRel,lastModel,lastReal,lastPost,lastMean⟩ :=
      ih next nextReference nr nc updated (fun seed => (post seed).dictionaries) (fun seed => (post seed).control)
        (post (PaperAffineHash.sample width 0 0)).represented closed rel model reality nextPivot
        (fun v member => labels v (List.mem_cons_of_mem _ member)) nextChild nextRoot
        (by rw [pivotLevel];exact hlevel) nextRoom
    have joined:=PaperTreeControllerSource.growth_add records nr lastRecords growth lastGrowth
    have joinedGrowth : Growth records lastRecords (32*(w::rest).length) := by
      simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm] using joined
    let tail := fun seed => run bits r p rest seed (updated seed) (native next)
    have execution : ∀ seed,run bits r p (w::rest) seed (old seed) (native tree)=
        ⟨(tail seed).value,units (first seed)+units (tail seed)+64,0⟩ := by
      intro seed
      unfold run
      change (let out := run bits r p rest seed (updated seed) (first seed).value.side
        (⟨out.value,units (first seed)+units out+64,0⟩ : Result State))=_
      rw [(post seed).native]
    refine ⟨lastRecords,lastCursors,joinedGrowth,lastClosed,lastRel,lastModel,lastReal,?_,?_⟩
    · intro seed;rw [execution seed];exact lastPost seed
    · have equal : (fun seed => units (run bits r p (w::rest) seed (old seed) (native tree)))=
          (fun seed => units (first seed)+units (tail seed)+64) := by
        funext seed;rw [execution seed];rfl
      rw [equal,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add mean lastMean) _) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul,←Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [List.length_cons]
      omega

end DynamicLexBFS.PaperInitialDiscoveryRow
