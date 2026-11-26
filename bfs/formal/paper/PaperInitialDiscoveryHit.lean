module
public import PaperTreeReparentWord
public import PaperInitialTree

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initializer / LEX:extra:setup, thm:correct and thm:complexity.
The actual presence reply selects skip or the existing indexed reparent
primitive. This is a traversal dependency of the frozen initializer package,
not another field encoding or a new major completion obligation. -/
namespace DynamicLexBFS.PaperInitialDiscoveryHit
open PaperTreeWordState PaperTreeCallGrowth PaperVerifierMeter PaperLinearCursor

attribute [local irreducible] PaperRequestProgram.run PaperTreeReparentWord.reparent

def hit {width : Nat} (bits r p w : Nat) (seed : PaperAffineHash.Seed width)
    (old : Tables) (side : Side) : Result State :=
  let found := PaperRequestProgram.run seed (PaperDynamicScalar.read width bits .present w) old.scalar
  let probed : Tables := {old with scalar := found.value.2}
  if found.value.1.isSome then
    ⟨⟨probed,side⟩,units found+128,0⟩
  else
    let changed := PaperTreeReparentWord.reparent bits r p w seed probed side
    ⟨changed.value,units found+units changed+128,0⟩

theorem frontier (r p w : Nat) (tree : CircularTree.State Nat) :
    (PaperInitialTree.hit r p w tree).value.children.nextId≤tree.children.nextId+4 ∧
      (PaperInitialTree.hit r p w tree).value.roots.nextId≤tree.roots.nextId+2 := by
  by_cases present : tree.present w=true
  · simp only [PaperInitialTree.hit,ite_eq_left present]
    exact ⟨by omega,by omega⟩
  · simpa only [PaperInitialTree.hit,ite_eq_right present,PaperTreeControllerSource.reparent] using
      PaperTreeControllerSource.reparent_frontier r tree p w

theorem correct_mean {width : Nat} (bits r p w : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (related : CircularTree.Related r tree reference) (valid : VirtualTree.Model r reference)
    (real : VirtualDiscovery.Real r reference) (pivot : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (hv : w<2^bits)
    (hnextChild : tree.children.nextId+4<2^bits) (hnextRoot : tree.roots.nextId+2<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records 32) :
    let changed := (PaperInitialTree.hit r p w tree).value
    let nextReference := (VirtualDiscovery.hit r p w reference).1
    ∃ nextRecords nextCursors,
      Growth records nextRecords 32 ∧ Closed bits changed visited done bounds ∧
      CircularTree.Related r changed nextReference ∧ VirtualTree.Model r nextReference ∧
      VirtualDiscovery.Real r nextReference ∧
      (∀ seed,Post bits seed nextRecords nextCursors (hit bits r p w seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => units (hit bits r p w seed (old seed) (native tree)))≤
        134217728*PaperAffineHash.samples width := by
  let client := PaperDynamicScalar.read width bits .present w
  let found := fun seed => PaperRequestProgram.run seed client (old seed).scalar
  let probed := fun seed => ({old seed with scalar := (found seed).value.2} : Tables)
  let nc : Cursors := {c with scalar := PaperLinearPolicy.choose c.scalar records.scalar.length}
  have read := PaperDynamicScalar.read_correct (width:=width) bits .present w records.scalar
    (PaperDynamicScalar.project tree visited done bounds) c.scalar hm.scalar hw hb hv
  have primitive := PaperRequestMean.correct_mean (by omega : 2≤width) client
    (fun seed => (old seed).scalar) c.scalar records.scalar
    (fun seed => (hd seed).scalar) (fun seed => (hcur seed).scalar)
    (by have margin:=hroom.scalar;change records.scalar.length+1<2^(width-2);omega)
  have returned : ∀ seed,(found seed).value.1=PaperDynamicScalar.encode (tree.present w) ∧
      PaperLinearDictionary.Model seed (found seed).value.2 records.scalar ∧
      (found seed).value.2.cursor=nc.scalar := by
    intro seed
    have h:=primitive.1 seed
    change PaperRequestProgram.meaning client c.scalar records.scalar=_ at read
    rw [read] at h
    exact ⟨h.2.1,h.1,h.2.2⟩
  have probedModel : ∀ seed,Model seed (probed seed) records :=
    fun seed => ⟨(hd seed).children,(hd seed).roots,(returned seed).2.1⟩
  have probedControl : ∀ seed,Control (probed seed) nc :=
    fun seed => ⟨(hcur seed).children,(hcur seed).roots,(returned seed).2.2⟩
  have probeMean : PaperAffineHash.mean (fun seed => units (found seed))≤
      1048576*PaperAffineHash.samples width := by
    have bound:=primitive.2
    change PaperRequestProgram.meaning client c.scalar records.scalar=_ at read
    rw [read] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ (by decide : 64+262144*(1+1)≤1048576))
  have semantic := VirtualDiscovery.correct_cost r p w reference valid real pivot
  have source := (PaperInitialTree.hit_refines r p w tree).1
  have refined := (CircularDiscovery.refines r p w tree reference related valid).1
  have represented : CircularTree.Related r (PaperInitialTree.hit r p w tree).value
      (VirtualDiscovery.hit r p w reference).1 := by rw [source];exact refined
  by_cases present : tree.present w=true
  · have unchanged : (PaperInitialTree.hit r p w tree).value=tree := by
      simp only [PaperInitialTree.hit,ite_eq_left present]
    have execution : ∀ seed,hit bits r p w seed (old seed) (native tree)=
        ⟨⟨probed seed,native tree⟩,units (found seed)+128,0⟩ := by
      intro seed
      unfold hit
      dsimp only
      rw [(returned seed).1]
      simp only [PaperDynamicScalar.encode,present,ite_true,Option.isSome_some]
      rfl
    refine ⟨records,nc,⟨by omega,by omega,by omega⟩,?_,represented,semantic.1.valid,semantic.1.real,?_,?_⟩
    · rw [unchanged];exact hc
    · intro seed;rw [execution seed,unchanged]
      exact ⟨probedModel seed,probedControl seed,hm,rfl⟩
    · have equal : (fun seed => units (hit bits r p w seed (old seed) (native tree)))=
          (fun seed => units (found seed)+128) := by funext seed;rw [execution seed];rfl
      rw [equal,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      exact Nat.le_trans (Nat.add_le_add_right probeMean _) (by
        rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by decide : 1048576+128≤134217728))
  · have absent : tree.present w=false := by cases h : tree.present w <;> simp_all
    have refAbsent : reference.present w=false := by rw [←related.present];exact absent
    have notRoot : w≠r := by intro he;subst w;rw [valid.root_present] at refAbsent;cases refAbsent
    have distinct : p≠w := by intro he;subst p;rw [pivot] at refAbsent;cases refAbsent
    have reparent := PaperTreeReparentWord.correct_mean (width:=width) bits r p w tree reference visited done bounds
      records nc probed probedModel probedControl hm hc related valid notRoot distinct pivot hw hb hroot hp hv
      hnextChild hnextRoot hlevel hroom
    obtain ⟨nr,control,growth,closed,_,_,_,post,mean⟩ := reparent
    have changed : (PaperInitialTree.hit r p w tree).value=PaperTreeControllerSource.reparent r tree p w := by
      simp only [PaperInitialTree.hit,ite_eq_right present,PaperTreeControllerSource.reparent]
    let edited := fun seed => PaperTreeReparentWord.reparent bits r p w seed (probed seed) (native tree)
    have execution : ∀ seed,hit bits r p w seed (old seed) (native tree)=
        ⟨(edited seed).value,units (found seed)+units (edited seed)+128,0⟩ := by
      intro seed
      unfold hit
      dsimp only
      rw [(returned seed).1]
      simp only [PaperDynamicScalar.encode,absent,Bool.false_eq_true,ite_false,Option.isSome_none]
      rfl
    refine ⟨nr,control,growth,?_,represented,semantic.1.valid,semantic.1.real,?_,?_⟩
    · rw [changed];exact closed
    · intro seed;rw [execution seed,changed];exact post seed
    · have equal : (fun seed => units (hit bits r p w seed (old seed) (native tree)))=
          (fun seed => units (found seed)+units (edited seed)+128) := by
        funext seed;rw [execution seed];rfl
      rw [equal,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add probeMean mean) _) (by
        rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by decide : 1048576+67108864+128≤134217728))

end DynamicLexBFS.PaperInitialDiscoveryHit
