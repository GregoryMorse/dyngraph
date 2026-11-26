module
public import PaperVerifierMeter

@[expose] public section

/-! Cost the actual finite multiset and simultaneous-tree comparison clients.
All dictionary operations, even those on malformed candidates, are counted.
Each local 64-word allowance covers field/tag tests, scalar operations,
fixed-record construction and call/return; recursion adds its actual work. -/
namespace DynamicLexBFS.PaperVerifierCompare
open History PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def build : List α → Result (TreeBagCompare.Bag α)
  | [] => ⟨⟨fun _ => 0,0⟩,64,0⟩
  | v::vs =>
      let tail := build vs
      ⟨⟨TreeBagCompare.put tail.value.count v (tail.value.count v+1),tail.value.mass+1⟩,
        tail.words+64,tail.requests+2⟩

theorem build_refines (L : List α) :
    (build L).value=(TreeBagCompare.build L).1 ∧ units (build L) ≤ 128*L.length+64 := by
  induction L with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · simp only [build,ih.1,TreeBagCompare.build]
    · simp only [units,build,List.length_cons] at *
      omega

def consume (bag : TreeBagCompare.Bag α) : List α → Result Bool
  | [] => ⟨decide (bag.mass=0),64,0⟩
  | v::vs =>
      if bag.count v=0 then ⟨false,64,1⟩ else
        let tail := consume (TreeBagCompare.remove bag v) vs
        ⟨tail.value,tail.words+64,tail.requests+3⟩

theorem consume_refines (bag : TreeBagCompare.Bag α) (D : List α) :
    (consume bag D).value=(TreeBagCompare.consume bag D).1 ∧
      units (consume bag D) ≤ 128*D.length+64 := by
  induction D generalizing bag with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    by_cases hz : bag.count v=0
    · simp only [consume,TreeBagCompare.consume,ite_eq_left hz,List.length_cons,units]
      exact ⟨True.intro,by omega⟩
    · have ht := ih (TreeBagCompare.remove bag v)
      refine ⟨?_,?_⟩
      · simp only [consume,TreeBagCompare.consume,ite_eq_right hz,ht.1]
      · simp only [consume,ite_eq_right hz,units,List.length_cons]
        simp only [units] at ht
        omega

def bagCheck (C D : List α) : Result Bool :=
  let bag := build C
  let checked := consume bag.value D
  ⟨checked.value,bag.words+checked.words+64,bag.requests+checked.requests⟩

theorem bag_refines (C D : List α) :
    (bagCheck C D).value=(TreeBagCompare.checkBag C D).1 ∧
      units (bagCheck C D) ≤ 256*(C.length+D.length+1) := by
  have hb := build_refines C
  have hc := consume_refines (TreeBagCompare.build C).1 D
  refine ⟨?_,?_⟩
  · simp only [bagCheck,hb.1,hc.1,TreeBagCompare.checkBag]
  · simp only [bagCheck,hb.1,units]
    simp only [units] at hb hc
    omega

def ordered : List α → List α → Result Bool
  | [],[] => ⟨true,64,0⟩
  | v::vs,w::ws =>
      let tail := ordered vs ws
      ⟨decide (v=w) && tail.value,tail.words+64,tail.requests⟩
  | _,_ => ⟨false,64,0⟩

theorem ordered_refines (C D : List α) :
    (ordered C D).value=(TreeCompare.orderedEq C D).1 ∧
      units (ordered C D) ≤ 128*(C.length+D.length+1) := by
  induction C generalizing D with
  | nil =>
    cases D with
    | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
    | cons w ws => exact ⟨rfl,by change 64 ≤ 128*(0+(ws.length+1)+1); omega⟩
  | cons v vs ih =>
    cases D with
    | nil => exact ⟨rfl,by change 64 ≤ 128*((vs.length+1)+0+1); omega⟩
    | cons w ws =>
      have ht := ih ws
      refine ⟨?_,?_⟩
      · simp only [ordered,TreeCompare.orderedEq,ht.1]
      · simp only [ordered,units,List.length_cons]
        simp only [units] at ht
        omega

def compare : Tree α → Tree α → Result Bool
  | .cell C,.cell D =>
      let out := bagCheck D C
      ⟨out.value,out.words+64,out.requests⟩
  | .done v t,.done w s => ⟨decide (v=w) && decide (t=s),64,0⟩
  | .branch k t cache l r,.branch j s other a b =>
      let caches := ordered cache other
      let left := compare l a
      let right := compare r b
      ⟨TreeCompare.kindEq k j && decide (t=s) && caches.value && left.value && right.value,
        caches.words+left.words+right.words+64,caches.requests+left.requests+right.requests⟩
  | _,_ => ⟨false,64,0⟩

theorem compare_refines (h other : Tree α) :
    (compare h other).value=(TreeCompare.compare h other).1 ∧
      units (compare h other) ≤ 512*(TreeCompare.weight h+TreeCompare.weight other) := by
  induction h generalizing other with
  | cell C =>
    cases other with
    | cell D =>
      have hb := bag_refines D C
      refine ⟨hb.1,?_⟩
      simp only [compare,units,TreeCompare.weight]
      simp only [units] at hb
      omega
    | done v t => exact ⟨rfl,by simp only [compare,units,TreeCompare.weight]; omega⟩
    | branch k t cache l r => exact ⟨rfl,by simp only [compare,units,TreeCompare.weight]; omega⟩
  | done v t =>
    cases other <;> exact ⟨rfl,by simp only [compare,units,TreeCompare.weight]; omega⟩
  | branch k t cache l r ihl ihr =>
    cases other with
    | cell C => exact ⟨rfl,by simp only [compare,units,TreeCompare.weight]; omega⟩
    | done v s => exact ⟨rfl,by simp only [compare,units,TreeCompare.weight]; omega⟩
    | branch j s other a b =>
      have hc := ordered_refines cache other
      have hl := ihl a
      have hr := ihr b
      refine ⟨?_,?_⟩
      · simp only [compare,TreeCompare.compare,hc.1,hl.1,hr.1]
      · simp only [compare,units,TreeCompare.weight]
        simp only [units] at hc hl hr
        omega

theorem compare_correct (h other : Tree α) :
    (compare h other).value=true ↔ Equiv h other := by
  rw [(compare_refines h other).1]
  exact TreeCompare.compare_correct h other

end DynamicLexBFS.PaperVerifierCompare
