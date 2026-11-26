module
public import PaperVerifierMaps

@[expose] public section

/-! Complete finite candidate identity/map/residue validation outside graph
replay. Accumulators avoid growing-list concatenation. Input member/cache lists
are shared when a record is converted, not copied or enumerated for free. -/
namespace DynamicLexBFS.PaperVerifierCandidate
open History CandidateTree PaperVerifierMeter
variable {α : Type}

def prepend : List α → List α → Result (List α)
  | [],tail => ⟨tail,64,0⟩
  | v::vs,tail =>
      let out := prepend vs tail
      ⟨v::out.value,out.words+64,out.requests⟩

theorem prepend_refines (C tail : List α) :
    (prepend C tail).value=(CandidateCollect.prepend C tail).1 ∧
      units (prepend C tail) ≤ 128*(C.length+1) := by
  induction C with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · simp only [prepend,CandidateCollect.prepend,ih.1]
    · simp only [prepend,units,List.length_cons] at *
      omega

def idsFrom : View α → List Nat → Result (List Nat)
  | .cell i _,tail | .done i _ _,tail => ⟨i::tail,64,0⟩
  | .branch i _ _ _ l r,tail =>
      let right := idsFrom r tail
      let left := idsFrom l right.value
      ⟨i::left.value,right.words+left.words+64,right.requests+left.requests⟩

theorem ids_refines (h : View α) (tail : List Nat) :
    (idsFrom h tail).value=(CandidateCollect.idsFrom h tail).1 ∧
      units (idsFrom h tail) ≤ 128*TreeCompare.weight (forget h) := by
  induction h generalizing tail with
  | cell i C => exact ⟨rfl,by simp only [idsFrom,units,forget,TreeCompare.weight]; omega⟩
  | done i v t => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | branch i k t cache l r ihl ihr =>
    have hr := ihr tail
    have hl := ihl (CandidateCollect.idsFrom r tail).1
    refine ⟨?_,?_⟩
    · simp only [idsFrom,CandidateCollect.idsFrom,hr.1,hl.1]
    · simp only [idsFrom,hr.1,units,forget,TreeCompare.weight]
      simp only [units] at hr hl
      omega

def residualFrom : View α → List α → Result (List α)
  | .cell _ C,tail =>
      let out := prepend C tail
      ⟨out.value,out.words+64,out.requests⟩
  | .done _ _ _,tail => ⟨tail,64,0⟩
  | .branch _ _ _ _ l r,tail =>
      let right := residualFrom r tail
      let left := residualFrom l right.value
      ⟨left.value,right.words+left.words+64,right.requests+left.requests⟩

theorem residual_refines (h : View α) (tail : List α) :
    (residualFrom h tail).value=(CandidateCollect.residualFrom h tail).1 ∧
      units (residualFrom h tail) ≤ 256*TreeCompare.weight (forget h) := by
  induction h generalizing tail with
  | cell i C =>
    have hp := prepend_refines C tail
    refine ⟨hp.1,?_⟩
    simp only [residualFrom,units,forget,TreeCompare.weight]
    simp only [units] at hp
    omega
  | done i v t => exact ⟨rfl,by change 64 ≤ 256; decide⟩
  | branch i k t cache l r ihl ihr =>
    have hr := ihr tail
    have hl := ihl (CandidateCollect.residualFrom r tail).1
    refine ⟨?_,?_⟩
    · simp only [residualFrom,CandidateCollect.residualFrom,hr.1,hl.1]
    · simp only [residualFrom,hr.1,units,forget,TreeCompare.weight]
      simp only [units] at hr hl
      omega

def scan (bag : TreeBagCompare.Bag Nat) : List Nat → Result Bool
  | [] => ⟨true,64,0⟩
  | i::is =>
      if i≠0 ∧ bag.count i=1 then
        let tail := scan bag is
        ⟨tail.value,tail.words+64,tail.requests+1⟩
      else ⟨false,64,1⟩

theorem scan_refines (bag : TreeBagCompare.Bag Nat) (L : List Nat) :
    (scan bag L).value=(CandidateIds.scan bag L).1 ∧ units (scan bag L) ≤ 128*(L.length+1) := by
  induction L with
  | nil => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | cons i is ih =>
    by_cases he : i≠0 ∧ bag.count i=1
    · refine ⟨?_,?_⟩
      · simp only [scan,CandidateIds.scan,ite_eq_left he,ih.1]
      · simp only [scan,ite_eq_left he,units,List.length_cons]
        simp only [units] at ih
        omega
    · simp only [scan,CandidateIds.scan,ite_eq_right he,units,List.length_cons]
      exact ⟨True.intro,by omega⟩

def identity (h : View α) : Result Bool :=
  let collected := idsFrom h []
  let bag := PaperVerifierCompare.build collected.value
  let checked := scan bag.value collected.value
  ⟨checked.value,collected.words+bag.words+checked.words+64,
    collected.requests+bag.requests+checked.requests⟩

theorem identity_refines (h : View α) :
    (identity h).value=(CandidateIds.check h).1 ∧
      units (identity h) ≤ 2048*TreeCompare.weight (forget h) := by
  have hi := ids_refines h []
  have hb := PaperVerifierCompare.build_refines (CandidateCollect.idsFrom h []).1
  have hs := scan_refines (TreeBagCompare.build (CandidateCollect.idsFrom h []).1).1
    (CandidateCollect.idsFrom h []).1
  have hlen : (CandidateCollect.idsFrom h []).1.length=Size.nodes (forget h) := by
    rw [CandidateCollect.idsFrom_correct,List.append_nil,CandidateTree.ids_length]
  have hw := StoredSize.payload_bound (forget h)
  have hp := TreeCompare.weight_positive (forget h)
  refine ⟨?_,?_⟩
  · simp only [identity,hi.1,hb.1,hs.1,CandidateIds.check]
  · simp only [identity,hi.1,hb.1,units]
    simp only [units,hlen] at hi hb hs
    omega

variable [DecidableEq α]

def populate (M : CandidatePopulate.Maps α) : View α → Result (CandidatePopulate.Maps α)
  | .cell i C =>
      let written := PaperVerifierMaps.installCell M.leaf i C
      ⟨⟨written.value,M.rest⟩,written.words+64,written.requests⟩
  | .done i v _ => ⟨⟨RawMapCheck.put M.leaf v i,RawMapCheck.put M.rest v none⟩,64,2⟩
  | .branch _ k _ _ l r =>
      let left := populate M l
      let right := populate left.value r
      match k with
      | .pop v => ⟨⟨right.value.leaf,RawMapCheck.put right.value.rest v (some (root r))⟩,
          left.words+right.words+64,left.requests+right.requests+1⟩
      | _ => ⟨right.value,left.words+right.words+64,left.requests+right.requests⟩

theorem populate_refines (M : CandidatePopulate.Maps α) (h : View α) :
    (populate M h).value=(CandidatePopulate.run M h).1 ∧
      units (populate M h) ≤ 512*TreeCompare.weight (forget h) := by
  induction h generalizing M with
  | cell i C =>
    have hi := PaperVerifierMaps.installCell_refines M.leaf i C
    refine ⟨?_,?_⟩
    · simp only [populate,hi.1,CandidatePopulate.run]
    · simp only [populate,units,forget,TreeCompare.weight]
      simp only [units] at hi
      omega
  | done i v t => exact ⟨rfl,by change 66 ≤ 512; decide⟩
  | branch i k t cache l r ihl ihr =>
    have hl := ihl M
    have hr := ihr (CandidatePopulate.run M l).1
    cases k with
    | root =>
      refine ⟨?_,?_⟩
      · simp only [populate,hl.1,hr.1,CandidatePopulate.run]
      · simp only [populate,hl.1,units,forget,TreeCompare.weight]
        simp only [units] at hl hr
        omega
    | hit v =>
      refine ⟨?_,?_⟩
      · simp only [populate,hl.1,hr.1,CandidatePopulate.run]
      · simp only [populate,hl.1,units,forget,TreeCompare.weight]
        simp only [units] at hl hr
        omega
    | pop v =>
      refine ⟨?_,?_⟩
      · simp only [populate,hl.1,hr.1,CandidatePopulate.run]
      · simp only [populate,hl.1,units,forget,TreeCompare.weight]
        simp only [units] at hl hr
        omega

def validate (V order : List α) (h : View α) (leaf : List (α × Nat))
    (rest : List (α × Option Nat)) (residue : List α) : Result Bool :=
  let identified := identity h
  let expected := populate CandidatePopulate.empty h
  let leafCheck := PaperVerifierMaps.check V expected.value.leaf leaf
  let restCheck := PaperVerifierMaps.check order expected.value.rest rest
  let remaining := residualFrom h []
  let residueCheck := PaperVerifierCompare.bagCheck residue remaining.value
  ⟨identified.value && leafCheck.value && restCheck.value && residueCheck.value,
    identified.words+expected.words+leafCheck.words+restCheck.words+remaining.words+residueCheck.words+64,
    identified.requests+expected.requests+leafCheck.requests+restCheck.requests+remaining.requests+residueCheck.requests⟩

theorem validate_refines (V order : List α) (h : View α) (leaf : List (α × Nat))
    (rest : List (α × Option Nat)) (residue : List α) :
    (validate V order h leaf rest residue).value=(CandidateCaches.check V order h leaf rest residue).1 ∧
      units (validate V order h leaf rest residue) ≤
        8192*(TreeCompare.weight (forget h)+V.length+order.length+leaf.length+rest.length+residue.length+1) := by
  have hi := identity_refines h
  have hp := populate_refines CandidatePopulate.empty h
  have hl := PaperVerifierMaps.check_refines V (CandidatePopulate.run CandidatePopulate.empty h).1.leaf leaf
  have hr := PaperVerifierMaps.check_refines order (CandidatePopulate.run CandidatePopulate.empty h).1.rest rest
  have hc := residual_refines h []
  have hb := PaperVerifierCompare.bag_refines residue (CandidateCollect.residualFrom h []).1
  have hlen : (CandidateCollect.residualFrom h []).1.length=(CandidateCollect.residual h).length := by
    rw [CandidateCollect.residualFrom_correct,List.append_nil]
  have hm := CandidateCollect.residual_length h
  have hw := StoredSize.payload_bound (forget h)
  refine ⟨?_,?_⟩
  · simp only [validate,hi.1,hp.1,hl.1,hr.1,hc.1,hb.1,CandidateCaches.check]
  · simp only [validate,hp.1,hc.1,units]
    simp only [units,hlen] at hi hp hl hr hc hb
    omega

def convert : View α → Result (Tree α)
  | .cell _ C => ⟨.cell C,64,0⟩
  | .done _ v t => ⟨.done v t,64,0⟩
  | .branch _ k t cache l r =>
      let left := convert l
      let right := convert r
      ⟨.branch k t cache left.value right.value,left.words+right.words+64,left.requests+right.requests⟩

omit [DecidableEq α] in
theorem convert_refines (h : View α) :
    (convert h).value=forget h ∧ units (convert h) ≤ 128*TreeCompare.weight (forget h) := by
  induction h with
  | cell i C => exact ⟨rfl,by simp only [convert,units,forget,TreeCompare.weight]; omega⟩
  | done i v t => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | branch i k t cache l r ihl ihr =>
    refine ⟨?_,?_⟩
    · simp only [convert,forget,ihl.1,ihr.1]
    · simp only [convert,units,forget,TreeCompare.weight] at *
      omega

end DynamicLexBFS.PaperVerifierCandidate
