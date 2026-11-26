module
public import PaperRecordingLinks

@[expose] public section

/-! S03.cost: actual indexed member edits, transfer and seeding. Extensional
owner/link stores are ADT semantics. Only finite input loops are traversed;
ghost erase/append member specifications are never executed by these clients. -/
namespace DynamicLexBFS.PaperRecordingCells
open PaperVerifierMeter IndexedCells
variable {α : Type} [DecidableEq α]

def move (state : State α) (v : α) (target : Nat) : Result (State α) :=
  match state.owner v with
  | none => ⟨state,64,1⟩
  | some source =>
      if source=target then ⟨state,64,1⟩ else
        let edited := PaperRecordingLinks.moveBefore state.links (member v) (sentinel target)
        ⟨⟨edited.value,IndexedOwners.put state.owner v (some target)⟩,edited.words+64,edited.requests+2⟩

theorem move_refines (state : State α) (v : α) (target : Nat) :
    (move state v target).value=(IndexedCells.move state v target).1 ∧ units (move state v target) ≤ 512 := by
  cases hs : state.owner v with
  | none => exact ⟨by simp only [move,IndexedCells.move,hs],by simp only [move,hs,units]; omega⟩
  | some source =>
    by_cases he : source=target
    · exact ⟨by simp only [move,IndexedCells.move,hs,ite_eq_left he],by simp only [move,hs,ite_eq_left he,units]; omega⟩
    · refine ⟨?_,?_⟩
      · simp only [move,IndexedCells.move,hs,ite_eq_right he,(PaperRecordingLinks.move_refines _ _ _).1]
      · simp only [move,hs,ite_eq_right he,units]
        change 267 ≤ 512
        decide

def erase (state : State α) (v : α) : Result (State α) :=
  match state.owner v with
  | none => ⟨state,64,1⟩
  | some _ =>
      let edited := PaperRecordingLinks.unlink state.links (member v)
      ⟨⟨edited.value,IndexedOwners.put state.owner v none⟩,edited.words+64,edited.requests+2⟩

theorem erase_refines (state : State α) (v : α) :
    (erase state v).value=(IndexedCells.erase state v).1 ∧ units (erase state v) ≤ 256 := by
  cases hs : state.owner v with
  | none => exact ⟨by simp only [erase,IndexedCells.erase,hs],by simp only [erase,hs,units]; omega⟩
  | some source =>
    refine ⟨?_,?_⟩
    · simp only [erase,IndexedCells.erase,hs,(PaperRecordingLinks.unlink_refines _ _).1]
    · simp only [erase,hs,units]
      change 134 ≤ 256
      decide

def insert (state : State α) (v : α) (target : Nat) : Result (State α) :=
  match state.owner v with
  | some _ => ⟨state,64,1⟩
  | none =>
      let edited := PaperRecordingLinks.insertBefore state.links (sentinel target) (member v)
      ⟨⟨edited.value,IndexedOwners.put state.owner v (some target)⟩,edited.words+64,edited.requests+2⟩

theorem insert_refines (state : State α) (v : α) (target : Nat) :
    (insert state v target).value=(IndexedCells.insert state v target).1 ∧ units (insert state v target) ≤ 256 := by
  cases hs : state.owner v with
  | some source => exact ⟨by simp only [insert,IndexedCells.insert,hs],by simp only [insert,hs,units]; omega⟩
  | none =>
    refine ⟨?_,?_⟩
    · simp only [insert,IndexedCells.insert,hs,(PaperRecordingLinks.insert_refines _ _ _).1]
    · simp only [insert,hs,units]
      change 135 ≤ 256
      decide

def prepend (state : State α) (v : α) (target : Nat) : Result (State α) :=
  match state.owner v with
  | some _ => ⟨state,64,1⟩
  | none =>
      let pivot := state.links.next (sentinel target)
      let edited := PaperRecordingLinks.insertBefore state.links pivot (member v)
      ⟨⟨edited.value,IndexedOwners.put state.owner v (some target)⟩,edited.words+64,edited.requests+3⟩

theorem prepend_refines (state : State α) (v : α) (target : Nat) :
    (prepend state v target).value=(IndexedPrepend.prepend state v target).1 ∧ units (prepend state v target) ≤ 256 := by
  cases hs : state.owner v with
  | some source => exact ⟨by simp only [prepend,IndexedPrepend.prepend,hs],by simp only [prepend,hs,units]; omega⟩
  | none =>
    refine ⟨?_,?_⟩
    · simp only [prepend,IndexedPrepend.prepend,hs,(PaperRecordingLinks.insert_refines _ _ _).1]
    · simp only [prepend,hs,units]
      change 136 ≤ 256
      decide

def emptyCell (state : State α) (c : Nat) : Result Bool :=
  ⟨IndexedCells.emptyCell state c,64,1⟩

theorem empty_refines (state : State α) (c : Nat) :
    (emptyCell state c).value=IndexedCells.emptyCell state c ∧ units (emptyCell state c) ≤ 128 :=
  ⟨rfl,by change 65 ≤ 128; decide⟩

def transfer (target : Nat) : List α → State α → Result (State α)
  | [],state => ⟨state,64,0⟩
  | v::vs,state =>
      let first := move state v target
      let rest := transfer target vs first.value
      ⟨rest.value,first.words+rest.words+64,first.requests+rest.requests⟩

theorem transfer_refines (target : Nat) (hits : List α) (state : State α) :
    (transfer target hits state).value=(IndexedCells.transfer target hits state).1 ∧
      units (transfer target hits state) ≤ 640*hits.length+64 := by
  induction hits generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have hf := move_refines state v target
    have ht := ih (IndexedCells.move state v target).1
    refine ⟨?_,?_⟩
    · simp only [transfer,IndexedCells.transfer,hf.1,ht.1]
    · simp only [transfer,hf.1,units,List.length_cons]
      simp only [units] at hf ht
      omega

def split (state : IndexedRefinement.State α) (source fresh : Nat) (hits : List α) :
    Result (IndexedRefinement.State α) :=
  let moved := transfer fresh hits state.members
  let empty := emptyCell moved.value source
  let ordered := PaperRecordingLinks.splice state.outer source fresh empty.value
  ⟨⟨moved.value,ordered.value⟩,moved.words+empty.words+ordered.words+64,
    moved.requests+empty.requests+ordered.requests⟩

theorem split_refines (state : IndexedRefinement.State α) (source fresh : Nat) (hits : List α) :
    (split state source fresh hits).value=(IndexedRefinement.split state source fresh hits).1 ∧
      units (split state source fresh hits) ≤ 1024*(hits.length+1) := by
  have hm := transfer_refines fresh hits state.members
  have he := empty_refines (IndexedCells.transfer fresh hits state.members).1 source
  have ho := PaperRecordingLinks.splice_refines state.outer source fresh
    (IndexedCells.emptyCell (IndexedCells.transfer fresh hits state.members).1 source)
  refine ⟨?_,?_⟩
  · simp only [split,hm.1,he.1,ho.1,IndexedRefinement.split]
  · simp only [split,hm.1,he.1,units]
    simp only [units] at hm he ho
    omega

def insertMany (target : Nat) : List α → State α → Result (State α)
  | [],state => ⟨state,64,0⟩
  | v::vs,state =>
      let first := insert state v target
      let rest := insertMany target vs first.value
      ⟨rest.value,first.words+rest.words+64,first.requests+rest.requests⟩

theorem insertMany_refines (target : Nat) (C : List α) (state : State α) :
    (insertMany target C state).value=(IndexedSeed.insertMany target C state).1 ∧
      units (insertMany target C state) ≤ 384*C.length+64 := by
  induction C generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have hf := insert_refines state v target
    have ht := ih (IndexedCells.insert state v target).1
    refine ⟨?_,?_⟩
    · simp only [insertMany,IndexedSeed.insertMany,hf.1,ht.1]
    · simp only [insertMany,hf.1,units,List.length_cons]
      simp only [units] at hf ht
      omega

def appendCell (state : IndexedRefinement.State α) (target : Nat) (C : List α) :
    Result (IndexedRefinement.State α) :=
  let members := insertMany target C state.members
  let outer := PaperRecordingLinks.insertBefore state.outer 0 target
  ⟨⟨members.value,outer.value⟩,members.words+outer.words+64,members.requests+outer.requests⟩

theorem append_refines (state : IndexedRefinement.State α) (target : Nat) (C : List α) :
    (appendCell state target C).value=(IndexedSeed.appendCell state target C).1 ∧
      units (appendCell state target C) ≤ 512*(C.length+1) := by
  have hm := insertMany_refines target C state.members
  have ho := PaperRecordingLinks.insert_refines state.outer 0 target
  refine ⟨?_,?_⟩
  · simp only [appendCell,hm.1,ho.1,IndexedSeed.appendCell]
  · simp only [appendCell,units]
    simp only [units] at hm ho
    omega

end DynamicLexBFS.PaperRecordingCells
