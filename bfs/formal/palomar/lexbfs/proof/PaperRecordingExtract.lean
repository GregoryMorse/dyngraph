module
public import PaperVerifierMeter

@[expose] public section

/-! Complete client cost for reading the actual heap/member links. The
normalization against the old read counter is proved for every fuel and
store, including failure. The graph invariant later bounds that counter;
no cheap extraction or correct output is supplied as an input contract. -/
namespace DynamicLexBFS.PaperRecordingExtract
open PaperVerifierMeter History CertificateHeap
variable {α : Type}

def memberWalk (next : Sum Nat α → Sum Nat α) (sent : Nat) :
    Nat → Sum Nat α → Result (Option (List α))
  | 0,.inl c => ⟨if c=sent then some [] else none,64,0⟩
  | 0,.inr _ => ⟨none,64,0⟩
  | _fuel+1,.inl c => ⟨if c=sent then some [] else none,64,0⟩
  | fuel+1,.inr v =>
      let tail := memberWalk next sent fuel (next (.inr v))
      ⟨tail.value.map (v::·),tail.words+64,tail.requests+1⟩

theorem memberWalk_refines (next : Sum Nat α → Sum Nat α) (sent fuel : Nat) (address : Sum Nat α) :
    (memberWalk next sent fuel address).value=(IndexedRead.walk next sent fuel address).1 ∧
      units (memberWalk next sent fuel address) ≤ 128*(IndexedRead.walk next sent fuel address).2 := by
  induction fuel generalizing address with
  | zero => cases address <;> exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | succ fuel ih =>
    cases address with
    | inl c => exact ⟨rfl,by change 64 ≤ 128; decide⟩
    | inr v =>
      have ht := ih (next (.inr v))
      refine ⟨?_,?_⟩
      · simp only [memberWalk,IndexedRead.walk,ht.1]
      · simp only [memberWalk,IndexedRead.walk,units]
        simp only [units] at ht
        omega

def memberRead (heap : IndexedLinks.Heap (Sum Nat α)) (sent fuel : Nat) : Result (Option (List α)) :=
  let out := memberWalk heap.next sent fuel (heap.next (.inl sent))
  ⟨out.value,out.words+64,out.requests+1⟩

theorem memberRead_refines (heap : IndexedLinks.Heap (Sum Nat α)) (sent fuel : Nat) :
    (memberRead heap sent fuel).value=(IndexedRead.read heap sent fuel).1 ∧
      units (memberRead heap sent fuel) ≤ 128*(IndexedRead.read heap sent fuel).2 := by
  have h := memberWalk_refines heap.next sent fuel (heap.next (.inl sent))
  refine ⟨h.1,?_⟩
  simp only [memberRead,IndexedRead.read,units]
  simp only [units] at h
  omega

def read (heap : Heap α) (links : IndexedLinks.Heap (Sum Nat α)) (memberFuel : Nat) :
    Nat → Nat → Result (Option (Tree α))
  | 0,_ => ⟨none,64,0⟩
  | fuel+1,nodeId =>
      match heap nodeId with
      | none => ⟨none,64,1⟩
      | some node =>
          match node.data with
          | .cell c =>
              let members := memberRead links c memberFuel
              ⟨members.value.map Tree.cell,members.words+64,members.requests+1⟩
          | .done v t => ⟨some (.done v t),64,1⟩
          | .branch k t left right =>
              let l := read heap links memberFuel fuel left
              let r := read heap links memberFuel fuel right
              ⟨match l.value,r.value with | some a,some b => some (.branch k t [] a b) | _,_ => none,
                l.words+r.words+64,l.requests+r.requests+1⟩

theorem read_refines (heap : Heap α) (links : IndexedLinks.Heap (Sum Nat α))
    (memberFuel fuel nodeId : Nat) :
    (read heap links memberFuel fuel nodeId).value=(StoredExtract.read heap links memberFuel fuel nodeId).1 ∧
      units (read heap links memberFuel fuel nodeId) ≤ 128*(StoredExtract.read heap links memberFuel fuel nodeId).2 := by
  induction fuel generalizing nodeId with
  | zero => exact ⟨rfl,by change 64 ≤ 128; decide⟩
  | succ fuel ih =>
    cases hn : heap nodeId with
    | none => exact ⟨by simp only [read,StoredExtract.read,hn],by simp only [read,StoredExtract.read,hn,units]; omega⟩
    | some node =>
      cases hd : node.data with
      | cell c =>
        have hm := memberRead_refines links c memberFuel
        refine ⟨?_,?_⟩
        · simp only [read,StoredExtract.read,hn,hd,hm.1]
        · simp only [read,StoredExtract.read,hn,hd,units]
          simp only [units] at hm
          omega
      | done v t =>
        exact ⟨by simp only [read,StoredExtract.read,hn,hd],
          by simp only [read,StoredExtract.read,hn,hd,units]; omega⟩
      | branch k t left right =>
        have hl := ih left
        have hr := ih right
        refine ⟨?_,?_⟩
        · simp only [read,StoredExtract.read,hn,hd,hl.1,hr.1]
          cases (StoredExtract.read heap links memberFuel fuel left).1 <;>
            cases (StoredExtract.read heap links memberFuel fuel right).1 <;> rfl
        · simp only [read,StoredExtract.read,hn,hd,units]
          simp only [units] at hl hr
          omega

def extract (state : StoredMachine.State α) (fuel memberFuel : Nat) : Result (Option (Tree α)) :=
  let out := read state.base.certificate.heap state.base.partition.members.links memberFuel fuel 1
  ⟨out.value,out.words+64,out.requests⟩

theorem extract_refines (state : StoredMachine.State α) (fuel memberFuel : Nat) :
    (extract state fuel memberFuel).value=(StoredReadModel.extract state fuel memberFuel).1 ∧
      units (extract state fuel memberFuel) ≤ 128*(StoredReadModel.extract state fuel memberFuel).2+64 := by
  have h := read_refines state.base.certificate.heap state.base.partition.members.links memberFuel fuel 1
  refine ⟨h.1,?_⟩
  simp only [extract,StoredReadModel.extract,units]
  simp only [units] at h
  omega

end DynamicLexBFS.PaperRecordingExtract
