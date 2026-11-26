module
public import PaperWholeSpaceBoundaryProgram
public import PaperWholeSpaceDictionaryProgram

@[expose] public section

/-! LEX:lem:correction and LEX:complexity:certificate_space. Observe the
certificate and done dictionaries together at every request of correction.
Each observation uses the incoming banks and the same reply and returned
banks as the costed client. Scratch and native records are counted by the
phase caller. These observation lists are mathematical, never allocated. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open CertificateHeap PaperLeafFringeMean PaperCertificateSpaceModel PaperRequestProgram

def resident (old : Banks) : Nat := dictionaryWords old.certificate + dictionaryWords old.done

def certificate {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width)
    (client : Program width α) (old : Banks) : List Nat :=
  (PaperWholeSpaceDictionary.programPoints seed client old.certificate).map (· + dictionaryWords old.done)

def done {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width)
    (client : Program width α) (old : Banks) : List Nat :=
  (PaperWholeSpaceDictionary.programPoints seed client old.done).map (dictionaryWords old.certificate + ·)

def locate {width : Nat} (bits v : Nat) (seed : PaperAffineHash.Seed width) (old : Banks) : List Nat :=
  let head := PaperLeafFringeMean.head width bits v
  let first := run seed head old.certificate
  certificate seed head old ++
    match first.value.1 with
    | .inr _ => [resident ⟨first.value.2,old.done⟩]
    | .inl key => done seed (PaperPrefixScanWord.read width bits key) ⟨first.value.2,old.done⟩

def leaves {width : Nat} (bits : Nat) : List Nat → PaperAffineHash.Seed width → Banks → List Nat
  | [],_,old => [resident old]
  | v::vs,seed,old =>
    locate bits v seed old ++ leaves bits vs seed (PaperLeafFringeMean.locate bits v seed old).value.2

def reconstruct {width : Nat} (bits T : Nat) (input : List Nat) (seed : PaperAffineHash.Seed width)
    (old : Banks) : List Nat :=
  let prepared := PaperLeafFringeMean.leaves bits input seed old
  leaves bits input seed old ++
    certificate seed (PaperFringeMean.program width bits T prepared.value.1) prepared.value.2

def erase {width : Nat} (bits i : Nat) (data : Data Nat) (seed : PaperAffineHash.Seed width)
    (old : Banks) : List Nat :=
  let client := PaperReclaimMeanBase.eraseCertificate width bits i data
  let cut := run seed client old.certificate
  certificate seed client old ++
    done seed (PaperReclaimMeanBase.eraseDone width bits data) ⟨cut.value.2,old.done⟩

def clear {width : Nat} (bits : Nat) : Nat → Nat → PaperAffineHash.Seed width → Banks → List Nat
  | 0,_,_,old => [resident old]
  | fuel+1,i,seed,old =>
    let found := PaperReclaimMeanBase.read bits i seed old
    certificate seed (PaperCertificateWord.read width bits i) old ++
      match found.value.1 with
      | none => [resident found.value.2]
      | some node =>
        match node.data with
        | .branch _ _ left right =>
          let l := PaperReclaimMean.clear bits fuel left seed found.value.2
          let r := PaperReclaimMean.clear bits fuel right seed l.value
          clear bits fuel left seed found.value.2 ++ clear bits fuel right seed l.value ++
            erase bits i node.data seed r.value
        | .cell _ | .done _ _ => erase bits i node.data seed found.value.2

def collapse {width : Nat} (bits fuel target fresh : Nat) (seed : PaperAffineHash.Seed width)
    (old : Banks) : List Nat :=
  let found := PaperReclaimMeanBase.read bits target seed old
  certificate seed (PaperCertificateWord.read width bits target) old ++
    match found.value.1 with
    | none => [resident found.value.2]
    | some node =>
      let cleared := PaperReclaimMean.clear bits fuel target seed found.value.2
      clear bits fuel target seed found.value.2 ++
        certificate seed (PaperCollapseMean.installProgram width bits target fresh node) cleared.value

def collect {width : Nat} (bits nextNode : Nat) :
    List (Nat × List Nat) → Nat → PaperAffineHash.Seed width → Banks → List Nat
  | [],_,_,old => [resident old]
  | (target,_)::rest,slot,seed,old =>
    let first := PaperCollapseMean.collapse bits nextNode target slot seed old
    collapse bits nextNode target slot seed old ++ collect bits nextNode rest (slot+1) seed first.value

def prepare {width : Nat} (bits T nextNode nextSlot : Nat) (input : List Nat)
    (seed : PaperAffineHash.Seed width) (old : Banks) : List Nat :=
  let found := PaperLeafFringeMean.reconstruct bits T input seed old
  let drain := PaperWholeSpaceOuterDrain.program width bits input
  let drained := run seed drain found.value.2.certificate
  let afterDrain : Banks := ⟨drained.value.2,found.value.2.done⟩
  reconstruct bits T input seed old ++ certificate seed drain found.value.2 ++
    collect bits nextNode found.value.1 nextSlot seed afterDrain

def surgery {width : Nat} (bits next slot target : Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) (seed : PaperAffineHash.Seed width) (old : Banks) : List Nat :=
  let held := PaperBoundaryRows.edit ins y event
  let cleared := PaperCollapseMean.collapse bits next target slot seed old
  collapse bits next target slot seed old ++
    match held.value with
    | .unsplit _ => [resident cleared.value]
    | .split _ _ =>
      certificate seed (PaperBoundaryForkMean.program width bits next (slot+1) target slot pivot time) cleared.value

def correct {width : Nat} (bits T nextNode nextSlot : Nat) (input : List Nat) (ins : Bool) (pivot y : Nat)
    (seed : PaperAffineHash.Seed width) (old : Banks) : List Nat :=
  let prepared := PaperWholeSpaceBoundaryProgram.prepare bits T nextNode nextSlot input seed old
  let found := PaperBoundaryQuery.discover bits prepared.value.rows pivot y T seed prepared.value.banks
  let changed := PaperBoundaryApplyMean.apply bits nextNode prepared.value.nextSlot prepared.value.rows ins pivot y T
    found.value.1 seed found.value.2
  prepare bits T nextNode nextSlot input seed old ++
    certificate seed (PaperBoundaryQuery.query width bits prepared.value.rows pivot y T) prepared.value.banks ++
    (match found.value.1 with
     | none => [resident found.value.2]
     | some ((target,event),_) => surgery bits nextNode prepared.value.nextSlot target ins pivot y T event seed found.value.2) ++
    certificate seed (PaperRecordingWordSeed.seedRows width bits changed.value.rows) changed.value.registers.banks

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
