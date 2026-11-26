module
public import PaperWholeSpaceDispatch
public import PaperWholeSpacePositionedPoints
public import PaperWholeSpaceGatherPeak
public import PaperWholeSpaceHeadPeak
public import PaperWholeSpaceTreeTailPeak
public import PaperWholeSpaceGuardPeak

@[expose] public section

/-! LEX:complexity:certificate_space. The active dictionary observations
are driven by the actual gather, head, positioned replay and tree tail
returns. The final publication keeps the tail's certificate and indexes
resident. The enclosing space proof adds the native owned records and
workspace. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open PaperBankProgram PaperWholeSpaceBoundaryProgram
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (resident)
open PaperWholeSpaceCacheMaintenance (certificateBanks)

def activeBankPoints {width : Nat} (bits : Nat) (ins : Bool)
    (r x y T count registered next slot tip : Nat) (links : OrderLinks.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) : List Nat :=
  let gathered := PaperActiveGatherMean.gather bits x count (registered+1) links seed old.banks
  let incoming := PaperRequestProgram.run seed (PaperRowWordProgram.program width bits ins y x old.incoming)
    (gathered.value.2 .incoming)
  let head := { PaperActiveJoinHead.head old with incoming := incoming.value.2 }
  let started := PaperWholeSpaceActiveCall.beginCall bits ins r x y count registered links seed old
  let h := started.value.2
  let indexed := resume_positioned bits T next slot r x y registered tip count ins started.value.1
    h.outgoing h.incoming seed h.banks h.position
  let body := PaperWholeSpaceTreeTail.execute bits r T h.outgoing seed indexed h.tree
  (PaperActiveGatherMean.gatherPoints bits (registered+1) seed old.banks).map (dictionaryWords old.position + ·) ++
    (PaperHeadMean.positionPoints bits ins r x y incoming.value.1 seed head).map
      (resident (certificateBanks gathered.value.2) + ·) ++
    positionedPoints bits T next slot r x y registered tip count ins started.value.1
      h.outgoing h.incoming seed h.banks h.position ++
    PaperWholeSpaceTreeTail.tailBankPoints bits r T h.outgoing seed indexed.value h.tree ++
    [resident (certificateBanks body.value.index.banks) + dictionaryWords body.value.index.position]

def executeBankPoints {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State) : List Nat :=
  let guard := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
  let ready := {old with core := {old.core with fields := guard.value.2}}
  PaperWholeSpaceGuardPeak.prelude bits ins x y seed old.core.fields ++
    if guard.value.1 then
      [PaperWholeSpaceGuardPeak.residentWords (PaperRawEntryProgram.edit bits ins x y seed ready.core.fields).value]
    else
      let pivot := cut bits x seed ready
      let found := pivot.value.2
      activeBankPoints bits ins r x y pivot.value.1 found.core.count found.registered found.core.nextNode
        found.core.nextSlot found.tip found.core.links seed found.core.fields

def registrationBankPoints {width : Nat} (bits : Nat) (vertices : List Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State) : List Nat :=
  (PaperWholeSpaceBank.points seed (PaperRegistrationBatch.program width bits (PaperRawEntryProgram.payload old) vertices)
    old.core.fields.banks).map (dictionaryWords old.core.fields.position + ·)

def stepBankPoints {width : Nat} (bits r : Nat) (action : PaperGrowingStored.Action Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State) : List Nat :=
  match action with
  | .register v => registrationBankPoints bits [v] seed old
  | .arc ins x y =>
    let vertices := if ins then [x,y] else []
    let registered := PaperRawEntryProgram.registrations bits vertices seed old
    registrationBankPoints bits vertices seed old ++ executeBankPoints bits ins r x y seed registered.value

end DynamicLexBFS.PaperWholeSpaceDispatch
