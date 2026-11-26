module
public import PaperWholeSpaceInitializeIndexBanks
public import PaperWholeSpaceInitialPublish

@[expose] public section

/-! LEX:complexity:certificate_space. The initializer carries the
normalized certificate and installed position dictionary into actual
publication. Building the separate auxiliary tree and boundary view
does not change those three stores. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open PaperBankProgram PaperHashChain PaperVerifierMeter
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (resident)
open PaperWholeSpaceCacheMaintenance (certificateBanks)

def initializerBankPoints {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) : List Nat :=
  let client := program width bits r V outgoing incoming
  let attached := initialize_index bits r V outgoing incoming fresh seed old
  PaperWholeSpaceBank.points seed client (PaperInitialSearchSeed.stores fresh old) ++
    initializerIndexPoints bits r V outgoing incoming fresh seed old ++
    [resident (certificateBanks attached.value.banks) + dictionaryWords attached.value.position]

theorem publish_preserves_certificate_banks {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : Table) (seed : PaperAffineHash.Seed width)
    (first : Result InitialIndex) :
    let out := (publish bits r V outgoing incoming fresh seed first).value.fields
    certificateBanks out.banks=certificateBanks first.value.banks ∧ out.position=first.value.position :=
  ⟨rfl,rfl⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
