module
public import PaperWholeSpaceDictionaryProgram

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Read the four resident stores at
each actual bank-client call. The active dictionary observation also counts
its old words, which is a conservative overlap. On return only the updated
store is carried to the next client. The observation list is proof data. -/
namespace DynamicLexBFS.PaperWholeSpaceBank
open PaperBankProgram PaperCertificateSpaceModel

def resident (stores : Stores) : Nat :=
  dictionaryWords (stores .certificate) + dictionaryWords (stores .done) +
    dictionaryWords (stores .outgoing) + dictionaryWords (stores .incoming)

def points {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width) :
    Program width α → Stores → List Nat
  | .halt _ _, stores => [resident stores]
  | .call bank client _ next, stores =>
    let out := PaperRequestProgram.run seed client (stores bank)
    let returned := put stores bank out.value.2
    (PaperWholeSpaceDictionary.programPoints seed client (stores bank)).map (resident stores + ·) ++
      points seed (next out.value.1) returned

end DynamicLexBFS.PaperWholeSpaceBank
