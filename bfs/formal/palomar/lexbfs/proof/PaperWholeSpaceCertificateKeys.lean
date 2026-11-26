module
public import PaperWholeSpaceMemberInventory
public import PaperWholeSpaceScratch
public import PaperRowLookup

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Classify the actual certificate
dictionary keys by record family. A write outside all these families
would defeat a bound on the filtered resident count. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperHashBuckets

def ResidentKey (bits q : Nat) : Prop :=
  PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q

def CertificateKey (bits q : Nat) : Prop :=
  ResidentKey bits q ∨ PaperWholeSpaceScratch.Keys bits q

def OnlyCertificate (bits : Nat) (records : List Entry) : Prop :=
  ∀ q ∈ records.map Prod.fst, CertificateKey bits q

theorem keeps_certificate_domain (bits : Nat) (before after : List Entry)
    (old : OnlyCertificate bits before)
    (frame : PaperIndexedWordFrame.Keeps (fun q => ¬ CertificateKey bits q) before after) :
    OnlyCertificate bits after := by
  intro q present
  apply Classical.byContradiction
  intro outside
  have absent : q ∉ before.map Prod.fst := fun oldHere => outside (old q oldHere)
  have missing := (PaperRowLookup.none_iff before q).mpr absent
  have still := (PaperRowLookup.none_iff after q).mp ((frame q outside).trans missing)
  exact still present

end DynamicLexBFS.PaperWholeSpaceEntry
