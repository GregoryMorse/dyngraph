module
public import PaperWholeSpaceStoredFinish
public import PaperInitialSearchSeed

@[expose] public section

/-! D4 / LEX:extra:setup and LEX:complexity:certificate_space.
The same root seed, front read and automatic continuation use the
release-aware advance and finish. Their actual replies supply the root,
slot and node counters, and each next client receives the returned banks. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open PaperBankProgram PaperWholeSpaceStoredStep

def program (width bits r : Nat) (V : List Nat) (outgoing incoming : PaperRowWordModel.Native) :
    Program width (List Nat × (Nat × Nat)) :=
  let counted := PaperRecordingRecord.count V
  charge (counted.words+128) (bind (PaperInitialSearchSeed.program width bits r V) (fun regs =>
    bind (PaperStoredSearchRead.peek width bits) (fun found =>
      match found with
      | none => .halt ([],regs) 64
      | some (source,v) => bind (advance width bits regs.1 regs.2 source v 1 outgoing) (fun next =>
          bind (PaperWholeSpaceStoredFinish.finish width bits r outgoing incoming counted.value 2 next.1 next.2)
            (fun tail => .halt (v::tail.1,tail.2) 128)))))

end DynamicLexBFS.PaperWholeSpaceInitialSearch
