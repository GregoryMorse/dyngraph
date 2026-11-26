module
public import PaperCertificatePeakProgram

@[expose] public section

/-! D4 node-heap component. This is exact source-heap ownership/peak,
not yet member/map/scratch/dictionary word-space or all-state space. -/
namespace DynamicLexBFS.PaperCertificatePeakModel
open PaperGrowingStored PaperRawHistoryModel

def boundary (E : Nat → Nat → Bool) (V : List Nat) (source : State Nat) : Prop :=
  (CertificateFootprint.allocated source.bfs.base.base.base.core.machine.base.certificate).length≤
    2*PaperTimeClausesModel.graphSize E V+3

def BoundaryTree {r : Nat} : {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | E,V,source,_,_,_,_,.nil _ => boundary E V source
  | E,V,source,_,_,_,_,@Schedule.cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail =>
      boundary E V source ∧ BoundaryTree tail

end DynamicLexBFS.PaperCertificatePeakModel
