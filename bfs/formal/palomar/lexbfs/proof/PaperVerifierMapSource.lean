module
public import PaperVerifierMaps

@[expose] public section

/-! Public source equations used by the actual word map clients. -/
namespace DynamicLexBFS.PaperVerifierMapSource
variable {β : Type}

theorem install_nil (M : RawMapCheck.Index Nat β) : (PaperVerifierMaps.install M []).value=M := by rfl

theorem install_cons (M : RawMapCheck.Index Nat β) (v : Nat) (b : β) (rows : List (Nat × β)) :
    (PaperVerifierMaps.install M ((v,b)::rows)).value=(PaperVerifierMaps.install (RawMapCheck.put M v b) rows).value := by rfl

theorem agrees_nil [DecidableEq β] (expected observed : RawMapCheck.Index Nat β) :
    (PaperVerifierMaps.agrees expected observed []).value=true := by rfl

theorem agrees_equal [DecidableEq β] (expected observed : RawMapCheck.Index Nat β) (v : Nat) (vs : List Nat)
    (he : observed v=expected v) :
    (PaperVerifierMaps.agrees expected observed (v::vs)).value=(PaperVerifierMaps.agrees expected observed vs).value := by
  simp only [PaperVerifierMaps.agrees,ite_eq_left he]

theorem agrees_unequal [DecidableEq β] (expected observed : RawMapCheck.Index Nat β) (v : Nat) (vs : List Nat)
    (he : observed v≠expected v) : (PaperVerifierMaps.agrees expected observed (v::vs)).value=false := by
  simp only [PaperVerifierMaps.agrees,ite_eq_right he]

theorem check_value [DecidableEq β] (domain : List Nat) (expected : RawMapCheck.Index Nat β) (rows : List (Nat × β)) :
    (PaperVerifierMaps.check domain expected rows).value=
      ((PaperVerifierCompare.bagCheck (PaperVerifierMaps.keys rows).value domain).value &&
        (PaperVerifierMaps.agrees expected (PaperVerifierMaps.install (fun _ => none) rows).value domain).value) := by rfl

theorem keys_exact (rows : List (Nat × β)) :
    PaperVerifierMaps.keys rows=⟨rows.map Prod.fst,64*(rows.length+1),0⟩ := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [PaperVerifierMaps.keys,ih,List.map_cons,List.length_cons]
    congr 1 <;> omega

end DynamicLexBFS.PaperVerifierMapSource
