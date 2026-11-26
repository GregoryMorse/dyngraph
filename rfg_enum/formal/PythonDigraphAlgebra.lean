module
public import PythonDigraphStrongModels

@[expose] public section

/-! Literal _digraph_algebra: D=_graph_ci, E=_inv_ggf(D),
S=_neg_ci(_log_ci(E)); returned in the original D,E,S order. -/
namespace ReducibleFlow.Formal

def pythonDigraphAlgebraSource (loops : Bool) (bound : Nat) :
    List GgfWordTable × List GgfWordTable × List GgfWordTable :=
  let D := pythonGraphCiSource loops bound
  let E := ggfSourceInverse D
  let S := negCiSource (logCiSource E)
  (D, E, S)

theorem python_digraph_algebra_D (loops : Bool) (bound : Nat) :
    (pythonDigraphAlgebraSource loops bound).fst = pythonGraphCiSource loops bound := rfl

theorem python_digraph_algebra_E (loops : Bool) (bound : Nat) :
    (pythonDigraphAlgebraSource loops bound).snd.fst = pythonDigraphInverseSource loops bound := rfl

theorem python_digraph_algebra_S (loops : Bool) (bound : Nat) :
    (pythonDigraphAlgebraSource loops bound).snd.snd = pythonDigraphStrongSource loops bound := rfl

theorem python_digraph_algebra_whole_lengths (loops : Bool) (bound : Nat) :
    (pythonDigraphAlgebraSource loops bound).fst.length = bound + 1 ∧
    (pythonDigraphAlgebraSource loops bound).snd.fst.length = bound + 1 ∧
    (pythonDigraphAlgebraSource loops bound).snd.snd.length = bound + 1 :=
  ⟨python_graph_ci_source_length loops bound,
    python_digraph_inverse_source_length loops bound, python_digraph_strong_source_length loops bound⟩

theorem python_digraph_algebra_whole_D_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphAlgebraSource loops bound).fst.getD row []) key =
      weightedTableLookup (ggfProfileTable (ggfUnrestrictedProfileSeries loops) row) key := by
  rw [python_digraph_algebra_D, python_graph_ci_source_every_native_input_getter loops bound row bounded key,
    ggf_profile_levels_getter _ _ row bounded]

theorem python_digraph_algebra_whole_E_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphAlgebraSource loops bound).snd.fst.getD row []) key =
      weightedTableLookup (ggfProfileTable (sccSourceSignedProfileSeries loops) row) key :=
  python_digraph_inverse_whole_signed_profile_table loops bound row bounded key

theorem python_digraph_algebra_whole_S_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphAlgebraSource loops bound).snd.snd.getD row []) key =
      weightedTableLookup (ggfProfileTable (actualStrongCiProfileSeries loops) row) key :=
  python_digraph_strong_whole_profile_table loops bound row bounded key

end ReducibleFlow.Formal

