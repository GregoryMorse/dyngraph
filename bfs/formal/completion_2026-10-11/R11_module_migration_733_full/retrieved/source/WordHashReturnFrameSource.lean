module
public import WordHashPhysicalStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashReturnFrameSource
open WordHashCallerIngress (Input)
open WordHashFrameReadProgram (Field)
open WordHashFlatCaller (Store)

theorem run_frames {width : Nat} (left right : Input width) (same : left.frame=right.frame)
    (fields : List Field) (store : Store width) :
    WordHashCallerIngress.run left
      (fields.map (fun field=>(WordHashCallerIR.Location.frame .returned field,WordHashCallerIngress.Source.frame field))) store=
    WordHashCallerIngress.run right
      (fields.map (fun field=>(WordHashCallerIR.Location.frame .returned field,WordHashCallerIngress.Source.frame field))) store := by
  induction fields generalizing store with
  | nil => rfl
  | cons field rest ih =>
    simp only [List.map_cons,WordHashCallerIngress.run,WordHashCallerIngress.read,same]
    exact ih _

theorem return_same_frame {width : Nat} (left right : Input width) (same : left.frame=right.frame)
    (store : Store width) :
    WordHashCallerIngress.run left WordHashCallerIngress.returnProgram store=
      WordHashCallerIngress.run right WordHashCallerIngress.returnProgram store := by
  unfold WordHashCallerIngress.returnProgram WordHashCallerIngress.returnLocations
  simp only [List.map_map,Function.comp_def,WordHashCallerIngress.sourceFor]
  exact run_frames left right same WordHashCallerIR.fields store

theorem return_length : WordHashCallerIngress.returnProgram.length=15 := rfl

end DynamicLexBFS.WordHashReturnFrameSource
