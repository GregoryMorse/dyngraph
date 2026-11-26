module
public import WordHashCommonBackendOwnedMarshalInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEditArguments
open WordHashLookupPacket (Word Packet word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedArguments (Arguments)

def kind {width : Nat} : WordHashResizeMode.Edit width→WordHashCommonBackendOwnedMigrating.Edit
  | .put _ _ => .put
  | .erase _ => .erase

def arguments {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) :
    WordHashResizeMode.Edit width→Arguments width
  | .put key value => ⟨limit,frame,scratch,word width 0,key,value⟩
  | .erase key => ⟨limit,frame,scratch,word width 0,key,word width 0⟩

theorem edit_round_trip (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) :
    WordHashCommonBackendOwnedMarshalInput.edit (kind edit) (arguments limit frame scratch edit)=edit := by
  cases edit <;> rfl

theorem static_fields (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) :
    (arguments limit frame scratch edit).limit=limit ∧ (arguments limit frame scratch edit).frame=frame ∧
    (arguments limit frame scratch edit).packet=scratch ∧ (arguments limit frame scratch edit).fuel=word width 0 := by
  cases edit <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem input_source (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (heap : Word width→Word width) :
    WordHashCommonBackendOwnedArguments.input (arguments limit frame scratch edit) heap=
      match edit with
      | .put key value => WordHashMaterializedSetup.source limit frame heap scratch (word width 0) key value
      | .erase key => WordHashMaterializedSetup.source limit frame heap scratch (word width 0) key (word width 0) := by
  cases edit <;> rfl

end DynamicLexBFS.WordHashCommonBackendOwnedEditArguments
