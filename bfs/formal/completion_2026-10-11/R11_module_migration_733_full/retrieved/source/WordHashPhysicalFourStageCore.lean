module
public import WordHashPhysicalBatchStages
public import WordHashPhysicalCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalFourStageCore
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)

attribute [local irreducible] WordHashPhysicalControl.dual WordHashPhysicalControl.eraseBoth
  WordHashPhysicalBatchStages.stages

def put {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (key value : Word width) (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.Outcome width :=
  let edited:=WordHashPhysicalControl.dual base limit frame scratch key value physical
  if edited.accepted then ⟨WordHashPhysicalBatchStages.stages base limit frame scratch 4 edited.state,true⟩
  else ⟨edited.state,false⟩

theorem put_eq (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (key value : Word width) (physical : WordHashPhysicalControl.State width) (fits : 4<2^width) :
    WordHashPhysicalSchedule.put base limit frame scratch key value physical=put base limit frame scratch key value physical := by
  let edited:=WordHashPhysicalControl.dual base limit frame scratch key value physical
  have h:=WordHashPhysicalBatchStages.four_eq_batch width base limit frame scratch edited.state fits
  unfold WordHashPhysicalSchedule.put put
  dsimp only
  split
  · exact congrArg (fun result : WordHashPhysicalControl.Outcome width=>
      (⟨result.state,true⟩ : WordHashPhysicalControl.Outcome width)) h.symm
  · rfl

def erase {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (key : Word width) (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.Outcome width :=
  let edited:=WordHashPhysicalControl.eraseBoth base limit frame scratch key physical
  ⟨WordHashPhysicalBatchStages.stages base limit frame scratch 4 edited.state,true⟩

theorem erase_eq (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (key : Word width) (physical : WordHashPhysicalControl.State width) (fits : 4<2^width) :
    WordHashPhysicalSchedule.erase base limit frame scratch key physical=erase base limit frame scratch key physical := by
  let edited:=WordHashPhysicalControl.eraseBoth base limit frame scratch key physical
  have h:=WordHashPhysicalBatchStages.four_eq_batch width base limit frame scratch edited.state fits
  exact congrArg (fun result : WordHashPhysicalControl.Outcome width=>
    (⟨result.state,true⟩ : WordHashPhysicalControl.Outcome width)) h.symm

def migrating {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalStack.State width) : WordHashPhysicalControl.Outcome width :=
  match edit with
  | .put key value => put base limit frame scratch key value (WordHashPhysicalCore.control frame physical)
  | .erase key => erase base limit frame scratch key (WordHashPhysicalCore.control frame physical)

theorem migrating_eq (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalStack.State width) (fits : 4<2^width) :
    WordHashPhysicalCore.migrating base limit frame scratch edit physical=migrating base limit frame scratch edit physical := by
  cases edit with
  | put key value => exact put_eq width base limit frame scratch key value (WordHashPhysicalCore.control frame physical) fits
  | erase key => exact erase_eq width base limit frame scratch key (WordHashPhysicalCore.control frame physical) fits

def body {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalStack.State width) : WordHashPhysicalCore.Outcome width :=
  if frame.tag.val=1 then WordHashPhysicalCore.finishDual frame (migrating base limit frame scratch edit physical) else
    match edit with
    | .put key value => WordHashPhysicalCore.finishPut frame
        (WordHashPhysicalControl.put base limit frame false frame.head frame.count scratch key value physical)
    | .erase key => WordHashPhysicalCore.finishErase frame
        (WordHashPhysicalControl.erase base limit frame false frame.head frame.count scratch key physical)

theorem body_eq (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalStack.State width) (fits : 4<2^width) :
    WordHashPhysicalCore.body base limit frame scratch edit physical=body base limit frame scratch edit physical := by
  unfold WordHashPhysicalCore.body body
  split
  · exact congrArg (WordHashPhysicalCore.finishDual frame) (migrating_eq width base limit frame scratch edit physical fits)
  · rfl

def execute {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalStack.State width) : WordHashPhysicalCore.Outcome width :=
  let normalized:=WordHashPhysicalFrame.normalize frame physical
  body base limit normalized.frame scratch edit normalized.core

theorem execute_eq (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalStack.State width) (fits : 4<2^width) :
    WordHashPhysicalCore.execute base limit frame scratch edit physical=execute base limit frame scratch edit physical := by
  unfold WordHashPhysicalCore.execute execute
  exact body_eq width base limit (WordHashPhysicalFrame.normalize frame physical).frame scratch edit
    (WordHashPhysicalFrame.normalize frame physical).core fits

end DynamicLexBFS.WordHashPhysicalFourStageCore
