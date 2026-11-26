module
public import WordHashInteriorHash
public import WordHashMaterializedBank

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorPorts
open WordHashLookupPacket WordHashFlatControl
open WordHashFlatCaller (Store)

def source {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (scratch : Packet width) : WordHashCallerIngress.Input width :=
  WordHashMaterializedSetup.source (word width 0) frame bank.memory scratch bank.headCount bank.liveCount (word width 0)

def incoming {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Store width :=
  WordHashCallerIngress.initializeStore (source frame bank scratch)

def loadCode : WordHashCallerIR.Code := WordHashCallerIR.block
  [.assign (.input .start) (.read (.argument .start)),.assign (.input .capacity) (.read (.argument .capacity))]

def loaded {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Store width :=
  WordHashFlatCaller.run loadCode (incoming frame bank scratch)

theorem loaded_decode {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    WordHashFlatCaller.decode (loaded frame bank scratch)=WordHashCallerIR.run loadCode
      (WordHashCallerSetup.initial (word width 0) frame false bank.memory scratch bank.headCount bank.liveCount (word width 0)) := by
  unfold loaded incoming
  rw [WordHashFlatCaller.run_refinement,WordHashCallerIngress.initialized]
  rfl

def refreshStore {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Store width :=
  WordHashFlatABI.run (WordHashABIBank.refreshCode destination) (loaded frame bank scratch)

def refresh {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Frame width :=
  (WordHashFlatABI.view (refreshStore frame destination bank scratch)).frame

theorem refresh_equal {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    refresh frame destination bank scratch=WordHashMaterializedBank.refresh frame destination bank scratch := by
  unfold refresh refreshStore
  rw [WordHashFlatABI.view_run]
  change (WordHashErasedMachineABI.run (WordHashABIBank.refreshCode destination)
    (WordHashFlatCaller.decode (loaded frame bank scratch)).active).frame=_
  rw [loaded_decode]
  cases destination <;> rfl

theorem packet_preserved {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    (WordHashFlatABI.view (refreshStore frame destination bank scratch)).packet=scratch := by
  unfold refreshStore
  rw [WordHashFlatABI.view_run]
  change (WordHashErasedMachineABI.run (WordHashABIBank.refreshCode destination)
    (WordHashFlatCaller.decode (loaded frame bank scratch)).active).packet=_
  rw [loaded_decode]
  cases destination <;> rfl

theorem heap_preserved {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    (refreshStore frame destination bank scratch).heap=bank.memory := by
  generalize he : refreshStore frame destination bank scratch=out
  change (WordHashFlatABI.view out).heap=_
  rw [←he]
  unfold refreshStore
  rw [WordHashFlatABI.view_run]
  change (WordHashErasedMachineABI.run (WordHashABIBank.refreshCode destination)
    (WordHashFlatCaller.decode (loaded frame bank scratch)).active).heap=_
  rw [loaded_decode]
  cases destination <;> rfl

def charge {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Nat :=
  (WordHashCallerIngress.charged (source frame bank scratch) WordHashCallerIngress.program ⟨fun _=>word width 0,bank.memory⟩).2+
    (WordHashFlatCaller.charged loadCode (incoming frame bank scratch)).2+
    (WordHashFlatABI.charged (WordHashABIBank.refreshCode destination) (loaded frame bank scratch)).2+2

theorem charge_bound {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    charge frame destination bank scratch≤252 := by
  have hi:=WordHashCallerIngress.initialize_work (source frame bank scratch) (⟨fun _=>word width 0,bank.memory⟩ : Store width)
  have hl:=WordHashFlatCaller.work_bound loadCode (incoming frame bank scratch)
  have hb : WordHashCallerIR.bound loadCode=7:=rfl
  rw [hb] at hl
  have hr:=WordHashFlatABI.work_bound (WordHashABIBank.refreshCode destination) (loaded frame bank scratch)
  have hc : WordHashMachineABI.bound (WordHashABIBank.refreshCode destination)=5:=by cases destination <;> rfl
  rw [hc] at hr
  unfold charge
  omega
end DynamicLexBFS.WordHashInteriorPorts
