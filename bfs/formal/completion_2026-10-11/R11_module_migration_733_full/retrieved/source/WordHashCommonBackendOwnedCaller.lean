module
public import WordHashCommonBackendControlLimit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCaller
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCallerIngress (Source)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendIncomingBuild.profile
  WordHashCommonBackendControlLimit.save WordHashCommonBackendControlInit.boot

structure CoreState (cfg : WordHashCommonLayout.Layout) where
  current : WordHashCommonBackendControlLimit.CoreState cfg
  owned : Source→Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonBackendControlLimit.CPURegister)
  | owned (source : Source)
  deriving DecidableEq

def registers : List CPURegister :=
  WordHashCommonBackendControlLimit.registers.map CPURegister.existing ++
    WordHashCommonBackendIngress.sources.map CPURegister.owned

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register => exact List.mem_append_left _ (List.mem_map.mpr
      ⟨register,WordHashCommonBackendControlLimit.registers_complete register,rfl⟩)
  | owned source => exact List.mem_append_right _ (List.mem_map.mpr
      ⟨source,WordHashCommonBackendIngress.sources_complete source,rfl⟩)

theorem registers_length : registers.length=85 := by
  simp only [registers,List.length_append,List.length_map,
    WordHashCommonBackendControlLimit.registers_length,WordHashCommonBackendIngress.sources_length]

def read {dataWidth : Nat} (state : State dataWidth) : CPURegister→Word (width (layout dataWidth budget))
  | .existing register => WordHashCommonBackendControlLimit.read state.current register
  | .owned source => state.owned source

def capture (dataWidth : Nat) (source : Source) (state : State dataWidth) : State dataWidth×Nat :=
  ({state with owned:=fun target=>if target=source then
    state.current.control.bank.bank.incoming source else state.owned target},1)

theorem capture_read (dataWidth : Nat) (source : Source) (state : State dataWidth) (register : CPURegister) :
    read (capture dataWidth source state).1 register=
      if register=CPURegister.owned source then state.current.control.bank.bank.incoming source else read state register := by
  cases register with
  | existing register => rfl
  | owned target => simp only [read,capture,CPURegister.owned.injEq]

def copies (dataWidth : Nat) : List Source→State dataWidth→State dataWidth×Nat
  | [],state => (state,0)
  | source::rest,state =>
    let first:=capture dataWidth source state
    let later:=copies dataWidth rest first.1
    (later.1,first.2+later.2)

theorem copies_current (dataWidth : Nat) (sources : List Source) (state : State dataWidth) :
    (copies dataWidth sources state).1.current=state.current := by
  induction sources generalizing state with
  | nil => rfl
  | cons source rest ih => exact ih (capture dataWidth source state).1

theorem copies_owned (dataWidth : Nat) (sources : List Source) (state : State dataWidth) (target : Source) :
    (copies dataWidth sources state).1.owned target=
      if target∈sources then state.current.control.bank.bank.incoming target else state.owned target := by
  induction sources generalizing state with
  | nil => simp only [copies,List.not_mem_nil,ite_false]
  | cons source rest ih =>
    change (copies dataWidth rest (capture dataWidth source state).1).1.owned target=_
    rw [ih]
    by_cases same : target=source <;> by_cases member : target∈rest <;>
      simp [capture,same,member]

theorem copies_count (dataWidth : Nat) (sources : List Source) (state : State dataWidth) :
    (copies dataWidth sources state).2=sources.length := by
  induction sources generalizing state with
  | nil => rfl
  | cons source rest ih =>
    change 1+(copies dataWidth rest (capture dataWidth source state).1).2=(source::rest).length
    rw [ih,List.length_cons]
    omega

attribute [local irreducible] copies

def OwnedRep {dataWidth : Nat} (state : State dataWidth) (input : WordHashCallerIngress.Input dataWidth) : Prop :=
  ∀ source,state.owned source=WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)

def withIngress (dataWidth : Nat) (state : State dataWidth)
    (incoming : WordHashCommonBackendIngress.State dataWidth×Nat) : State dataWidth×Nat :=
  (⟨⟨⟨⟨incoming.1,state.current.control.bank.depth⟩,state.current.control.counters⟩,state.current.limit⟩,
    state.owned⟩,incoming.2)

def build (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let incoming:=WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources
    state.current.control.bank.bank
  let staged:=withIngress dataWidth state incoming
  let copied:=copies dataWidth WordHashCommonBackendIngress.sources staged.1
  (copied.1,staged.2+copied.2)

theorem build_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    CoreRep dataWidth (build dataWidth state).1.current.control.bank.bank.backend physical ∧
    Cache dataWidth (build dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (build dataWidth state).1 (WordHashCommonBackendIncomingBuild.input physical) ∧
    (build dataWidth state).2≤203 := by
  let incoming:=WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources
    state.current.control.bank.bank
  let staged:=withIngress dataWidth state incoming
  have hp:=WordHashCommonBackendIncomingBuild.initialized_refines dataWidth state.current.control.bank.bank physical h cache
  have hc:=copies_current dataWidth WordHashCommonBackendIngress.sources staged.1
  refine ⟨?_,?_,?_,?_⟩
  · change CoreRep dataWidth (copies dataWidth WordHashCommonBackendIngress.sources staged.1).1.current.control.bank.bank.backend physical
    rw [hc]
    exact hp.1
  · change Cache dataWidth (copies dataWidth WordHashCommonBackendIngress.sources staged.1).1.current.control.bank.bank.backend
    rw [hc]
    exact hp.2.1
  · intro source
    have ho:=copies_owned dataWidth WordHashCommonBackendIngress.sources staged.1 source
    rw [ite_eq_left (WordHashCommonBackendIngress.sources_complete source)] at ho
    exact ho.trans (hp.2.2.1 source)
  · change incoming.2+(copies dataWidth WordHashCommonBackendIngress.sources staged.1).2≤203
    rw [copies_count,WordHashCommonBackendIngress.sources_length]
    have hn : incoming.2≤174 := hp.2.2.2
    omega

theorem build_preserves (dataWidth : Nat) (state : State dataWidth) :
    (build dataWidth state).1.current.control.bank.depth=state.current.control.bank.depth ∧
    (build dataWidth state).1.current.control.counters=state.current.control.counters ∧
    (build dataWidth state).1.current.limit=state.current.limit ∧
    (build dataWidth state).1.current.control.bank.bank.backend.extra .address=
      state.current.control.bank.bank.backend.extra .address := by
  let incoming:=WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources
    state.current.control.bank.bank
  have hc:=copies_current dataWidth WordHashCommonBackendIngress.sources (withIngress dataWidth state incoming).1
  have hd:=congrArg (fun current : WordHashCommonBackendControlLimit.State dataWidth=>current.control.bank.depth) hc
  have hk:=congrArg (fun current : WordHashCommonBackendControlLimit.State dataWidth=>current.control.counters) hc
  have hl:=congrArg (fun current : WordHashCommonBackendControlLimit.State dataWidth=>current.limit) hc
  have ha:=congrArg (fun current : WordHashCommonBackendControlLimit.State dataWidth=>current.control.bank.bank.backend.extra .address) hc
  exact ⟨hd,hk,hl,ha.trans (WordHashCommonBackendIncomingBuild.profile_address dataWidth WordHashCommonBackendIngress.sources
    state.current.control.bank.bank)⟩

attribute [local irreducible] build

def start (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let saved:=WordHashCommonBackendControlLimit.save dataWidth state.current
  let staged : State dataWidth:=⟨saved.1,state.owned⟩
  let captured:=build dataWidth staged
  (captured.1,saved.2+captured.2)

theorem start_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    CoreRep dataWidth (start dataWidth state).1.current.control.bank.bank.backend physical ∧
    Cache dataWidth (start dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (start dataWidth state).1 (WordHashCommonBackendIncomingBuild.input physical) ∧
    (start dataWidth state).1.current.limit=WordHashCommonRAM.data (layout dataWidth budget)
      (WordHashCommonBackendArgumentStage.limit physical) ∧
    (start dataWidth state).2≤209 := by
  let staged : State dataWidth:=⟨(WordHashCommonBackendControlLimit.save dataWidth state.current).1,state.owned⟩
  have hs:=WordHashCommonBackendControlLimit.save_refines dataWidth state.current physical h cache
  have hc:=build_correct_cost dataWidth staged physical hs.1 hs.2.1
  have hl:=(build_preserves dataWidth staged).2.2.1
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hl.trans hs.2.2.1,Nat.add_le_add hs.2.2.2 hc.2.2.2⟩

attribute [local irreducible] start

def withControl (dataWidth : Nat) (state : State dataWidth)
    (result : WordHashCommonBackendControlState.State dataWidth×Nat) : State dataWidth×Nat :=
  (⟨(WordHashCommonBackendControlLimit.replaceControl dataWidth state.current result).1,state.owned⟩,result.2)

theorem with_control_preserves (dataWidth : Nat) (state : State dataWidth)
    (result : WordHashCommonBackendControlState.State dataWidth×Nat) :
    (withControl dataWidth state result).1.owned=state.owned ∧
    (withControl dataWidth state result).1.current.limit=state.current.limit :=
  ⟨rfl,WordHashCommonBackendControlLimit.replace_keeps_limit dataWidth state.current result⟩

def boot (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let prepared:=start dataWidth state
  let initialized:=withControl dataWidth prepared.1
    (WordHashCommonBackendControlInit.boot dataWidth prepared.1.current.control)
  (initialized.1,prepared.2+initialized.2)

theorem boot_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    WordHashCommonBackendControlState.Rep (boot dataWidth state).1.current.control
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) ∧
    Cache dataWidth (boot dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (boot dataWidth state).1 (WordHashCommonBackendIncomingBuild.input physical) ∧
    (boot dataWidth state).1.current.limit=WordHashCommonRAM.data (layout dataWidth budget)
      (WordHashCommonBackendArgumentStage.limit physical) ∧
    (boot dataWidth state).2≤233 := by
  let prepared:=(start dataWidth state).1
  let initialized:=WordHashCommonBackendControlInit.boot dataWidth prepared.current.control
  have hs:=start_correct_cost dataWidth state physical h cache
  have hb:=WordHashCommonBackendControlInit.initialize_refines dataWidth prepared.current.control physical hs.1 hs.2.1
  have hp:=with_control_preserves dataWidth prepared initialized
  refine ⟨hb.1,hb.2.1,?_,hp.2.trans hs.2.2.2.1,Nat.add_le_add hs.2.2.2.2 hb.2.2⟩
  intro source
  exact (congrArg (fun owned=>owned source) hp.1).trans (hs.2.2.1 source)

end DynamicLexBFS.WordHashCommonBackendOwnedCaller
