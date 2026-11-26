module
public import PaperVerifierMapCheck

@[expose] public section

namespace DynamicLexBFS.PaperVerifierMapFrames
open PaperHashBuckets PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWriteScope PaperVerifierMapBasic

theorem writes_mono {width : Nat} {α : Type} (small large : Nat → Prop) (p : Program width α)
    (hp : Writes small p) (hsub : ∀ q,small q → large q) : Writes large p := by
  induction p with
  | halt answer words => exact True.intro
  | ask action words next ih =>
    refine ⟨?_,fun answer => ih answer (hp.2 answer)⟩
    cases action with
    | get k => exact True.intro
    | put k value => exact hsub k.val hp.1
    | erase k => exact hsub k.val hp.1

theorem check_writes {width : Nat} (bits tag expectedOwner observedOwner bagOwner : Nat) (domain : List Nat) (rows : List (Nat × Nat))
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : observedOwner<2^bits) (hb : bagOwner<2^bits)
    (hd : ∀ q,q∈domain → q<2^bits) (hr : ∀ row,row∈rows → row.1<2^bits) :
    Writes (fun q => Region bits tag observedOwner q ∨ Region bits tag bagOwner q)
      (PaperVerifierMapCheck.check width bits tag expectedOwner observedOwner bagOwner domain rows) := by
  let region := fun q => Region bits tag observedOwner q ∨ Region bits tag bagOwner q
  have hs := writes_mono _ region _ (PaperVerifierMapInit.sweep_writes (width:=width) bits tag observedOwner none domain hw ht ho hd) (fun _ h => Or.inl h)
  have hi := writes_mono _ region _ (install_writes (width:=width) bits tag observedOwner rows hw ht ho hr) (fun _ h => Or.inl h)
  have hk : ∀ q,q∈rows.map Prod.fst → q<2^bits := by
    intro q hq;obtain ⟨row,hrow,heq⟩ := List.mem_map.mp hq;subst q;exact hr row hrow
  have hb' := writes_mono _ region _ (PaperVerifierCountFrames.bag_writes (width:=width) bits tag bagOwner (rows.map Prod.fst) domain hw ht hb hk hd) (fun _ h => Or.inr h)
  simp only [PaperVerifierMapCheck.check,PaperVerifierMapSource.keys_exact]
  apply charge_writes _ _ _
  apply bind_writes _ _ _ hs
  intro _
  apply bind_writes _ _ _ hi
  intro _
  apply bind_writes _ _ _ hb'
  intro _
  exact bind_writes _ _ _ (PaperVerifierMapAgrees.agrees_writes _ _ _ _ _ region) (fun _ => True.intro)

theorem check_frame {width : Nat} (bits tag expectedOwner observedOwner bagOwner keptOwner : Nat)
    (domain : List Nat) (rows : List (Nat × Nat)) (keptDomain : Nat → Prop) (M : RawMapCheck.Index Nat Nat)
    (records : List Entry) (c : Cursor) (hm : Rep bits tag keptOwner keptDomain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : observedOwner<2^bits) (hb : bagOwner<2^bits) (hk : keptOwner<2^bits)
    (hneO : keptOwner≠observedOwner) (hneB : keptOwner≠bagOwner)
    (hd : ∀ q,q∈domain → q<2^bits) (hr : ∀ row,row∈rows → row.1<2^bits) (hkd : ∀ q,keptDomain q → q<2^bits) :
    Rep bits tag keptOwner keptDomain
      (meaning (PaperVerifierMapCheck.check width bits tag expectedOwner observedOwner bagOwner domain rows) c records).records M := by
  intro q hq
  have hs := check_writes (width:=width) bits tag expectedOwner observedOwner bagOwner domain rows hw ht ho hb hd hr
  have hn : ¬(Region bits tag observedOwner (pack bits tag keptOwner q) ∨ Region bits tag bagOwner (pack bits tag keptOwner q)) := by
    intro he
    exact he.elim (other_region bits tag observedOwner tag keptOwner q ho hk (hkd q hq) (Or.inr hneO))
      (other_region bits tag bagOwner tag keptOwner q hb hk (hkd q hq) (Or.inr hneB))
  rw [meaning_frame _ _ records c _ hs hn]
  exact hm q hq

end DynamicLexBFS.PaperVerifierMapFrames
