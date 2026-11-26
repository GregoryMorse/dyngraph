module
public import WordHashArenaSlotController

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaEpoch
open WordHashLookupPacket WordHashArenaMode
abbrev Descriptor (width : Nat) := WordHashArenaEntry.Request width
abbrev Names := Bool → Nat
abbrev Catalog (width : Nat) := Nat → Option (Descriptor width)

def Tagged {width : Nat} (catalog : Catalog width) (names : Names) (state : State width) : Prop :=
  match state.layout with
  | .single cap hash slot => catalog (names slot)=some ⟨cap,hash⟩
  | .active oc nc oh nh os ns => catalog (names os)=some ⟨oc,oh⟩ ∧ catalog (names ns)=some ⟨nc,nh⟩

def Fresh {width : Nat} (next : Nat) (catalog : Catalog width) : Prop :=
  ∀ epoch,next≤epoch → catalog epoch=none

-- Observe creation from the actual prepared state's descriptor and lane.
def birth {width : Nat} (current : State width) : Option (State width) → Option (Bool × Descriptor width)
  | none => none
  | some prepared =>
    match current.layout with
    | .active _ _ _ _ _ _ => none
    | .single _ _ oldSlot =>
      match prepared.layout with
      | .active _ cap _ hash _ slot => some (slot,⟨cap,hash⟩)
      | .single cap hash slot => if slot=oldSlot then none else some (slot,⟨cap,hash⟩)

def prepareBirth {width : Nat} (limit : Nat) (state : State width) (supply : Option (Descriptor width)) :=
  birth (normalize state) (WordHashArenaController.prepare limit state supply)

def recordNames {width : Nat} (epoch : Nat) (creation : Option (Bool × Descriptor width)) (names : Names) : Names :=
  match creation with
  | none => names
  | some (slot,_) => fun lane=>if lane=slot then epoch else names lane

def recordCatalog {width : Nat} (epoch : Nat) (creation : Option (Bool × Descriptor width)) (catalog : Catalog width) : Catalog width :=
  match creation with
  | none => catalog
  | some (_,descriptor) => fun index=>if index=epoch then some descriptor else catalog index

def OptionalTagged {width : Nat} (catalog : Catalog width) (names : Names) : Option (State width) → Prop
  | none => True
  | some state => Tagged catalog names state

theorem existing_before {width : Nat} (next epoch : Nat) (catalog : Catalog width) (descriptor : Descriptor width)
    (hf : Fresh next catalog) (he : catalog epoch=some descriptor) : epoch<next := by
  by_cases h : epoch<next
  · exact h
  · have hn:=hf epoch (by omega)
    rw [he] at hn;cases hn

theorem record_fresh {width : Nat} (next : Nat) (creation : Option (Bool × Descriptor width)) (catalog : Catalog width)
    (hf : Fresh next catalog) : Fresh (next+1) (recordCatalog next creation catalog) := by
  intro epoch he
  cases creation with
  | none => exact hf epoch (by omega)
  | some value =>
    rcases value with ⟨slot,descriptor⟩
    have hn : epoch≠next:=by omega
    simp only [recordCatalog,hn,ite_false]
    exact hf epoch (by omega)

theorem same_layout_tagged {width : Nat} (catalog : Catalog width) (names : Names) (left right : State width)
    (ht : Tagged catalog names left) (hl : right.layout=left.layout) : Tagged catalog names right := by
  unfold Tagged
  rw [hl]
  exact ht

theorem normalize_tagged {width : Nat} (catalog : Catalog width) (names : Names) (state : State width)
    (ht : Tagged catalog names state) : Tagged catalog names (normalize state) := by
  cases hl : state.layout with
  | single cap hash slot => simpa only [normalize,hl] using ht
  | active oc nc oh nh os ns =>
    change (match state.layout with | .single cap hash slot=>_ | .active oc nc oh nh os ns=>_) at ht
    rw [hl] at ht
    by_cases hz : state.count.val=0
    · simpa only [normalize,hl,hz,ite_true,Tagged] using ht.2
    · simpa only [normalize,hl,hz,ite_false] using (show Tagged catalog names state from by simpa only [Tagged,hl] using ht)

theorem enter_tagged {width : Nat} (next cap : Nat) (state : State width) (hash : Word width → Fin cap) (slot newSlot : Bool)
    (request : Descriptor width) (arena : WordHashArena.State width) (catalog : Catalog width) (names : Names)
    (hl : state.layout=.single cap hash slot) (ht : Tagged catalog names state) (hf : Fresh next catalog) (hne : slot≠newSlot) :
    Tagged (recordCatalog next (some (newSlot,request)) catalog) (recordNames next (some (newSlot,request)) names)
      (WordHashArenaEntry.enter state cap hash slot request arena newSlot) := by
  have hold : catalog (names slot)=some ⟨cap,hash⟩:=by simpa only [Tagged,hl] using ht
  have hb:=existing_before next (names slot) catalog ⟨cap,hash⟩ hf hold
  have he : names slot≠next:=by omega
  simp only [Tagged,WordHashArenaEntry.enter,recordNames,recordCatalog,hne,he,ite_false,ite_true]
  exact ⟨hold,True.intro⟩

theorem birth_enter {width : Nat} (cap : Nat) (state : State width) (hash : Word width → Fin cap) (slot newSlot : Bool)
    (request : Descriptor width) (arena : WordHashArena.State width)
    (hl : state.layout=.single cap hash slot) (hne : slot≠newSlot) :
    birth state (some (normalize (WordHashArenaEntry.enter state cap hash slot request arena newSlot)))=some (newSlot,request) := by
  by_cases hz : state.count.val=0
  · simp [birth,normalize,WordHashArenaEntry.enter,hl,hz,Ne.symm hne]
  · simp [birth,normalize,WordHashArenaEntry.enter,hl,hz]

theorem prepare_tagged {width : Nat} (limit next : Nat) (state : State width) (supply : Option (Descriptor width))
    (catalog : Catalog width) (names : Names) (ho : Owned limit state) (ht : Tagged catalog names state) (hf : Fresh next catalog) :
    OptionalTagged (recordCatalog next (prepareBirth limit state supply) catalog)
      (recordNames next (prepareBirth limit state supply) names) (WordHashArenaController.prepare limit state supply) := by
  have htag:=normalize_tagged catalog names state ht
  have hown:=normalize_owned limit state ho
  unfold prepareBirth WordHashArenaController.prepare
  dsimp only
  generalize he : normalize state=current at htag hown ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oc nc oh nh os ns => exact htag
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    cases hs : WordHashLazySchedule.target count.val cap with
    | none => simpa only [hs,birth,recordCatalog,recordNames,OptionalTagged,ite_true] using htag
    | some destination =>
      simp only [hs]
      cases supply with
      | none => exact True.intro
      | some request =>
        by_cases hd : request.cap=destination
        · subst destination
          simp only [ite_true]
          cases hr : WordHashArena.reserve limit request.cap arena with
          | none => exact True.intro
          | some allocated =>
            rcases allocated with ⟨newArena,newSlot⟩
            have hnew:=WordHashArenaEntry.enter_owned limit s cap hash slot rfl hown request newArena newSlot hr
            have hne : slot≠newSlot:=hnew.2.2.2.2.1
            have hb:=birth_enter cap s hash slot newSlot request newArena rfl hne
            have ht':=enter_tagged next cap s hash slot newSlot request newArena catalog names rfl htag hf hne
            have hn:=normalize_tagged _ _ _ ht'
            dsimp only [s] at hb hn
            rw [hb]
            exact hn
        · simp only [hd,ite_false];exact True.intro

def metadata {width : Nat} (creation : Option (Bool × Descriptor width)) : Option (Bool × Nat) :=
  creation.map (fun pair=>(pair.1,pair.2.cap))

theorem birth_metadata_coupled {width : Nat} (limit : Nat) (left right : State width) (lp rp : Option (State width))
    (hc : WordHashArenaSlots.Aligned limit left right) (hp : WordHashArenaSlotController.OptionalAligned limit lp rp) :
    metadata (birth left lp)=metadata (birth right rp) := by
  cases lp with
  | none => cases rp <;> first | rfl | cases hp
  | some l =>
    cases rp with
    | none => cases hp
    | some r =>
      change WordHashArenaSlots.Aligned limit l r at hp
      have hs:=hc.2.2
      cases hl : left.layout with
      | active oc nc oh nh os ns =>
        cases hr : right.layout with
        | single cap hash slot => simp only [WordHashArenaSlots.Shape,hl,hr] at hs
        | active roc rnc roh rnh ros rns => simp only [birth,hl,hr,metadata,Option.map_none]
      | single cap hash slot =>
        cases hr : right.layout with
        | active oc nc oh nh os ns => simp only [WordHashArenaSlots.Shape,hl,hr] at hs
        | single rcap rhash rslot =>
          simp only [WordHashArenaSlots.Shape,hl,hr] at hs
          have hslot:=hs.2.1
          subst rslot
          have hn:=hp.2.2
          cases hpl : l.layout with
          | single lc lh ls =>
            cases hpr : r.layout with
            | active oc nc oh nh os ns => simp only [WordHashArenaSlots.Shape,hpl,hpr] at hn
            | single rc rh rs =>
              simp only [WordHashArenaSlots.Shape,hpl,hpr] at hn
              have he:=hn.1;have hf:=hn.2.1
              subst rc;subst rs
              by_cases he : ls=slot <;> simp [birth,metadata,hl,hr,hpl,hpr,he]
          | active oc nc oh nh os ns =>
            cases hpr : r.layout with
            | single rc rh rs => simp only [WordHashArenaSlots.Shape,hpl,hpr] at hn
            | active roc rnc roh rnh ros rns =>
              simp only [WordHashArenaSlots.Shape,hpl,hpr] at hn
              have he:=hn.2.1;have hf:=hn.2.2.2.1
              subst rnc;subst rns
              simp only [birth,hl,hr,hpl,hpr,metadata,Option.map_some]

def CapsAligned {width : Nat} (left right : Catalog width) : Prop :=
  ∀ epoch,(left epoch).map WordHashArenaEntry.Request.cap=(right epoch).map WordHashArenaEntry.Request.cap

theorem record_coupled {width : Nat} (next : Nat) (left right : Option (Bool × Descriptor width))
    (names : Names) (lc rc : Catalog width) (hm : metadata left=metadata right) (hc : CapsAligned lc rc) :
    recordNames next left names=recordNames next right names ∧
      CapsAligned (recordCatalog next left lc) (recordCatalog next right rc) := by
  cases left with
  | none =>
    cases right with
    | none => exact ⟨rfl,hc⟩
    | some value => simp only [metadata,Option.map_none,Option.map_some] at hm;cases hm
  | some l =>
    cases right with
    | none => simp only [metadata,Option.map_none,Option.map_some] at hm;cases hm
    | some r =>
      rcases l with ⟨ls,ld⟩;rcases r with ⟨rs,rd⟩
      have he:=Option.some.inj hm
      have hs:=congrArg Prod.fst he
      have hd:=congrArg Prod.snd he
      dsimp only at hs hd
      subst rs
      refine ⟨rfl,?_⟩
      intro epoch
      by_cases hx : epoch=next
      · simp only [recordCatalog,hx,ite_true,Option.map_some]
        exact congrArg some hd
      · simp only [recordCatalog,hx,ite_false]
        exact hc epoch

end DynamicLexBFS.WordHashArenaEpoch
