module
public import PaperWholeSpaceMemberInventory
public import PaperWholeSpaceRequestPeak

@[expose] public section

/-! S04.space / LEX:complexity:certificate_space. Preserve the encoded
vertex universe and default omission at each actual member-link request.
The next write address comes from the pointer that the program reads. -/
namespace DynamicLexBFS.PaperWholeSpaceMemberInventory
open PaperHashBuckets PaperHashChain PaperWordStore PaperWordKeys PaperLinearCursor
open PaperWholeSpaceRequestStates PaperRequestProgram PaperIndexedWordModel

theorem frame_canonical (bits : Nat) (vertices : List Nat) (old new : List Entry)
    (frame : PaperIndexedWordFrame.Keeps (fun q => ∃ back address,
      address < 2^bits ∧ q = pack bits (tag back) 1 address) old new)
    (canonical : Canonical bits vertices old) : Canonical bits vertices new := by
  intro back address value bound present
  rw [frame _ ⟨back,address,bound,rfl⟩] at present
  exact canonical back address value bound present

theorem write_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (back : Bool) (address value : Nat) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (addressBound : address<2^bits) (valueBound : value<2^bits)
    (addressAllowed : Allowed vertices address) (valueAllowed : Allowed vertices value)
    (canonical : Canonical bits vertices records) :
    Canonical bits vertices (after records (putAction width bits 1 none back address value)) := by
  have hval : ∀ v, stored none address value=some v → v<2^width := by
    intro v he
    by_cases hv : value=address
    · simp only [stored,Option.getD_none,hv,ite_true] at he
      cases he
    · have eq : value=v := by simpa only [stored,Option.getD_none,hv,ite_false,Option.some.injEq] using he
      have powers := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)
      omega
  intro direction query result queryBound found
  rw [putAction,edit_lookup records _ _ hval,key_value bits 1 back address hw row addressBound] at found
  by_cases same : pack bits (tag direction) 1 query = pack bits (tag back) 1 address
  · have fields := pack_injective bits _ 1 query _ 1 address row queryBound row addressBound same
    have queryEq := fields.2.2
    subst query
    rw [update,ite_eq_left same] at found
    by_cases equal : value=address
    · simp only [stored,Option.getD_none,equal,ite_true] at found
      cases found
    · have eq : value=result := by simpa only [stored,Option.getD_none,equal,ite_false,Option.some.injEq] using found
      exact ⟨addressAllowed,eq ▸ valueAllowed,eq ▸ equal⟩
  · rw [update_other _ _ _ _ same] at found
    exact canonical direction query result queryBound found

theorem read_canonical (bits : Nat) (vertices : List Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (back : Bool) (a : Nat)
    (represented : Rep bits 1 none records heap) (domain : a<2^bits)
    (allowed : Allowed vertices a) (canonical : Canonical bits vertices records) :
    Allowed vertices (field heap back a) := by
  have value := represented back a domain
  change (lookup records (pack bits (tag back) 1 a)).getD a = field heap back a at value
  cases read : lookup records (pack bits (tag back) 1 a) with
  | none =>
    rw [read] at value
    exact value ▸ allowed
  | some v =>
    rw [read] at value
    exact value ▸ (canonical back a v domain read).2.1

theorem read_unchanged {width : Nat} (bits : Nat) (ok : List Entry → Prop)
    (back : Bool) (a : Nat) (records : List Entry) (c : Cursor) (h : ok records) :
    Throughout ok (PaperIndexedWordProgram.read width bits 1 none back a) c records :=
  ⟨h,h⟩

theorem unlink_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (a : Nat) (c : Cursor)
    (represented : Rep bits 1 none records heap) (closed : Closed bits heap)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (domain : a<2^bits)
    (allowed : Allowed vertices a) (canonical : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (PaperIndexedWordProgram.unlink width bits 1 none a) c records := by
  have prevAllowed := read_canonical bits vertices records heap true a represented domain allowed canonical
  have nextAllowed := read_canonical bits vertices records heap false a represented domain allowed canonical
  have prevBound := closed true a domain
  have nextBound := closed false a domain
  let r1 := after records (putAction width bits 1 none false (heap.prev a) (heap.next a))
  have s1 : Canonical bits vertices r1 :=
    write_canonical bits vertices records false _ _ hw row prevBound nextBound prevAllowed nextAllowed canonical
  have s2 := write_canonical bits vertices r1 true _ _ hw row nextBound prevBound nextAllowed prevAllowed s1
  simp only [PaperIndexedWordProgram.unlink,charge_iff,bind_iff,
    PaperIndexedWordProgram.read_meaning bits 1 none records heap true a _ represented hw row domain,
    PaperIndexedWordProgram.read_meaning bits 1 none records heap false a _ represented hw row domain,
    read_unchanged bits _ _ _ _ _ canonical, PaperIndexedWordProgram.write,Throughout,meaning,field]
  repeat' first | assumption | trivial | constructor

theorem insert_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat) (c : Cursor)
    (represented : Rep bits 1 none records heap) (closed : Closed bits heap)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (pivotBound : pivot<2^bits) (freshBound : fresh<2^bits)
    (pivotAllowed : Allowed vertices pivot) (freshAllowed : Allowed vertices fresh)
    (canonical : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (PaperIndexedWordProgram.insertBefore width bits 1 none pivot fresh) c records := by
  have prevAllowed := read_canonical bits vertices records heap true pivot represented pivotBound pivotAllowed canonical
  have prevBound := closed true pivot pivotBound
  let r1 := after records (putAction width bits 1 none false (heap.prev pivot) fresh)
  let r2 := after r1 (putAction width bits 1 none false fresh pivot)
  let r3 := after r2 (putAction width bits 1 none true pivot fresh)
  have s1 : Canonical bits vertices r1 :=
    write_canonical bits vertices records false _ _ hw row prevBound freshBound prevAllowed freshAllowed canonical
  have s2 : Canonical bits vertices r2 :=
    write_canonical bits vertices r1 false _ _ hw row freshBound pivotBound freshAllowed pivotAllowed s1
  have s3 : Canonical bits vertices r3 :=
    write_canonical bits vertices r2 true _ _ hw row pivotBound freshBound pivotAllowed freshAllowed s2
  have s4 := write_canonical bits vertices r3 true _ _ hw row freshBound prevBound freshAllowed prevAllowed s3
  simp only [PaperIndexedWordProgram.insertBefore,charge_iff,bind_iff,
    PaperIndexedWordProgram.read_meaning bits 1 none records heap true pivot _ represented hw row pivotBound,
    read_unchanged bits _ _ _ _ _ canonical,PaperIndexedWordProgram.write,Throughout,meaning,field]
  repeat' first | assumption | trivial | constructor

end DynamicLexBFS.PaperWholeSpaceMemberInventory
