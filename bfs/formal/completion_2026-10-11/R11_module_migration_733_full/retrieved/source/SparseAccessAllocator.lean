module
public import SparseAccessProgram

@[expose] public section


set_option autoImplicit false

/-! A source-shaped allocator instruction program. Reads are cached before
    branching; successor/predecessor and equality are explicit instructions.
    Range patches contain a fixed three-word record, and packing is a
    fixed-size primitive. Arbitrary continuation cost is not hidden here. -/
namespace DynamicLexBFS.SparseAccessAllocator
open SparseIntervalPool SparseAccessProgram

def modify (key : Nat) (f : Range → Range) : Program Unit :=
  .equal key 0 (.ret ()) (.range key fun value => match value with
    | none => .ret ()
    | some range => .write (.range key (some (f range))) (.ret ()))

def unlink (key : Nat) (range : Range) : Program Unit :=
  bind (modify range.previous (fun node => {node with following:=range.following})) fun _ =>
  bind (modify range.following (fun node => {node with previous:=range.previous})) fun _ =>
  .head fun oldHead =>
  .equal range.previous 0
    (.write (.first range.following) (.write (.range key none) (.write (.endpoint range.upper none) (.pack (.ret ())))))
    (.write (.first oldHead) (.write (.range key none) (.write (.endpoint range.upper none) (.pack (.ret ())))))

def shift (old new : Nat) (range : Range) : Program Unit :=
  bind (modify range.previous (fun node => {node with following:=new})) fun _ =>
  bind (modify range.following (fun node => {node with previous:=new})) fun _ =>
  .head fun oldHead =>
  .equal range.previous 0
    (.write (.first new) (.write (.range old none) (.write (.range new (some range))
      (.write (.endpoint range.upper (some new)) (.pack (.ret ()))))))
    (.write (.first oldHead) (.write (.range old none) (.write (.range new (some range))
      (.write (.endpoint range.upper (some new)) (.pack (.ret ()))))))

def allocate : Program Nat :=
  .head fun first => .equal first 0
    (.capacity fun capacity => .successor capacity fun handle =>
      .write (.capacity handle) (.write (.live handle true) (.pack (.ret handle))))
    (.range first fun value => match value with
      | none => .pack (.ret 0)
      | some range =>
          .equal first range.upper
            (bind (unlink first range) fun _ => .write (.live first true) (.pack (.ret first)))
            (.successor first fun new =>
              bind (shift first new range) fun _ => .write (.live first true) (.pack (.ret first))))

def insertRange (handle : Nat) : Program Unit :=
  .head fun first =>
  bind (modify first (fun range => {range with previous:=handle})) fun _ =>
    .write (.first handle) (.write (.range handle (some ⟨handle,0,first⟩))
      (.write (.endpoint handle (some handle)) (.pack (.ret ()))))

def extend (key upper : Nat) : Program Unit :=
  .range key fun value => match value with
    | none => .pack (.ret ())
    | some range =>
      .write (.range key (some {range with upper:=upper}))
        (.write (.endpoint range.upper none) (.write (.endpoint upper (some key)) (.pack (.ret ()))))

def release (handle : Nat) : Program Unit :=
  .live handle fun live =>
  .control (if live then
    .predecessor handle fun leftKey =>
    .endpoint leftKey fun left =>
    .successor handle fun rightKey =>
    .range rightKey fun right =>
    .control (bind (match left,right with
      | none,none => insertRange handle
      | some start,none => extend start handle
      | none,some range => shift rightKey handle range
      | some start,some range => bind (unlink rightKey range) fun _ => extend start range.upper)
      fun _ => .write (.live handle false) (.pack (.ret ())))
    else .pack (.ret ()))

end DynamicLexBFS.SparseAccessAllocator
