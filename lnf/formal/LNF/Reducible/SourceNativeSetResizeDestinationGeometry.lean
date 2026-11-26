module

import LNF.Reducible.SourceNativeIntegerContextGraphAdd
public import LNF.Reducible.SourceNativeSetTableGeometry

public section

/-! The actual selected table geometry derives separation from initial owned
client views. Original storage uses its original extent, inline storage the
real object subview, and fresh storage its actual allocator contract. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeSetCurrentTableGeometry_view_disjoint (allocations : List NativeWordBuffer)
    (object original oldSlots : Nat) (result : NativeSetResizeDriverResult V)
    (geometry : NativeSetCurrentTableGeometry allocations object original oldSlots result)
    (kept : NativeWordBuffer) (owned : NativeWordOwns allocations kept)
    (objectSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept)
    (oldSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer original oldSlots) kept) :
    NativeWordBuffersDisjoint (nativeSetTableBuffer result.destination result.state.array.entries.length) kept := by
  rcases geometry with originalRange | smallRange | freshRange
  · rw [originalRange.1, originalRange.2]
    exact oldSeparate
  · rw [smallRange.1, smallRange.2]
    exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl kept) objectSeparate
  · exact freshRange kept owned

end LNF.Reducible
