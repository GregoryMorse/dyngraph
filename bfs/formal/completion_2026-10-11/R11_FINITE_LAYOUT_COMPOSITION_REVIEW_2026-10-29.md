# Concrete storage reconciliation

The submitted layout screens 702/703 concern a mathematically separate
85-CPU-word plus 49-position-word layout. They do not establish compatibility
with the actual callback pipeline. Do not substitute their addresses into it.

The existing pipeline already constructs, reads and preserves a physical
directory: `WordHashCommonROMDirectoryIndex.values_length = 98` stores both
position and length for each of 49 entries. Its start is
`6*PlanCatalogue.capacity+1`; the preceding word is the live ROM control header.
`ROMNativeCall.invoke` calls `ROMDirectoryCall.invoke`, and the existing
`Cache` explicitly includes both the directory and the installed ROM image.
The earlier description of physical directory reads as wholly outstanding
was inaccurate. Those existing constructions and reads must be reused.

Consequently the unsubmitted `R11_native_finite_storage_drafts_2026-10-29`
component is withdrawn. Its source is retained as uncompiled draft history.
It must not be launched, included in a verified pipeline, or counted as proof.

The next component places only the actual 85-word CPU bank after the entire
existing reserved block. It keeps the current layout, word width and budget.
The generic `ROMLayout.extra_fits` theorem has enough existing width slack to
derive the enlarged live address range. Required exits are actual writes,
readback, no wrap, separation from ALL reserved words, and preservation of the
existing header, 98-word directory, ROM image and original typed regions.
Callback preservation must refer to the actual existing native call.

This does not close finite encoding/execution of all enclosing controllers,
cold source/code construction and ownership, allocation/deallocation/lifetimes,
total simultaneous RAM, graph runtime or either paper's final verification.
No runtime, manuscript, benchmark, quota or acceptance criterion changes here.
