# Ordinary BFS model and corrected claims

The vertex set is finite and fixed. The input enumeration has no duplicates,
contains every vertex, and supplies exact duplicate-free adjacency rows. Each
update changes one ordered pair, with the same distinguished root throughout
the history. A previously undiscovered vertex remains in the input universe.
`OrdinaryBFSPaperHistory.initialized_paper_history` takes these inputs and
produces the initialized execution. `OrdinaryBFSMixedStepRecords.step_records`
derives a successful step from the maintained invariant and supplied edit.

## Storage and primitive operations

The ordinary bound uses the unit-dictionary word-RAM of the accounting section.
The state has direct child handles, cached row sizes, forward and inverse BFS
numbering, and indexed level boundaries. A graph edit writes both adjacency
indexes. Indexed map lookups are ADT operations. A child handle identifies a
single owned entry and gives direct access to its next link. The
actual row walks, materialized rows, boundary appends and removals, journal
visits, and parent-pointer walks are charged where they execute. The
certificate proof uses list views and support witnesses to specify the live
indexed representation. Those proof witnesses add no heap records.

The word-RAM charge separates the dictionary implementation from the
algorithm. LexBFS's hashing theorem uses a separate probability model and
retained-seed hypotheses. A global polynomial word-domain reconciliation
belongs to S01.model and the final statement audit.

## Corrected accounting

| Symbol | Counter on the executable call |
| --- | --- |
| P | Numbered owner-loop visits in insertion and deletion repair, including fast-path dispatch. |
| C | Child and queued-candidate iterations, plus each old-subtree visit in the deletion prescan. |
| Q | Entries examined in the reverse cleanup log, including entries that are kept. |
| X | Successor entries examined by insertion and predecessor entries examined by deletion. |
| L | Processed sweep layers, including the deletion prescan layers. |
| B | Boundary-array writes, appends, and removed entries. |
| H | Parent-pointer reads inside ancestry tests. Their constant tests are charged to the enclosing predecessor visit or pointer read. |

`OrdinaryBFSUpdateAccounting.indexed_update_accounting` bounds a single
call, including the graph edit, by `4116*(1+P+C+Q+X+L+B+H)`. Its two
certificate branches use the actual `insertMetered` and `deleteMetered`
results. `OrdinaryBFSPaperHistory.update_reads` identifies the same metered
return used by its read trace. `OrdinaryBFSIndexedInsertionParent.parent_fast_refines`
checks the constant owner skip and `OrdinaryBFSIndexedEmission.edit_units`
checks the constant tree edit used by an emission. The deletion charges
run each owner arm and include writes to the numbered state.

`OrdinaryBFSStaticAndSetup.static_bfs` gives a static FIFO charge at most
`20*(1+n+m)` and the row-by-row `9n+1` additional-record trace.
`OrdinaryBFSPaperSpace.initialized_storage_and_history` includes registration
of the supplied adjacency entries and charges the initialized mixed execution
at most `120*(1+n+m₀) + 4116*Σvolume`, where `m₀` is the initial arc count.

The v1 affected-set bound is refuted by the numbering family. The
v1 per-update `O(n+m)` bound and distinct-vertex or distinct-edge visit bounds
are superseded. The current theorem counts multiplicities, including level
assignments and visits for unchanged-parent vertices.

## Storage, query and witness clauses

| Claim | Exact checked declaration and consequence |
| --- | --- |
| BFS:14 | `OrdinaryBFSPersistentRecords.persistent_records` counts the retained certificate within `12n` records. Both adjacency indexes with the certificate use at most `16n+4m` at a published state. |
| BFS:14, candidate index | `OrdinaryBFSPaperSpace.metered_candidate_entries` ties the same deletion's actual prescan and its returned index to a cap of `m` occupied candidate keys, with `m` measured in the edited graph. `OrdinaryBFSPrescanPhaseSpace.prescan_phases` and its entry proofs supply the same cap at every examined predecessor. |
| BFS:14, update workspace | `OrdinaryBFSInsertionLifetime.insertion_lifetime` and `OrdinaryBFSDeletionLifetimeRecords.tree_deletion_records` follow the indexed phases with resident graph indexes, temporary rows and journals, and intermediate tree edits. `OrdinaryBFSPaperSpace.insertion_boundary_overlap` and `deletion_boundary_overlap` count an overlapping replacement boundary in addition to the one-array bound. |
| BFS:17 | `OrdinaryBFSSourceSCCWitness.sparse_quadratic_witness` gives the `k(k+2)` lower bound for separate explicit numberings, and `virtual_root_has_different_domain` identifies the distinct root interface. |
| BFS:34 | `OrdinaryBFSPaperSpace.output_at_cut` uses the actual certificate at a history split. Reachability takes two units. At level `d` the returned shortest path has `d+1` vertices and takes `6d+10` units. An unreachable vertex returns no path in four units. |
| BFS:35 | `OrdinaryBFSFigureWitness.figures_replay` evaluates the initializer and the two illustrated updates and checks the stored fields against the displayed rows. |
| BFS:13 | `OrdinaryBFSUpdateWitnesses` checks actual metered insertion and deletion on four vertices. The internal replacement example changes the old head's parent to a former descendant after another vertex supplies an entering edge. `reached_region_has_entry` proves the need for an external entry whenever a region away from the root remains reachable. |
| BFS:16 and revised numbering witness | `OrdinaryBFSNumberingSweepWitness.family_sweep` checks the guard, changed edge and all `k` first-pass owners in the two-level family. `ArxivBFSNumberingLists.list_numbering_witness` gives the `k-1` changed inverse slots for either permitted first child-block order. |

The stored certificate and temporary update workspace are distinct counts.
Simultaneous record bounds apply to the specified mathematical layout with
array overlap and occupied keys. They are independent of Python allocation
and benchmark measurements.
