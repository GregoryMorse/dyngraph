# Actual iterator prefix and yielded byte bank

## Observed starting state and repaired verification

The retained verification report covers **654 sources / 5,633 roots** under
Lean `leanprover/lean4:v4.35.0-rc3`. Local captured comparison commit is
`2dd6948dc4ad27dab816e72165cbd12817145dd2`.
The latest controller result observed on resume was a failed full audit at
`audit-80fbd3884173.log`: the new yielded-bank proof contained an unresolved
word-heap placeholder. Its failure evidence remains retained. The placeholder,
missing byte-run append lemma and literal byte-event simplifications were fixed.
The explicitly requested SourceRehangTrace setup command exited 0 and passed
262 cached dependencies; reading .lnf-grind/result.json then still showed the
failed full audit. Focused final cursor verification subsequently exited 0
and passed 580 dependencies. Full original audit and immutable checkpoint
observations follow below; neither paper nor the Goal is marked complete.

## Four modules and sixteen registered roots

| Module | Roots | Derived result |
| --- | ---: | --- |
| SourceNativeIntegerIteratorBankFrame | 3 | Initial iterator/payload/type/shared separation; complete byte-frame bank transport |
| SourceNativeIntegerIteratorPrefixBank | 6 | Actual iterator write targets and prefix byte execution with complete bank |
| SourceNativeIntegerIteratorYieldBank | 3 | Byte-run composition and SAME literal yielded-key INCREF bank |
| SourceNativeIntegerIteratorCursorBank | 4 | Current-population cursor construction and SAME produced yielded byte bank/population |

The first module derives counter separation as a subview of actual whole
integer payload separation. Byte frames protect all initialized integer, hash,
rich-slot, reference, type, thread and Boolean fields and decode the same
registered integer values. Padding need not be initialized.

The second module follows actual guard, scan and advance constructors. Key
tests and scan loads are read-only; size-change and normal advance stores
write only the actual iterator's six-word object. The original owned memory
run and this footprint construct a byte-library run and generic byte frame.
That same frame derives the complete bank for detached, changed, yielded and
exhausted prefixes, before any reference suffix.

The third module uses the resulting prefix byte heap and bank for literal
INCREF of the returned key. Actual table reads derive pool membership. Its
actual counter read is equated to the derived current bank count; actual
signed bounds justify literal eight-byte storage. Prefix and counter events
compose into the byte realization of the SAME original whole yielded run.
All registered integer values and the complete updated bank are derived.

The fourth module derives the key-reference fields needed by the preserved
cursor constructor from actual persistent initialized owner words, exact
current temporary matching and at most one current temporary. Physical
address capacity derives increment room; no initial/future scalar reference
budget is supplied. The ordinary receiver and cursor construct next. For
each actual returned key, that SAME run constructs one after byte heap with
its byte events, valid heap, complete updated bank, actual pointer/counter,
no-deallocation result, retained persistent initialized slots, new head
live temporary, exact total counts, signed count+2 room and stable values.
Slot frames follow the actual advance and reference suffix. Independent byte
realizations are never merged on the basis of equal aligned word projections.

## Scope and remaining job

Iterator byte-bank batch adds four modules and sixteen audited roots. Ordinary initial iterator versus whole integer payload, type and shared-field separation derives counter separation and complete bank transport through actual byte frames. Actual detached, size-changed, scan/yield and exhaustion iterator-prefix writes stay within the six-word iterator object; the SAME prefix word execution constructs its byte-library execution, aligned projection, valid heap, complete initialized integer/reference/type/shared/thread/Boolean bank and stable registered integer values. Literal yielded-key INCREF uses that produced prefix bank and heap, deriving the SAME whole yielded byte execution and updated complete bank. Current persistent initialized pointer words and at most one CURRENT live temporary derive increment room and the actual cursor key-reference fields. Ordinary receiver/cursor/iterator ownership and immediate set-counter observations construct literal reference-next without a scalar future reserve or desired run. The SAME constructed cursor result derives, on every returned key, its registered pointer, counter identity, no-deallocation result, complete byte bank, persistent initialized owning fields, exact head-temporary count matching and continuing signed count+2 room on ONE produced byte heap. Persistent word frames are transported through the actual advance and reference suffix on that heap; equal aligned projections are never used to identify independent byte heaps. No desired after bank, population, field, frame, history or cost certificate is an existence input. Normal exhaustion constructs its literal set-reference suffix through the existing cursor constructor; complete byte-bank transport through exhausted set DECREF/deallocator/GC handoff is not newly claimed. NEXT: use the yielded bank with live transient ownership to construct the SAME graph add, then yielded-key release and normal/error finite/GC caller handoffs. Full caller/constructor integration, birth and registry growth, complete concrete interpreter/global/cache/C-local/register/container/external owning inventory and initialization/source producer, physical dictionary/method/interpreter return/control, installed globals/GIL/ABI/code/binary/compiler/library/allocator/machine and all prior general/full runtime, seed/header/later-stage/root/LCA/sort/snapshot/transaction/backend Delta, consistent d/asymptotic/correctness/correction/evidence/full-paper gates remain OPEN. See PINNED_INTEGER_ITERATOR_BYTE_BANK_REVIEW.md.

Ordinary initial exact owner/count matching, whole payload/type/shared
separation, cursor fields, receiver readiness, immediate set-reference
observations and root/table versus iterator/counter separation remain explicit
representation inputs. They are current observations and geometry, not wanted
postconditions. Complete concrete interpreter ownership enumeration and its
source initialization remain open. The exhausted set DECREF exists through
the cursor constructor, but its complete bank and GC/deallocator handoff do
not follow from the yielded-key theorem.

NEXT: construct the transient-aware integer graph add from this produced
bank and ownership; derive actual yielded-key release, then normal/error
finite/GC caller handoffs. Preserve all earlier source-binding corrections,
old proofs, four false retracted flags, statuses and manuscript editions.
Only the four existing cost rows append roots and this remaining-work scope;
other 183 rows and both full-paper flags are unchanged. Reducible 55 unfinished,
then irreducible 110. Goal active.


Full original guarded audit observed terminal exit 0 at 2026-10-07T21:26:16.929095+00:00:
**658 Lean sources / 5,649 audited roots**, including sixteen new roots
under Lean 4.35.0-rc3. Every new root uses only accepted logical axioms.
Preservation comparison against local capture 2dd6948dc4ad27dab816e72165cbd12817145dd2
(retained report 654 sources / 5,633 roots) passed: all prior axiom sets
and Lean bytes preserved, with exact-prefix appended imports/registrations
and exactly four new sources. All current source/claim/paper/tool hashes
and compiler commit match. All 24 protected inputs are unchanged; all
paths outside the authorized proof/bookkeeping set are unchanged. Only
four cost rows append roots/remaining; other 183 rows, all statuses and
metadata remain unchanged. Every previous Boolean, structured source
correction and four retracted false flags remains unchanged. Original
checker constraints, hard quotas and inventory/ledgers passed. Both full-paper
flags remain false; Goal active. Transient-aware graph add/release/caller
composition, exhausted set-counter/GC bank transport and complete concrete
ownership initialization remain open. Independent immutable checkpoint
follows after request terminal/result observation.


Independent immutable checkpoint observed after request terminal exit 0;
local .lnf-grind/result.json read and confirmed:
`20261007T212726Z-97b663362aba` (commit `97b663362aba8862e7d74d429ae5211bdd479d2d`),
checked 2026-10-07T21:27:34.904126+00:00; **658 sources / 5,649 roots**
under leanprover/lean4:v4.35.0-rc3. Verified, atomically committed and
all original checker constraints passed. Both full-paper flags remain
false; counts unchanged. Reducible 55 unfinished, then irreducible 110.
Claims SHA-256: d3d8ee013c12c524edbc07a21f0ee4e67904a17e9f5cfecddbb7bfae17e7aba5.
Bundle SHA-256: d51a07ead72735cb6d5bd5d45cd0819a5eebfef088e34ceb5d027dd0f042b5c8.
Artifacts SHA-256: d1a406dccb1f457104ac20fda8fcb9a94b9f466ea6293f7a296e9231242e2131.
NEXT: construct the SAME transient-aware graph add using the yielded
byte bank and live owning-reference matching, then actual yielded-key
release and normal/error finite/GC caller handoffs. Exhausted set-counter/GC
bank transport and complete concrete owner initialization remain open.
Both papers incomplete; Goal active. Trusted Stop captures this final
documentation before the next substantive turn.
