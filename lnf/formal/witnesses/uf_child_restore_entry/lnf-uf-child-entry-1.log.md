Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[240/240] Compile LNF.Reducible.SourceUfChildRestoreEntry
LNF/Reducible/SourceUfChildRestoreEntry.lean:64:38: error: don't know how to synthesize placeholder for argument `owners`
context:
before after : OwnedHeap
target oldRows savedRows tree : Nat
rows : List UfSavedRow
family : Int → StorageRole
role : StorageRole
registry : TreeFieldRegistry before tree
rowOwners : ∀ (row : UfSavedRow), row ∈ rows → before.owners row.row = some (family row.key)
rowsNonPrivate : ∀ (key : Int) (token : Nat), StorageRole.privateStorage token ≠ family key
targetOwner : before.owners target = some role
targetNonPrivate : ∀ (token : Nat), StorageRole.privateStorage token ≠ role
middle✝ : OwnedHeap
dictionaryRun : SourceShallowDictionaryRestoreRun target oldRows middle✝ after
entries✝ : Int → Option Value
order✝ : List Int
iteration : before.heap oldRows = some (Object.dictionary entries✝ order✝)
keys : List.map UfSavedRow.key rows = order✝
loop : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before middle✝
first : PrivateStorageFrame before middle✝
registryMid : TreeFieldRegistry middle✝ tree
owners : middle✝.owners = before.owners
currentOwner : middle✝.owners target = some role
second : PrivateStorageFrame middle✝ after
ownersAfter : after.owners = middle✝.owners
entries : String → Option Value
order : List String
typed : middle✝.heap tree = some (Object.attributes entries order)
registryEnd : TreeFieldRegistry { heap := after.heap, owners := middle✝.owners } tree
⊢ StorageOwners

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfChildRestoreEntry; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfChildRestoreEntry.log
