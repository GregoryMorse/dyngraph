Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[245/245] Compile LNF.Reducible.SourceUfOuterSavedMemory
LNF/Reducible/SourceUfOuterSavedMemory.lean:46:45: error(lean.invalidField): Invalid field notation: Type of
  link
is not known; cannot resolve field `row`

Hint: Consider replacing the field projection with a call to one of the following:
  • `UfSavedLink.row`
  • `UfSavedRow.row`
LNF/Reducible/SourceUfOuterSavedMemory.lean:46:24: error: Application type mismatch: The argument
  links
has type
  state.owners saved.linksList = some (StorageRole.privateStorage 90)
of sort `Prop` but is expected to have type
  ?m.22 link
of sort `Type ?u.18` in the application
  Membership.mem links
LNF/Reducible/SourceUfOuterSavedMemory.lean:55:80: error(lean.unknownIdentifier): Unknown identifier `UfInsertionOuterSavedMemory`

Note: It is not possible to treat `UfInsertionOuterSavedMemory` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfOuterSavedMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfOuterSavedMemory.log
