Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[1495/1495] Compile LNF.Reducible.SourceUfRestoreGraphFrames
Build: 1 compiled, 1494 exact cache hits.
Kernel root/axiom output retained in axiom_audit.log; 9974 roots.
Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 209, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/check.py", line 130, in main
    raise ValueError(f'Unaudited local theorem declarations: {sorted(own_theorems-observed.keys())}')
ValueError: Unaudited local theorem declarations: ['LNF.Reducible.DfsD3.sourceUfInsertionRestore_graphDictionaryFrame']
