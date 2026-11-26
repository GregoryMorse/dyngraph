Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[452/452] Compile LNF.Reducible.SourceRegistrationJungle
LNF/Reducible/SourceRegistrationJungle.lean:53:62: error: unexpected identifier; expected '}'
LNF/Reducible/SourceRegistrationJungle.lean:53:9: error: Insufficient number of fields for `⟨...⟩` constructor: Constructor `Exists.intro` has 2 explicit field, but only 1 was provided
LNF/Reducible/SourceRegistrationJungle.lean:53:10: error: Fields missing: `interval_valid`, `pre_injective`, `post_injective`, `interval_laminar`, `events_distinct`, `parent_strict`, `spans`, `ancestry_intervals`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRegistrationJungle; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRegistrationJungle.log
