# All Lean invocations require a resource guard

Every Lean-related executable invocation is a potentially intensive operation.
This includes `lean`, `leanchecker`, Lake, version/help queries, evaluators,
dependency queries and diagnostic modes. Never infer that a flag is harmless.
Read the pinned installed source or official documentation to discover flags.

- Locally, use the existing `lnf/formal/tools/memory_exec.py` process-tree
  guard and its shared mutex. Run one verification job at a time; do not bypass
  failures or change its verified limits.
- Remotely, run Lean utilities only inside a verified process-tree cgroup on
  the authorized `.111`/`.78` servers, with at most8GB aggregate, no swap and
  the existing time/process limits. Run only one intensive research job at a
  time. Verify limits before invoking a utility, including help/version modes.
- Plain file reads, source searches and process/cgroup observations may remain
  read-only lightweight commands. They must not invoke a Lean executable.
- Do not run research on `.79`. Preserve LNF's manual pause/STOP marker and
  disabled retrieval/watchers. BFS `.111` retrieval has standing authorization;
  that permission does not extend to unrelated checkpoint retrieval.

This rule follows a real incident on2026-10-27: an unguarded
`leanchecker --help` invocation unexpectedly allocated very large resident
memory. The identified process was killed, both associated processes were
confirmed gone, and its output is excluded from verification evidence. The
separate proof audit's8GB/no-swap cgroup remained active. This is not evidence
that the aggregate session limit was respected during the incident.
